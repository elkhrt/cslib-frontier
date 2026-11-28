module

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Prod

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Systems over `ZMod 2`, `Res(⊕)` Refutations, and Parity Decision DAGs

Core proof-complexity definitions and structural transformations for resolution over parities
(`Res(⊕)`):

- Linear forms, affine forms, linear equations, and linear systems over `ZMod 2`, together with
  rank, semantic implication, and linear-algebraic satisfiability criteria.
- Linear clauses, `Res(⊕)` derivations and refutations (`ResXorStep`, `ResXorRefutation`) with
  explicit size, width, and depth measures, and simulation of ordinary resolution.
- Parity decision DAGs (`ParityDAG`) with size, width, depth, path-implication invariants, and a
  size-, width-, and depth-preserving transformation `ResXorRefutation.toParityDAG`.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Arithmetic in `ZMod 2` and Boolean conversion -/

/-- Convert a Boolean value to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToF2 : Bool → ZMod 2
  | false => 0
  | true => 1

/-- Convert an element of `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose] def f2ToBool (a : ZMod 2) : Bool := decide (a ≠ 0)

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Every element of `ZMod 2` is self-inverse under addition. -/
@[simp] theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- Negation is the identity in `ZMod 2`. -/
theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  revert a; decide

/-- Subtraction coincides with addition in `ZMod 2`. -/
@[simp] theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

/-- Converting `Bool` to `ZMod 2` and back is the identity. -/
@[simp] theorem f2ToBool_boolToF2 (b : Bool) : f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

/-- Converting `ZMod 2` to `Bool` and back is the identity. -/
@[simp] theorem boolToF2_f2ToBool (a : ZMod 2) : boolToF2 (f2ToBool a) = a := by
  revert a; decide

/-- Boolean negation corresponds to adding `1` in `ZMod 2`. -/
@[simp] theorem boolToF2_not (b : Bool) : boolToF2 (!b) = boolToF2 b + 1 := by
  cases b <;> decide

/-- Adding `1` in `ZMod 2` corresponds to Boolean negation. -/
@[simp] theorem f2ToBool_add_one (a : ZMod 2) : f2ToBool (a + 1) = !f2ToBool a := by
  revert a; decide

/-- `boolToF2` is injective. -/
theorem boolToF2_injective : Function.Injective boolToF2 :=
  Function.LeftInverse.injective f2ToBool_boolToF2

/-- `f2ToBool` is injective. -/
theorem f2ToBool_injective : Function.Injective f2ToBool :=
  Function.LeftInverse.injective boolToF2_f2ToBool

/-- Equivalence between `Bool` and `ZMod 2`. -/
@[expose] def boolEquivF2 : Bool ≃ ZMod 2 where
  toFun := boolToF2
  invFun := f2ToBool
  left_inv := f2ToBool_boolToF2
  right_inv := boolToF2_f2ToBool

/-! ### Linear forms, affine forms, equations, and systems over `ZMod 2` -/

/-- A homogeneous `ZMod 2`-linear form in variables from `X`, given by its coefficient vector. -/
abbrev LinForm (X : Type*) : Type _ := X → ZMod 2

/-- An affine form `f(x) + c` over `ZMod 2`, represented as `(f, c)`. -/
abbrev AffForm (X : Type*) : Type _ := LinForm X × ZMod 2

/-- A linear equation `f(x) = a` over `ZMod 2`, represented as `(f, a)`. -/
abbrev LinEq (X : Type*) : Type _ := LinForm X × ZMod 2

/-- A finite `ZMod 2`-linear system, represented as a list of linear equations. -/
abbrev LinSys (X : Type*) : Type _ := List (LinEq X)

/-- A linear clause (disjunction of `ZMod 2`-linear equations). -/
abbrev LinClause (X : Type*) : Type _ := List (LinEq X)

section LinearAlgebra

variable {X : Type*} [Fintype X]

/-- Evaluate a linear form `f` at an assignment `x : X → ZMod 2`. -/
@[expose] def evalForm (f : LinForm X) (x : X → ZMod 2) : ZMod 2 :=
  ∑ i, f i * x i

/-- Sum expansion of `evalForm`. -/
theorem evalForm_eq_sum (f : LinForm X) (x : X → ZMod 2) :
    evalForm f x = ∑ i, f i * x i := rfl

/-- Evaluate an affine form `(f, c)` at an assignment `x : X → ZMod 2`. -/
@[expose] def evalAff (a : AffForm X) (x : X → ZMod 2) : ZMod 2 :=
  evalForm a.1 x + a.2

/-- Expansion of `evalAff` into linear and constant parts. -/
theorem evalAff_eq (a : AffForm X) (x : X → ZMod 2) :
    evalAff a x = evalForm a.1 x + a.2 := rfl

/-- `evalForm` vanishes on the zero form. -/
@[simp] theorem evalForm_zero (x : X → ZMod 2) : evalForm (0 : LinForm X) x = 0 := by
  simp [evalForm]

/-- `evalForm` vanishes on the zero assignment. -/
@[simp] theorem evalForm_apply_zero (f : LinForm X) : evalForm f (0 : X → ZMod 2) = 0 := by
  simp [evalForm]

/-- `evalForm` is additive in the form. -/
@[simp] theorem evalForm_add (f g : LinForm X) (x : X → ZMod 2) :
    evalForm (f + g) x = evalForm f x + evalForm g x := by
  simp [evalForm, add_mul, Finset.sum_add_distrib]

/-- `evalForm` is additive in the assignment. -/
@[simp] theorem evalForm_apply_add (f : LinForm X) (x y : X → ZMod 2) :
    evalForm f (x + y) = evalForm f x + evalForm f y := by
  simp [evalForm, mul_add, Finset.sum_add_distrib]

/-- `evalForm` is homogeneous in the form. -/
@[simp] theorem evalForm_smul (c : ZMod 2) (f : LinForm X) (x : X → ZMod 2) :
    evalForm (c • f) x = c * evalForm f x := by
  simp [evalForm, Finset.mul_sum, mul_assoc]

/-- Evaluating a single-variable linear form `Pi.single i 1` returns `x i`. -/
@[simp] theorem evalForm_single [DecidableEq X] (i : X) (x : X → ZMod 2) :
    evalForm (Pi.single i (1 : ZMod 2)) x = x i := by
  simp [evalForm, Pi.single_apply]

/-- An assignment `x` satisfies the linear equation `(f, a)` when `f(x) = a`. -/
@[expose] def LinEq.Satisfies (x : X → ZMod 2) (e : LinEq X) : Prop :=
  evalForm e.1 x = e.2

/-- Negate a linear equation `f = a` over `ZMod 2` to `f = a + 1`. -/
@[expose] def LinEq.negate (e : LinEq X) : LinEq X := (e.1, e.2 + 1)

/-- Negating a linear equation flips satisfaction. -/
theorem LinEq.satisfies_negate_iff (x : X → ZMod 2) (e : LinEq X) :
    e.negate.Satisfies x ↔ ¬ e.Satisfies x := by
  rcases e with ⟨f, a⟩
  simp only [LinEq.Satisfies, LinEq.negate]
  rcases zmod2_eq_zero_or_one (evalForm f x) with h | h <;>
    rcases zmod2_eq_zero_or_one a with ha | ha <;> simp [h, ha]

/-- The zero equation `(0, 0)` is satisfied by every assignment. -/
@[simp] theorem LinEq.satisfies_zero (x : X → ZMod 2) :
    LinEq.Satisfies x (0 : LinEq X) := by
  simp [LinEq.Satisfies]

/-- Adding two satisfied linear equations yields a satisfied linear equation. -/
theorem LinEq.satisfies_add {x : X → ZMod 2} {e₁ e₂ : LinEq X}
    (h₁ : e₁.Satisfies x) (h₂ : e₂.Satisfies x) : (e₁ + e₂).Satisfies x := by
  simp only [LinEq.Satisfies] at h₁ h₂ ⊢
  simp [h₁, h₂]

/-- Scaling a satisfied linear equation yields a satisfied linear equation. -/
theorem LinEq.satisfies_smul {x : X → ZMod 2} (c : ZMod 2) {e : LinEq X}
    (h : e.Satisfies x) : (c • e).Satisfies x := by
  simp only [LinEq.Satisfies] at h ⊢
  simp [h]

/-- An assignment `x` satisfies a linear system `Φ` when it satisfies every equation in `Φ`. -/
@[expose] def LinSys.Satisfies (x : X → ZMod 2) (Φ : LinSys X) : Prop :=
  ∀ e ∈ Φ, e.Satisfies x

/-- A linear system `Φ` is satisfiable if some assignment satisfies all its equations. -/
@[expose] def LinSys.Satisfiable (Φ : LinSys X) : Prop :=
  ∃ x : X → ZMod 2, Φ.Satisfies x

/-- Semantic implication `Φ₁ ⊨ Φ₂` between linear systems. -/
@[expose] def LinSys.Implies (Φ₁ Φ₂ : LinSys X) : Prop :=
  ∀ x : X → ZMod 2, Φ₁.Satisfies x → Φ₂.Satisfies x

/-- The set `L(Φ)` of linear forms appearing in a linear system `Φ`. -/
@[expose] def LinSys.forms (Φ : LinSys X) : Set (LinForm X) :=
  {f | ∃ a, (f, a) ∈ Φ}

/-- The `ZMod 2`-linear span `⟨L(Φ)⟩` of the linear forms of `Φ`. -/
@[expose] def LinSys.spanForms (Φ : LinSys X) : Submodule (ZMod 2) (LinForm X) :=
  Submodule.span (ZMod 2) Φ.forms

/-- The `ZMod 2`-linear span of the equations in `Φ` inside `LinEq X`. -/
@[expose] def LinSys.spanEqs (Φ : LinSys X) : Submodule (ZMod 2) (LinEq X) :=
  Submodule.span (ZMod 2) {e | e ∈ Φ}

/-- The rank `dim ⟨L(Φ)⟩` of a linear system `Φ`. -/
@[expose] noncomputable def LinSys.rank (Φ : LinSys X) : ℕ :=
  Module.finrank (ZMod 2) Φ.spanForms

omit [Fintype X] in
/-- Membership characterization for `LinSys.forms`. -/
theorem LinSys.mem_forms_iff {Φ : LinSys X} {f : LinForm X} :
    f ∈ LinSys.forms Φ ↔ ∃ a, (f, a) ∈ Φ := Iff.rfl

omit [Fintype X] in
/-- The empty linear system has no linear forms. -/
@[simp] theorem LinSys.forms_nil : LinSys.forms ([] : LinSys X) = ∅ := by
  ext f; simp [LinSys.forms]

omit [Fintype X] in
/-- Explicit span formula for `LinSys.spanForms`. -/
theorem LinSys.spanForms_eq_span (Φ : LinSys X) :
    LinSys.spanForms Φ = Submodule.span (ZMod 2) (LinSys.forms Φ) := rfl

omit [Fintype X] in
/-- The empty linear system has trivial span of forms. -/
@[simp] theorem LinSys.spanForms_nil : LinSys.spanForms ([] : LinSys X) = ⊥ := by
  simp [LinSys.spanForms]

omit [Fintype X] in
/-- Explicit span formula for `LinSys.spanEqs`. -/
theorem LinSys.spanEqs_eq_span (Φ : LinSys X) :
    LinSys.spanEqs Φ = Submodule.span (ZMod 2) {e | e ∈ Φ} := rfl

omit [Fintype X] in
/-- Characterization of `LinSys.rank` as `Module.finrank`. -/
theorem LinSys.rank_eq_finrank (Φ : LinSys X) :
    LinSys.rank Φ = Module.finrank (ZMod 2) (LinSys.spanForms Φ) := rfl

/-- Characterization of `LinEq.Satisfies`. -/
theorem LinEq.satisfies_iff (x : X → ZMod 2) (e : LinEq X) :
    e.Satisfies x ↔ evalForm e.1 x = e.2 := Iff.rfl

/-- Every assignment satisfies the empty linear system. -/
@[simp] theorem LinSys.satisfies_nil (x : X → ZMod 2) : LinSys.Satisfies x ([] : LinSys X) := by
  intro e he
  cases he

/-- The empty linear system is satisfiable. -/
@[simp] theorem LinSys.satisfiable_nil : LinSys.Satisfiable ([] : LinSys X) :=
  ⟨0, satisfies_nil 0⟩

/-- Satisfaction of a cons linear system splits into head and tail. -/
theorem LinSys.satisfies_cons_iff {x : X → ZMod 2} {e : LinEq X} {Φ : LinSys X} :
    LinSys.Satisfies x (e :: Φ) ↔ e.Satisfies x ∧ Φ.Satisfies x := by
  simp [LinSys.Satisfies]

/-- Satisfaction of an appended linear system splits into left and right parts. -/
theorem LinSys.satisfies_append_iff {x : X → ZMod 2} {Φ₁ Φ₂ : LinSys X} :
    LinSys.Satisfies x (Φ₁ ++ Φ₂) ↔ Φ₁.Satisfies x ∧ Φ₂.Satisfies x := by
  simp only [LinSys.Satisfies, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun ⟨h₁, h₂⟩ e he => he.elim (h₁ e) (h₂ e)⟩

/-- Semantic implication is reflexive. -/
theorem LinSys.Implies.refl (Φ : LinSys X) : Φ.Implies Φ := fun _ h => h

/-- Semantic implication is transitive. -/
theorem LinSys.Implies.trans {Φ₁ Φ₂ Φ₃ : LinSys X}
    (h₁₂ : Φ₁.Implies Φ₂) (h₂₃ : Φ₂.Implies Φ₃) : Φ₁.Implies Φ₃ :=
  fun x hx => h₂₃ x (h₁₂ x hx)

omit [Fintype X] in
/-- The empty linear system has rank `0`. -/
@[simp] theorem LinSys.rank_nil : LinSys.rank ([] : LinSys X) = 0 := by
  rw [LinSys.rank, LinSys.spanForms_nil]
  exact finrank_bot _ _

/-- If `x` satisfies `Φ`, then `x` satisfies every equation in `Φ.spanEqs`. -/
theorem LinSys.satisfies_spanEqs {x : X → ZMod 2} {Φ : LinSys X} (hx : Φ.Satisfies x)
    {e : LinEq X} (he : e ∈ Φ.spanEqs) : e.Satisfies x := by
  induction he using Submodule.span_induction with
  | mem e hm => exact hx e hm
  | zero => exact LinEq.satisfies_zero x
  | add _ _ _ _ ih₁ ih₂ => exact LinEq.satisfies_add ih₁ ih₂
  | smul c _ _ ih => exact LinEq.satisfies_smul c ih

/-- **Linear-algebraic satisfiability criterion**: a `ZMod 2`-linear system `Φ` is satisfiable
if and only if the contradictory equation `(0, 1)` does not belong to `Φ.spanEqs`. -/
theorem LinSys.satisfiable_iff_zero_one_notMem_spanEqs (Φ : LinSys X) :
    Φ.Satisfiable ↔ ((0, 1) : LinEq X) ∉ Φ.spanEqs := by
  classical
  constructor
  · rintro ⟨x, hx⟩ hmem
    have h01 := satisfies_spanEqs hx hmem
    simp [LinEq.Satisfies] at h01
  · intro hnot
    obtain ⟨ψ, hψ1, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
    have hψ_one : ψ (0, 1) = 1 := by
      rcases zmod2_eq_zero_or_one (ψ (0, 1)) with h | h
      · exact absurd h hψ1
      · exact h
    refine ⟨fun i => ψ (Pi.single i 1, 0), fun e he => ?_⟩
    rcases e with ⟨f, a⟩
    have hmem : (f, a) ∈ LinearMap.ker ψ := hker (Submodule.subset_span he)
    have hdecomp : ((f, a) : LinEq X) =
        (∑ i : X, f i • ((Pi.single i 1, 0) : LinEq X)) + a • ((0, 1) : LinEq X) := by
      ext i
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    have hzero : ψ (f, a) = 0 := hmem
    rw [hdecomp, map_add, map_sum, map_smul, hψ_one, smul_eq_mul, mul_one] at hzero
    simp only [map_smul, smul_eq_mul] at hzero
    change evalForm f (fun i => ψ (Pi.single i 1, 0)) = a
    have hsum : evalForm f (fun i => ψ (Pi.single i 1, 0)) + a = 0 := hzero
    have := congrArg (· + a) hsum
    simpa [add_assoc] using this

/-- **Linear-algebraic semantic implication criterion**: a satisfiable `ZMod 2`-linear system `Φ`
semantically implies an equation `e` if and only if `e ∈ Φ.spanEqs`. -/
theorem LinSys.implies_eq_iff_mem_spanEqs {Φ : LinSys X} (hsat : Φ.Satisfiable) (e : LinEq X) :
    (∀ x, Φ.Satisfies x → e.Satisfies x) ↔ e ∈ Φ.spanEqs := by
  constructor
  · intro himp
    have hunsat : ¬ LinSys.Satisfiable (e.negate :: Φ) := by
      rintro ⟨x, hx⟩
      rw [satisfies_cons_iff, LinEq.satisfies_negate_iff] at hx
      exact hx.1 (himp x hx.2)
    rw [satisfiable_iff_zero_one_notMem_spanEqs, not_not] at hunsat
    have hspan : LinSys.spanEqs (e.negate :: Φ) =
        Submodule.span (ZMod 2) (insert e.negate {d | d ∈ Φ}) := by
      rw [LinSys.spanEqs]
      congr 1
      ext d
      simp
    rw [hspan, Submodule.mem_span_insert] at hunsat
    obtain ⟨c, z, hz, heq⟩ := hunsat
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp only [zero_smul, zero_add] at heq
      exact absurd (heq ▸ hz) ((satisfiable_iff_zero_one_notMem_spanEqs Φ).1 hsat)
    · simp only [one_smul] at heq
      have hz_eq : e = z := by
        rcases e with ⟨f, a⟩
        rcases z with ⟨g, b⟩
        simp only [LinEq.negate, Prod.mk_add_mk, Prod.mk.injEq] at heq
        ext i
        · have h : (0 : ZMod 2) = f i + g i := congrFun heq.1 i
          dsimp only
          rcases zmod2_eq_zero_or_one (f i) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (g i) with h2 | h2 <;>
            rw [h1, h2] at h ⊢
          · exact absurd h (by decide)
          · exact absurd h (by decide)
        · have h := heq.2
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
            first | rfl | exact absurd h (by decide)
      exact hz_eq ▸ hz
  · intro hmem x hx
    exact satisfies_spanEqs hx hmem

/-- If `Φ₁` is satisfiable and semantically implies `Φ₂`, then `Φ₂.spanEqs ≤ Φ₁.spanEqs`. -/
theorem LinSys.spanEqs_le_of_implies {Φ₁ Φ₂ : LinSys X}
    (hsat : Φ₁.Satisfiable) (himp : Φ₁.Implies Φ₂) : Φ₂.spanEqs ≤ Φ₁.spanEqs := by
  refine Submodule.span_le.2 fun e he => ?_
  exact (implies_eq_iff_mem_spanEqs hsat e).1 (fun x hx => himp x hx e he)

omit [Fintype X] in
/-- Mapping `Prod.fst` sends `Φ.spanEqs` onto `Φ.spanForms`. -/
theorem LinSys.map_fst_spanEqs (Φ : LinSys X) :
    (LinSys.spanEqs Φ).map (LinearMap.fst (ZMod 2) (LinForm X) (ZMod 2)) = LinSys.spanForms Φ := by
  rw [LinSys.spanEqs, Submodule.map_span, LinSys.spanForms]
  congr 1
  ext f
  simp [LinSys.forms]

/-- If `Φ₁` is satisfiable and semantically implies `Φ₂`, then `Φ₂.spanForms ≤ Φ₁.spanForms`. -/
theorem LinSys.spanForms_le_of_implies {Φ₁ Φ₂ : LinSys X}
    (hsat : Φ₁.Satisfiable) (himp : Φ₁.Implies Φ₂) : Φ₂.spanForms ≤ Φ₁.spanForms := by
  rw [← map_fst_spanEqs Φ₂, ← map_fst_spanEqs Φ₁]
  exact Submodule.map_mono (spanEqs_le_of_implies hsat himp)

/-- For a satisfiable system `Φ`, `finrank (ZMod 2) Φ.spanEqs = Φ.rank`. -/
theorem LinSys.finrank_spanEqs_eq_rank {Φ : LinSys X} (hsat : Φ.Satisfiable) :
    Module.finrank (ZMod 2) Φ.spanEqs = Φ.rank := by
  let π : Φ.spanEqs →ₗ[ZMod 2] Φ.spanForms :=
    (LinearMap.fst (ZMod 2) (LinForm X) (ZMod 2)).restrict fun e he => by
      rw [← map_fst_spanEqs Φ]
      exact ⟨e, he, rfl⟩
  have hbij : Function.Bijective π := by
    constructor
    · intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      ext : 1
      have hf : e₁.1 = e₂.1 := congrArg Subtype.val hEq
      have hsub : e₁ + e₂ ∈ Φ.spanEqs := Φ.spanEqs.add_mem he₁ he₂
      have h0 : (e₁ + e₂).1 = 0 := by
        ext i
        simp [hf]
      have hsnd : (e₁ + e₂).2 = 0 := by
        rcases zmod2_eq_zero_or_one (e₁ + e₂).2 with h | h
        · exact h
        · have h01 : ((0, 1) : LinEq X) = e₁ + e₂ := Prod.ext h0.symm h.symm
          exact absurd (h01 ▸ hsub) ((satisfiable_iff_zero_one_notMem_spanEqs Φ).1 hsat)
      rcases e₁ with ⟨f₁, a₁⟩
      rcases e₂ with ⟨f₂, a₂⟩
      simp only [Prod.fst_add, Prod.snd_add] at h0 hsnd
      refine Prod.ext hf ?_
      have := congrArg (· + a₂) hsnd
      simpa [add_assoc] using this
    · rintro ⟨f, hf⟩
      rw [← map_fst_spanEqs Φ] at hf
      obtain ⟨e, he, rfl⟩ := hf
      exact ⟨⟨e, he⟩, rfl⟩
  exact (LinearEquiv.ofBijective π hbij).finrank_eq

/-- If `f ∈ Φ.spanForms`, then `Φ` fixes `evalForm f` to a constant on all its solutions. -/
theorem LinSys.exists_val_of_mem_spanForms {Φ : LinSys X}
    {f : LinForm X} (hf : f ∈ Φ.spanForms) :
    ∃ γ : ZMod 2, ∀ x, Φ.Satisfies x → evalForm f x = γ := by
  rw [← map_fst_spanEqs Φ] at hf
  obtain ⟨⟨g, γ⟩, hmem, hg⟩ := hf
  dsimp at hg
  subst hg
  exact ⟨γ, fun x hx => satisfies_spanEqs hx hmem⟩

end LinearAlgebra

/-! ### Linear clauses and `Res(⊕)` refutations -/

section ResXor

variable {X : Type*} [Fintype X]

/-- An assignment `x` satisfies a linear clause `C` when it satisfies at least one equation. -/
@[expose] def LinClause.Satisfies (x : X → ZMod 2) (C : LinClause X) : Prop :=
  ∃ e ∈ C, e.Satisfies x

/-- Negating a linear clause `⋁ (fᵢ = aᵢ)` produces the linear system `⋀ (fᵢ = aᵢ + 1)`. -/
@[expose] def LinClause.negate (C : LinClause X) : LinSys X :=
  C.map LinEq.negate

omit [Fintype X] in
/-- Negating the empty linear clause gives the empty linear system. -/
@[simp] theorem LinClause.negate_nil : LinClause.negate ([] : LinClause X) = [] := rfl

/-- `C.negate` is satisfied by `x` if and only if `C` is falsified by `x`. -/
theorem LinClause.satisfies_negate_iff (x : X → ZMod 2) (C : LinClause X) :
    C.negate.Satisfies x ↔ ¬ C.Satisfies x := by
  simp only [LinClause.negate, LinSys.Satisfies, LinClause.Satisfies, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, LinEq.satisfies_negate_iff, not_exists,
    not_and]

/-- Embed a plain propositional clause as a linear clause over `ZMod 2`. -/
@[expose] def Clause.toLinClause [DecidableEq X] (c : Clause X) : LinClause X :=
  c.map fun l => (Pi.single l.1 1, boolToF2 l.2)

omit [Fintype X] in
/-- Embedding the empty clause yields the empty linear clause. -/
@[simp] theorem Clause.toLinClause_nil [DecidableEq X] :
    Clause.toLinClause ([] : Clause X) = [] := rfl

omit [Fintype X] in
/-- Membership characterization for `Clause.toLinClause`. -/
theorem Clause.mem_toLinClause_iff [DecidableEq X] (c : Clause X) (e : LinEq X) :
    e ∈ Clause.toLinClause c ↔ ∃ l ∈ c, (Pi.single l.1 1, boolToF2 l.2) = e :=
  List.mem_map

/-- `Clause.toLinClause c` has the same Boolean semantics as `c`. -/
theorem Clause.satisfies_toLinClause_iff [DecidableEq X] (x : X → ZMod 2) (c : Clause X) :
    (Clause.toLinClause c).Satisfies x ↔ c.eval (fun v => f2ToBool (x v)) = true := by
  rw [Clause.eval_eq_true_iff]
  simp only [Clause.toLinClause, LinClause.Satisfies, List.mem_map, exists_exists_and_eq_and,
    LinEq.Satisfies, evalForm_single]
  constructor
  · rintro ⟨l, hl, hxl⟩
    exact ⟨l, hl, by rw [hxl, f2ToBool_boolToF2]⟩
  · rintro ⟨l, hl, hxl⟩
    exact ⟨l, hl, by rw [← hxl, boolToF2_f2ToBool]⟩

/-- A single inference step at line `i` of a `Res(⊕)` refutation of `φ`. -/
inductive ResXorStep [DecidableEq X] (φ : CNF X) {s : ℕ}
    (lines : Fin s → LinClause X) (i : Fin s) : Type _
  /-- Initial clause of `φ`. -/
  | axiomClause (c : Clause X) (hc : c ∈ φ) (heq : lines i = Clause.toLinClause c)
  /-- Resolution over a linear form `f`: from `C ∨ (f = a)` and `D ∨ (f = a + 1)` infer `C ∨ D`. -/
  | resolve (j k : Fin s) (hj : j < i) (hk : k < i) (f : LinForm X) (a : ZMod 2)
      (C D : LinClause X)
      (hC : ∀ e, e ∈ lines j ↔ e ∈ C ∨ e = (f, a))
      (hD : ∀ e, e ∈ lines k ↔ e ∈ D ∨ e = (f, a + 1))
      (hCD : ∀ e, e ∈ lines i ↔ e ∈ C ∨ e ∈ D)
  /-- Semantic weakening rule: from `C` infer `D` whenever `C ⊨ D`. -/
  | weaken (j : Fin s) (hj : j < i)
      (himp : ∀ x, (lines j).Satisfies x → (lines i).Satisfies x)

/-- A `Res(⊕)` refutation of a CNF formula `φ`. -/
structure ResXorRefutation [DecidableEq X] (φ : CNF X) where
  /-- Number of linear clauses (size) in the refutation. -/
  size : ℕ
  /-- The refutation has at least one line. -/
  size_pos : 0 < size
  /-- The sequence of linear clauses `C₁, …, Cₛ`. -/
  lines : Fin size → LinClause X
  /-- Justification of each line by axiom, resolution, or semantic weakening. -/
  steps : ∀ i : Fin size, ResXorStep φ lines i
  /-- The final line is the empty linear clause. -/
  last_empty : lines ⟨size - 1, Nat.sub_lt size_pos Nat.one_pos⟩ = []

namespace ResXorRefutation

variable [DecidableEq X] {φ : CNF X}

/-- Number of resolution steps along the longest path from an initial clause to line `i`
(weakening steps are not counted). -/
def stepDepth (R : ResXorRefutation φ) (i : Fin R.size) : ℕ :=
  match R.steps i with
  | .axiomClause _ _ _ => 0
  | .resolve j k _hj _hk _ _ _ _ _ _ _ => max (R.stepDepth j) (R.stepDepth k) + 1
  | .weaken j _hj _ => R.stepDepth j
termination_by i.val
decreasing_by
  all_goals first | exact _hj | exact _hk

/-- Depth of a `Res(⊕)` refutation: maximum number of resolution steps on a path to the empty
clause. -/
def depth (R : ResXorRefutation φ) : ℕ :=
  R.stepDepth ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩

/-- Width of a `Res(⊕)` refutation: maximal rank of the negation of a linear clause. -/
noncomputable def width (R : ResXorRefutation φ) : ℕ :=
  Finset.univ.sup fun i => (R.lines i).negate.rank

/-- Follow weakening steps from line `i` until reaching an axiom or resolution step. -/
def bypass (R : ResXorRefutation φ) (i : Fin R.size) : Fin R.size :=
  match R.steps i with
  | .weaken j _hj _ => R.bypass j
  | _ => i
termination_by i.val
decreasing_by exact _hj

/-- `bypass` never increases the line index. -/
theorem bypass_le (R : ResXorRefutation φ) (i : Fin R.size) : (R.bypass i).val ≤ i.val := by
  conv_lhs => unfold bypass
  cases hst : R.steps i with
  | axiomClause _ _ _ => exact le_rfl
  | resolve _ _ _ _ _ _ _ _ _ _ _ => exact le_rfl
  | weaken j hj _ => exact (R.bypass_le j).trans (Nat.le_of_lt hj)
termination_by i.val

/-- `bypass` preserves `stepDepth`. -/
theorem stepDepth_bypass (R : ResXorRefutation φ) (i : Fin R.size) :
    R.stepDepth (R.bypass i) = R.stepDepth i := by
  cases hst : R.steps i with
  | axiomClause _ _ _ =>
    have hb : R.bypass i = i := by conv_lhs => unfold bypass; simp [hst]
    rw [hb]
  | resolve _ _ _ _ _ _ _ _ _ _ _ =>
    have hb : R.bypass i = i := by conv_lhs => unfold bypass; simp [hst]
    rw [hb]
  | weaken j hj _ =>
    have hb : R.bypass i = R.bypass j := by conv_lhs => unfold bypass; simp [hst]
    have hd : R.stepDepth i = R.stepDepth j := by conv_lhs => unfold stepDepth; simp [hst]
    rw [hb, hd]
    exact R.stepDepth_bypass j
termination_by i.val

/-- Negated clauses imply their weakened predecessors across `bypass`. -/
theorem negate_implies_bypass (R : ResXorRefutation φ) (i : Fin R.size) :
    (R.lines i).negate.Implies (R.lines (R.bypass i)).negate := by
  cases hst : R.steps i with
  | axiomClause _ _ _ =>
    have hb : R.bypass i = i := by conv_lhs => unfold bypass; simp [hst]
    rw [hb]
    exact LinSys.Implies.refl _
  | resolve _ _ _ _ _ _ _ _ _ _ _ =>
    have hb : R.bypass i = i := by conv_lhs => unfold bypass; simp [hst]
    rw [hb]
    exact LinSys.Implies.refl _
  | weaken j hj himp =>
    have hb : R.bypass i = R.bypass j := by conv_lhs => unfold bypass; simp [hst]
    rw [hb]
    refine LinSys.Implies.trans ?_ (R.negate_implies_bypass j)
    intro x hx
    rw [LinClause.satisfies_negate_iff] at hx ⊢
    exact fun h => hx (himp x h)
termination_by i.val

/-- Every bypassed node is an axiom or a resolution step (never a weakening step). -/
theorem bypass_not_weaken (R : ResXorRefutation φ) (i : Fin R.size) :
    ∀ j hj himp, R.steps (R.bypass i) ≠ ResXorStep.weaken j hj himp := by
  intro j hj himp
  cases hst : R.steps i with
  | axiomClause c hc heq =>
    have hb : R.bypass i = i := by conv_lhs => unfold bypass; simp [hst]
    revert hj himp
    rw [hb]
    intro hj himp hwe
    rw [hst] at hwe
    cases hwe
  | resolve j₁ k₁ hj₁ hk₁ f a C D hC hD hCD =>
    have hb : R.bypass i = i := by conv_lhs => unfold bypass; simp [hst]
    revert hj himp
    rw [hb]
    intro hj himp hwe
    rw [hst] at hwe
    cases hwe
  | weaken j' hj' himp' =>
    have hb : R.bypass i = R.bypass j' := by conv_lhs => unfold bypass; simp [hst]
    revert hj himp
    rw [hb]
    intro hj himp
    exact R.bypass_not_weaken j' j hj himp
termination_by i.val
decreasing_by exact hj'

/-- `bypass` is idempotent. -/
theorem bypass_idem (R : ResXorRefutation φ) (i : Fin R.size) :
    R.bypass (R.bypass i) = R.bypass i := by
  conv_lhs => unfold bypass
  cases hst : R.steps (R.bypass i) with
  | axiomClause _ _ _ => rfl
  | resolve _ _ _ _ _ _ _ _ _ _ _ => rfl
  | weaken j hj himp => exact absurd hst (R.bypass_not_weaken i j hj himp)

/-- `stepDepth` at an axiom line is `0`. -/
theorem stepDepth_axiomClause (R : ResXorRefutation φ) {i : Fin R.size} {c : Clause X}
    {hc : c ∈ φ} {heq : R.lines i = Clause.toLinClause c}
    (h : R.steps i = .axiomClause c hc heq) : R.stepDepth i = 0 := by
  conv_lhs => unfold stepDepth
  rw [h]

/-- `stepDepth` at a resolution line is `max (stepDepth j) (stepDepth k) + 1`. -/
theorem stepDepth_resolve (R : ResXorRefutation φ) {i j k : Fin R.size} {hj : j < i} {hk : k < i}
    {f : LinForm X} {a : ZMod 2} {C D : LinClause X}
    {hC : ∀ e, e ∈ R.lines j ↔ e ∈ C ∨ e = (f, a)}
    {hD : ∀ e, e ∈ R.lines k ↔ e ∈ D ∨ e = (f, a + 1)}
    {hCD : ∀ e, e ∈ R.lines i ↔ e ∈ C ∨ e ∈ D}
    (h : R.steps i = .resolve j k hj hk f a C D hC hD hCD) :
    R.stepDepth i = max (R.stepDepth j) (R.stepDepth k) + 1 := by
  conv_lhs => unfold stepDepth
  rw [h]

/-- `stepDepth` at a weakening line equals `stepDepth` of its premise. -/
theorem stepDepth_weaken (R : ResXorRefutation φ) {i j : Fin R.size} {hj : j < i}
    {himp : ∀ x, (R.lines j).Satisfies x → (R.lines i).Satisfies x}
    (h : R.steps i = .weaken j hj himp) : R.stepDepth i = R.stepDepth j := by
  conv_lhs => unfold stepDepth
  rw [h]

/-- Characterization of `ResXorRefutation.depth` in terms of `stepDepth`. -/
theorem depth_eq_stepDepth (R : ResXorRefutation φ) :
    R.depth = R.stepDepth ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩ := by
  unfold depth; rfl

end ResXorRefutation

/-- every resolution refutation (`Cslib.Logic.PL.CNF.IsProof` deriving `[]`)
yields a `Res(⊕)` refutation of at most the same size. -/
theorem exists_resXorRefutation_of_isProof [DecidableEq X] {φ : CNF X} {ls : List (Clause X)}
    (hp : φ.IsProof ls) (hnil : [] ∈ ls) :
    ∃ R : ResXorRefutation φ, R.size ≤ ls.length := by
  classical
 -- Build lines in forward order by reversing `ls` up to the first occurrence of `[]`.
  let rev := ls.reverse
  have hrev_len : rev.length = ls.length := List.length_reverse
  have hnil_rev : [] ∈ rev := List.mem_reverse.2 hnil
  have hrev_pos : 0 < rev.length := List.length_pos_of_mem hnil_rev
 -- Helper: every prefix of `ls` is a proof; work by direct induction on `hp` building an
 -- indexed proof of all lines of `ls` in reverse order.
  have hbuild : ∀ {ls' : List (Clause X)}, φ.IsProof ls' →
      ∃ (s : ℕ) (lines : Fin s → LinClause X),
        s = ls'.length ∧
        (∀ i : Fin s, ∃ c ∈ ls', lines i = Clause.toLinClause c) ∧
        (∀ c ∈ ls', ∃ i : Fin s, lines i = Clause.toLinClause c) ∧
        ∀ i : Fin s, Nonempty (ResXorStep φ lines i) := by
    intro ls' hp'
    induction hp' with
    | nil =>
      exact ⟨0, Fin.elim0, rfl, fun i => i.elim0, fun _ hc => absurd hc List.not_mem_nil,
        fun i => i.elim0⟩
    | @mem ls0 c h0 hc ih =>
      obtain ⟨s, lines, rfl, hsub, hmem, hsteps⟩ := ih
      let lines' : Fin (ls0.length + 1) → LinClause X :=
        Fin.snoc lines (Clause.toLinClause c)
      refine ⟨ls0.length + 1, lines', rfl, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact ⟨c, List.mem_cons_self, by simp [lines']⟩
        · obtain ⟨d, hd, hdj⟩ := hsub j
          exact ⟨d, List.mem_cons_of_mem _ hd, by simpa [lines'] using hdj⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨Fin.last ls0.length, by simp [lines']⟩
        · obtain ⟨j, hj⟩ := hmem d hd
          exact ⟨j.castSucc, by simpa [lines'] using hj⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact ⟨ResXorStep.axiomClause c hc (by simp [lines'])⟩
        · obtain ⟨st⟩ := hsteps j
          cases st with
          | axiomClause d hd heq =>
            exact ⟨ResXorStep.axiomClause d hd (by simpa [lines'] using heq)⟩
          | resolve j₁ j₂ hj₁ hj₂ f a C D hC hD hCD =>
            refine ⟨ResXorStep.resolve j₁.castSucc j₂.castSucc
              (Fin.castSucc_lt_castSucc_iff.2 hj₁) (Fin.castSucc_lt_castSucc_iff.2 hj₂)
              f a C D ?_ ?_ ?_⟩
            · simpa [lines'] using hC
            · simpa [lines'] using hD
            · simpa [lines'] using hCD
          | weaken j₁ hj₁ himp =>
            exact ⟨ResXorStep.weaken j₁.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj₁)
              (by simpa [lines'] using himp)⟩
    | @resolvent ls0 c₁ c₂ v h0 h₁ h₂ hv₁ hv₂ ih =>
      obtain ⟨s, lines, rfl, hsub, hmem, hsteps⟩ := ih
      obtain ⟨i₁, hi₁⟩ := hmem c₁ h₁
      obtain ⟨i₂, hi₂⟩ := hmem c₂ h₂
      let lines' : Fin (ls0.length + 1) → LinClause X :=
        Fin.snoc lines (Clause.toLinClause (c₁.resolvent c₂ v))
      refine ⟨ls0.length + 1, lines', rfl, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact ⟨c₁.resolvent c₂ v, List.mem_cons_self, by simp [lines']⟩
        · obtain ⟨d, hd, hdj⟩ := hsub j
          exact ⟨d, List.mem_cons_of_mem _ hd, by simpa [lines'] using hdj⟩
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact ⟨Fin.last ls0.length, by simp [lines']⟩
        · obtain ⟨j, hj⟩ := hmem d hd
          exact ⟨j.castSucc, by simpa [lines'] using hj⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · let C := Clause.toLinClause (c₁.filter (· ≠ (v, true)))
          let D := Clause.toLinClause (c₂.filter (· ≠ (v, false)))
          refine ⟨ResXorStep.resolve i₁.castSucc i₂.castSucc
            (Fin.castSucc_lt_last i₁) (Fin.castSucc_lt_last i₂)
            (Pi.single v 1) 1 C D ?_ ?_ ?_⟩
          · intro e
            simp only [lines', Fin.snoc_castSucc, hi₁, C, Clause.toLinClause, List.mem_map,
              List.mem_filter, ne_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨l, hl, rfl⟩
              by_cases hlv : l = (v, true)
              · subst hlv; exact Or.inr rfl
              · exact Or.inl ⟨l, ⟨hl, hlv⟩, rfl⟩
            · rintro (⟨l, ⟨hl, _⟩, rfl⟩ | rfl)
              · exact ⟨l, hl, rfl⟩
              · exact ⟨(v, true), hv₁, rfl⟩
          · intro e
            simp only [lines', Fin.snoc_castSucc, hi₂, D, Clause.toLinClause, List.mem_map,
              List.mem_filter, ne_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨l, hl, rfl⟩
              by_cases hlv : l = (v, false)
              · subst hlv; exact Or.inr (Prod.ext rfl (by change (0 : ZMod 2) = 1 + 1; decide))
              · exact Or.inl ⟨l, ⟨hl, hlv⟩, rfl⟩
            · rintro (⟨l, ⟨hl, _⟩, rfl⟩ | rfl)
              · exact ⟨l, hl, rfl⟩
              · exact ⟨(v, false), hv₂, Prod.ext rfl (by change (0 : ZMod 2) = 1 + 1; decide)⟩
          · intro e
            simp only [lines', Fin.snoc_last, C, D, Clause.toLinClause, List.mem_map,
              Clause.mem_resolvent, List.mem_filter, ne_eq, decide_eq_true_eq]
            constructor
            · rintro ⟨l, (⟨hl, hne⟩ | ⟨hl, hne⟩), rfl⟩
              · exact Or.inl ⟨l, ⟨hl, hne⟩, rfl⟩
              · exact Or.inr ⟨l, ⟨hl, hne⟩, rfl⟩
            · rintro (⟨l, ⟨hl, hne⟩, rfl⟩ | ⟨l, ⟨hl, hne⟩, rfl⟩)
              · exact ⟨l, Or.inl ⟨hl, hne⟩, rfl⟩
              · exact ⟨l, Or.inr ⟨hl, hne⟩, rfl⟩
        · obtain ⟨st⟩ := hsteps j
          cases st with
          | axiomClause d hd heq =>
            exact ⟨ResXorStep.axiomClause d hd (by simpa [lines'] using heq)⟩
          | resolve j₁ j₂ hj₁ hj₂ f a C D hC hD hCD =>
            refine ⟨ResXorStep.resolve j₁.castSucc j₂.castSucc
              (Fin.castSucc_lt_castSucc_iff.2 hj₁) (Fin.castSucc_lt_castSucc_iff.2 hj₂)
              f a C D ?_ ?_ ?_⟩
            · simpa [lines'] using hC
            · simpa [lines'] using hD
            · simpa [lines'] using hCD
          | weaken j₁ hj₁ himp =>
            exact ⟨ResXorStep.weaken j₁.castSucc (Fin.castSucc_lt_castSucc_iff.2 hj₁)
              (by simpa [lines'] using himp)⟩
  obtain ⟨s, lines, rfl, _, hmem, hsteps⟩ := hbuild hp
  obtain ⟨i₀, hi₀⟩ := hmem [] hnil
  have hi₀_empty : lines i₀ = [] := by simpa [Clause.toLinClause] using hi₀
 -- Truncate to prefix `0, …, i₀` so the last line is `[]`.
  let s' := i₀.val + 1
  let emb : Fin s' → Fin ls.length := fun j => ⟨j.val, lt_of_lt_of_le j.isLt i₀.isLt⟩
  let lines' : Fin s' → LinClause X := fun j => lines (emb j)
  have hsteps' : ∀ j : Fin s', ResXorStep φ lines' j := fun j => by
    have st := Classical.choice (hsteps (emb j))
    cases st with
    | axiomClause c hc heq => exact ResXorStep.axiomClause c hc heq
    | resolve j₁ j₂ hj₁ hj₂ f a C D hC hD hCD =>
      exact ResXorStep.resolve ⟨j₁.val, lt_trans hj₁ j.isLt⟩ ⟨j₂.val, lt_trans hj₂ j.isLt⟩
        hj₁ hj₂ f a C D hC hD hCD
    | weaken j₁ hj₁ himp =>
      exact ResXorStep.weaken ⟨j₁.val, lt_trans hj₁ j.isLt⟩ hj₁ himp
  refine ⟨⟨s', Nat.succ_pos _, lines', hsteps', ?_⟩, i₀.isLt⟩
  change lines ⟨i₀.val, _⟩ = []
  exact hi₀_empty

end ResXor

/-! ### Parity decision DAGs and path implication -/

/-- A parity decision DAG (affine DAG) over variable set `X`. -/
structure ParityDAG (X : Type*) [Fintype X] where
  /-- Vertex type of the DAG. -/
  V : Type
  /-- Finiteness of the vertex set. -/
  [fintypeV : Fintype V]
  /-- Decidable equality on vertices. -/
  [decEqV : DecidableEq V]
  /-- The unique source node. -/
  src : V
  /-- Indicator for sink nodes. -/
  isSink : V → Bool
  /-- Linear system `Φ_v` labeling each node `v`. -/
  sys : V → LinSys X
  /-- Linear form `f_v` queried at each non-sink node `v`. -/
  query : V → LinForm X
  /-- Children `v_0` and `v_1` of each non-sink node `v`. -/
  child : V → ZMod 2 → V
  /-- Topological height witnessing acyclicity (strictly decreasing along edges). -/
  topo : V → ℕ
  /-- Every outgoing edge from a non-sink strictly decreases `topo`. -/
  topo_child : ∀ v α, isSink v = false → topo (child v α) < topo v
  /-- Edge implication invariant: `Φ_v ∧ (f_v = α) ⊨ Φ_{v_α}` for every non-sink `v`. -/
  edge_implies : ∀ v α, isSink v = false →
    LinSys.Implies ((query v, α) :: sys v) (sys (child v α))

namespace ParityDAG

variable {X : Type*} [Fintype X]

instance instFintypeV (G : ParityDAG X) : Fintype G.V := G.fintypeV
instance instDecEqV (G : ParityDAG X) : DecidableEq G.V := G.decEqV

/-- Number of vertices of a parity decision DAG. -/
def size (G : ParityDAG X) : ℕ := Fintype.card G.V

/-- Characterization of `ParityDAG.size` as `Fintype.card G.V`. -/
theorem size_eq_card (G : ParityDAG X) : G.size = Fintype.card G.V := by
  unfold size; rfl

/-- Width of a parity decision DAG: maximal rank of its node systems. -/
noncomputable def width (G : ParityDAG X) : ℕ :=
  Finset.univ.sup fun v => (G.sys v).rank

/-- Every node's linear-system rank is bounded by `G.width`. -/
theorem rank_sys_le_width (G : ParityDAG X) (v : G.V) : (G.sys v).rank ≤ G.width := by
  unfold width
  exact Finset.le_sup (f := fun u => (G.sys u).rank) (Finset.mem_univ v)

/-- `G.width ≤ k` whenever every node's linear-system rank is at most `k`. -/
theorem width_le_of_forall (G : ParityDAG X) {k : ℕ} (h : ∀ v : G.V, (G.sys v).rank ≤ k) :
    G.width ≤ k := by
  unfold width
  exact Finset.sup_le fun v _ => h v

/-- Longest path length from node `v` to a sink. -/
def depthFrom (G : ParityDAG X) (v : G.V) : ℕ :=
  if h : G.isSink v = false then
    1 + max (G.depthFrom (G.child v 0)) (G.depthFrom (G.child v 1))
  else
    0
termination_by G.topo v
decreasing_by
  all_goals exact G.topo_child v _ h

/-- Depth of a parity decision DAG: length of the longest source-to-sink path. -/
def depth (G : ParityDAG X) : ℕ := G.depthFrom G.src

/-- Characterization of `ParityDAG.depth` as `depthFrom G.src`. -/
theorem depth_eq_depthFrom (G : ParityDAG X) : G.depth = G.depthFrom G.src := by
  unfold depth; rfl

/-- `depthFrom` at a sink is `0`. -/
@[simp] theorem depthFrom_sink (G : ParityDAG X) {v : G.V} (hv : G.isSink v = true) :
    G.depthFrom v = 0 := by
  unfold depthFrom
  simp [hv]

/-- `depthFrom` at a non-sink node `v` equals `1 + max` of its children's depths. -/
theorem depthFrom_of_isSink_false (G : ParityDAG X) {v : G.V} (hv : G.isSink v = false) :
    G.depthFrom v = 1 + max (G.depthFrom (G.child v 0)) (G.depthFrom (G.child v 1)) := by
  conv_lhs => unfold depthFrom
  simp [hv]

/-- `depthFrom` at a non-sink node `v` is strictly larger than at either child. -/
theorem depthFrom_child_lt (G : ParityDAG X) {v : G.V} (hv : G.isSink v = false) (α : ZMod 2) :
    G.depthFrom (G.child v α) < G.depthFrom v := by
  conv_rhs => unfold depthFrom
  simp only [hv, ↓reduceDIte]
  rcases zmod2_eq_zero_or_one α with rfl | rfl <;> omega

/-- A parity decision DAG `G` refutes a CNF formula `φ`. -/
@[expose] def Refutes (G : ParityDAG X) (φ : CNF X) : Prop :=
  G.sys G.src = [] ∧
  ∀ v : G.V, G.isSink v = true →
    ∃ c ∈ φ, ∀ x : X → ZMod 2, (G.sys v).Satisfies x →
      c.eval (fun i => f2ToBool (x i)) = false

/-- Validity of a sequence of edge labels `bs : List (ZMod 2)` starting at node `u`. -/
@[expose] def ValidPath (G : ParityDAG X) : G.V → List (ZMod 2) → Prop
  | _, [] => True
  | u, α :: rest => G.isSink u = false ∧ G.ValidPath (G.child u α) rest

/-- Endpoint of following edge labels `bs` starting at node `u`. -/
def endpoint (G : ParityDAG X) : G.V → List (ZMod 2) → G.V
  | u, [] => u
  | u, α :: rest => G.endpoint (G.child u α) rest

/-- Linear system `Ψ_p` consisting of the equations labeling edges along path `bs` from `u`. -/
def pathSys (G : ParityDAG X) : G.V → List (ZMod 2) → LinSys X
  | _, [] => []
  | u, α :: rest => (G.query u, α) :: G.pathSys (G.child u α) rest

/-- Empty path is valid. -/
@[simp] theorem validPath_nil (G : ParityDAG X) (u : G.V) : G.ValidPath u [] := trivial

/-- Cons characterization of `ValidPath`. -/
theorem validPath_cons_iff (G : ParityDAG X) (u : G.V) (α : ZMod 2) (rest : List (ZMod 2)) :
    G.ValidPath u (α :: rest) ↔ G.isSink u = false ∧ G.ValidPath (G.child u α) rest := Iff.rfl

/-- Endpoint of the empty path is the starting node. -/
@[simp] theorem endpoint_nil (G : ParityDAG X) (u : G.V) : G.endpoint u [] = u := by
  unfold endpoint; rfl

/-- Endpoint of a cons path advances along the first edge. -/
@[simp] theorem endpoint_cons (G : ParityDAG X) (u : G.V) (α : ZMod 2) (rest : List (ZMod 2)) :
    G.endpoint u (α :: rest) = G.endpoint (G.child u α) rest := by
  conv_lhs => unfold endpoint

/-- System of the empty path is empty. -/
@[simp] theorem pathSys_nil (G : ParityDAG X) (u : G.V) : G.pathSys u [] = [] := by
  unfold pathSys; rfl

/-- System of a cons path prepends the first edge equation. -/
@[simp] theorem pathSys_cons (G : ParityDAG X) (u : G.V) (α : ZMod 2) (rest : List (ZMod 2)) :
    G.pathSys u (α :: rest) = (G.query u, α) :: G.pathSys (G.child u α) rest := by
  conv_lhs => unfold pathSys

/-- Concatenating two valid paths preserves validity. -/
theorem validPath_append {G : ParityDAG X} {u : G.V} {bs₁ bs₂ : List (ZMod 2)}
    (h₁ : G.ValidPath u bs₁) (h₂ : G.ValidPath (G.endpoint u bs₁) bs₂) :
    G.ValidPath u (bs₁ ++ bs₂) := by
  induction bs₁ generalizing u with
  | nil => exact h₂
  | cons α rest ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- Endpoint of a concatenated path. -/
theorem endpoint_append (G : ParityDAG X) (u : G.V) (bs₁ bs₂ : List (ZMod 2)) :
    G.endpoint u (bs₁ ++ bs₂) = G.endpoint (G.endpoint u bs₁) bs₂ := by
  induction bs₁ generalizing u with
  | nil => rfl
  | cons α rest ih => exact ih (G.child u α)

/-- Path system of a concatenated path is the concatenation of the path systems. -/
theorem pathSys_append (G : ParityDAG X) (u : G.V) (bs₁ bs₂ : List (ZMod 2)) :
    G.pathSys u (bs₁ ++ bs₂) = G.pathSys u bs₁ ++ G.pathSys (G.endpoint u bs₁) bs₂ := by
  induction bs₁ generalizing u with
  | nil => rfl
  | cons α rest ih =>
    simp only [List.cons_append, pathSys, endpoint]
    rw [ih]

/-- Length of `pathSys` equals the length of the path. -/
@[simp] theorem length_pathSys (G : ParityDAG X) (u : G.V) (bs : List (ZMod 2)) :
    (G.pathSys u bs).length = bs.length := by
  induction bs generalizing u with
  | nil => rfl
  | cons α rest ih => simp [pathSys, ih]

/-- for any valid path `p` from `u` to `v = endpoint u p` in a parity
decision DAG `G`, `Φ_u ∧ Ψ_p ⊨ Φ_v`. -/
theorem path_implies {G : ParityDAG X} {u : G.V} {bs : List (ZMod 2)}
    (h : G.ValidPath u bs) :
    LinSys.Implies (G.pathSys u bs ++ G.sys u) (G.sys (G.endpoint u bs)) := by
  induction bs generalizing u with
  | nil =>
    intro x hx
    simpa using hx
  | cons α rest ih =>
    intro x hx
    rw [pathSys, List.cons_append, LinSys.satisfies_cons_iff,
      LinSys.satisfies_append_iff] at hx
    have hchild : (G.sys (G.child u α)).Satisfies x :=
      G.edge_implies u α h.1 x (LinSys.satisfies_cons_iff.2 ⟨hx.1, hx.2.2⟩)
    exact ih h.2 x (LinSys.satisfies_append_iff.2 ⟨hx.2.1, hchild⟩)

/-- At the source of a refuting DAG, `Ψ_p ⊨ Φ_{endpoint p}` directly. -/
theorem path_implies_of_src {G : ParityDAG X} {φ : CNF X} (hG : G.Refutes φ)
    {bs : List (ZMod 2)} (h : G.ValidPath G.src bs) :
    LinSys.Implies (G.pathSys G.src bs) (G.sys (G.endpoint G.src bs)) := by
  have h1 := path_implies h
  rwa [hG.1, List.append_nil] at h1

/-- Every valid path from `u` has length at most `depthFrom u`, and in fact
`bs.length + depthFrom (endpoint u bs) ≤ depthFrom u`. -/
theorem length_add_depthFrom_le {G : ParityDAG X} {u : G.V} {bs : List (ZMod 2)}
    (h : G.ValidPath u bs) :
    bs.length + G.depthFrom (G.endpoint u bs) ≤ G.depthFrom u := by
  induction bs generalizing u with
  | nil => simp
  | cons α rest ih =>
    have h1 := ih h.2
    have h2 := G.depthFrom_child_lt h.1 α
    simp only [List.length_cons, endpoint]
    omega

/-- In particular, every valid path starting at `src` has length at most `G.depth`. -/
theorem length_le_depth {G : ParityDAG X} {bs : List (ZMod 2)} (h : G.ValidPath G.src bs) :
    bs.length ≤ G.depth := by
  rw [depth_eq_depthFrom]
  have := length_add_depthFrom_le h
  omega

/-- Every valid path from `u` strictly decreases `topo` at every step, so `bs.length ≤ topo u`. -/
theorem length_le_topo {G : ParityDAG X} {u : G.V} {bs : List (ZMod 2)} (h : G.ValidPath u bs) :
    bs.length + G.topo (G.endpoint u bs) ≤ G.topo u := by
  induction bs generalizing u with
  | nil => simp
  | cons α rest ih =>
    have h1 := ih h.2
    have h2 := G.topo_child u α h.1
    simp only [List.length_cons, endpoint]
    omega

/-- The subgraph `G_v` rooted at a node `v` (all nodes with `src := v`; size `≤ G.size`,
depth `= G.depthFrom v`). -/
@[expose] def subgraph (G : ParityDAG X) (v : G.V) : ParityDAG X where
  V := G.V
  src := v
  isSink := G.isSink
  sys := G.sys
  query := G.query
  child := G.child
  topo := G.topo
  topo_child := G.topo_child
  edge_implies := G.edge_implies

/-- `subgraph` has the same size as `G`. -/
@[simp] theorem size_subgraph (G : ParityDAG X) (v : G.V) : (G.subgraph v).size = G.size := by
  unfold size subgraph; rfl

/-- `depthFrom` in `subgraph` coincides with `depthFrom` in `G`. -/
theorem depthFrom_subgraph (G : ParityDAG X) (v u : G.V) :
    (G.subgraph v).depthFrom u = G.depthFrom u := by
  by_cases h : G.isSink u = false
  · rw [depthFrom_of_isSink_false (G.subgraph v) h, depthFrom_of_isSink_false G h]
    exact congrArg (1 + ·) (congrArg₂ max
      (depthFrom_subgraph G v (G.child u 0))
      (depthFrom_subgraph G v (G.child u 1)))
  · have ht : G.isSink u = true := Bool.eq_true_of_not_eq_false h
    rw [depthFrom_sink (G.subgraph v) ht, depthFrom_sink G ht]
termination_by G.topo u
decreasing_by
  all_goals exact G.topo_child u _ h

/-- Depth of `G.subgraph v` equals `G.depthFrom v`. -/
@[simp] theorem depth_subgraph (G : ParityDAG X) (v : G.V) :
    (G.subgraph v).depth = G.depthFrom v := by
  rw [depth_eq_depthFrom]
  exact depthFrom_subgraph G v v

/-- The vertices visited along a valid path `bs` from `u`. -/
def pathNodes (G : ParityDAG X) : G.V → List (ZMod 2) → List G.V
  | u, [] => [u]
  | u, α :: rest => u :: G.pathNodes (G.child u α) rest

/-- Vertices of the empty path. -/
@[simp] theorem pathNodes_nil (G : ParityDAG X) (u : G.V) : G.pathNodes u [] = [u] := by
  unfold pathNodes; rfl

/-- Vertices of a cons path. -/
@[simp] theorem pathNodes_cons (G : ParityDAG X) (u : G.V) (α : ZMod 2) (rest : List (ZMod 2)) :
    G.pathNodes u (α :: rest) = u :: G.pathNodes (G.child u α) rest := by
  conv_lhs => unfold pathNodes

/-- All vertices along a valid path in a DAG are pairwise distinct (acyclicity). -/
theorem nodup_pathNodes {G : ParityDAG X} {u : G.V} {bs : List (ZMod 2)} (h : G.ValidPath u bs) :
    (G.pathNodes u bs).Nodup := by
  have htopo : ∀ {v : G.V} {cs : List (ZMod 2)}, G.ValidPath v cs →
      ∀ w ∈ G.pathNodes v cs, G.topo w ≤ G.topo v := by
    intro v cs hcs
    induction cs generalizing v with
    | nil =>
      intro w hw
      simp only [pathNodes, List.mem_singleton] at hw
      exact hw ▸ le_rfl
    | cons β rest ih =>
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact le_rfl
      · exact (ih hcs.2 w hw).trans (Nat.le_of_lt (G.topo_child v β hcs.1))
  induction bs generalizing u with
  | nil => simp [pathNodes]
  | cons α rest ih =>
    rw [pathNodes, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h.2⟩
    have h1 := htopo h.2 u hmem
    have h2 := G.topo_child u α h.1
    omega

end ParityDAG

/-! ### Transforming a `Res(⊕)` refutation into a parity decision DAG -/

namespace ResXorRefutation

variable {X : Type*} [Fintype X] [DecidableEq X] {φ : CNF X}

/-- ** Transformation ([20])**: transform any `Res(⊕)` refutation `R` of `φ` into a parity
decision DAG refuting `φ` with `G.size ≤ R.size`, `G.width ≤ R.width`, and
`G.depth ≤ R.depth`. -/
def toParityDAG (R : ResXorRefutation φ) : ParityDAG X :=
  let lastIdx : Fin R.size := ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩
  let root : Fin R.size := R.bypass lastIdx
  let V := { i : Fin R.size // R.bypass i = i }
  let toV (i : Fin R.size) : V := ⟨R.bypass i, R.bypass_idem i⟩
  { V := V
    src := toV lastIdx
    isSink := fun v =>
      match R.steps v.1 with
      | .axiomClause _ _ _ => true
      | _ => false
    sys := fun v => if v.1 = root then [] else (R.lines v.1).negate
    query := fun v =>
      match R.steps v.1 with
      | .resolve _ _ _ _ f _ _ _ _ _ _ => f
      | _ => 0
    child := fun v α =>
      match R.steps v.1 with
      | .resolve j k _ _ _ a _ _ _ _ _ => if α = a then toV k else toV j
      | _ => v
    topo := fun v => v.1.val
    topo_child := fun v α hv => by
      cases hst : R.steps v.1 with
      | axiomClause c hc heq =>
        simp [hst] at hv
      | resolve j k hj hk f a C D hC hD hCD =>
        dsimp only
        split_ifs
        · exact (R.bypass_le k).trans_lt hk
        · exact (R.bypass_le j).trans_lt hj
      | weaken j hj himp =>
        exfalso
        have hv2 := v.2
        revert hj himp hst
        rw [← hv2]
        intro hj himp hst
        exact R.bypass_not_weaken v.1 j hj himp hst
    edge_implies := fun v α hv => by
      have hroot_sat : ∀ x : X → ZMod 2, (R.lines root).negate.Satisfies x := fun x => by
        have h1 := R.negate_implies_bypass lastIdx x
        have h2 : (R.lines lastIdx).negate.Satisfies x := by
          simp [lastIdx, R.last_empty, LinClause.negate]
        exact h1 h2
      have hsys_implies : ∀ u : V, LinSys.Implies
          (if u.1 = root then ([] : LinSys X) else (R.lines u.1).negate)
          (R.lines u.1).negate := by
        intro u x hx
        split_ifs at hx with hu
        · rw [hu]; exact hroot_sat x
        · exact hx
      have hneg_implies_sys : ∀ u : V, LinSys.Implies (R.lines u.1).negate
          (if u.1 = root then ([] : LinSys X) else (R.lines u.1).negate) := by
        intro u x hx
        split_ifs with hu
        · exact LinSys.satisfies_nil x
        · exact hx
      cases hst : R.steps v.1 with
      | axiomClause c hc heq => simp [hst] at hv
      | weaken j hj himp =>
        exfalso
        have hv2 := v.2
        revert hj himp hst
        rw [← hv2]
        intro hj himp hst
        exact R.bypass_not_weaken v.1 j hj himp hst
      | resolve j k hj hk f a C D hC hD hCD =>
        intro x hx
        rw [LinSys.satisfies_cons_iff] at hx
        have hfv : evalForm f x = α := hx.1
        have hnegv : (R.lines v.1).negate.Satisfies x := hsys_implies v x hx.2
        rw [LinClause.satisfies_negate_iff] at hnegv
        dsimp only
        by_cases hα : α = a
        · simp only [hα, ↓reduceIte]
          subst hα
          apply hneg_implies_sys (toV k)
          apply R.negate_implies_bypass k
          rw [LinClause.satisfies_negate_iff]
          rintro ⟨e, hek, hex⟩
          rcases (hD e).1 hek with heD | rfl
          · exact hnegv ⟨e, (hCD e).2 (Or.inr heD), hex⟩
          · have h1 : evalForm f x = α + 1 := hex
            rw [hfv] at h1
            rcases zmod2_eq_zero_or_one α with rfl | rfl <;> exact absurd h1 (by decide)
        · simp only [hα, ↓reduceIte]
          apply hneg_implies_sys (toV j)
          apply R.negate_implies_bypass j
          rw [LinClause.satisfies_negate_iff]
          rintro ⟨e, hej, hex⟩
          rcases (hC e).1 hej with heC | rfl
          · exact hnegv ⟨e, (hCD e).2 (Or.inl heC), hex⟩
          · have h1 : evalForm f x = a := hex
            exact hα (hfv.symm.trans h1) }

/-- `toParityDAG R` refutes `φ`. -/
theorem toParityDAG_refutes (R : ResXorRefutation φ) : R.toParityDAG.Refutes φ := by
  refine ⟨?_, ?_⟩
  · simp [toParityDAG]
  · intro v hv
    dsimp only [toParityDAG] at hv ⊢
    cases hst : R.steps v.1 with
    | axiomClause c hc heq =>
      refine ⟨c, hc, fun x hx => ?_⟩
      have hneg : (R.lines v.1).negate.Satisfies x := by
        split_ifs at hx with hvroot
        · rw [hvroot]
          exact R.negate_implies_bypass ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩ x
            (by simp [R.last_empty, LinClause.negate])
        · exact hx
      rw [LinClause.satisfies_negate_iff, heq, Clause.satisfies_toLinClause_iff] at hneg
      exact Bool.eq_false_iff.2 hneg
    | resolve _ _ _ _ _ _ _ _ _ _ _ => simp [hst] at hv
    | weaken _ _ _ => simp [hst] at hv

/-- `toParityDAG R` has size at most `R.size`. -/
theorem toParityDAG_size_le (R : ResXorRefutation φ) : R.toParityDAG.size ≤ R.size := by
  simpa [ParityDAG.size, toParityDAG] using
    (Fintype.card_subtype_le fun i : Fin R.size => R.bypass i = i)

/-- `toParityDAG R` has width at most `R.width`. -/
theorem toParityDAG_width_le (R : ResXorRefutation φ) : R.toParityDAG.width ≤ R.width := by
  refine Finset.sup_le fun v _ => ?_
  dsimp only [toParityDAG]
  split_ifs
  · simp
  · exact Finset.le_sup (f := fun i => (R.lines i).negate.rank) (Finset.mem_univ v.1)

private theorem toParityDAG_depthFrom_le (R : ResXorRefutation φ) (v : R.toParityDAG.V) :
    R.toParityDAG.depthFrom v ≤ R.stepDepth v.1 := by
  by_cases hns : R.toParityDAG.isSink v = false
  · rw [ParityDAG.depthFrom_of_isSink_false R.toParityDAG hns]
    cases hst : R.steps v.1 with
    | axiomClause _ _ _ =>
      simp [toParityDAG, hst] at hns
    | weaken j hj himp =>
      exfalso
      have hv2 := v.2
      revert hj himp hst
      rw [← hv2]
      intro hj himp hst
      exact R.bypass_not_weaken v.1 j hj himp hst
    | resolve j k hj hk f a C D hC hD hCD =>
      rw [R.stepDepth_resolve hst]
      have hc0 := toParityDAG_depthFrom_le R (R.toParityDAG.child v 0)
      have hc1 := toParityDAG_depthFrom_le R (R.toParityDAG.child v 1)
      have h0 : R.toParityDAG.depthFrom (R.toParityDAG.child v 0) ≤
          max (R.stepDepth j) (R.stepDepth k) := by
        dsimp only [toParityDAG] at hc0 ⊢
        simp only [hst] at hc0 ⊢
        split_ifs at hc0 ⊢
        · exact hc0.trans ((R.stepDepth_bypass k).le.trans (le_max_right _ _))
        · exact hc0.trans ((R.stepDepth_bypass j).le.trans (le_max_left _ _))
      have h1 : R.toParityDAG.depthFrom (R.toParityDAG.child v 1) ≤
          max (R.stepDepth j) (R.stepDepth k) := by
        dsimp only [toParityDAG] at hc1 ⊢
        simp only [hst] at hc1 ⊢
        split_ifs at hc1 ⊢
        · exact hc1.trans ((R.stepDepth_bypass k).le.trans (le_max_right _ _))
        · exact hc1.trans ((R.stepDepth_bypass j).le.trans (le_max_left _ _))
      omega
  · have ht : R.toParityDAG.isSink v = true := Bool.eq_true_of_not_eq_false hns
    rw [ParityDAG.depthFrom_sink R.toParityDAG ht]
    exact Nat.zero_le _
termination_by R.toParityDAG.topo v
decreasing_by
  all_goals exact R.toParityDAG.topo_child v _ hns

/-- `toParityDAG R` has depth at most `R.depth`. -/
theorem toParityDAG_depth_le (R : ResXorRefutation φ) : R.toParityDAG.depth ≤ R.depth := by
  calc
    R.toParityDAG.depth = R.toParityDAG.depthFrom R.toParityDAG.src :=
      ParityDAG.depth_eq_depthFrom _
    _ ≤ R.stepDepth R.toParityDAG.src.1 := toParityDAG_depthFrom_le R R.toParityDAG.src
    _ = R.depth := by
      rw [R.depth_eq_stepDepth]
      exact R.stepDepth_bypass ⟨R.size - 1, Nat.sub_lt R.size_pos Nat.one_pos⟩

end ResXorRefutation

end CslibFrontier.Logics.Propositional.ResXor

end
