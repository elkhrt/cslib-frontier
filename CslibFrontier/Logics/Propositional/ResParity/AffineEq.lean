module
-- upstream: candidate

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine Equations over GF(2), Linear Clauses, and XNF Formulas

Foundational linear-algebraic definitions for parity resolution over `ZMod 2`: affine equations
`∑ v, a v * x v = b`, consistent subspaces of equations, linear clauses (non-tautological
disjunctions of affine equations), linear negation subspaces `neg(C)`, and XNF / `k`-XNF formulas.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.AffineEq`: affine equations over `ZMod 2`.
* `CslibFrontier.Logics.Propositional.ResParity.IsConsistentSubspace`: consistency of an affine
  equation subspace.
* `CslibFrontier.Logics.Propositional.ResParity.LinearClause`: non-tautological disjunctions of
  affine equations.
* `CslibFrontier.Logics.Propositional.ResParity.LinearClause.linneg`: linear negation subspace.
* `CslibFrontier.Logics.Propositional.ResParity.XNF`,
  `CslibFrontier.Logics.Propositional.ResParity.IsKXNF`: XNF and `k`-XNF formulas.

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.isConsistentSubspace_iff_eqFalse_notMem`:
  consistency equals exclusion of `[0 = 1]`.
* `CslibFrontier.Logics.Propositional.ResParity.entails_iff_mem_of_consistent`: linear-algebraic
  duality between semantic entailment and subspace membership.
* `CslibFrontier.Logics.Propositional.ResParity.LinearClause.equiv_iff_linneg_eq`: two linear
  clauses are semantically equivalent iff their linear negation subspaces coincide.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

/-- An affine parity equation `∑ v, coeffs v * x v = rhs` over `𝔽₂ = ZMod 2` on variables `V`. -/
@[ext]
structure AffineEq (V : Type*) where
  /-- Linear coefficients of the variables. -/
  coeffs : V → ZMod 2
  /-- Right-hand side constant bit. -/
  rhs : ZMod 2

namespace AffineEq

variable {V : Type*}

/-- Equivalence between `AffineEq V` and `(V → ZMod 2) × ZMod 2`. -/
def toProdEquiv : AffineEq V ≃ (V → ZMod 2) × ZMod 2 where
  toFun f := (f.coeffs, f.rhs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype V] : DecidableEq (AffineEq V) :=
  toProdEquiv.decidableEq

instance [Fintype V] [DecidableEq V] : Fintype (AffineEq V) :=
  Fintype.ofEquiv ((V → ZMod 2) × ZMod 2) toProdEquiv.symm

instance [Finite V] : Finite (AffineEq V) :=
  Finite.of_equiv ((V → ZMod 2) × ZMod 2) toProdEquiv.symm

instance : AddCommGroup (AffineEq V) where
  zero := ⟨0, 0⟩
  add f g := ⟨f.coeffs + g.coeffs, f.rhs + g.rhs⟩
  neg f := ⟨-f.coeffs, -f.rhs⟩
  sub f g := ⟨f.coeffs - g.coeffs, f.rhs - g.rhs⟩
  nsmul n f := ⟨n • f.coeffs, n • f.rhs⟩
  zsmul z f := ⟨z • f.coeffs, z • f.rhs⟩
  zero_add f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact zero_add _
  add_zero f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact add_zero _
  add_assoc f g h := by
    cases f; cases g; cases h
    apply congrArg₂ AffineEq.mk <;> exact add_assoc _ _ _
  add_comm f g := by
    cases f; cases g
    apply congrArg₂ AffineEq.mk <;> exact add_comm _ _
  neg_add_cancel f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact neg_add_cancel _
  sub_eq_add_neg f g := by
    cases f; cases g
    apply congrArg₂ AffineEq.mk <;> exact sub_eq_add_neg _ _
  nsmul_zero f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact zero_smul ℕ _
  nsmul_succ n f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact succ_nsmul _ _
  zsmul_zero' f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact zero_smul ℤ _
  zsmul_succ' n f := by
    cases f
    change AffineEq.mk ((Nat.succ n : ℤ) • _) ((Nat.succ n : ℤ) • _) =
      AffineEq.mk ((n : ℤ) • _ + _) ((n : ℤ) • _ + _)
    apply congrArg₂ AffineEq.mk <;>
      simp only [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := by
    cases f
    change AffineEq.mk ((Int.negSucc n) • _) ((Int.negSucc n) • _) =
      AffineEq.mk (-((Nat.succ n : ℤ) • _)) (-((Nat.succ n : ℤ) • _))
    apply congrArg₂ AffineEq.mk <;>
      simp only [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]

instance : Module (ZMod 2) (AffineEq V) where
  smul c f := ⟨c • f.coeffs, c • f.rhs⟩
  one_smul f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact one_smul (ZMod 2) _
  mul_smul a b f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact mul_smul a b _
  smul_zero a := by
    apply congrArg₂ AffineEq.mk <;> exact smul_zero a
  smul_add a f g := by
    cases f; cases g
    apply congrArg₂ AffineEq.mk <;> exact smul_add a _ _
  add_smul a b f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact add_smul a b _
  zero_smul f := by
    cases f
    apply congrArg₂ AffineEq.mk <;> exact zero_smul (ZMod 2) _

@[simp] lemma zero_coeffs : (0 : AffineEq V).coeffs = 0 := by rfl
@[simp] lemma zero_rhs : (0 : AffineEq V).rhs = 0 := by rfl
@[simp] lemma add_coeffs (f g : AffineEq V) : (f + g).coeffs = f.coeffs + g.coeffs := by rfl
@[simp] lemma add_rhs (f g : AffineEq V) : (f + g).rhs = f.rhs + g.rhs := by rfl
lemma neg_coeffs (f : AffineEq V) : (-f).coeffs = -f.coeffs := by rfl
lemma neg_rhs (f : AffineEq V) : (-f).rhs = -f.rhs := by rfl
lemma sub_coeffs (f g : AffineEq V) : (f - g).coeffs = f.coeffs - g.coeffs := by rfl
lemma sub_rhs (f g : AffineEq V) : (f - g).rhs = f.rhs - g.rhs := by rfl
@[simp] lemma smul_coeffs (c : ZMod 2) (f : AffineEq V) : (c • f).coeffs = c • f.coeffs := by rfl
@[simp] lemma smul_rhs (c : ZMod 2) (f : AffineEq V) : (c • f).rhs = c • f.rhs := by rfl

/-- Linear equivalence between `AffineEq V` and `(V → ZMod 2) × ZMod 2`. -/
def toProdLinearEquiv : AffineEq V ≃ₗ[ZMod 2] (V → ZMod 2) × ZMod 2 where
  toFun f := (f.coeffs, f.rhs)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

/-- Every element of `ZMod 2` added to itself equals `0`. -/
theorem zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

/-- In characteristic 2, adding an affine equation to itself gives `0`. -/
@[simp]
theorem add_self (f : AffineEq V) : f + f = 0 := by
  ext v
  · exact zmod2_add_self (f.coeffs v)
  · exact zmod2_add_self f.rhs

/-- Adding an equation twice cancels it on the right. -/
@[simp]
theorem add_add_cancel_right (f g : AffineEq V) : f + g + g = f := by
  rw [add_assoc, add_self, add_zero]

/-- Adding an equation twice cancels it on the left. -/
@[simp]
theorem add_add_cancel_left (f g : AffineEq V) : f + (f + g) = g := by
  rw [← add_assoc, add_self, zero_add]

/-- Negation is the identity on `AffineEq V`. -/
@[simp]
theorem neg_eq_self (f : AffineEq V) : -f = f := by
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg]
  exact add_self (-f)

/-- Subtraction coincides with addition in characteristic 2. -/
@[simp]
theorem sub_eq_add (f g : AffineEq V) : f - g = f + g := by
  rw [sub_eq_add_neg, neg_eq_self]

/-- The identically true equation `[0 = 0]`. -/
def eqTrue : AffineEq V := 0

/-- The identically false equation `[0 = 1]`. -/
def eqFalse : AffineEq V := ⟨0, 1⟩

@[simp] theorem eqTrue_eq_zero : (eqTrue : AffineEq V) = 0 := by rfl
@[simp] theorem eqFalse_coeffs : (eqFalse : AffineEq V).coeffs = 0 := by rfl
@[simp] theorem eqFalse_rhs : (eqFalse : AffineEq V).rhs = 1 := by rfl

/-- `eqFalse` is nonzero. -/
@[simp]
theorem eqFalse_ne_zero : (eqFalse : AffineEq V) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := congrArg AffineEq.rhs h
  exact one_ne_zero h1

/-- `eqFalse` differs from `eqTrue`. -/
theorem eqFalse_ne_eqTrue : (eqFalse : AffineEq V) ≠ eqTrue := eqFalse_ne_zero

/-- The single-variable equation `[v = b]`. -/
def single [DecidableEq V] (v : V) (b : ZMod 2) : AffineEq V :=
  ⟨fun w ↦ if w = v then 1 else 0, b⟩

@[simp] theorem single_coeffs [DecidableEq V] (v w : V) (b : ZMod 2) :
    (single v b).coeffs w = if w = v then 1 else 0 := by rfl

@[simp] theorem single_rhs [DecidableEq V] (v : V) (b : ZMod 2) :
    (single v b).rhs = b := by rfl

/-- Evaluating the affine residual `∑ v, f.coeffs v * x v + f.rhs` at an assignment `x`. -/
def residual [Fintype V] (x : V → ZMod 2) : AffineEq V →ₗ[ZMod 2] ZMod 2 where
  toFun f := (∑ v : V, f.coeffs v * x v) + f.rhs
  map_add' f g := by
    simp only [add_coeffs, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_rhs]
    ring
  map_smul' c f := by
    simp only [smul_coeffs, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      smul_rhs, RingHom.id_apply]
    ring

/-- An assignment `x : V → ZMod 2` satisfies an affine equation `f` iff `∑ v, a v * x v = b`. -/
def eval [Fintype V] (x : V → ZMod 2) (f : AffineEq V) : Prop :=
  (∑ v : V, f.coeffs v * x v) = f.rhs

instance [Fintype V] (x : V → ZMod 2) (f : AffineEq V) : Decidable (f.eval x) :=
  inferInstanceAs (Decidable ((∑ v : V, f.coeffs v * x v) = f.rhs))

/-- Satisfaction is equivalent to vanishing of the linear residual functional. -/
theorem eval_iff_residual_eq_zero [Fintype V] (x : V → ZMod 2) (f : AffineEq V) :
    f.eval x ↔ residual x f = 0 := by
  change (∑ v : V, f.coeffs v * x v) = f.rhs ↔ (∑ v : V, f.coeffs v * x v) + f.rhs = 0
  rcases zmod2_eq_zero_or_one (∑ v : V, f.coeffs v * x v) with hs | hs <;>
    rcases zmod2_eq_zero_or_one f.rhs with hb | hb <;>
    · rw [hs, hb]; decide

/-- Falsification is equivalent to the residual functional equaling `1`. -/
theorem not_eval_iff_residual_eq_one [Fintype V] (x : V → ZMod 2) (f : AffineEq V) :
    ¬ f.eval x ↔ residual x f = 1 := by
  rw [eval_iff_residual_eq_zero]
  rcases zmod2_eq_zero_or_one (residual x f) with hr | hr <;> · rw [hr]; decide

@[simp]
theorem eval_zero [Fintype V] (x : V → ZMod 2) : (0 : AffineEq V).eval x := by
  simp [eval]

theorem eval_eqTrue [Fintype V] (x : V → ZMod 2) : (eqTrue : AffineEq V).eval x :=
  eval_zero x

@[simp]
theorem not_eval_eqFalse [Fintype V] (x : V → ZMod 2) : ¬ (eqFalse : AffineEq V).eval x := by
  simp [eval, eqFalse]

@[simp]
theorem residual_eqFalse [Fintype V] (x : V → ZMod 2) : residual x eqFalse = 1 := by
  simp [residual, eqFalse]

/-- Adding `eqFalse` negates the truth value of an affine equation. -/
@[simp]
theorem eval_add_eqFalse [Fintype V] (x : V → ZMod 2) (f : AffineEq V) :
    (f + eqFalse).eval x ↔ ¬ f.eval x := by
  rw [eval_iff_residual_eq_zero, not_eval_iff_residual_eq_one, map_add, residual_eqFalse]
  rcases zmod2_eq_zero_or_one (residual x f) with hr | hr <;> · rw [hr]; decide

/-- Adding two satisfied affine equations yields a satisfied affine equation. -/
theorem eval_add_of_eval [Fintype V] {x : V → ZMod 2} {f g : AffineEq V}
    (hf : f.eval x) (hg : g.eval x) : (f + g).eval x := by
  rw [eval_iff_residual_eq_zero, map_add,
    (eval_iff_residual_eq_zero x f).mp hf, (eval_iff_residual_eq_zero x g).mp hg, add_zero]

/-- Satisfaction of a single-variable equation `[v = b]`. -/
@[simp]
theorem eval_single [Fintype V] [DecidableEq V] (x : V → ZMod 2) (v : V) (b : ZMod 2) :
    (single v b).eval x ↔ x v = b := by
  simp [eval, single]

/-- Residual of a single-variable equation `[v = b]` at `x` is `x v + b`. -/
@[simp]
theorem residual_single [Fintype V] [DecidableEq V] (x : V → ZMod 2) (v : V) (b : ZMod 2) :
    residual x (single v b) = x v + b := by
  simp [residual, single]

/-- The `𝔽₂`-dimension of the space of affine equations on `V` is `|V| + 1`. -/
theorem finrank_eq [Fintype V] :
    Module.finrank (ZMod 2) (AffineEq V) = Fintype.card V + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [toProdLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Every `ZMod 2`-linear functional on `AffineEq V` sending `eqFalse` to `1` is `residual x` for
some assignment `x : V → ZMod 2`. -/
theorem exists_residual_eq_of_map_eqFalse [Fintype V] (φ : AffineEq V →ₗ[ZMod 2] ZMod 2)
    (hφ : φ eqFalse = 1) : ∃ x : V → ZMod 2, residual x = φ := by
  classical
  refine ⟨fun v ↦ φ (single v 0), ?_⟩
  ext f
  have hsum_coeffs : ∀ (s : Finset V) (v : V),
      (∑ w ∈ s, f.coeffs w • single w 0).coeffs v =
        ∑ w ∈ s, f.coeffs w * (single w 0).coeffs v := by
    intro s v
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons, add_coeffs, Pi.add_apply, smul_coeffs, Pi.smul_apply,
        smul_eq_mul, ih]
  have hsum_rhs : ∀ (s : Finset V), (∑ w ∈ s, f.coeffs w • single w 0).rhs = 0 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons, add_rhs, smul_rhs, single_rhs, smul_zero, zero_add, ih]
  have hdecomp : f = (∑ v : V, f.coeffs v • single v 0) + f.rhs • eqFalse := by
    ext v
    · simp only [add_coeffs, Pi.add_apply, smul_coeffs, eqFalse_coeffs, Pi.zero_apply,
        smul_zero, add_zero, hsum_coeffs, single_coeffs, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [add_rhs, smul_rhs, eqFalse_rhs, smul_eq_mul, mul_one, hsum_rhs, zero_add]
  conv_rhs => rw [hdecomp]
  rw [map_add, map_sum, map_smul, hφ]
  simp only [map_smul, smul_eq_mul, mul_one, residual, LinearMap.coe_mk, AddHom.coe_mk]

end AffineEq

/-! ### Subspace Consistency and Linear-Algebraic Duality -/

section SubspaceAlgebra

variable {V : Type*}

/-- Membership in `U ⊔ span {g}` over `𝔽₂` is equivalent to `f ∈ U ∨ f + g ∈ U`. -/
theorem mem_sup_span_singleton_iff {U : Submodule (ZMod 2) (AffineEq V)} {g f : AffineEq V} :
    f ∈ U ⊔ Submodule.span (ZMod 2) {g} ↔ f ∈ U ∨ f + g ∈ U := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    rcases AffineEq.zmod2_eq_zero_or_one c with rfl | rfl
    · left; simpa using hu
    · right; simpa using hu
  · rintro (hf | hfg)
    · exact ⟨f, hf, 0, Submodule.zero_mem _, add_zero f⟩
    · refine ⟨f + g, hfg, g, Submodule.subset_span (Set.mem_singleton g), ?_⟩
      simp

/-- Adjoining `g` to a consistent subspace `U` stays consistent iff `g + eqFalse ∉ U`. -/
theorem consistent_sup_singleton_iff {U : Submodule (ZMod 2) (AffineEq V)}
    (hU : AffineEq.eqFalse ∉ U) (g : AffineEq V) :
    AffineEq.eqFalse ∉ U ⊔ Submodule.span (ZMod 2) {g} ↔ g + AffineEq.eqFalse ∉ U := by
  rw [mem_sup_span_singleton_iff]
  constructor
  · intro h hg
    exact h (Or.inr (by rwa [add_comm]))
  · rintro h (hbot | hg)
    · exact hU hbot
    · exact h (by rwa [add_comm])

end SubspaceAlgebra

/-- Strict dimension increase when adjoining an equation outside `U`. -/
theorem finrank_sup_singleton_eq_add_one {V : Type*} [Finite V]
    {U : Submodule (ZMod 2) (AffineEq V)} {f : AffineEq V} (hf : f ∉ U) :
    Module.finrank (ZMod 2) (U ⊔ Submodule.span (ZMod 2) {f} : Submodule (ZMod 2) (AffineEq V)) =
      Module.finrank (ZMod 2) U + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {f})
  have hinf : U ⊓ Submodule.span (ZMod 2) {f} = ⊥ := by
    rw [eq_bot_iff]
    intro y ⟨hyU, hyf⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hyf
    rcases hyf with ⟨c, rfl⟩
    rcases AffineEq.zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · simp only [SetLike.mem_coe, one_smul] at hyU
      exact (hf hyU).elim
  have hfnz : f ≠ 0 := fun h ↦ hf (h ▸ U.zero_mem)
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {f}) = 1 :=
    finrank_span_singleton hfnz
  rw [hinf, finrank_bot, add_zero, hspan] at hmod
  exact hmod

section SubspaceDuality

variable {V : Type*} [Fintype V]

/-- A set of affine equations is consistent if all its equations share a common solution. -/
def IsConsistentSet (S : Set (AffineEq V)) : Prop :=
  ∃ x : V → ZMod 2, ∀ f ∈ S, f.eval x

/-- A subspace of affine equations is consistent if all its equations share a common solution. -/
def IsConsistentSubspace (U : Submodule (ZMod 2) (AffineEq V)) : Prop :=
  ∃ x : V → ZMod 2, ∀ f ∈ U, f.eval x

/-- Satisfaction of a subspace is equivalent to vanishing of its span's generating set. -/
theorem eval_span_iff (x : V → ZMod 2) (S : Set (AffineEq V)) :
    (∀ f ∈ Submodule.span (ZMod 2) S, f.eval x) ↔ ∀ f ∈ S, f.eval x := by
  constructor
  · intro h f hf
    exact h f (Submodule.subset_span hf)
  · intro h f hf
    rw [AffineEq.eval_iff_residual_eq_zero]
    have hle : Submodule.span (ZMod 2) S ≤ LinearMap.ker (AffineEq.residual x) := by
      rw [Submodule.span_le]
      intro g hg
      exact (AffineEq.eval_iff_residual_eq_zero x g).mp (h g hg)
    exact hle hf

/-- A set of equations is consistent iff its `𝔽₂`-linear span is consistent. -/
theorem isConsistentSet_iff_span (S : Set (AffineEq V)) :
    IsConsistentSet S ↔ IsConsistentSubspace (Submodule.span (ZMod 2) S) := by
  simp only [IsConsistentSet, IsConsistentSubspace, eval_span_iff]

/-- **Subspace consistency criterion**: a subspace `U` of affine equations over `𝔽₂` is consistent
if and only if `eqFalse ∉ U`. -/
theorem isConsistentSubspace_iff_eqFalse_notMem (U : Submodule (ZMod 2) (AffineEq V)) :
    IsConsistentSubspace U ↔ AffineEq.eqFalse ∉ U := by
  constructor
  · rintro ⟨x, hx⟩ hmem
    exact AffineEq.not_eval_eqFalse x (hx AffineEq.eqFalse hmem)
  · intro hnot
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let K := Submodule.span (ZMod 2) ({AffineEq.eqFalse} : Set (AffineEq V))
    have hdisj : Disjoint U K := by
      rw [Submodule.disjoint_def]
      intro y hyU hyK
      rw [Submodule.mem_span_singleton] at hyK
      rcases hyK with ⟨c, rfl⟩
      rcases AffineEq.zmod2_eq_zero_or_one c with rfl | rfl
      · simp
      · simp only [one_smul] at hyU
        exact (hnot hyU).elim
    let UK := U ⊔ K
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl UK
    let pUK : AffineEq V →ₗ[ZMod 2] UK := Submodule.projectionOnto UK W hW
    have hdisjSub : Disjoint (U.comap UK.subtype) (K.comap UK.subtype) := by
      rw [Submodule.disjoint_def]
      intro y hyU hyK
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hdisj y.1 hyU hyK
    have hcodisj : U.comap UK.subtype ⊔ K.comap UK.subtype = ⊤ := by
      rw [eq_top_iff]
      intro ⟨y, hy⟩ _
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, k, hk, rfl⟩
      have hu' : (⟨u, Submodule.mem_sup_left hu⟩ : UK) ∈ U.comap UK.subtype := hu
      have hk' : (⟨k, Submodule.mem_sup_right hk⟩ : UK) ∈ K.comap UK.subtype := hk
      have hsum : (⟨u + k, hy⟩ : UK) =
          ⟨u, Submodule.mem_sup_left hu⟩ + ⟨k, Submodule.mem_sup_right hk⟩ := rfl
      rw [hsum]
      exact Submodule.add_mem_sup hu' hk'
    have hcomplUK : IsCompl (K.comap UK.subtype) (U.comap UK.subtype) :=
      ⟨hdisjSub.symm, by rw [codisjoint_iff, sup_comm]; exact hcodisj⟩
    let pK : UK →ₗ[ZMod 2] K.comap UK.subtype :=
      Submodule.projectionOnto (K.comap UK.subtype) (U.comap UK.subtype) hcomplUK
    let coord : K.comap UK.subtype →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun y ↦ y.1.1.rhs
        map_add' := fun _ _ ↦ AffineEq.add_rhs _ _
        map_smul' := fun _ _ ↦ AffineEq.smul_rhs _ _ }
    let φ : AffineEq V →ₗ[ZMod 2] ZMod 2 := coord.comp (pK.comp pUK)
    have hφ_eqFalse : φ AffineEq.eqFalse = 1 := by
      have hmemK : AffineEq.eqFalse ∈ K := Submodule.subset_span (Set.mem_singleton _)
      have hmemUK : AffineEq.eqFalse ∈ UK := Submodule.mem_sup_right hmemK
      have hpUK : pUK AffineEq.eqFalse = ⟨AffineEq.eqFalse, hmemUK⟩ :=
        Submodule.projectionOnto_apply_left hW ⟨AffineEq.eqFalse, hmemUK⟩
      have hpK : pK ⟨AffineEq.eqFalse, hmemUK⟩ = ⟨⟨AffineEq.eqFalse, hmemUK⟩, hmemK⟩ :=
        Submodule.projectionOnto_apply_left hcomplUK ⟨⟨AffineEq.eqFalse, hmemUK⟩, hmemK⟩
      change coord (pK (pUK AffineEq.eqFalse)) = 1
      rw [hpUK, hpK]
      rfl
    obtain ⟨x, hx⟩ := AffineEq.exists_residual_eq_of_map_eqFalse φ hφ_eqFalse
    refine ⟨x, fun f hf ↦ ?_⟩
    rw [AffineEq.eval_iff_residual_eq_zero, hx]
    have hmemUK : f ∈ UK := Submodule.mem_sup_left hf
    have hpUK : pUK f = ⟨f, hmemUK⟩ := Submodule.projectionOnto_apply_left hW ⟨f, hmemUK⟩
    have hpK : pK ⟨f, hmemUK⟩ = 0 :=
      Submodule.projectionOnto_apply_right hcomplUK ⟨⟨f, hmemUK⟩, hf⟩
    change coord (pK (pUK f)) = 0
    rw [hpUK, hpK, map_zero]

/-- **Linear-algebraic duality**: the set of affine equations logically implied
by a consistent subspace `U` is precisely `U`. -/
theorem entails_iff_mem_of_consistent {U : Submodule (ZMod 2) (AffineEq V)}
    (hU : AffineEq.eqFalse ∉ U) (g : AffineEq V) :
    (∀ x : V → ZMod 2, (∀ f ∈ U, f.eval x) → g.eval x) ↔ g ∈ U := by
  constructor
  · intro hent
    by_contra hg
    have hcons : AffineEq.eqFalse ∉ U ⊔ Submodule.span (ZMod 2) {g + AffineEq.eqFalse} := by
      rw [consistent_sup_singleton_iff hU]
      simpa using hg
    obtain ⟨x, hx⟩ := (isConsistentSubspace_iff_eqFalse_notMem _).mpr hcons
    have hxU : ∀ f ∈ U, f.eval x := fun f hf ↦ hx f (Submodule.mem_sup_left hf)
    have hxg : g.eval x := hent x hxU
    have hxneg : (g + AffineEq.eqFalse).eval x :=
      hx _ (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    exact (AffineEq.eval_add_eqFalse x g).mp hxneg hxg
  · intro hg x hx
    exact hx g hg

/-- Any consistent subspace of affine equations on `V` has `𝔽₂`-dimension at most `|V|`. -/
theorem finrank_le_card_of_consistent {U : Submodule (ZMod 2) (AffineEq V)}
    (hU : AffineEq.eqFalse ∉ U) : Module.finrank (ZMod 2) U ≤ Fintype.card V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlt : Module.finrank (ZMod 2) U < Module.finrank (ZMod 2) (AffineEq V) := by
    apply Submodule.finrank_lt
    intro htop
    exact hU (htop ▸ Submodule.mem_top)
  rw [AffineEq.finrank_eq] at hlt
  omega

/-- A consistent subspace of dimension `|V|` decides every affine equation. -/
theorem mem_or_add_eqFalse_mem_of_finrank_eq_card {U : Submodule (ZMod 2) (AffineEq V)}
    (hU : AffineEq.eqFalse ∉ U) (hdim : Module.finrank (ZMod 2) U = Fintype.card V)
    (g : AffineEq V) : g ∈ U ∨ g + AffineEq.eqFalse ∈ U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsup : U ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_sup_singleton_eq_add_one hU, hdim, AffineEq.finrank_eq]
  have hg : g ∈ U ⊔ Submodule.span (ZMod 2) {AffineEq.eqFalse} := hsup ▸ Submodule.mem_top
  exact mem_sup_span_singleton_iff.mp hg

/-- A consistent subspace of dimension `|V|` has a unique common solution. -/
theorem existsUnique_solution_of_finrank_eq_card {U : Submodule (ZMod 2) (AffineEq V)}
    (hU : AffineEq.eqFalse ∉ U) (hdim : Module.finrank (ZMod 2) U = Fintype.card V) :
    ∃! x : V → ZMod 2, ∀ f ∈ U, f.eval x := by
  classical
  obtain ⟨x, hx⟩ := (isConsistentSubspace_iff_eqFalse_notMem U).mpr hU
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  funext v
  rcases mem_or_add_eqFalse_mem_of_finrank_eq_card hU hdim (AffineEq.single v (x v)) with h | h
  · exact (AffineEq.eval_single y v (x v)).mp (hy _ h)
  · exfalso
    have hxneg := hx _ h
    rw [AffineEq.eval_add_eqFalse, AffineEq.eval_single] at hxneg
    exact hxneg rfl

end SubspaceDuality

/-! ### Linear Clauses, Linear Negation, and XNF Formulas -/

/-- A non-tautological linear clause: a disjunction of affine equations over `𝔽₂` that is falsified
by at least one assignment. -/
@[ext]
structure LinearClause (V : Type*) [Fintype V] where
  /-- The disjuncts (affine parity equations) of the clause. -/
  eqs : List (AffineEq V)
  /-- Non-tautologicality: there exists an assignment falsifying every equation in the clause. -/
  nonTaut : ∃ x : V → ZMod 2, ∀ f ∈ eqs, ¬ f.eval x

namespace LinearClause

variable {V : Type*} [Fintype V]

/-- A linear clause evaluates to true on `x` iff at least one of its equations holds on `x`. -/
def eval (x : V → ZMod 2) (C : LinearClause V) : Prop :=
  ∃ f ∈ C.eqs, f.eval x

instance (x : V → ZMod 2) (C : LinearClause V) : Decidable (C.eval x) :=
  inferInstanceAs (Decidable (∃ f ∈ C.eqs, f.eval x))

/-- Characterization of clause evaluation. -/
theorem eval_iff (x : V → ZMod 2) (C : LinearClause V) :
    C.eval x ↔ ∃ f ∈ C.eqs, f.eval x := Iff.rfl

/-- Semantic equivalence of linear clauses (`C ≡ D`). -/
def Equiv (C D : LinearClause V) : Prop :=
  ∀ x : V → ZMod 2, C.eval x ↔ D.eval x

/-- Characterization of semantic equivalence of linear clauses. -/
theorem equiv_iff (C D : LinearClause V) : C.Equiv D ↔ ∀ x, C.eval x ↔ D.eval x := Iff.rfl

/-- Semantic entailment of linear clauses (`C ⇒ D`). -/
def Entails (C D : LinearClause V) : Prop :=
  ∀ x : V → ZMod 2, C.eval x → D.eval x

/-- Characterization of semantic entailment of linear clauses. -/
theorem entails_iff (C D : LinearClause V) : C.Entails D ↔ ∀ x, C.eval x → D.eval x := Iff.rfl

/-- A clause is a unit clause if it contains a single affine equation. -/
def IsUnit (C : LinearClause V) : Prop :=
  C.eqs.length = 1

/-- The linear negation of a clause `C = f₁ ∨ ⋯ ∨ fₘ` is the subspace
`neg(C) = span(f₁ + 1, …, fₘ + 1)`. -/
def linneg (C : LinearClause V) : Submodule (ZMod 2) (AffineEq V) :=
  Submodule.span (ZMod 2) ((fun f ↦ f + AffineEq.eqFalse) '' {f | f ∈ C.eqs})

/-- `neg(C) ≤ U` holds iff `f + eqFalse ∈ U` for every equation `f ∈ C.eqs`. -/
theorem linneg_le_iff {C : LinearClause V} {U : Submodule (ZMod 2) (AffineEq V)} :
    C.linneg ≤ U ↔ ∀ f ∈ C.eqs, f + AffineEq.eqFalse ∈ U := by
  rw [linneg, Submodule.span_le]
  constructor
  · intro h f hf
    exact h ⟨f, hf, rfl⟩
  · rintro h _ ⟨f, hf, rfl⟩
    exact h f hf

/-- Linear negation equals the span of the negated equation list. -/
theorem linneg_eq_span (C : LinearClause V) :
    C.linneg = Submodule.span (ZMod 2) ((fun f ↦ f + AffineEq.eqFalse) '' {f | f ∈ C.eqs}) := by
  rfl

/-- If `C.eqs` is a permutation of `f :: R`, then `neg(C) = span {f + 1} ⊔ span (R + 1)`. -/
theorem linneg_of_perm_cons {C : LinearClause V} {f : AffineEq V} {R : List (AffineEq V)}
    (hp : C.eqs.Perm (f :: R)) :
    C.linneg = Submodule.span (ZMod 2) {f + AffineEq.eqFalse} ⊔
      Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R}) := by
  rw [linneg, ← Submodule.span_union]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, hp.mem_iff, List.mem_cons, Set.mem_union,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl | ha, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨f, Or.inl rfl, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

/-- If `C.eqs` is a permutation of `f :: (R₁ ++ R₂)`, its linear negation splits as a join. -/
theorem linneg_of_perm_cons_append {C : LinearClause V} {f : AffineEq V}
    {R₁ R₂ : List (AffineEq V)} (hp : C.eqs.Perm (f :: (R₁ ++ R₂))) :
    C.linneg = Submodule.span (ZMod 2) {f + AffineEq.eqFalse} ⊔
      (Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₁}) ⊔
       Submodule.span (ZMod 2) ((fun e ↦ e + AffineEq.eqFalse) '' {e | e ∈ R₂})) := by
  rw [linneg_of_perm_cons hp]
  congr 1
  rw [← Submodule.span_union]
  congr 1
  ext g
  simp

/-- An assignment falsifies `C` iff it satisfies every equation in `neg(C)`. -/
theorem not_eval_iff_forall_linneg (x : V → ZMod 2) (C : LinearClause V) :
    ¬ C.eval x ↔ ∀ g ∈ C.linneg, g.eval x := by
  rw [linneg, eval_span_iff]
  simp only [eval, not_exists, not_and, Set.mem_image, Set.mem_ofPred_eq, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, AffineEq.eval_add_eqFalse]

/-- The linear negation of a non-tautological clause is consistent (`eqFalse ∉ neg(C)`). -/
theorem linneg_consistent (C : LinearClause V) : AffineEq.eqFalse ∉ C.linneg := by
  rw [← isConsistentSubspace_iff_eqFalse_notMem]
  obtain ⟨x, hx⟩ := C.nonTaut
  refine ⟨x, (not_eval_iff_forall_linneg x C).mp ?_⟩
  simp only [eval, not_exists, not_and]
  exact hx

/-- If `f ∈ C.eqs`, then `f + eqFalse ∈ C.linneg`. -/
theorem add_eqFalse_mem_linneg {C : LinearClause V} {f : AffineEq V} (hf : f ∈ C.eqs) :
    f + AffineEq.eqFalse ∈ C.linneg :=
  Submodule.subset_span ⟨f, hf, rfl⟩

/-- Semantic entailment `C ⇒ D` is equivalent to `neg(C) ≤ neg(D)`. -/
theorem entails_iff_linneg_le (C D : LinearClause V) :
    C.Entails D ↔ C.linneg ≤ D.linneg := by
  constructor
  · intro hCD g hg
    rw [← entails_iff_mem_of_consistent D.linneg_consistent]
    intro x hxD
    have hnotD : ¬ D.eval x := (not_eval_iff_forall_linneg x D).mpr hxD
    have hnotC : ¬ C.eval x := fun hC ↦ hnotD (hCD x hC)
    exact (not_eval_iff_forall_linneg x C).mp hnotC g hg
  · intro hle x hC
    by_contra hnotD
    have hxD := (not_eval_iff_forall_linneg x D).mp hnotD
    have hnotC := (not_eval_iff_forall_linneg x C).mpr (fun g hg ↦ hxD g (hle hg))
    exact hnotC hC

/-- **Linear clause equivalence**: For any non-tautological linear clauses `C` and `D`,
`C ≡ D` if and only if `neg(C) = neg(D)`. -/
theorem equiv_iff_linneg_eq (C D : LinearClause V) :
    C.Equiv D ↔ C.linneg = D.linneg := by
  have h : C.Equiv D ↔ C.Entails D ∧ D.Entails C := by
    simp only [Equiv, Entails, iff_iff_implies_and_implies, forall_and]
  rw [h, entails_iff_linneg_le, entails_iff_linneg_le, le_antisymm_iff]

/-- Equivalence of linear clauses is reflexive. -/
theorem Equiv.refl (C : LinearClause V) : C.Equiv C := fun _ ↦ Iff.rfl

/-- Equivalence of linear clauses is symmetric. -/
theorem Equiv.symm {C D : LinearClause V} (h : C.Equiv D) : D.Equiv C := fun x ↦ (h x).symm

/-- Equivalence of linear clauses is transitive. -/
theorem Equiv.trans {C D E : LinearClause V} (h1 : C.Equiv D) (h2 : D.Equiv E) : C.Equiv E :=
  fun x ↦ (h1 x).trans (h2 x)

/-- The contradiction unit clause `[0 = 1]`. -/
def bot : LinearClause V where
  eqs := [AffineEq.eqFalse]
  nonTaut := ⟨0, by simp⟩

@[simp]
theorem bot_eval (x : V → ZMod 2) : ¬ (bot : LinearClause V).eval x := by
  simp [bot, eval]

@[simp]
theorem bot_linneg : (bot : LinearClause V).linneg = ⊥ := by
  rw [linneg, bot]
  simp only [List.mem_singleton, Set.ofPred_eq_eq_singleton, Set.image_singleton,
    AffineEq.add_self, Submodule.span_singleton_eq_bot]

/-- A linear clause is equivalent to `bot` iff its linear negation is `⊥`. -/
theorem equiv_bot_iff (C : LinearClause V) : C.Equiv bot ↔ C.linneg = ⊥ := by
  rw [equiv_iff_linneg_eq, bot_linneg]

/-- Construct a `LinearClause` from a list of equations whose linear negation is consistent. -/
def ofList (eqs : List (AffineEq V))
    (hcons : AffineEq.eqFalse ∉
      Submodule.span (ZMod 2) ((fun f ↦ f + AffineEq.eqFalse) '' {f | f ∈ eqs})) :
    LinearClause V where
  eqs := eqs
  nonTaut := by
    obtain ⟨x, hx⟩ := (isConsistentSubspace_iff_eqFalse_notMem _).mpr hcons
    refine ⟨x, fun f hf ↦ ?_⟩
    have hmem : f + AffineEq.eqFalse ∈
        Submodule.span (ZMod 2) ((fun g ↦ g + AffineEq.eqFalse) '' {g | g ∈ eqs}) :=
      Submodule.subset_span ⟨f, hf, rfl⟩
    exact (AffineEq.eval_add_eqFalse x f).mp (hx _ hmem)

@[simp]
theorem ofList_eqs (eqs : List (AffineEq V)) (hcons) : (ofList eqs hcons).eqs = eqs := by rfl

@[simp]
theorem ofList_linneg (eqs : List (AffineEq V)) (hcons) :
    (ofList eqs hcons).linneg =
      Submodule.span (ZMod 2) ((fun f ↦ f + AffineEq.eqFalse) '' {f | f ∈ eqs}) := by rfl

/-- The linear negation of `ofList (f :: C'.eqs)` is `span {f + 1} ⊔ C'.linneg`. -/
theorem linneg_ofList_cons_clause {f : AffineEq V} {C' : LinearClause V} (hcons) :
    (ofList (f :: C'.eqs) hcons).linneg =
      Submodule.span (ZMod 2) {f + AffineEq.eqFalse} ⊔ C'.linneg := by
  rw [linneg_of_perm_cons (List.Perm.refl _), linneg_eq_span]

/-- The linear negation of `ofList (f :: (C'.eqs ++ D'.eqs))` is
`C'.linneg ⊔ D'.linneg ⊔ span {f + 1}`. -/
theorem linneg_ofList_cons_append_clauses {f : AffineEq V} {C' D' : LinearClause V} (hcons) :
    (ofList (f :: (C'.eqs ++ D'.eqs)) hcons).linneg =
      C'.linneg ⊔ D'.linneg ⊔ Submodule.span (ZMod 2) {f + AffineEq.eqFalse} := by
  rw [linneg_of_perm_cons_append (List.Perm.refl _), linneg_eq_span, linneg_eq_span, sup_comm]

/-- Construct a unit clause `[f]` for any `f ≠ eqTrue`. -/
def unit (f : AffineEq V) (hf : f ≠ AffineEq.eqTrue) : LinearClause V :=
  ofList [f] (by
    intro hmem
    have h : AffineEq.eqFalse ∈ Submodule.span (ZMod 2) ({f + AffineEq.eqFalse} : Set _) := by
      simpa using hmem
    rw [Submodule.mem_span_singleton] at h
    rcases h with ⟨c, hc⟩
    rcases AffineEq.zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc
      exact AffineEq.eqFalse_ne_zero hc.symm
    · simp only [one_smul] at hc
      have hf0 : f = 0 := by
        have := congrArg (· + AffineEq.eqFalse) hc
        simpa using this
      exact hf hf0)

@[simp]
theorem unit_eval (f : AffineEq V) (hf : f ≠ AffineEq.eqTrue) (x : V → ZMod 2) :
    (unit f hf).eval x ↔ f.eval x := by
  simp [unit, eval]

@[simp]
theorem unit_linneg (f : AffineEq V) (hf : f ≠ AffineEq.eqTrue) :
    (unit f hf).linneg = Submodule.span (ZMod 2) {f + AffineEq.eqFalse} := by
  simp [unit]

/-- Linear negation of a list append is the join of the linear negations. -/
theorem linneg_append_eq {eqs₁ eqs₂ : List (AffineEq V)} (h₁) (h₂) (h₁₂) :
    (ofList (eqs₁ ++ eqs₂) h₁₂).linneg = (ofList eqs₁ h₁).linneg ⊔ (ofList eqs₂ h₂).linneg := by
  simp only [ofList_linneg, ← Submodule.span_union]
  congr 1
  ext g
  simp

/-- Linear negation of a `cons` clause `f :: eqs`. -/
theorem linneg_cons_eq {f : AffineEq V} {eqs : List (AffineEq V)} (h) (h') :
    (ofList (f :: eqs) h).linneg =
      Submodule.span (ZMod 2) {f + AffineEq.eqFalse} ⊔ (ofList eqs h').linneg := by
  simp only [ofList_linneg, ← Submodule.span_union]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl | ha, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨f, Or.inl rfl, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

/-- Every consistent subspace `U` of affine equations is the linear negation of a linear clause. -/
theorem exists_of_consistent_subspace (U : Submodule (ZMod 2) (AffineEq V))
    (hU : AffineEq.eqFalse ∉ U) : ∃ C : LinearClause V, C.linneg = U := by
  classical
  let s : Finset (AffineEq V) := Finset.univ.filter (fun g ↦ g ∈ U)
  let eqs : List (AffineEq V) := s.toList.map (· + AffineEq.eqFalse)
  have hspan :
      Submodule.span (ZMod 2) ((fun f ↦ f + AffineEq.eqFalse) '' {f | f ∈ eqs}) = U := by
    have hset : ((fun f ↦ f + AffineEq.eqFalse) '' {f | f ∈ eqs}) = (U : Set (AffineEq V)) := by
      ext g
      simp only [Set.mem_image, Set.mem_ofPred_eq, eqs, List.mem_map, Finset.mem_toList,
        s, Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        simpa using hu
      · intro hg
        exact ⟨g + AffineEq.eqFalse, ⟨g, hg, rfl⟩, by simp⟩
    rw [hset, Submodule.span_eq]
  exact ⟨ofList eqs (hspan.symm ▸ hU), hspan⟩

/-- Choose a linear clause whose linear negation equals a given consistent subspace `U`. -/
noncomputable def ofSubspace (U : Submodule (ZMod 2) (AffineEq V))
    (hU : AffineEq.eqFalse ∉ U) : LinearClause V :=
  (exists_of_consistent_subspace U hU).choose

@[simp]
theorem ofSubspace_linneg (U : Submodule (ZMod 2) (AffineEq V)) (hU : AffineEq.eqFalse ∉ U) :
    (ofSubspace U hU).linneg = U :=
  (exists_of_consistent_subspace U hU).choose_spec

/-- Permutation of `eqs` preserves linear negation. -/
theorem linneg_eq_of_perm {C D : LinearClause V} (h : C.eqs.Perm D.eqs) :
    C.linneg = D.linneg := by
  simp only [linneg]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun f ↦ and_congr_left' h.mem_iff

end LinearClause

/-- An XNF formula is a set (conjunction) of non-tautological linear clauses. -/
abbrev XNF (V : Type*) [Fintype V] : Type _ := Set (LinearClause V)

/-- A `k`-XNF formula has at most `k` equations in every clause. -/
def IsKXNF {V : Type*} [Fintype V] (k : ℕ) (Δ : XNF V) : Prop :=
  ∀ C ∈ Δ, C.eqs.length ≤ k

/-- An assignment satisfies an XNF formula `Δ` iff it satisfies every clause in `Δ`. -/
def XNF.Satisfies {V : Type*} [Fintype V] (x : V → ZMod 2) (Δ : XNF V) : Prop :=
  ∀ C ∈ Δ, C.eval x

/-- Characterization of XNF satisfaction. -/
theorem XNF.satisfies_iff {V : Type*} [Fintype V] (x : V → ZMod 2) (Δ : XNF V) :
    XNF.Satisfies x Δ ↔ ∀ C ∈ Δ, C.eval x := Iff.rfl

/-- An XNF formula `Δ` is satisfiable iff some assignment satisfies it. -/
def XNF.Satisfiable {V : Type*} [Fintype V] (Δ : XNF V) : Prop :=
  ∃ x : V → ZMod 2, XNF.Satisfies x Δ

/-- Characterization of XNF satisfiability. -/
theorem XNF.satisfiable_iff {V : Type*} [Fintype V] (Δ : XNF V) :
    XNF.Satisfiable Δ ↔ ∃ x : V → ZMod 2, XNF.Satisfies x Δ := Iff.rfl

end CslibFrontier.Logics.Propositional.ResParity
