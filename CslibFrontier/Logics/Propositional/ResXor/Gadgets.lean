module

public import Mathlib.Basic.Real.Basic
public import CslibFrontier.Logics.Propositional.ResXor.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gadget Lifting, 1-Stifling Gadgets, and Affine Restrictions

Gadget-lifting primitives and affine restrictions over block-structured `ZMod 2` variables:

- Clause-wise CNF lifting (`Gadget`, `GadgetCNF`, `liftClause`, `liftCNF`) and satisfiability
  equivalence.
- 1-stifling (`IsOneStifling`) and 1-subspace-resilient (`IsOneSubspaceResilient`) Boolean gadgets,
  showing that 1-stifling implies 1-subspace-resilience and proving that the 3-bit majority gadget
  `maj3` is 1-stifling.
- Affine restrictions (`AffineRestriction`), restriction of linear/affine forms and systems,
  extension maps, touched blocks, and block-size (`bsize`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL

/-! ### Lifting by Boolean gadgets and stifling / subspace resilience -/

/-- A Boolean gadget on `ℓ` input bits. -/
abbrev Gadget (ℓ : ℕ) : Type := (Fin ℓ → Bool) → Bool

/-- A fixed non-tautological CNF representation of `g = true` and `g = false`. -/
structure GadgetCNF {ℓ : ℕ} (g : Gadget ℓ) where
  /-- CNF encoding of `g(x) = a` for `a ∈ {false, true}`. -/
  cnf : Bool → CNF (Fin ℓ)
  /-- Correctness of the CNF encoding for every polarity and input. -/
  eval_cnf : ∀ (a : Bool) (x : Fin ℓ → Bool), (cnf a).eval x = (g x == a)
  /-- No clause of `cnf a` is a syntactic tautology containing both `v` and `¬v`. -/
  noTaut : ∀ (a : Bool), ∀ c ∈ cnf a, ∀ v : Fin ℓ, ¬ ((v, true) ∈ c ∧ (v, false) ∈ c)

/-- Standard CNF representation of the disjunction of two CNF formulas (equation (1)). -/
def cnfOr {V : Type*} (φ₁ φ₂ : CNF V) : CNF V :=
  φ₁.flatMap fun c₁ => φ₂.map fun c₂ => c₁ ++ c₂

/-- Semantics of `cnfOr`: disjunction of `φ₁` and `φ₂`. -/
@[simp] theorem eval_cnfOr {V : Type*} (σ : V → Bool) (φ₁ φ₂ : CNF V) :
    (cnfOr φ₁ φ₂).eval σ = (φ₁.eval σ || φ₂.eval σ) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, Bool.or_eq_true, CNF.eval_eq_true_iff,
    CNF.eval_eq_true_iff]
  simp only [cnfOr, List.mem_flatMap, List.mem_map, forall_exists_index, and_imp]
  constructor
  · intro h
    by_cases h₁ : ∀ c ∈ φ₁, c.eval σ = true
    · exact Or.inl h₁
    · push Not at h₁
      obtain ⟨c₁, hc₁, hne₁⟩ := h₁
      refine Or.inr fun c₂ hc₂ => ?_
      have h12 := h (c₁ ++ c₂) c₁ hc₁ c₂ hc₂ rfl
      rw [Clause.eval_eq_true_iff] at h12
      obtain ⟨l, hl, hls⟩ := h12
      rcases List.mem_append.1 hl with hl₁ | hl₂
      · exact absurd ((Clause.eval_eq_true_iff σ c₁).2 ⟨l, hl₁, hls⟩) hne₁
      · exact (Clause.eval_eq_true_iff σ c₂).2 ⟨l, hl₂, hls⟩
  · rintro (h₁ | h₂) c c₁ hc₁ c₂ hc₂ rfl
    · rw [Clause.eval_eq_true_iff]
      obtain ⟨l, hl, hls⟩ := (Clause.eval_eq_true_iff σ c₁).1 (h₁ c₁ hc₁)
      exact ⟨l, List.mem_append_left _ hl, hls⟩
    · rw [Clause.eval_eq_true_iff]
      obtain ⟨l, hl, hls⟩ := (Clause.eval_eq_true_iff σ c₂).1 (h₂ c₂ hc₂)
      exact ⟨l, List.mem_append_right _ hl, hls⟩

/-- Membership in `cnfOr φ₁ φ₂`. -/
theorem mem_cnfOr {V : Type*} {φ₁ φ₂ : CNF V} {c : Clause V} :
    c ∈ cnfOr φ₁ φ₂ ↔ ∃ c₁ ∈ φ₁, ∃ c₂ ∈ φ₂, c = c₁ ++ c₂ := by
  simp only [cnfOr, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩; exact ⟨c₁, hc₁, c₂, hc₂, rfl⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩; exact ⟨c₁, hc₁, c₂, hc₂, rfl⟩

/-- Length of `cnfOr φ₁ φ₂`. -/
@[simp] theorem length_cnfOr {V : Type*} (φ₁ φ₂ : CNF V) :
    (cnfOr φ₁ φ₂).length = φ₁.length * φ₂.length := by
  simp [cnfOr, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Standard CNF representation of the disjunction of a list of CNF formulas (equation (1)). -/
def cnfDisj {V : Type*} : List (CNF V) → CNF V
  | [] => [[]]
  | φ :: rest => cnfOr φ (cnfDisj rest)

/-- `cnfDisj` on the empty list is `[[]]`. -/
@[simp] theorem cnfDisj_nil {V : Type*} : cnfDisj ([] : List (CNF V)) = [[]] := by
  unfold cnfDisj; rfl

/-- `cnfDisj` on a cons list. -/
@[simp] theorem cnfDisj_cons {V : Type*} (φ : CNF V) (rest : List (CNF V)) :
    cnfDisj (φ :: rest) = cnfOr φ (cnfDisj rest) := by
  conv_lhs => unfold cnfDisj

/-- Semantics of `cnfDisj`. -/
theorem eval_cnfDisj {V : Type*} (σ : V → Bool) (φs : List (CNF V)) :
    (cnfDisj φs).eval σ = true ↔ ∃ φ ∈ φs, φ.eval σ = true := by
  induction φs with
  | nil => simp [cnfDisj]
  | cons φ rest ih =>
    simp only [cnfDisj, eval_cnfOr, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

/-- Clause-wise lifting `C ∘ g` of a single clause `C` over `Fin m`. -/
def liftClause {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g) (c : Clause (Fin m)) :
    CNF (Fin m × Fin ℓ) :=
  cnfDisj (c.map fun l => (gc.cnf l.2).relabel (fun j => (l.1, j)))

/-- Lifting the empty clause yields `[[]]`. -/
@[simp] theorem liftClause_nil {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g) :
    liftClause gc ([] : Clause (Fin m)) = [[]] := by
  unfold liftClause cnfDisj; rfl

/-- Lifting a cons clause equals `cnfOr` of the lifted head literal and lifted tail. -/
@[simp] theorem liftClause_cons {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (l : Literal (Fin m)) (c : Clause (Fin m)) :
    liftClause gc (l :: c) =
      cnfOr ((gc.cnf l.2).relabel (fun j => (l.1, j))) (liftClause gc c) := by
  unfold liftClause
  simp only [List.map_cons, cnfDisj_cons]

/-- Explicit expansion of `liftClause` via `cnfDisj`. -/
theorem liftClause_eq_cnfDisj {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g) (c : Clause (Fin m)) :
    liftClause gc c = cnfDisj (c.map fun l => (gc.cnf l.2).relabel (fun j => (l.1, j))) := by
  unfold liftClause; rfl

/-- Lifted CNF formula `φ ∘ g` over block variables `Fin m × Fin ℓ`. -/
def liftCNF {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g) (φ : CNF (Fin m)) :
    CNF (Fin m × Fin ℓ) :=
  φ.flatMap (liftClause gc)

/-- Explicit expansion of `liftCNF` via `List.flatMap`. -/
theorem liftCNF_eq_flatMap {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g) (φ : CNF (Fin m)) :
    liftCNF gc φ = φ.flatMap (liftClause gc) := by
  unfold liftCNF; rfl

/-- Membership characterization for `liftCNF`. -/
theorem mem_liftCNF_iff {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g) {φ : CNF (Fin m)}
    {c' : Clause (Fin m × Fin ℓ)} :
    c' ∈ liftCNF gc φ ↔ ∃ c ∈ φ, c' ∈ liftClause gc c := by
  unfold liftCNF; exact List.mem_flatMap

/-- Semantics of `liftClause`: `(C ∘ g)(x) = C(g(x₁), …, g(xₘ))`. -/
@[simp] theorem eval_liftClause {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (c : Clause (Fin m)) (x : Fin m × Fin ℓ → Bool) :
    (liftClause gc c).eval x = c.eval (fun i => g (fun j => x (i, j))) := by
  rw [Bool.eq_iff_iff, liftClause, eval_cnfDisj, Clause.eval_eq_true_iff]
  simp only [List.mem_map, exists_exists_and_eq_and, CNF.eval_relabel, Function.comp_def,
    gc.eval_cnf, beq_iff_eq]

/-- Semantics of `liftCNF`: `(φ ∘ g)(x) = φ(g(x₁), …, g(xₘ))`. -/
@[simp] theorem eval_liftCNF {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (φ : CNF (Fin m)) (x : Fin m × Fin ℓ → Bool) :
    (liftCNF gc φ).eval x = φ.eval (fun i => g (fun j => x (i, j))) := by
  rw [Bool.eq_iff_iff, liftCNF, CNF.eval_flatMap_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [eval_liftClause]

/-- Lifting preserves unsatisfiability. -/
theorem not_satisfiable_liftCNF {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    {φ : CNF (Fin m)} (h : ¬ φ.Satisfiable) : ¬ (liftCNF gc φ).Satisfiable := by
  rintro ⟨x, hx⟩
  rw [eval_liftCNF] at hx
  exact h ⟨fun i => g (fun j => x (i, j)), hx⟩

/-- a Boolean function `g : {0, 1}^ℓ → {0, 1}` is `1`-stifling
if `ℓ > 0` and for every coordinate `i ∈ Fin ℓ` and target bit `a`, some assignment to the
remaining coordinates forces `g` to output `a` regardless of coordinate `i`. -/
@[expose] def IsOneStifling {ℓ : ℕ} (g : Gadget ℓ) : Prop :=
  0 < ℓ ∧ ∀ (i : Fin ℓ) (a : Bool), ∃ x : Fin ℓ → Bool,
    ∀ y : Fin ℓ → Bool, (∀ j, j ≠ i → y j = x j) → g y = a

/-- Every `1`-stifling function is surjective (both preimages are nonempty). -/
theorem IsOneStifling.exists_eval_eq {ℓ : ℕ} {g : Gadget ℓ} (hg : IsOneStifling g) (a : Bool) :
    ∃ x : Fin ℓ → Bool, g x = a := by
  obtain ⟨x, hx⟩ := hg.2 ⟨0, hg.1⟩ a
  exact ⟨x, hx x fun _ _ => rfl⟩

/-- a Boolean function `g : {0, 1}^ℓ → {0, 1}` is `1`-subspace-resilient
if for every codimension-1 affine subspace `W = {x | f(x) = b}` (`f ≠ 0`) and every `y`,
the preimage `g⁻¹(y)` is not contained in `W`. -/
@[expose] def IsOneSubspaceResilient {ℓ : ℕ} (g : Gadget ℓ) : Prop :=
  ∀ (f : LinForm (Fin ℓ)), f ≠ 0 → ∀ (b : ZMod 2) (y : Bool),
    ∃ x : Fin ℓ → Bool, g x = y ∧ evalForm f (fun j => boolToF2 (x j)) ≠ b

/-- The preimage finset `g⁻¹(y)` inside `Fin ℓ → Bool`. -/
def gadgetPreimage {ℓ : ℕ} (g : Gadget ℓ) (y : Bool) : Finset (Fin ℓ → Bool) :=
  Finset.univ.filter fun x => g x = y

/-- Membership characterization for `gadgetPreimage`. -/
theorem mem_gadgetPreimage_iff {ℓ : ℕ} {g : Gadget ℓ} {y : Bool} {x : Fin ℓ → Bool} :
    x ∈ gadgetPreimage g y ↔ g x = y := by
  simp [gadgetPreimage]

/-- A `1`-subspace-resilient function with `ℓ > 0` has nonempty preimages. -/
theorem IsOneSubspaceResilient.preimage_nonempty {ℓ : ℕ} {g : Gadget ℓ} (hℓ : 0 < ℓ)
    (hg : IsOneSubspaceResilient g) (y : Bool) : (gadgetPreimage g y).Nonempty := by
  have hf : (Pi.single ⟨0, hℓ⟩ (1 : ZMod 2) : LinForm (Fin ℓ)) ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hℓ⟩
    simp at h0
  obtain ⟨x, hx, _⟩ := hg _ hf 0 y
  exact ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩

/-- for a `1`-subspace-resilient function `g : {0, 1}^ℓ → {0, 1}`, any `y`,
and any codimension-1 affine subspace `W = {x | f(x) = b}` (`f ≠ 0`), picking `x` uniformly at
random from `g⁻¹(y)` satisfies `Pr[x ∉ W] ≥ 2^(-ℓ)`. -/
theorem oneSubspaceResilient_prob_notMem {ℓ : ℕ} {g : Gadget ℓ} (hℓ : 0 < ℓ)
    (hg : IsOneSubspaceResilient g) (y : Bool) (f : LinForm (Fin ℓ)) (hf : f ≠ 0) (b : ZMod 2) :
    ((2 : ℝ) ^ ℓ)⁻¹ ≤
      (((gadgetPreimage g y).filter fun x => evalForm f (fun j => boolToF2 (x j)) ≠ b).card : ℝ) /
        ((gadgetPreimage g y).card : ℝ) := by
  obtain ⟨x₀, hx₀g, hx₀f⟩ := hg f hf b y
  have hx₀mem : x₀ ∈ (gadgetPreimage g y).filter
      (fun x => evalForm f (fun j => boolToF2 (x j)) ≠ b) :=
    Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀g⟩, hx₀f⟩
  have hnum_pos : (1 : ℝ) ≤
      (((gadgetPreimage g y).filter fun x => evalForm f (fun j => boolToF2 (x j)) ≠ b).card : ℝ) :=
    by exact_mod_cast Finset.card_pos.2 ⟨x₀, hx₀mem⟩
  have hden_pos : (0 : ℝ) < ((gadgetPreimage g y).card : ℝ) := by
    exact_mod_cast (hg.preimage_nonempty hℓ y).card_pos
  have hden_le : ((gadgetPreimage g y).card : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have hc : (gadgetPreimage g y).card ≤ Fintype.card (Fin ℓ → Bool) :=
      Finset.card_le_univ _
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    exact_mod_cast hc
  calc
    ((2 : ℝ) ^ ℓ)⁻¹ = 1 / (2 : ℝ) ^ ℓ := one_div _ |>.symm
    _ ≤ 1 / ((gadgetPreimage g y).card : ℝ) :=
      one_div_le_one_div_of_le hden_pos hden_le
    _ ≤ _ := div_le_div_of_nonneg_right hnum_pos hden_pos.le

/-- every `1`-stifling function is `1`-subspace-resilient. -/
theorem IsOneStifling.isOneSubspaceResilient {ℓ : ℕ} {g : Gadget ℓ}
    (hg : IsOneStifling g) : IsOneSubspaceResilient g := by
  intro f hf b y
  have hex : ∃ i : Fin ℓ, f i = 1 := by
    by_contra hall
    push Not at hall
    apply hf
    ext i
    rcases zmod2_eq_zero_or_one (f i) with h | h
    · exact h
    · exact absurd h (hall i)
  obtain ⟨i, hi⟩ := hex
  obtain ⟨x, hx⟩ := hg.2 i y
  by_cases hxb : evalForm f (fun j => boolToF2 (x j)) ≠ b
  · exact ⟨x, hx x fun _ _ => rfl, hxb⟩
  · push Not at hxb
    let x' : Fin ℓ → Bool := Function.update x i (!x i)
    have hgx' : g x' = y := hx x' fun j hj => Function.update_of_ne hj _ _
    have hdiff : evalForm f (fun j => boolToF2 (x' j)) =
        evalForm f (fun j => boolToF2 (x j)) + 1 := by
      have hterm : ∀ j : Fin ℓ, f j * boolToF2 (x' j) =
          f j * boolToF2 (x j) + if j = i then 1 else 0 := fun j => by
        by_cases hj : j = i
        · subst hj
          simp [x', hi]
        · simp [x', hj]
      simp only [evalForm_eq_sum, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    refine ⟨x', hgx', ?_⟩
    rw [hdiff, hxb]
    intro hcontra
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> exact absurd hcontra (by decide)

/-- The 3-bit majority gadget `MAJ₃`. -/
@[expose] def maj3 : Gadget 3 := fun x =>
  (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)

/-- `MAJ₃` is `1`-stifling. -/
theorem isOneStifling_maj3 : IsOneStifling maj3 := by
  refine ⟨by decide, fun i a => ?_⟩
  refine ⟨fun _ => a, fun y hy => ?_⟩
  fin_cases i <;> cases a
  · have h1 := hy 1 (by decide); have h2 := hy 2 (by decide)
    simp [maj3, h1, h2]
  · have h1 := hy 1 (by decide); have h2 := hy 2 (by decide)
    simp [maj3, h1, h2]
  · have h0 := hy 0 (by decide); have h2 := hy 2 (by decide)
    simp [maj3, h0, h2]
  · have h0 := hy 0 (by decide); have h2 := hy 2 (by decide)
    simp [maj3, h0, h2]
  · have h0 := hy 0 (by decide); have h1 := hy 1 (by decide)
    simp [maj3, h0, h1]
  · have h0 := hy 0 (by decide); have h1 := hy 1 (by decide)
    simp [maj3, h0, h1]

/-- `MAJ₃` is `1`-subspace-resilient. -/
theorem isOneSubspaceResilient_maj3 : IsOneSubspaceResilient maj3 :=
  isOneStifling_maj3.isOneSubspaceResilient

/-- Prime-implicate 3-clause CNF representation of `MAJ₃` and `¬MAJ₃`. -/
def maj3CNF : GadgetCNF maj3 where
  cnf a := [
    [(0, a), (1, a)],
    [(1, a), (2, a)],
    [(0, a), (2, a)]
  ]
  eval_cnf a x := by
    cases a <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [maj3, CNF.eval, Clause.eval, Literal.eval, hx0, hx1, hx2]
  noTaut a c hc v := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> cases a <;> fin_cases v <;> decide

/-- Explicit list of clauses of `maj3CNF.cnf a`. -/
@[simp] theorem maj3CNF_cnf (a : Bool) :
    maj3CNF.cnf a = [[(0, a), (1, a)], [(1, a), (2, a)], [(0, a), (2, a)]] := by
  unfold maj3CNF; rfl

/-- Canonical full truth-table CNF representation for any Boolean gadget `g : Gadget ℓ`. -/
noncomputable def GadgetCNF.truthTable {ℓ : ℕ} (g : Gadget ℓ) : GadgetCNF g where
  cnf a :=
    (Finset.univ.filter (fun z : Fin ℓ → Bool => g z ≠ a)).toList.map fun z =>
      (List.finRange ℓ).map fun j => (j, !z j)
  eval_cnf a x := by
    rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, beq_iff_eq]
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Clause.eval_eq_true_iff]
    constructor
    · intro h
      by_contra hne
      obtain ⟨l, hl, hxl⟩ := h x hne
      simp only [List.mem_finRange, true_and] at hl
      obtain ⟨j, rfl⟩ := hl
      cases hx : x j <;> simp [hx] at hxl
    · intro hgx z hgz
      by_contra hall
      push Not at hall
      have hzx : z = x := by
        ext j
        have hj := hall (j, !z j) ⟨j, List.mem_finRange j, rfl⟩
        cases hxj : x j <;> cases hzj : z j <;> simp_all
      exact hgz (hzx ▸ hgx)
  noTaut a c hc v := by
    simp only [List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hc
    obtain ⟨z, _, rfl⟩ := hc
    simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq]
    rintro ⟨⟨j₁, rfl, h1⟩, ⟨j₂, hEq, h2⟩⟩
    subst hEq
    rw [h1] at h2
    exact Bool.noConfusion h2

/-! ### Affine restrictions and block-respecting structure -/

/-- An affine restriction `ρ = {x₁ := f₁, …, xₖ := fₖ}` where assigned variables do not appear
in any right-hand side affine form. -/
@[ext] structure AffineRestriction (X : Type*) where
  /-- Assigned affine form for each variable in the support, or `none` if unassigned. -/
  assign : X → Option (AffForm X)
  /-- Independence condition: no variable in the support appears in any right-hand side. -/
  indep : ∀ x a, assign x = some a → ∀ y, assign y ≠ none → a.1 y = 0

namespace AffineRestriction

variable {X : Type*}

/-- The empty affine restriction. -/
def empty : AffineRestriction X where
  assign _ := none
  indep _ _ h := by cases h

/-- `empty` assigns `none` to every variable. -/
@[simp] theorem empty_assign (i : X) : (empty : AffineRestriction X).assign i = none := by
  unfold empty; rfl

/-- Support (domain) of an affine restriction as a `Finset`. -/
def support [Fintype X] (ρ : AffineRestriction X) : Finset X :=
  Finset.univ.filter fun x => (ρ.assign x).isSome

/-- Membership in `ρ.support`. -/
@[simp] theorem mem_support [Fintype X] (ρ : AffineRestriction X) (x : X) :
    x ∈ ρ.support ↔ (ρ.assign x).isSome := by
  simp [support]

/-- `empty` has empty support. -/
@[simp] theorem empty_support [Fintype X] : (empty : AffineRestriction X).support = ∅ := by
  ext x; simp [support, empty]

/-- An affine restriction is plain (a partial assignment) if every RHS is a constant. -/
@[expose] def IsPlain (ρ : AffineRestriction X) : Prop :=
  ∀ x a, ρ.assign x = some a → a.1 = 0

/-- Extend an assignment `x` by applying `ρ` on its support and keeping `x` off its support. -/
def extend [Fintype X] (ρ : AffineRestriction X) (x : X → ZMod 2) : X → ZMod 2 :=
  fun i => match ρ.assign i with
    | some a => evalAff a x
    | none => x i

/-- On variables outside the support, `ρ.extend x` agrees with `x`. -/
theorem extend_of_none [Fintype X] (ρ : AffineRestriction X) (x : X → ZMod 2)
    {i : X} (hi : ρ.assign i = none) : ρ.extend x i = x i := by
  simp [extend, hi]

/-- On variables in the support, `ρ.extend x` equals the assigned affine form evaluated at `x`. -/
theorem extend_of_some [Fintype X] (ρ : AffineRestriction X) (x : X → ZMod 2)
    {i : X} {a : AffForm X} (hi : ρ.assign i = some a) : ρ.extend x i = evalAff a x := by
  simp [extend, hi]

/-- `ρ.extend` is idempotent because right-hand sides do not depend on support variables. -/
theorem extend_idem [Fintype X] (ρ : AffineRestriction X) (x : X → ZMod 2) :
    ρ.extend (ρ.extend x) = ρ.extend x := by
  ext i
  cases hi : ρ.assign i with
  | none => simp [extend, hi]
  | some a =>
    simp only [extend, hi, evalAff_eq, evalForm_eq_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hj : ρ.assign j with
    | none => rfl
    | some b =>
      have h0 : a.1 j = 0 := ρ.indep i a hi j (by simp [hj])
      simp [h0]

/-- Substitute an affine restriction `ρ` into a linear form `f`, returning an affine form `f|_ρ`. -/
def applyForm [Fintype X] (ρ : AffineRestriction X) (f : LinForm X) : AffForm X :=
  (fun j => match ρ.assign j with
      | some _ => 0
      | none => f j + ∑ i, match ρ.assign i with
        | some a => f i * a.1 j
        | none => 0,
   ∑ i, match ρ.assign i with
      | some a => f i * a.2
      | none => 0)

/-- Fundamental substitution identity: `evalAff (ρ.applyForm f) x = evalForm f (ρ.extend x)`. -/
theorem evalAff_applyForm [Fintype X] (ρ : AffineRestriction X) (f : LinForm X)
    (x : X → ZMod 2) :
    evalAff (ρ.applyForm f) x = evalForm f (ρ.extend x) := by
  classical
  simp only [evalAff_eq, applyForm, evalForm_eq_sum]
  have h1 : ∑ j : X, (match ρ.assign j with
      | some _ => (0 : ZMod 2)
      | none => f j + ∑ i : X, match ρ.assign i with
        | some a => f i * a.1 j
        | none => 0) * x j =
      (∑ j : X, match ρ.assign j with
        | some _ => (0 : ZMod 2)
        | none => f j * x j) +
      ∑ i : X, match ρ.assign i with
        | some a => f i * ∑ j : X, a.1 j * x j
        | none => 0 := by
    have hsplit : ∀ j : X, (match ρ.assign j with
        | some _ => (0 : ZMod 2)
        | none => f j + ∑ i : X, match ρ.assign i with
          | some a => f i * a.1 j
          | none => 0) * x j =
        (match ρ.assign j with | some _ => (0 : ZMod 2) | none => f j * x j) +
        (∑ i : X, match ρ.assign i with
          | some a => f i * (a.1 j * x j)
          | none => 0) := fun j => by
      cases hj : ρ.assign j with
      | none =>
        simp only [add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        cases ρ.assign i with
        | none => simp
        | some a => ring
      | some b =>
        simp only [zero_mul, zero_add]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        cases hi : ρ.assign i with
        | none => rfl
        | some a =>
          have h0 : a.1 j = 0 := ρ.indep i a hi j (by simp [hj])
          simp [h0]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases ρ.assign i with
    | none => simp
    | some a => simp [Finset.mul_sum]
  rw [h1, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : ρ.assign i with
  | none => simp [extend, hi]
  | some a =>
    simp only [extend, hi, evalAff_eq, evalForm_eq_sum, zero_add]
    ring

/-- The linear part of `ρ.applyForm f` vanishes on `ρ.support`. -/
theorem applyForm_fst_eq_zero_of_some [Fintype X] (ρ : AffineRestriction X) (f : LinForm X)
    {j : X} {a : AffForm X} (hj : ρ.assign j = some a) :
    (ρ.applyForm f).1 j = 0 := by
  simp [applyForm, hj]

/-- The linear part of `ρ.applyForm f` at an unassigned coordinate. -/
theorem applyForm_fst_of_none [Fintype X] (ρ : AffineRestriction X) (f : LinForm X)
    {j : X} (hj : ρ.assign j = none) :
    (ρ.applyForm f).1 j =
      f j + ∑ i, match ρ.assign i with | some a => f i * a.1 j | none => 0 := by
  simp only [applyForm, hj]
  rfl

/-- Applying `empty` to a linear form returns `(f, 0)`. -/
@[simp] theorem empty_applyForm [Fintype X] (f : LinForm X) :
    (empty : AffineRestriction X).applyForm f = (f, 0) := by
  ext j
  · simp [applyForm, empty]
  · simp [applyForm, empty]

/-- Substitute an affine restriction `ρ` into an affine form `a = (f, c)`. -/
def applyAff [Fintype X] (ρ : AffineRestriction X) (a : AffForm X) : AffForm X :=
  let r := ρ.applyForm a.1
  (r.1, r.2 + a.2)

/-- Linear part of `ρ.applyAff a`. -/
@[simp] theorem applyAff_fst [Fintype X] (ρ : AffineRestriction X) (a : AffForm X) :
    (ρ.applyAff a).1 = (ρ.applyForm a.1).1 := by
  unfold applyAff; rfl

/-- Constant part of `ρ.applyAff a`. -/
@[simp] theorem applyAff_snd [Fintype X] (ρ : AffineRestriction X) (a : AffForm X) :
    (ρ.applyAff a).2 = (ρ.applyForm a.1).2 + a.2 := by
  unfold applyAff; rfl

/-- Substitution identity for affine forms. -/
theorem evalAff_applyAff [Fintype X] (ρ : AffineRestriction X) (a : AffForm X)
    (x : X → ZMod 2) :
    evalAff (ρ.applyAff a) x = evalAff a (ρ.extend x) := by
  simp only [applyAff, evalAff_eq, ← evalAff_applyForm]
  ring

/-- Substitute an affine restriction `ρ` into a linear equation `(f, b)`. -/
def applyEq [Fintype X] (ρ : AffineRestriction X) (e : LinEq X) : LinEq X :=
  let r := ρ.applyForm e.1
  (r.1, r.2 + e.2)

/-- Satisfaction of `ρ.applyEq e` at `x` coincides with satisfaction of `e` at `ρ.extend x`. -/
theorem satisfies_applyEq_iff [Fintype X] (ρ : AffineRestriction X) (e : LinEq X)
    (x : X → ZMod 2) :
    (ρ.applyEq e).Satisfies x ↔ e.Satisfies (ρ.extend x) := by
  have h := evalAff_applyForm ρ e.1 x
  rw [LinEq.satisfies_iff, LinEq.satisfies_iff]
  simp only [applyEq, evalAff_eq] at h ⊢
  constructor
  · intro h1
    rw [← h, h1]
    have h2 : (ρ.applyForm e.1).2 + e.2 + (ρ.applyForm e.1).2 = e.2 := by
      rw [add_right_comm, zmod2_add_self, zero_add]
    exact h2
  · intro h1
    rw [← h] at h1
    have h2 := congrArg (· + (ρ.applyForm e.1).2) h1
    rw [add_assoc, zmod2_add_self, add_zero, add_comm] at h2
    exact h2

/-- Substitute an affine restriction `ρ` into a linear system `Φ`. -/
def applySys [Fintype X] (ρ : AffineRestriction X) (Φ : LinSys X) : LinSys X :=
  Φ.map ρ.applyEq

/-- Substituting into the empty linear system yields the empty linear system. -/
@[simp] theorem applySys_nil [Fintype X] (ρ : AffineRestriction X) :
    ρ.applySys [] = [] := by
  unfold applySys; rfl

/-- Substituting into a cons linear system. -/
@[simp] theorem applySys_cons [Fintype X] (ρ : AffineRestriction X) (e : LinEq X) (Φ : LinSys X) :
    ρ.applySys (e :: Φ) = ρ.applyEq e :: ρ.applySys Φ := by
  unfold applySys; rfl

/-- Satisfaction of `ρ.applySys Φ` at `x` coincides with satisfaction of `Φ` at `ρ.extend x`. -/
theorem satisfies_applySys_iff [Fintype X] (ρ : AffineRestriction X) (Φ : LinSys X)
    (x : X → ZMod 2) :
    (ρ.applySys Φ).Satisfies x ↔ Φ.Satisfies (ρ.extend x) := by
  constructor
  · intro h e he
    exact (satisfies_applyEq_iff ρ e x).1 (h (ρ.applyEq e) (List.mem_map_of_mem he))
  · intro h e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact (satisfies_applyEq_iff ρ e x).2 (h e he)

/-- View an affine restriction `ρ` as the linear system `⋀_{x := a ∈ ρ} (x + a.1 = a.2)`. -/
noncomputable def toLinSys [Fintype X] [DecidableEq X] (ρ : AffineRestriction X) : LinSys X :=
  (Finset.univ.filter fun i => (ρ.assign i).isSome).toList.filterMap fun i =>
    match ρ.assign i with
    | some a => some (Pi.single i 1 + a.1, a.2)
    | none => none

/-- Membership characterization for `ρ.toLinSys`. -/
theorem mem_toLinSys_iff [Fintype X] [DecidableEq X] (ρ : AffineRestriction X) (e : LinEq X) :
    e ∈ ρ.toLinSys ↔ ∃ i a, ρ.assign i = some a ∧ e = (Pi.single i 1 + a.1, a.2) := by
  simp only [toLinSys, List.mem_filterMap, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, _, hi⟩
    cases h : ρ.assign i with
    | none => simp [h] at hi
    | some a =>
      simp only [h, Option.some.injEq] at hi
      exact ⟨i, a, h, hi.symm⟩
  · rintro ⟨i, a, hi, rfl⟩
    exact ⟨i, by simp [hi], by simp [hi]⟩

/-- The empty affine restriction has an empty linear system. -/
@[simp] theorem empty_toLinSys [Fintype X] [DecidableEq X] :
    (empty : AffineRestriction X).toLinSys = [] := by
  simp [toLinSys, empty]

/-- An assignment `y` satisfies `ρ.toLinSys` iff `y = ρ.extend y`. -/
theorem satisfies_toLinSys_iff [Fintype X] [DecidableEq X] (ρ : AffineRestriction X)
    (y : X → ZMod 2) :
    ρ.toLinSys.Satisfies y ↔ y = ρ.extend y := by
  constructor
  · intro h
    ext i
    cases hi : ρ.assign i with
    | none => simp [extend, hi]
    | some a =>
      have heq := h (Pi.single i 1 + a.1, a.2) ((mem_toLinSys_iff ρ _).2 ⟨i, a, hi, rfl⟩)
      rw [LinEq.satisfies_iff, evalForm_add, evalForm_single] at heq
      rw [extend_of_some ρ y hi, evalAff_eq]
      have h2 := congrArg (· + evalForm a.1 y) heq
      rw [add_assoc, zmod2_add_self, add_zero, add_comm] at h2
      exact h2
  · intro h e he
    obtain ⟨i, a, hai, rfl⟩ := (mem_toLinSys_iff ρ e).1 he
    have hyi : y i = evalAff a y := by
      conv_lhs => rw [h]
      exact extend_of_some ρ y hai
    rw [LinEq.satisfies_iff, evalForm_add, evalForm_single, hyi, evalAff_eq,
      add_right_comm, zmod2_add_self, zero_add]

/-- Every extended assignment `ρ.extend x` satisfies `ρ.toLinSys`. -/
theorem satisfies_toLinSys_extend [Fintype X] [DecidableEq X] (ρ : AffineRestriction X)
    (x : X → ZMod 2) : ρ.toLinSys.Satisfies (ρ.extend x) :=
  (satisfies_toLinSys_iff ρ (ρ.extend x)).2 (ρ.extend_idem x).symm

/-- Every affine restriction viewed as a linear system is satisfiable. -/
theorem satisfiable_toLinSys [Fintype X] [DecidableEq X] (ρ : AffineRestriction X) :
    ρ.toLinSys.Satisfiable :=
  ⟨ρ.extend 0, satisfies_toLinSys_extend ρ 0⟩

/-- `ρ` satisfies a linear system `Φ` (`ρ ⊨ Φ`) iff `ρ.applySys Φ` is identically true. -/
theorem toLinSys_implies_iff_applySys_valid [Fintype X] [DecidableEq X]
    (ρ : AffineRestriction X) (Φ : LinSys X) :
    ρ.toLinSys.Implies Φ ↔ ∀ x, (ρ.applySys Φ).Satisfies x := by
  constructor
  · intro himp x
    rw [satisfies_applySys_iff]
    exact himp (ρ.extend x) (satisfies_toLinSys_extend ρ x)
  · intro hall y hy
    have hyeq := (satisfies_toLinSys_iff ρ y).1 hy
    rw [hyeq]
    exact (satisfies_applySys_iff ρ Φ y).1 (hall y)

/-- Convert a plain affine restriction to a partial assignment `X → Option Bool`. -/
def toPartialAssign (ρ : AffineRestriction X) : X → Option Bool :=
  fun i => (ρ.assign i).map fun a => f2ToBool a.2

/-- Pointwise evaluation of `toPartialAssign`. -/
theorem toPartialAssign_apply (ρ : AffineRestriction X) (i : X) :
    ρ.toPartialAssign i = (ρ.assign i).map fun a => f2ToBool a.2 := by
  unfold toPartialAssign; rfl

/-- Construct a plain affine restriction from a partial assignment `τ : X → Option Bool`. -/
def ofPartialAssign (τ : X → Option Bool) : AffineRestriction X where
  assign i := (τ i).map fun b => (0, boolToF2 b)
  indep i a hi j _ := by
    cases hτ : τ i with
    | none => simp [hτ] at hi
    | some b =>
      simp only [hτ, Option.map_some, Option.some.injEq] at hi
      subst hi
      rfl

/-- Assignment field of `ofPartialAssign τ`. -/
@[simp] theorem ofPartialAssign_assign (τ : X → Option Bool) (i : X) :
    (ofPartialAssign τ).assign i = (τ i).map fun b => (0, boolToF2 b) := by
  unfold ofPartialAssign; rfl

/-- `ofPartialAssign τ` is plain. -/
theorem isPlain_ofPartialAssign (τ : X → Option Bool) : (ofPartialAssign τ).IsPlain := by
  intro x a h
  cases hτ : τ x with
  | none => simp [ofPartialAssign, hτ] at h
  | some b =>
    simp only [ofPartialAssign, hτ, Option.map_some, Option.some.injEq] at h
    subst h
    rfl

/-- `toPartialAssign` after `ofPartialAssign` recovers `τ`. -/
@[simp] theorem toPartialAssign_ofPartialAssign (τ : X → Option Bool) :
    (ofPartialAssign τ).toPartialAssign = τ := by
  ext i
  cases hτ : τ i <;> simp [toPartialAssign, ofPartialAssign, hτ]

end AffineRestriction

/-! ### Block-respecting restrictions and induced assignments -/

/-- A restriction `ρ` on `Fin m × Fin ℓ` is block-respecting if on each block `i` it is either
defined on all `j` or undefined on all `j`. -/
@[expose] def IsBlockRespecting {m ℓ : ℕ} (ρ : AffineRestriction (Fin m × Fin ℓ)) : Prop :=
  ∀ i : Fin m, (∀ j : Fin ℓ, (ρ.assign (i, j)).isSome) ∨
    (∀ j : Fin ℓ, ρ.assign (i, j) = none)

/-- The set of blocks touched by a restriction `ρ` on `Fin m × Fin ℓ`. -/
def touchedBlocks {m ℓ : ℕ} (ρ : AffineRestriction (Fin m × Fin ℓ)) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ j : Fin ℓ, (ρ.assign (i, j)).isSome

/-- Membership characterization for `touchedBlocks`. -/
theorem mem_touchedBlocks_iff {m ℓ : ℕ} (ρ : AffineRestriction (Fin m × Fin ℓ)) (i : Fin m) :
    i ∈ touchedBlocks ρ ↔ ∃ j : Fin ℓ, (ρ.assign (i, j)).isSome := by
  simp [touchedBlocks]

/-- The empty affine restriction touches no blocks. -/
@[simp] theorem touchedBlocks_empty {m ℓ : ℕ} :
    touchedBlocks (AffineRestriction.empty : AffineRestriction (Fin m × Fin ℓ)) = ∅ := by
  ext i; simp [touchedBlocks, AffineRestriction.empty]

/-- Block-size `bsize(ρ)` of a restriction on `Fin m × Fin ℓ`. -/
def bsize {m ℓ : ℕ} (ρ : AffineRestriction (Fin m × Fin ℓ)) : ℕ :=
  (touchedBlocks ρ).card

/-- `bsize ρ` equals `(touchedBlocks ρ).card`. -/
theorem bsize_eq_card_touchedBlocks {m ℓ : ℕ} (ρ : AffineRestriction (Fin m × Fin ℓ)) :
    bsize ρ = (touchedBlocks ρ).card := by
  unfold bsize; rfl

/-- The empty affine restriction has block-size `0`. -/
@[simp] theorem bsize_empty {m ℓ : ℕ} :
    bsize (AffineRestriction.empty : AffineRestriction (Fin m × Fin ℓ)) = 0 := by
  simp [bsize]

/-- A partial assignment `τ : Fin m × Fin ℓ → Option Bool` forces block `i` to `a` under `g`
if every completion of `τ` on block `i` evaluates `g` to `a`. -/
@[expose] def ForcesBlock {m ℓ : ℕ} (g : Gadget ℓ) (τ : Fin m × Fin ℓ → Option Bool)
    (i : Fin m) (a : Bool) : Prop :=
  ∀ z : Fin ℓ → Bool, (∀ j b, τ (i, j) = some b → z j = b) → g z = a

/-- Induced full unlifted assignment `induced_g(x)` from a full lifted assignment `x`. -/
def inducedFull {m ℓ : ℕ} (g : Gadget ℓ) (x : Fin m × Fin ℓ → ZMod 2) : Fin m → Bool :=
  fun i => g (fun j => f2ToBool (x (i, j)))

/-- Pointwise evaluation of `inducedFull`. -/
theorem inducedFull_apply {m ℓ : ℕ} (g : Gadget ℓ) (x : Fin m × Fin ℓ → ZMod 2) (i : Fin m) :
    inducedFull g x i = g (fun j => f2ToBool (x (i, j))) := by
  unfold inducedFull; rfl

/-- Restrict a full unlifted assignment `σ : Fin m → Bool` to a finset `S` of blocks. -/
def restrictAssign {m : ℕ} (σ : Fin m → Bool) (S : Finset (Fin m)) : Fin m → Option Bool :=
  fun i => if i ∈ S then some (σ i) else none

/-- Pointwise evaluation of `restrictAssign`. -/
theorem restrictAssign_apply {m : ℕ} (σ : Fin m → Bool) (S : Finset (Fin m)) (i : Fin m) :
    restrictAssign σ S i = if i ∈ S then some (σ i) else none := by
  unfold restrictAssign; rfl

/-- `restrictAssign` on a block in `S`. -/
@[simp] theorem restrictAssign_apply_of_mem {m : ℕ} (σ : Fin m → Bool) {S : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S) : restrictAssign σ S i = some (σ i) := by
  simp [restrictAssign, hi]

/-- `restrictAssign` on a block outside `S`. -/
@[simp] theorem restrictAssign_apply_of_notMem {m : ℕ} (σ : Fin m → Bool) {S : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ S) : restrictAssign σ S i = none := by
  simp [restrictAssign, hi]

/-- Domain of a partial assignment `σ : V → Option Bool`. -/
def partialDom {V : Type*} [Fintype V] (σ : V → Option Bool) : Finset V :=
  Finset.univ.filter fun v => (σ v).isSome

/-- Membership characterization for `partialDom`. -/
theorem mem_partialDom_iff {V : Type*} [Fintype V] (σ : V → Option Bool) (v : V) :
    v ∈ partialDom σ ↔ (σ v).isSome := by
  simp [partialDom]

/-- Subassignment relation `σ₁ ⊆ σ₂` between partial assignments. -/
@[expose] def PartialSub {V : Type*} (σ₁ σ₂ : V → Option Bool) : Prop :=
  ∀ v b, σ₁ v = some b → σ₂ v = some b

/-- Empty partial assignment `ε`. -/
@[expose] def emptyPartial {V : Type*} : V → Option Bool := fun _ => none

/-- Pointwise value of `emptyPartial`. -/
theorem emptyPartial_apply {V : Type*} (v : V) : (emptyPartial : V → Option Bool) v = none := rfl

/-- Restricting any full assignment to `∅` gives `emptyPartial`. -/
@[simp] theorem restrictAssign_empty {m : ℕ} (σ : Fin m → Bool) :
    restrictAssign σ ∅ = emptyPartial := by
  ext i; simp [restrictAssign, emptyPartial]

/-- Domain of `emptyPartial` is empty. -/
@[simp] theorem partialDom_empty {V : Type*} [Fintype V] :
    partialDom (emptyPartial : V → Option Bool) = ∅ := by
  ext v; simp [partialDom, emptyPartial]

/-- Domain of `restrictAssign σ S` is `S`. -/
@[simp] theorem partialDom_restrictAssign {m : ℕ} (σ : Fin m → Bool) (S : Finset (Fin m)) :
    partialDom (restrictAssign σ S) = S := by
  ext i; simp [partialDom, restrictAssign]

/-- `PartialSub` is reflexive. -/
theorem PartialSub.refl {V : Type*} (σ : V → Option Bool) : PartialSub σ σ :=
  fun _ _ h => h

/-- `PartialSub` is transitive. -/
theorem PartialSub.trans {V : Type*} {σ₁ σ₂ σ₃ : V → Option Bool}
    (h₁₂ : PartialSub σ₁ σ₂) (h₂₃ : PartialSub σ₂ σ₃) : PartialSub σ₁ σ₃ :=
  fun v b h => h₂₃ v b (h₁₂ v b h)

/-- `PartialSub` implies domain inclusion. -/
theorem PartialSub.dom_subset {V : Type*} [Fintype V] {σ₁ σ₂ : V → Option Bool}
    (h : PartialSub σ₁ σ₂) : partialDom σ₁ ⊆ partialDom σ₂ := by
  intro v hv
  simp only [partialDom, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    at hv ⊢
  obtain ⟨b, hb⟩ := hv
  exact ⟨b, h v b hb⟩

/-- A partial assignment `ρ` falsifies a clause `c` if every literal of `c` is falsified by `ρ`. -/
@[expose] def PartialFalsifies {V : Type*} (ρ : V → Option Bool) (c : Clause V) : Prop :=
  ∀ l ∈ c, ρ l.1 = some (!l.2)

/-- `PartialFalsifies` is equivalent to `[] ∈ [c].restrictBy ρ` (and no extension satisfies `c`). -/
theorem partialFalsifies_iff_filter_nil {V : Type*} (ρ : V → Option Bool) (c : Clause V) :
    PartialFalsifies ρ c ↔
      (∀ l ∈ c, ρ l.1 ≠ some l.2) ∧ c.filter (fun l => decide (ρ l.1 = none)) = [] := by
  constructor
  · intro h
    refine ⟨fun l hl hsat => ?_, List.filter_eq_nil_iff.2 fun l hl => ?_⟩
    · have h1 := h l hl
      rw [hsat] at h1
      cases l.2 <;> simp at h1
    · simp [h l hl]
  · rintro ⟨hns, hnil⟩ ⟨v, p⟩ hl
    have hne : ρ v ≠ none := by
      have := List.filter_eq_nil_iff.1 hnil (v, p) hl
      simpa using this
    cases hρ : ρ v with
    | none => exact absurd hρ hne
    | some b =>
      have hnb : b ≠ p := fun hb => hns (v, p) hl (hb ▸ hρ)
      cases b <;> cases p <;> simp_all

/-- `PartialFalsifies` is monotone under extending the partial assignment. -/
theorem PartialFalsifies.mono {V : Type*} {ρ₁ ρ₂ : V → Option Bool} {c : Clause V}
    (h : PartialFalsifies ρ₁ c) (hsub : PartialSub ρ₁ ρ₂) : PartialFalsifies ρ₂ c :=
  fun l hl => hsub l.1 (!l.2) (h l hl)

/-- Every partial assignment falsifies the empty clause. -/
@[simp] theorem partialFalsifies_nil {V : Type*} (ρ : V → Option Bool) :
    PartialFalsifies ρ ([] : Clause V) := by
  intro l hl; cases hl

end CslibFrontier.Logics.Propositional.ResXor

end
