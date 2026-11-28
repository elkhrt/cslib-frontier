module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.Leaves
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decision Tree Size Complexity, Certificate Patch-Up, and Multiplicative XOR

This module develops decision tree leaf-size complexity (`dtSize`) on partial Boolean domains,
root-to-leaf path partitions (`leafRestr`, `leafDom`, `graftLeaves`), partial-domain certificate
complexity (`certAt`), and three structural theorems:

* **Certificate Patch-Up Lemma** (`dtSize_le_one_add_sum_certAt`, `patch_up_dt`): the minimum
  leaf count of a decision tree computing a partial Boolean function `f : D → Bool` is bounded by
  `|T| + ∑_{x ∈ D, f x = true} Cert(f_{π(x)}, x)` for any decision tree `T`.
* **Multiplicative XOR Theorem for Partial Domains** (`dtSize_xorFun_eq`, `dtSize_xorPow_eq`):
  decision tree leaf count is exactly multiplicative under disjoint-variable XOR composition of
  partial Boolean functions: `dtSize (prodDom Ds) (xorFun fs) = ∏ i, dtSize (Ds i) (fs i)`.
* **Leaf-Indexed XOR Patch-Up Lemma** (`patchup_xor_leaves`, `patchup_xor_leaves_two_pow`):
  upper-bounding `dtSize (powDom D r) (xorPow f r)` in terms of `|T|` and the leaf-wise product
  of block certificate sums over nonconstant leaves of `T`.

## Main definitions

* `CslibFrontier.Computability.DecisionTree.dtSize`: minimum leaf count of a decision tree
  computing a partial Boolean function on a domain `D`.
* `CslibFrontier.Computability.DecisionTree.pathRestriction`, `leafOf`, `leafDom`, `graftLeaves`:
  leaf-path partition and grafting operators for decision trees.
* `CslibFrontier.Computability.DecisionTree.IsCertOn`, `certAt`: certificate complexity on a
  partial domain.
* `CslibFrontier.Computability.DecisionTree.xorFin`, `xorFun`, `prodDom`, `xorPow`, `powDom`,
  `blockRestr`: multi-fold XOR composition on partial domains.

## Main results

* `CslibFrontier.Computability.DecisionTree.dtSize_le_one_add_sum_certAt`, `patch_up_dt`:
  certificate patch-up bounds for partial and total Boolean functions.
* `CslibFrontier.Computability.DecisionTree.dtSize_xorFun_eq`, `dtSize_xorPow_eq`: exact
  multiplicativity of decision tree size under XOR on partial domains.
* `CslibFrontier.Computability.DecisionTree.patchup_xor_leaves`, `patchup_xor_leaves_two_pow`:
  leaf-indexed XOR certificate patch-up bounds.
-/

public section

namespace CslibFrontier.Computability.DecisionTree

open Cslib Cslib.DecisionTree

/-! ### Partial assignments and domain restrictions -/

section PartialAssignments

variable {ι : Type*}

/-- An input `x` is consistent with a partial assignment `ρ` when `x` agrees with every fixed
coordinate of `ρ`. -/
@[expose] def Consistent (ρ : ι → Option Bool) (x : ι → Bool) : Prop :=
  ∀ i b, ρ i = some b → x i = b

instance instDecidableConsistent [Fintype ι] (ρ : ι → Option Bool) (x : ι → Bool) :
    Decidable (Consistent ρ x) :=
  inferInstanceAs (Decidable (∀ i b, ρ i = some b → x i = b))

/-- Every input is consistent with the empty partial assignment. -/
theorem consistent_empty (x : ι → Bool) : Consistent (fun _ => none) x := by
  intro _ _ h
  cases h

/-- Restrict a finite domain `D` to the inputs consistent with `ρ`. -/
def restrictDom [Fintype ι] (D : Finset (ι → Bool)) (ρ : ι → Option Bool) :
    Finset (ι → Bool) :=
  D.filter (Consistent ρ)

@[simp]
theorem mem_restrictDom [Fintype ι] {D : Finset (ι → Bool)} {ρ : ι → Option Bool}
    {x : ι → Bool} : x ∈ restrictDom D ρ ↔ x ∈ D ∧ Consistent ρ x := by
  simp [restrictDom]

/-- Restricting by the empty partial assignment leaves a domain unchanged. -/
@[simp]
theorem restrictDom_empty [Fintype ι] (D : Finset (ι → Bool)) :
    restrictDom D (fun _ => none) = D := by
  ext x
  simp [consistent_empty]

/-- Restricting a domain yields a subset of the original domain. -/
theorem restrictDom_subset [Fintype ι] (D : Finset (ι → Bool)) (ρ : ι → Option Bool) :
    restrictDom D ρ ⊆ D :=
  Finset.filter_subset _ _

/-- Extend a partial assignment `ρ` by fixing coordinate `i` to `b`, returning `none` if `ρ`
already fixes `i` to `!b`. -/
def extendAssign [DecidableEq ι] (ρ : ι → Option Bool) (i : ι) (b : Bool) :
    Option (ι → Option Bool) :=
  match ρ i with
  | none => some (Function.update ρ i (some b))
  | some b' => if b' = b then some ρ else none

/-- Consistency with `extendAssign ρ i b` is equivalent to consistency with `ρ` together with
`x i = b`. -/
theorem consistent_extendAssign_iff [DecidableEq ι] {ρ : ι → Option Bool} {i : ι} {b : Bool}
    {x : ι → Bool} :
    (∃ ρ', extendAssign ρ i b = some ρ' ∧ Consistent ρ' x) ↔ Consistent ρ x ∧ x i = b := by
  unfold extendAssign
  cases hρ : ρ i with
  | none =>
    simp only [Option.some.injEq, exists_eq_left']
    constructor
    · intro h
      refine ⟨fun j c hj => h j c ?_, h i b (by simp)⟩
      by_cases hji : j = i
      · subst hji; simp [hρ] at hj
      · simpa [Function.update_of_ne hji] using hj
    · rintro ⟨hρx, hxi⟩ j c hj
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self, Option.some.injEq] at hj
        exact hj ▸ hxi
      · rw [Function.update_of_ne hji] at hj
        exact hρx j c hj
  | some b' =>
    by_cases hbb : b' = b
    · subst hbb
      simp only [↓reduceIte, Option.some.injEq, exists_eq_left']
      exact ⟨fun h => ⟨h, h i b' hρ⟩, fun h => h.1⟩
    · simp only [hbb, ↓reduceIte, reduceCtorEq, false_and, exists_false, false_iff, not_and]
      intro hρx hxi
      exact hbb ((hρx i b' hρ).symm.trans hxi)

end PartialAssignments

/-! ### Decision tree size complexity on partial domains -/

section DecisionTreeSize

variable {ι β γ : Type*}

/-- A decision tree computes `f` on a domain `D` when it agrees with `f` at every `x ∈ D`. -/
@[expose] def ComputesOn (t : DecisionTree ι β) (D : Finset (ι → Bool)) (f : (ι → Bool) → β) :
    Prop :=
  ∀ x ∈ D, t.eval x = f x

/-- A function is constant on `D` when it takes the same value at any two inputs in `D`. -/
@[expose] def IsConstOn (D : Finset (ι → Bool)) (f : (ι → Bool) → β) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, f x = f y

instance instDecidableIsConstOn [DecidableEq β] (D : Finset (ι → Bool)) (f : (ι → Bool) → β) :
    Decidable (IsConstOn D f) :=
  inferInstanceAs (Decidable (∀ x ∈ D, ∀ y ∈ D, f x = f y))

/-- On a finite variable set, every Boolean function is computed by some decision tree on `D`. -/
theorem exists_computesOn [Finite ι] (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) :
    ∃ t : DecisionTree ι Bool, ComputesOn t D f := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes f
  exact ⟨t, fun x _ => ht x⟩

/-- The decision tree size complexity `DT(f)` of a partial function `f : D → Bool`, measured by
the minimum number of leaves (`leafCount`) of a decision tree computing `f` on `D`. -/
noncomputable def dtSize (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) : ℕ :=
  sInf {s | ∃ t : DecisionTree ι Bool, ComputesOn t D f ∧ t.leafCount = s}

/-- Replacing every leaf of `t` by a tree of `m` leaves multiplies `leafCount` by `m`. -/
theorem leafCount_bind_of_const (t : DecisionTree ι β) (k : β → DecisionTree ι γ) {m : ℕ}
    (hk : ∀ b, (k b).leafCount = m) : (t.bind k).leafCount = t.leafCount * m := by
  induction t with
  | leaf b => simp [leafCount, hk b]
  | node i l r ihl ihr =>
    simp only [node_bind, leafCount, ihl, ihr, Nat.add_mul]

/-- Mapping leaf labels preserves `leafCount`. -/
@[simp]
theorem leafCount_map (f : β → γ) (t : DecisionTree ι β) :
    (t.map f).leafCount = t.leafCount := by
  induction t with
  | leaf => rfl
  | node _ l r ihl ihr => simp [DecisionTree.map, leafCount, ihl, ihr]

/-- Precomposition with an equivalence `e : ι ≃ κ`, packaged as an embedding on Boolean vectors. -/
def compEquivEmb {κ : Type*} (e : ι ≃ κ) : (κ → Bool) ↪ (ι → Bool) :=
  ⟨fun x => x ∘ e, fun _ _ h => funext fun k => by simpa using congrFun h (e.symm k)⟩

@[simp]
theorem compEquivEmb_apply {κ : Type*} (e : ι ≃ κ) (x : κ → Bool) :
    compEquivEmb e x = x ∘ e := by
  unfold compEquivEmb; rfl

/-- Any decision tree computing `f` on `D` has at least `dtSize D f` leaves. -/
theorem dtSize_le_leafCount {D : Finset (ι → Bool)} {f : (ι → Bool) → Bool}
    {t : DecisionTree ι Bool} (ht : ComputesOn t D f) : dtSize D f ≤ t.leafCount :=
  Nat.sInf_le ⟨t, ht, rfl⟩

section FiniteDT

variable [Finite ι]

/-- Some decision tree computing `f` on `D` achieves `dtSize D f` leaves. -/
theorem exists_computesOn_leafCount_eq_dtSize (D : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) :
    ∃ t : DecisionTree ι Bool, ComputesOn t D f ∧ t.leafCount = dtSize D f := by
  have hne : {s | ∃ t : DecisionTree ι Bool, ComputesOn t D f ∧ t.leafCount = s}.Nonempty := by
    obtain ⟨t, ht⟩ := exists_computesOn D f
    exact ⟨t.leafCount, t, ht, rfl⟩
  exact Nat.sInf_mem hne

/-- `dtSize D f ≤ s` iff there exists a tree of at most `s` leaves computing `f` on `D`. -/
theorem dtSize_le_iff {D : Finset (ι → Bool)} {f : (ι → Bool) → Bool} {s : ℕ} :
    dtSize D f ≤ s ↔ ∃ t : DecisionTree ι Bool, ComputesOn t D f ∧ t.leafCount ≤ s := by
  constructor
  · intro h
    obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D f
    exact ⟨t, ht, hcard.le.trans h⟩
  · rintro ⟨t, ht, hcard⟩
    exact (dtSize_le_leafCount ht).trans hcard

/-- Every partial Boolean function has positive decision tree size (`≥ 1`). -/
theorem dtSize_pos (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) : 0 < dtSize D f := by
  obtain ⟨t, -, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D f
  exact hcard ▸ t.leafCount_pos

/-- Shrinking the domain cannot increase decision tree size complexity. -/
@[gcongr]
theorem dtSize_mono {D₁ D₂ : Finset (ι → Bool)} {f : (ι → Bool) → Bool} (h : D₁ ⊆ D₂) :
    dtSize D₁ f ≤ dtSize D₂ f := by
  obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D₂ f
  exact (dtSize_le_leafCount fun x hx => ht x (h hx)).trans_eq hcard

/-- Functions agreeing on `D` have the same decision tree size complexity on `D`. -/
theorem dtSize_congr {D : Finset (ι → Bool)} {f g : (ι → Bool) → Bool}
    (h : ∀ x ∈ D, f x = g x) : dtSize D f = dtSize D g := by
  apply le_antisymm
  · obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D g
    exact (dtSize_le_leafCount fun x hx => (ht x hx).trans (h x hx).symm).trans_eq hcard
  · obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D f
    exact (dtSize_le_leafCount fun x hx => (ht x hx).trans (h x hx)).trans_eq hcard

/-- A function has decision tree size `1` on `D` iff it is constant on `D`. -/
theorem dtSize_eq_one_iff {D : Finset (ι → Bool)} {f : (ι → Bool) → Bool} :
    dtSize D f = 1 ↔ IsConstOn D f := by
  constructor
  · intro h x hx y hy
    obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D f
    rw [h] at hcard
    cases t with
    | leaf b => exact (ht x hx).symm.trans (ht y hy)
    | node _ l r =>
      have hl := l.leafCount_pos
      have hr := r.leafCount_pos
      simp only [leafCount] at hcard
      omega
  · intro h
    refine le_antisymm ?_ (dtSize_pos D f)
    by_cases hD : D.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hD
      exact dtSize_le_leafCount (t := DecisionTree.leaf (f x₀)) fun y hy => h x₀ hx₀ y hy
    · rw [Finset.not_nonempty_iff_eq_empty] at hD
      subst hD
      exact dtSize_le_leafCount (t := DecisionTree.leaf false) fun _ hx => absurd hx (by simp)

/-- Splitting on a single coordinate `i` bounds `dtSize` by the sum of the two branch sizes. -/
theorem dtSize_le_add_of_split (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) (i : ι) :
    dtSize D f ≤
      dtSize (D.filter fun x => x i = false) f + dtSize (D.filter fun x => x i = true) f := by
  obtain ⟨t₀, ht₀, hc₀⟩ := exists_computesOn_leafCount_eq_dtSize (D.filter fun x => x i = false) f
  obtain ⟨t₁, ht₁, hc₁⟩ := exists_computesOn_leafCount_eq_dtSize (D.filter fun x => x i = true) f
  refine (dtSize_le_leafCount (t := DecisionTree.node i t₀ t₁) fun x hx => ?_).trans_eq ?_
  · cases hxi : x i
    · simpa [hxi] using ht₀ x (Finset.mem_filter.mpr ⟨hx, hxi⟩)
    · simpa [hxi] using ht₁ x (Finset.mem_filter.mpr ⟨hx, hxi⟩)
  · simp [leafCount, hc₀, hc₁]

/-- Negating a Boolean function preserves its decision tree size complexity. -/
theorem dtSize_not (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) :
    dtSize D (fun x => !f x) = dtSize D f := by
  have hle (g : (ι → Bool) → Bool) : dtSize D (fun x => !g x) ≤ dtSize D g := by
    obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D g
    refine (dtSize_le_leafCount (t := t.map Bool.not) fun x hx => ?_).trans_eq
      ((leafCount_map Bool.not t).trans hcard)
    simp [ht x hx]
  refine le_antisymm (hle f) ?_
  have h2 := hle (fun x => !f x)
  simpa [Bool.not_not] using h2

/-- Relabeling variables along an equivalence preserves decision tree size complexity. -/
theorem dtSize_equiv {κ : Type*} [Finite κ] (e : ι ≃ κ) (D : Finset (κ → Bool))
    (f : (κ → Bool) → Bool) :
    dtSize (D.map (compEquivEmb e)) (fun x => f (x ∘ e.symm)) = dtSize D f := by
  classical
  apply le_antisymm
  · obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize D f
    refine (dtSize_le_leafCount (t := t.mapQueries e.symm) fun y hy => ?_).trans_eq ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      have hcomp : (x ∘ e) ∘ e.symm = x := by
        funext k; simp
      simpa [compEquivEmb_apply, hcomp] using ht x hx
    · simp [hcard]
  · obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize (D.map (compEquivEmb e))
      (fun x => f (x ∘ e.symm))
    refine (dtSize_le_leafCount (t := t.mapQueries e) fun x hx => ?_).trans_eq ?_
    · have hmem : compEquivEmb e x ∈ D.map (compEquivEmb e) := Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hcomp : (x ∘ e) ∘ e.symm = x := by
        funext k; simp
      have htx := ht (compEquivEmb e x) hmem
      simpa [compEquivEmb_apply, hcomp] using htx
    · simp [hcard]

end FiniteDT

end DecisionTreeSize

/-! ### Leaf partitions and path restrictions of decision trees -/

section LeafPartition

variable {ι β γ : Type*}

/-- The partial assignment fixed along the root-to-leaf path followed by `x` in `t`. -/
@[expose] def pathRestriction [DecidableEq ι] :
    DecisionTree ι β → (ι → Bool) → (ι → Option Bool)
  | .leaf _, _ => fun _ => none
  | .node i t₀ t₁, x =>
    Function.update (cond (x i) (pathRestriction t₁ x) (pathRestriction t₀ x)) i (some (x i))

/-- A coordinate is fixed by `pathRestriction t x` iff it is queried on `x`, and then to `x i`. -/
theorem pathRestriction_eq_some_iff [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool)
    (j : ι) (b : Bool) : pathRestriction t x j = some b ↔ j ∈ t.queries x ∧ b = x j := by
  induction t with
  | leaf => simp [pathRestriction]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [pathRestriction, queries_node, Finset.mem_insert]
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.some.injEq, true_or, true_and, eq_comm]
    · rw [Function.update_of_ne hji]
      cases hxi : x i
      · simpa [hji, hxi] using ih₀
      · simpa [hji, hxi] using ih₁

/-- Every input `x` is consistent with its own path restriction in `t`. -/
theorem consistent_pathRestriction [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    Consistent (pathRestriction t x) x := by
  intro j b h
  exact ((pathRestriction_eq_some_iff t x j b).mp h).2.symm

/-- Consistency with `pathRestriction t x` is equivalent to agreeing with `x` on `t.queries x`. -/
theorem consistent_pathRestriction_iff [DecidableEq ι] (t : DecisionTree ι β) {x y : ι → Bool} :
    Consistent (pathRestriction t x) y ↔ ∀ j ∈ t.queries x, y j = x j := by
  constructor
  · intro h j hj
    exact h j (x j) ((pathRestriction_eq_some_iff t x j (x j)).mpr ⟨hj, rfl⟩)
  · intro h j b hb
    obtain ⟨hj, rfl⟩ := (pathRestriction_eq_some_iff t x j b).mp hb
    exact h j hj

/-- Inputs consistent with `pathRestriction t x` receive the same output from `t`. -/
theorem eval_eq_of_consistent_pathRestriction [DecidableEq ι] (t : DecisionTree ι β)
    {x y : ι → Bool} (h : Consistent (pathRestriction t x) y) : t.eval y = t.eval x :=
  t.eval_eq_of_forall_mem_queries ((consistent_pathRestriction_iff t).mp h)

/-- Inputs consistent with `pathRestriction t x` induce the same path restriction in `t`. -/
theorem pathRestriction_eq_of_consistent [DecidableEq ι] (t : DecisionTree ι β) {x y : ι → Bool}
    (h : Consistent (pathRestriction t x) y) :
    pathRestriction t y = pathRestriction t x := by
  have hq := (consistent_pathRestriction_iff t).mp h
  have hqeq := t.queries_eq_of_forall_mem_queries hq
  funext j
  cases hy : pathRestriction t y j with
  | none =>
    cases hx : pathRestriction t x j with
    | none => rfl
    | some b =>
      obtain ⟨hj, -⟩ := (pathRestriction_eq_some_iff t x j b).mp hx
      have hj' : j ∈ t.queries y := hqeq.symm ▸ hj
      have hsome := (pathRestriction_eq_some_iff t y j (y j)).mpr ⟨hj', rfl⟩
      simp [hy] at hsome
  | some b =>
    obtain ⟨hj, rfl⟩ := (pathRestriction_eq_some_iff t y j b).mp hy
    have hj' : j ∈ t.queries x := hqeq ▸ hj
    rw [hq j hj']
    exact ((pathRestriction_eq_some_iff t x j (x j)).mpr ⟨hj', rfl⟩).symm

/-- The structural leaf index `Fin t.leafCount` reached by input `x` in `t`. -/
@[expose] def leafOf : (t : DecisionTree ι β) → (ι → Bool) → Fin t.leafCount
  | .leaf _, _ => ⟨0, Nat.zero_lt_one⟩
  | .node i t₀ t₁, x =>
    if x i = false then Fin.castAdd t₁.leafCount (leafOf t₀ x)
    else Fin.natAdd t₀.leafCount (leafOf t₁ x)

/-- The label stored at structural leaf `ℓ` of `t`. -/
def leafLabel : (t : DecisionTree ι β) → Fin t.leafCount → β
  | .leaf b, _ => b
  | .node _ t₀ t₁, ℓ => Fin.addCases (leafLabel t₀) (leafLabel t₁) ℓ

/-- The output of `t` at `x` is the label of the leaf reached by `x`. -/
@[simp]
theorem leafLabel_leafOf (t : DecisionTree ι β) (x : ι → Bool) :
    leafLabel t (leafOf t x) = t.eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hxi : x i
    · simp only [leafOf, hxi, ↓reduceIte, leafLabel, eval_node, Bool.cond_false]
      rw [← ih₀]
      simp [Fin.addCases]
    · simp only [leafOf, hxi, Bool.true_eq_false, ↓reduceIte, leafLabel, eval_node, Bool.cond_true]
      rw [← ih₁]
      simp [Fin.addCases]

/-- The partial assignment along the path to leaf `ℓ` of `t`, or `none` if the path contains
contradictory queries on the same variable. -/
@[expose] def leafRestr [DecidableEq ι] :
    (t : DecisionTree ι β) → Fin t.leafCount → Option (ι → Option Bool)
  | .leaf _, _ => some (fun _ => none)
  | .node i t₀ t₁, ℓ =>
    Fin.addCases
      (fun ℓ₀ => (leafRestr t₀ ℓ₀).bind fun ρ => extendAssign ρ i false)
      (fun ℓ₁ => (leafRestr t₁ ℓ₁).bind fun ρ => extendAssign ρ i true)
      ℓ

/-- An input `x` reaches leaf `ℓ` iff `leafRestr t ℓ = some ρ` with `Consistent ρ x`. -/
theorem consistent_leafRestr_iff [DecidableEq ι] (t : DecisionTree ι β) (ℓ : Fin t.leafCount)
    (x : ι → Bool) :
    (∃ ρ, leafRestr t ℓ = some ρ ∧ Consistent ρ x) ↔ leafOf t x = ℓ := by
  induction t with
  | leaf b =>
    have hℓ : ℓ = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp ℓ.isLt)
    subst hℓ
    simp [leafRestr, leafOf, consistent_empty]
  | node i t₀ t₁ ih₀ ih₁ =>
    have hℓ_cases :
        (∃ ℓ₀ : Fin t₀.leafCount, ℓ = Fin.castAdd t₁.leafCount ℓ₀) ∨
        (∃ ℓ₁ : Fin t₁.leafCount, ℓ = Fin.natAdd t₀.leafCount ℓ₁) := by
      by_cases h : ℓ.val < t₀.leafCount
      · exact Or.inl ⟨⟨ℓ.val, h⟩, Fin.ext rfl⟩
      · have hlt : ℓ.val < t₀.leafCount + t₁.leafCount := ℓ.isLt
        exact Or.inr ⟨⟨ℓ.val - t₀.leafCount, by omega⟩, Fin.ext (by simp; omega)⟩
    rcases hℓ_cases with ⟨ℓ₀, rfl⟩ | ⟨ℓ₁, rfl⟩
    · have hlr : leafRestr (.node i t₀ t₁) (Fin.castAdd t₁.leafCount ℓ₀) =
          (leafRestr t₀ ℓ₀).bind (fun ρ => extendAssign ρ i false) := by
        simp [leafRestr, Fin.addCases]
      rw [hlr]
      constructor
      · rintro ⟨ρ, hbind, hρx⟩
        obtain ⟨ρ₀, hρ₀, hext⟩ := Option.bind_eq_some_iff.mp hbind
        have ⟨hρ₀x, hxi⟩ := consistent_extendAssign_iff.mp ⟨ρ, hext, hρx⟩
        have hl := (ih₀ ℓ₀).mp ⟨ρ₀, hρ₀, hρ₀x⟩
        simp only [leafOf, hxi, ↓reduceIte, hl]
        rfl
      · intro hl
        cases hxi : x i
        · simp only [leafOf, hxi, ↓reduceIte] at hl
          have hℓ₀ : leafOf t₀ x = ℓ₀ := Fin.ext (by
            have := congrArg Fin.val hl
            simpa using this)
          obtain ⟨ρ₀, hρ₀, hρ₀x⟩ := (ih₀ ℓ₀).mpr hℓ₀
          obtain ⟨ρ, hext, hρx⟩ := consistent_extendAssign_iff.mpr ⟨hρ₀x, hxi⟩
          exact ⟨ρ, Option.bind_eq_some_iff.mpr ⟨ρ₀, hρ₀, hext⟩, hρx⟩
        · simp only [leafOf, hxi, Bool.true_eq_false, ↓reduceIte] at hl
          have hlt := ℓ₀.isLt
          have hval := congrArg Fin.val hl
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
    · have hlr : leafRestr (.node i t₀ t₁) (Fin.natAdd t₀.leafCount ℓ₁) =
          (leafRestr t₁ ℓ₁).bind (fun ρ => extendAssign ρ i true) := by
        simp [leafRestr, Fin.addCases]
      rw [hlr]
      constructor
      · rintro ⟨ρ, hbind, hρx⟩
        obtain ⟨ρ₁, hρ₁, hext⟩ := Option.bind_eq_some_iff.mp hbind
        have ⟨hρ₁x, hxi⟩ := consistent_extendAssign_iff.mp ⟨ρ, hext, hρx⟩
        have hl := (ih₁ ℓ₁).mp ⟨ρ₁, hρ₁, hρ₁x⟩
        simp only [leafOf, hxi, Bool.true_eq_false, ↓reduceIte, hl]
        rfl
      · intro hl
        cases hxi : x i
        · simp only [leafOf, hxi, ↓reduceIte] at hl
          have hlt := (leafOf t₀ x).isLt
          have hval := congrArg Fin.val hl
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
        · simp only [leafOf, hxi, Bool.true_eq_false, ↓reduceIte] at hl
          have hℓ₁ : leafOf t₁ x = ℓ₁ := Fin.ext (by
            have := congrArg Fin.val hl
            simp only [Fin.val_natAdd] at this
            omega)
          obtain ⟨ρ₁, hρ₁, hρ₁x⟩ := (ih₁ ℓ₁).mpr hℓ₁
          obtain ⟨ρ, hext, hρx⟩ := consistent_extendAssign_iff.mpr ⟨hρ₁x, hxi⟩
          exact ⟨ρ, Option.bind_eq_some_iff.mpr ⟨ρ₁, hρ₁, hext⟩, hρx⟩

/-- Two inputs reach the same leaf iff `y` is consistent with `pathRestriction t x`. -/
theorem leafOf_eq_iff_consistent [DecidableEq ι] (t : DecisionTree ι β) {x y : ι → Bool} :
    leafOf t y = leafOf t x ↔ Consistent (pathRestriction t x) y := by
  induction t with
  | leaf b =>
    simp [leafOf, pathRestriction, consistent_empty]
  | node i t₀ t₁ ih₀ ih₁ =>
    rw [consistent_pathRestriction_iff]
    cases hxi : x i
    · cases hyi : y i
      · simp only [leafOf, hxi, hyi, ↓reduceIte, queries_node, Finset.mem_insert,
          Bool.cond_false, forall_eq_or_imp, true_and]
        have hinj : (Fin.castAdd t₁.leafCount (leafOf t₀ y) : Fin (t₀.leafCount + t₁.leafCount)) =
            Fin.castAdd t₁.leafCount (leafOf t₀ x) ↔ leafOf t₀ y = leafOf t₀ x :=
          Fin.castAdd_inj
        exact hinj.trans (ih₀.trans (consistent_pathRestriction_iff t₀))
      · simp only [leafOf, hxi, hyi, ↓reduceIte, Bool.true_eq_false, queries_node,
          Finset.mem_insert, Bool.cond_false, forall_eq_or_imp, false_and, iff_false]
        intro h
        have hlt := (leafOf t₀ x).isLt
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
    · cases hyi : y i
      · simp only [leafOf, hxi, hyi, ↓reduceIte, Bool.true_eq_false, queries_node,
          Finset.mem_insert, Bool.cond_true, forall_eq_or_imp]
        refine ⟨fun h => ?_, fun h => absurd h.1 (by decide)⟩
        have hlt := (leafOf t₀ y).isLt
        have hval := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
      · simp only [leafOf, hxi, hyi, Bool.true_eq_false, ↓reduceIte, queries_node,
          Finset.mem_insert, Bool.cond_true, forall_eq_or_imp, true_and]
        have hinj : (Fin.natAdd t₀.leafCount (leafOf t₁ y) : Fin (t₀.leafCount + t₁.leafCount)) =
            Fin.natAdd t₀.leafCount (leafOf t₁ x) ↔ leafOf t₁ y = leafOf t₁ x :=
          Fin.natAdd_inj t₀.leafCount
        exact hinj.trans (ih₁.trans (consistent_pathRestriction_iff t₁))

/-- The restriction stored at `leafOf t x` is `some (pathRestriction t x)`. -/
theorem leafRestr_leafOf [DecidableEq ι] (t : DecisionTree ι β) (x : ι → Bool) :
    leafRestr t (leafOf t x) = some (pathRestriction t x) := by
  obtain ⟨ρ, hρ, hρx⟩ := (consistent_leafRestr_iff t (leafOf t x) x).mpr rfl
  rw [hρ]
  congr 1
  funext j
  cases hj : ρ j with
  | none =>
    cases hpx : pathRestriction t x j with
    | none => rfl
    | some b =>
      exfalso
      have hflip_cons : Consistent ρ (Function.update x j (!x j)) := by
        intro k c hk
        by_cases hkj : k = j
        · subst hkj; simp [hj] at hk
        · rw [Function.update_of_ne hkj]
          exact hρx k c hk
      have hsame := (consistent_leafRestr_iff t (leafOf t x) (Function.update x j (!x j))).mp
        ⟨ρ, hρ, hflip_cons⟩
      have hcons := (leafOf_eq_iff_consistent t).mp hsame
      have hval := hcons j b hpx
      have hxb := ((pathRestriction_eq_some_iff t x j b).mp hpx).2
      simp [hxb] at hval
  | some b =>
    have hxb : x j = b := hρx j b hj
    have hnot : j ∈ t.queries x := by
      by_contra hq
      have hcons : Consistent (pathRestriction t x) (Function.update x j (!x j)) := by
        rw [consistent_pathRestriction_iff]
        intro k hk
        exact Function.update_of_ne (fun hkj => hq (by subst hkj; exact hk)) _ _
      have hsame := (leafOf_eq_iff_consistent t).mpr hcons
      obtain ⟨ρ', hρ', hρ'y⟩ := (consistent_leafRestr_iff t (leafOf t x) _).mpr hsame
      rw [hρ] at hρ'
      have hρeq : ρ = ρ' := Option.some.inj hρ'
      subst hρeq
      have hcontra := hρ'y j b hj
      simp [hxb] at hcontra
    exact ((pathRestriction_eq_some_iff t x j b).mpr ⟨hnot, hxb.symm⟩).symm

/-- Replace each leaf `ℓ` of `t` with the decision tree `k ℓ`. -/
def graftLeaves : (t : DecisionTree ι β) → (Fin t.leafCount → DecisionTree ι γ) →
    DecisionTree ι γ
  | .leaf _, k => k ⟨0, Nat.zero_lt_one⟩
  | .node i t₀ t₁, k =>
    .node i
      (graftLeaves t₀ fun ℓ₀ => k (Fin.castAdd t₁.leafCount ℓ₀))
      (graftLeaves t₁ fun ℓ₁ => k (Fin.natAdd t₀.leafCount ℓ₁))

/-- Grafting trees onto every leaf sums their leaf counts. -/
theorem leafCount_graftLeaves (t : DecisionTree ι β) (k : Fin t.leafCount → DecisionTree ι γ) :
    (graftLeaves t k).leafCount = ∑ ℓ : Fin t.leafCount, (k ℓ).leafCount := by
  induction t with
  | leaf b =>
    symm
    refine Finset.sum_eq_single (⟨0, Nat.zero_lt_one⟩ : Fin (DecisionTree.leaf b).leafCount)
      (fun ℓ _ hne => ?_) (fun h => absurd (Finset.mem_univ _) h)
    exact absurd (Fin.ext (Nat.lt_one_iff.mp ℓ.isLt)) hne
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [graftLeaves, leafCount, ih₀, ih₁]
    exact (Fin.sum_univ_add (f := fun ℓ => (k ℓ).leafCount)).symm

/-- Evaluating a leaf-grafted tree runs the tree attached to the leaf reached by `x`. -/
@[simp]
theorem eval_graftLeaves (t : DecisionTree ι β) (k : Fin t.leafCount → DecisionTree ι γ)
    (x : ι → Bool) : (graftLeaves t k).eval x = (k (leafOf t x)).eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hxi : x i
    · simp [graftLeaves, leafOf, hxi, ih₀]
    · simp [graftLeaves, leafOf, hxi, ih₁]

/-- The subset of inputs in `D` reaching structural leaf `ℓ` of `t`. -/
def leafDom (t : DecisionTree ι β) (D : Finset (ι → Bool)) (ℓ : Fin t.leafCount) :
    Finset (ι → Bool) :=
  D.filter fun x => leafOf t x = ℓ

@[simp]
theorem mem_leafDom {t : DecisionTree ι β} {D : Finset (ι → Bool)} {ℓ : Fin t.leafCount}
    {x : ι → Bool} : x ∈ leafDom t D ℓ ↔ x ∈ D ∧ leafOf t x = ℓ := by
  simp [leafDom]

/-- When `leafRestr t ℓ = some ρ`, `leafDom t D ℓ` equals `restrictDom D ρ`. -/
theorem leafDom_eq_restrictDom [Fintype ι] [DecidableEq ι] (t : DecisionTree ι β)
    (D : Finset (ι → Bool)) {ℓ : Fin t.leafCount} {ρ : ι → Option Bool}
    (hρ : leafRestr t ℓ = some ρ) : leafDom t D ℓ = restrictDom D ρ := by
  ext x
  simp only [mem_leafDom, mem_restrictDom, ← consistent_leafRestr_iff, hρ, Option.some.injEq,
    exists_eq_left']

/-- For any `x`, the leaf domain at `leafOf t x` equals `restrictDom D (pathRestriction t x)`. -/
theorem leafDom_leafOf [Fintype ι] [DecidableEq ι] (t : DecisionTree ι β)
    (D : Finset (ι → Bool)) (x : ι → Bool) :
    leafDom t D (leafOf t x) = restrictDom D (pathRestriction t x) :=
  leafDom_eq_restrictDom t D (leafRestr_leafOf t x)

/-- Summing a function over all leaf domains of `t` equals summing over `D`. -/
theorem sum_leafDom_eq_sum (t : DecisionTree ι β) (D : Finset (ι → Bool))
    {M : Type*} [AddCommMonoid M] (g : (ι → Bool) → M) :
    ∑ ℓ : Fin t.leafCount, ∑ x ∈ leafDom t D ℓ, g x = ∑ x ∈ D, g x := by
  classical
  simpa [leafDom] using (Finset.sum_fiberwise_of_maps_to (s := D) (t := Finset.univ)
    (g := leafOf t) (fun _ _ => Finset.mem_univ _) g)

/-- Decision tree size complexity is subadditive across the leaves of any tree `t`. -/
theorem dtSize_le_sum_leafDom [Finite ι] (t : DecisionTree ι β) (D : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) :
    dtSize D f ≤ ∑ ℓ : Fin t.leafCount, dtSize (leafDom t D ℓ) f := by
  choose k hk hcard using fun ℓ => exists_computesOn_leafCount_eq_dtSize (leafDom t D ℓ) f
  refine (dtSize_le_leafCount (t := graftLeaves t k) fun x hx => ?_).trans_eq ?_
  · rw [eval_graftLeaves]
    exact hk (leafOf t x) x (mem_leafDom.mpr ⟨hx, rfl⟩)
  · rw [leafCount_graftLeaves]
    exact Finset.sum_congr rfl fun ℓ _ => hcard ℓ

end LeafPartition

section Certificates

variable {ι : Type*}

/-- A coordinate set `S` certifies `f : D → Bool` at `x` when every `y ∈ D` agreeing with `x` on
`S` satisfies `f y = f x`. -/
@[expose] def IsCertOn (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) (x : ι → Bool)
    (S : Finset ι) : Prop :=
  ∀ y ∈ D, (∀ i ∈ S, y i = x i) → f y = f x

instance instDecidableIsCertOn (D : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) (x : ι → Bool) (S : Finset ι) :
    Decidable (IsCertOn D f x S) :=
  inferInstanceAs (Decidable (∀ y ∈ D, (∀ i ∈ S, y i = x i) → f y = f x))

/-- Querying all coordinates always certifies `f` at `x`. -/
theorem isCertOn_univ [Fintype ι] (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool)
    (x : ι → Bool) : IsCertOn D f x Finset.univ := fun _ _ hy =>
  congrArg f (funext fun i => hy i (Finset.mem_univ i))

/-- The certificate complexity `Cert(f, x)` on a partial domain `D`. -/
def certAt [Fintype ι] (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) (x : ι → Bool) : ℕ :=
  (Finset.univ.filter (IsCertOn D f x)).inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertOn_univ D f x⟩⟩ Finset.card

/-- Upper-bound rule for `certAt`: exhibit a certificate `S`. -/
theorem certAt_le [Fintype ι] {D : Finset (ι → Bool)} {f : (ι → Bool) → Bool} {x : ι → Bool}
    {S : Finset ι} (hS : IsCertOn D f x S) : certAt D f x ≤ S.card :=
  Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩)

/-- Lower-bound rule for `certAt`: bound every certificate from below. -/
theorem le_certAt [Fintype ι] {D : Finset (ι → Bool)} {f : (ι → Bool) → Bool} {x : ι → Bool}
    {k : ℕ} (h : ∀ S, IsCertOn D f x S → k ≤ S.card) : k ≤ certAt D f x :=
  Finset.le_inf' _ _ fun S hS => h S (Finset.mem_filter.mp hS).2

/-- Some certificate at `x` achieves cardinality `certAt D f x`. -/
theorem exists_isCertOn_card_eq_certAt [Fintype ι] (D : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    ∃ S : Finset ι, IsCertOn D f x S ∧ S.card = certAt D f x := by
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_inf'
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCertOn_univ D f x⟩⟩ Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard.symm⟩


end Certificates

section MultiFoldXor

/-- The XOR (parity) of a `Fin r`-indexed family of Booleans. -/
@[expose] def xorFin : {r : ℕ} → (Fin r → Bool) → Bool
  | 0, _ => false
  | _ + 1, b => xor (b 0) (xorFin (Fin.tail b))

@[simp]
theorem xorFin_zero (b : Fin 0 → Bool) : xorFin b = false := by
  rw [xorFin]

@[simp]
theorem xorFin_succ {r : ℕ} (b : Fin (r + 1) → Bool) :
    xorFin b = xor (b 0) (xorFin (Fin.tail b)) := by
  rw [xorFin]

/-- Updating one coordinate of `b` flips `xorFin b` iff the bit flipped. -/
theorem xorFin_update {r : ℕ} (b : Fin r → Bool) (i : Fin r) (v : Bool) :
    xorFin (Function.update b i v) = xor (xor (xorFin b) (b i)) v := by
  induction r with
  | zero => exact i.elim0
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [xorFin_succ, Function.update_self]
      have htail : Fin.tail (Function.update b 0 v) = Fin.tail b := by
        funext k
        simp [Fin.tail]
      rw [htail]
      cases b 0 <;> cases xorFin (Fin.tail b) <;> cases v <;> rfl
    · simp only [xorFin_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm]
      have htail : Fin.tail (Function.update b j.succ v) = Function.update (Fin.tail b) j v := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [Fin.tail]
        · simp [Fin.tail, hkj]
      rw [htail, ih (Fin.tail b) j]
      change (b 0 ^^ (xorFin (Fin.tail b) ^^ b j.succ ^^ v)) = _
      cases b 0 <;> cases xorFin (Fin.tail b) <;> cases b j.succ <;> cases v <;> rfl

/-- Flipping a single entry of `b` negates `xorFin b`. -/
theorem xorFin_update_not {r : ℕ} (b : Fin r → Bool) (i : Fin r) :
    xorFin (Function.update b i (!b i)) = !xorFin b := by
  rw [xorFin_update]
  cases xorFin b <;> cases b i <;> rfl

/-- Heterogeneous multi-fold XOR `f^(1) ⊕ ⋯ ⊕ f^(r)` on dependent blocks `(Σ i, ι i) → Bool`. -/
@[expose] def xorFun {r : ℕ} {ι : Fin r → Type*} (fs : ∀ i, (ι i → Bool) → Bool)
    (x : (Σ i, ι i) → Bool) : Bool :=
  xorFin fun i => fs i (fun v => x ⟨i, v⟩)

/-- Product domain `D^(1) × ⋯ × D^(r)` embedded into `(Σ i, ι i) → Bool`. -/
def prodDom {r : ℕ} {ι : Fin r → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (Ds : ∀ i, Finset (ι i → Bool)) : Finset ((Σ i, ι i) → Bool) :=
  Finset.univ.filter fun x => ∀ i, (fun v => x ⟨i, v⟩) ∈ Ds i

@[simp]
theorem mem_prodDom {r : ℕ} {ι : Fin r → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {Ds : ∀ i, Finset (ι i → Bool)} {x : (Σ i, ι i) → Bool} :
    x ∈ prodDom Ds ↔ ∀ i, (fun v => x ⟨i, v⟩) ∈ Ds i := by
  simp [prodDom]

/-- Homogeneous `r`-fold XOR `f^{⊕ r}` on flattened inputs `(Fin r × ι) → Bool`. -/
@[expose] def xorPow {ι : Type*} (f : (ι → Bool) → Bool) (r : ℕ) (x : Fin r × ι → Bool) : Bool :=
  xorFin fun i => f (fun v => x (i, v))

/-- Homogeneous `r`-fold product domain `D^r` on flattened inputs `(Fin r × ι) → Bool`. -/
def powDom {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset (ι → Bool)) (r : ℕ) :
    Finset (Fin r × ι → Bool) :=
  Finset.univ.filter fun x => ∀ i : Fin r, (fun v => x (i, v)) ∈ D

@[simp]
theorem mem_powDom {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Finset (ι → Bool)} {r : ℕ}
    {x : Fin r × ι → Bool} : x ∈ powDom D r ↔ ∀ i : Fin r, (fun v => x (i, v)) ∈ D := by
  simp [powDom]

/-- Project a partial assignment on `Fin r × ι` to its `i`-th block `ι → Option Bool`. -/
@[expose] def blockRestr {ι : Type*} {r : ℕ} (ρ : Fin r × ι → Option Bool) (i : Fin r) :
    ι → Option Bool :=
  fun v => ρ (i, v)

/-- Consistency on `Fin r × ι` decomposes block-by-block. -/
theorem consistent_prod_iff {ι : Type*} {r : ℕ} {ρ : Fin r × ι → Option Bool}
    {x : Fin r × ι → Bool} :
    Consistent ρ x ↔ ∀ i : Fin r, Consistent (blockRestr ρ i) (fun v => x (i, v)) := by
  constructor
  · intro h i v b hv
    exact h (i, v) b hv
  · intro h ⟨i, v⟩ b hv
    exact h i v b hv

/-- Restricting `powDom D r` by `ρ` equals the product of the block-restricted domains. -/
theorem restrictDom_powDom {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Finset (ι → Bool))
    (r : ℕ) (ρ : Fin r × ι → Option Bool) :
    restrictDom (powDom D r) ρ =
      Finset.univ.filter fun x => ∀ i : Fin r, (fun v => x (i, v)) ∈ restrictDom D (blockRestr ρ i)
    := by
  ext x
  simp only [mem_restrictDom, mem_powDom, Finset.mem_filter, Finset.mem_univ, true_and,
    consistent_prod_iff]
  exact ⟨fun ⟨hD, hC⟩ i => ⟨hD i, hC i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩


end MultiFoldXor

/-! ### Building a decision tree from certificates -/

section ZeroErrorPatchUp

variable {ι : Type*}

/-- A decision-list caterpillar verifying that `y` agrees with `x` on every coordinate in `l`. -/
private def caterpillar (x : ι → Bool) : List ι → DecisionTree ι Bool
  | [] => .leaf true
  | i :: l =>
    if x i then .node i (.leaf false) (caterpillar x l)
    else .node i (caterpillar x l) (.leaf false)

private theorem leafCount_caterpillar (x : ι → Bool) (l : List ι) :
    (caterpillar x l).leafCount = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [caterpillar, List.length_cons]
    cases x i <;> simp [leafCount, ih, Nat.add_comm]

private theorem eval_caterpillar_eq_true_iff (x : ι → Bool) (l : List ι) (y : ι → Bool) :
    (caterpillar x l).eval y = true ↔ ∀ i ∈ l, y i = x i := by
  induction l with
  | nil => simp [caterpillar]
  | cons i l ih =>
    simp only [caterpillar, List.mem_cons, forall_eq_or_imp]
    cases hxi : x i
    · cases hyi : y i <;> simp [hyi, ih]
    · cases hyi : y i <;> simp [hyi, ih]

/-- Replace the unique leaf of `t` reached by `x` with the subtree `u`. -/
private def replaceLeaf : DecisionTree ι Bool → (ι → Bool) → DecisionTree ι Bool →
    DecisionTree ι Bool
  | .leaf _, _, u => u
  | .node i t₀ t₁, x, u =>
    if x i = false then .node i (replaceLeaf t₀ x u) t₁
    else .node i t₀ (replaceLeaf t₁ x u)

private theorem leafCount_replaceLeaf_add_one (t : DecisionTree ι Bool) (x : ι → Bool)
    (u : DecisionTree ι Bool) :
    (replaceLeaf t x u).leafCount + 1 = t.leafCount + u.leafCount := by
  induction t with
  | leaf => simp [replaceLeaf, leafCount, Nat.add_comm]
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hxi : x i <;> simp only [replaceLeaf, hxi, Bool.true_eq_false, ↓reduceIte, leafCount] <;>
      omega

private theorem eval_replaceLeaf_of_leafOf_eq (t : DecisionTree ι Bool) {x y : ι → Bool}
    (u : DecisionTree ι Bool) (h : leafOf t y = leafOf t x) :
    (replaceLeaf t x u).eval y = u.eval y := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hxi : x i <;> cases hyi : y i
    · simp only [leafOf, hxi, hyi, ↓reduceIte] at h
      simp only [replaceLeaf, hxi, ↓reduceIte, eval_node, hyi, Bool.cond_false]
      exact ih₀ (Fin.castAdd_injective _ _ h)
    · simp only [leafOf, hxi, hyi, ↓reduceIte, Bool.true_eq_false] at h
      have hlt := (leafOf t₀ x).isLt
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    · simp only [leafOf, hxi, hyi, ↓reduceIte, Bool.true_eq_false] at h
      have hlt := (leafOf t₀ y).isLt
      have hval := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    · simp only [leafOf, hxi, hyi, ↓reduceIte, Bool.true_eq_false] at h
      simp only [replaceLeaf, hxi, Bool.true_eq_false, ↓reduceIte, eval_node, hyi, Bool.cond_true]
      exact ih₁ (Fin.natAdd_injective _ _ h)

private theorem eval_replaceLeaf_of_leafOf_ne (t : DecisionTree ι Bool) {x y : ι → Bool}
    (u : DecisionTree ι Bool) (h : leafOf t y ≠ leafOf t x) :
    (replaceLeaf t x u).eval y = t.eval y := by
  induction t with
  | leaf =>
    exfalso
    simp [leafOf] at h
  | node i t₀ t₁ ih₀ ih₁ =>
    cases hxi : x i <;> cases hyi : y i
    · simp only [leafOf, hxi, hyi, ↓reduceIte] at h
      simp only [replaceLeaf, hxi, ↓reduceIte, eval_node, hyi, Bool.cond_false]
      exact ih₀ fun heq => h (congrArg (Fin.castAdd t₁.leafCount) heq)
    · simp [replaceLeaf, hxi, hyi]
    · simp [replaceLeaf, hxi, hyi]
    · simp only [leafOf, hxi, hyi, Bool.true_eq_false, ↓reduceIte] at h
      simp only [replaceLeaf, hxi, Bool.true_eq_false, ↓reduceIte, eval_node, hyi, Bool.cond_true]
      exact ih₁ fun heq => h (congrArg (Fin.natAdd t₀.leafCount) heq)

/-- Any partial Boolean
function `f : D → Bool` admits a decision tree of size at most
`1 + ∑_{x ∈ D, f x = 1} Cert(f, x)`. -/
theorem dtSize_le_one_add_sum_certAt [Fintype ι] (D : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) :
    dtSize D f ≤ 1 + ∑ x ∈ D.filter (fun x => f x = true), certAt D f x := by
  classical
  suffices ∀ S : Finset (ι → Bool), S ⊆ D.filter (fun x => f x = true) →
      ∃ t : DecisionTree ι Bool,
        t.leafCount ≤ 1 + ∑ x ∈ S, certAt D f x ∧
        (∀ x ∈ S, t.eval x = true) ∧
        (∀ y ∈ D, t.eval y = true → f y = true) by
    obtain ⟨t, hcard, h1, h0⟩ := this (D.filter fun x => f x = true) (Finset.Subset.refl _)
    refine (dtSize_le_leafCount (t := t) fun y hy => ?_).trans hcard
    cases hfy : f y
    · cases hty : t.eval y
      · rfl
      · exact absurd (h0 y hy hty) (by simp [hfy])
    · exact h1 y (Finset.mem_filter.mpr ⟨hy, hfy⟩)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _
    exact ⟨.leaf false, by simp [leafCount], fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ h => by simp at h⟩
  | @insert x s hxs ih =>
    intro hsub
    have hx_mem : x ∈ D.filter (fun z => f z = true) := hsub (Finset.mem_insert_self x s)
    have hxD : x ∈ D := (Finset.mem_filter.mp hx_mem).1
    have hfx : f x = true := (Finset.mem_filter.mp hx_mem).2
    have hs_sub : s ⊆ D.filter (fun z => f z = true) :=
      (Finset.subset_insert x s).trans hsub
    obtain ⟨t, hcard, h1, h0⟩ := ih hs_sub
    by_cases htx : t.eval x = true
    · refine ⟨t, ?_, ?_, h0⟩
      · rw [Finset.sum_insert hxs]
        omega
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · exact htx
        · exact h1 z hzs
    · obtain ⟨C, hCcert, hCcard⟩ := exists_isCertOn_card_eq_certAt D f x
      let u := caterpillar x C.toList
      have hu_card : u.leafCount = certAt D f x + 1 := by
        rw [leafCount_caterpillar, Finset.length_toList, hCcard]
      refine ⟨replaceLeaf t x u, ?_, ?_, ?_⟩
      · have hrep := leafCount_replaceLeaf_add_one t x u
        rw [Finset.sum_insert hxs]
        omega
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzs
        · rw [eval_replaceLeaf_of_leafOf_eq t u rfl, eval_caterpillar_eq_true_iff]
          intro _ _
          rfl
        · have hne : leafOf t z ≠ leafOf t x := by
            intro heq
            have : t.eval z = t.eval x := by rw [← leafLabel_leafOf, heq, leafLabel_leafOf]
            exact htx (this.symm.trans (h1 z hzs))
          rw [eval_replaceLeaf_of_leafOf_ne t u hne]
          exact h1 z hzs
      · intro y hy hty
        by_cases hly : leafOf t y = leafOf t x
        · rw [eval_replaceLeaf_of_leafOf_eq t u hly, eval_caterpillar_eq_true_iff] at hty
          have hagree : ∀ i ∈ C, y i = x i := fun i hi => hty i (Finset.mem_toList.mpr hi)
          exact (hCcert y hy hagree).trans hfx
        · rw [eval_replaceLeaf_of_leafOf_ne t u hly] at hty
          exact h0 y hy hty

/-- Patching up any decision tree
`t` using 1-input certificates of its leaf subfunctions yields
`DT(f) ≤ |t| + ∑_{x ∈ D, f x = 1} Cert(f_{π(x)}, x)`. -/
theorem patch_up_dt [Fintype ι] [DecidableEq ι] (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool)
    (t : DecisionTree ι Bool) :
    dtSize D f ≤
      t.leafCount +
        ∑ x ∈ D.filter (fun x => f x = true),
          certAt (restrictDom D (pathRestriction t x)) f x := by
  calc dtSize D f
      ≤ ∑ ℓ : Fin t.leafCount, dtSize (leafDom t D ℓ) f := dtSize_le_sum_leafDom t D f
    _ ≤ ∑ ℓ : Fin t.leafCount,
          (1 + ∑ x ∈ (leafDom t D ℓ).filter (fun x => f x = true),
            certAt (leafDom t D ℓ) f x) :=
        Finset.sum_le_sum fun ℓ _ => dtSize_le_one_add_sum_certAt (leafDom t D ℓ) f
    _ = t.leafCount +
          ∑ ℓ : Fin t.leafCount,
            ∑ x ∈ leafDom t (D.filter fun x => f x = true) ℓ,
              certAt (restrictDom D (pathRestriction t x)) f x := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have hfilt : (leafDom t D ℓ).filter (fun x => f x = true) =
            leafDom t (D.filter fun x => f x = true) ℓ := by
          ext x
          simp only [Finset.mem_filter, mem_leafDom]
          tauto
        rw [hfilt]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hlx : leafOf t x = ℓ := (mem_leafDom.mp hx).2
        rw [← hlx, leafDom_leafOf]
    _ = t.leafCount +
          ∑ x ∈ D.filter (fun x => f x = true),
            certAt (restrictDom D (pathRestriction t x)) f x := by
        rw [sum_leafDom_eq_sum]

/-- Total-function specialization of
`patch_up_dt`. -/
theorem patch_up_dt_total [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (t : DecisionTree ι Bool) :
    dtSize Finset.univ f ≤
      t.leafCount +
        ∑ x ∈ Finset.univ.filter (fun x => f x = true),
          certAt (restrictDom Finset.univ (pathRestriction t x)) f x :=
  patch_up_dt Finset.univ f t

end ZeroErrorPatchUp

/-! ### Generalization of Exact multiplicative XOR theorem -/

section SavickyXor

/-- Decision tree size of an `r`-fold XOR is at most the product of the component sizes,
constructed by stacking trees. -/
theorem dtSize_xorFun_le :
    ∀ {r : ℕ} {ι : Fin r → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
      (Ds : ∀ i, Finset (ι i → Bool)) (fs : ∀ i, (ι i → Bool) → Bool),
      dtSize (prodDom Ds) (xorFun fs) ≤ ∏ i : Fin r, dtSize (Ds i) (fs i)
  | 0, ι, _, _, Ds, fs => by
    rw [Fin.prod_univ_zero]
    exact dtSize_le_leafCount (t := .leaf false) fun x _ => by simp [xorFun, xorFin]
  | r + 1, ι, _, _, Ds, fs => by
    obtain ⟨t₀, ht₀, hc₀⟩ := exists_computesOn_leafCount_eq_dtSize (Ds 0) (fs 0)
    have hih := dtSize_xorFun_le (fun j : Fin r => Ds j.succ) (fun j : Fin r => fs j.succ)
    obtain ⟨tTail, htTail, hcTail⟩ :=
      exists_computesOn_leafCount_eq_dtSize
        (prodDom (fun j : Fin r => Ds j.succ))
        (xorFun (fun j : Fin r => fs j.succ))
    let lift₀ : DecisionTree (Σ i : Fin (r + 1), ι i) Bool :=
      t₀.mapQueries (Sigma.mk 0)
    let liftTail : DecisionTree (Σ i : Fin (r + 1), ι i) Bool :=
      tTail.mapQueries fun p => ⟨p.1.succ, p.2⟩
    let stacked : DecisionTree (Σ i : Fin (r + 1), ι i) Bool :=
      lift₀.bind fun b => if b then liftTail.map Bool.not else liftTail
    have hcomp : ComputesOn stacked (prodDom Ds) (xorFun fs) := by
      intro x hx
      have hx' := mem_prodDom.mp hx
      have h0 : lift₀.eval x = fs 0 (fun v => x ⟨0, v⟩) := by
        rw [show lift₀.eval x = t₀.eval (fun v => x ⟨0, v⟩) from eval_mapQueries _ _ _]
        exact ht₀ (fun v => x ⟨0, v⟩) (hx' 0)
      have hT : liftTail.eval x = xorFun (fun j : Fin r => fs j.succ)
          (fun p => x ⟨p.1.succ, p.2⟩) := by
        rw [show liftTail.eval x = tTail.eval (fun p => x ⟨p.1.succ, p.2⟩) from
          eval_mapQueries _ _ _]
        exact htTail (fun p => x ⟨p.1.succ, p.2⟩) (mem_prodDom.mpr fun j => hx' j.succ)
      simp only [stacked, eval_bind, h0, xorFun, xorFin_succ]
      have htail : Fin.tail (fun i : Fin (r + 1) => fs i (fun v => x ⟨i, v⟩)) =
          fun i : Fin r => fs i.succ (fun v => x ⟨i.succ, v⟩) := rfl
      rw [htail]
      cases fs 0 (fun v => x ⟨0, v⟩)
      · simpa [xorFun] using hT
      · simpa [xorFun] using congrArg Bool.not hT
    have hleaf : stacked.leafCount = t₀.leafCount * tTail.leafCount := by
      refine (leafCount_bind_of_const lift₀ _ (m := tTail.leafCount) fun b => ?_).trans ?_
      · cases b <;> simp [liftTail]
      · simp [lift₀]
    calc dtSize (prodDom Ds) (xorFun fs)
        ≤ stacked.leafCount := dtSize_le_leafCount hcomp
      _ = t₀.leafCount * tTail.leafCount := hleaf
      _ = dtSize (Ds 0) (fs 0) * dtSize (prodDom (fun j => Ds j.succ))
            (xorFun (fun j => fs j.succ)) := by rw [hc₀, hcTail]
      _ ≤ dtSize (Ds 0) (fs 0) * ∏ j : Fin r, dtSize (Ds j.succ) (fs j.succ) :=
          Nat.mul_le_mul_left _ hih
      _ = ∏ i : Fin (r + 1), dtSize (Ds i) (fs i) :=
          (Fin.prod_univ_succ (f := fun i : Fin (r + 1) => dtSize (Ds i) (fs i))).symm

/-- Lower bound of multiplicative XOR's theorem on partial domains: any decision tree computing
`f^(1) ⊕ ⋯ ⊕ f^(r)` on nonempty partial domains `D^(i)` has at least `∏ i, DT(f^(i))` leaves. -/
theorem prod_dtSize_le_leafCount_xorFun {r : ℕ} {ι : Fin r → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (fs : ∀ i, (ι i → Bool) → Bool)
    (t : DecisionTree (Σ i, ι i) Bool) :
    ∀ (Ds : ∀ i, Finset (ι i → Bool)), (∀ i, (Ds i).Nonempty) →
      ComputesOn t (prodDom Ds) (xorFun fs) →
      ∏ i : Fin r, dtSize (Ds i) (fs i) ≤ t.leafCount := by
  induction t with
  | leaf b =>
    intro Ds hne ht
    have hconst : ∀ i : Fin r, dtSize (Ds i) (fs i) = 1 := by
      intro i
      rw [dtSize_eq_one_iff]
      intro u hu v hv
      choose a ha using hne
      let mk (w : ι i → Bool) : (Σ j, ι j) → Bool := fun p =>
        if h : p.1 = i then w (h ▸ p.2) else a p.1 p.2
      have hmem (w : ι i → Bool) (hw : w ∈ Ds i) : mk w ∈ prodDom Ds := by
        rw [mem_prodDom]
        intro j
        by_cases hji : j = i
        · subst hji
          simpa [mk] using hw
        · simpa [mk, hji] using ha j
      have hbu := ht (mk u) (hmem u hu)
      have hbv := ht (mk v) (hmem v hv)
      have heq : xorFun fs (mk u) = xorFun fs (mk v) := hbu.symm.trans hbv
      have hupd : (fun j => fs j (fun z => mk v ⟨j, z⟩)) =
          Function.update (fun j => fs j (fun z => mk u ⟨j, z⟩)) i (fs i v) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [mk]
        · simp [mk, hji]
      simp only [xorFun] at heq
      rw [hupd, xorFin_update] at heq
      have hu_at : fs i (fun z => mk u ⟨i, z⟩) = fs i u := by simp [mk]
      rw [hu_at] at heq
      cases hx : xorFin (fun j => fs j (fun z => mk u ⟨j, z⟩)) <;>
        cases hfu : fs i u <;> cases hfv : fs i v <;> simp_all
    simp [hconst, leafCount]
  | node q t₀ t₁ ih₀ ih₁ =>
    rcases q with ⟨i₀, v⟩
    intro Ds hne ht
    let D₀ : Finset (ι i₀ → Bool) := (Ds i₀).filter fun y => y v = false
    let D₁ : Finset (ι i₀ → Bool) := (Ds i₀).filter fun y => y v = true
    let Ds₀ : ∀ i, Finset (ι i → Bool) := fun i =>
      if h : i = i₀ then h ▸ D₀ else Ds i
    let Ds₁ : ∀ i, Finset (ι i → Bool) := fun i =>
      if h : i = i₀ then h ▸ D₁ else Ds i
    have hsub₀ : prodDom Ds₀ ⊆ prodDom Ds := by
      intro x hx
      rw [mem_prodDom] at hx ⊢
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hxi := hx i
        simp only [Ds₀, ↓reduceDIte] at hxi
        exact Finset.filter_subset _ _ hxi
      · simpa [Ds₀, hi] using hx i
    have hsub₁ : prodDom Ds₁ ⊆ prodDom Ds := by
      intro x hx
      rw [mem_prodDom] at hx ⊢
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hxi := hx i
        simp only [Ds₁, ↓reduceDIte] at hxi
        exact Finset.filter_subset _ _ hxi
      · simpa [Ds₁, hi] using hx i
    have htl : ComputesOn t₀ (prodDom Ds₀) (xorFun fs) := by
      intro x hx
      have hx0 : x ⟨i₀, v⟩ = false := by
        have := (mem_prodDom.mp hx) i₀
        simp only [Ds₀, ↓reduceDIte, D₀, Finset.mem_filter] at this
        exact this.2
      have hnode := ht x (hsub₀ hx)
      simpa [eval_node, hx0] using hnode
    have htr : ComputesOn t₁ (prodDom Ds₁) (xorFun fs) := by
      intro x hx
      have hx1 : x ⟨i₀, v⟩ = true := by
        have := (mem_prodDom.mp hx) i₀
        simp only [Ds₁, ↓reduceDIte, D₁, Finset.mem_filter] at this
        exact this.2
      have hnode := ht x (hsub₁ hx)
      simpa [eval_node, hx1] using hnode
    by_cases hD₀ : D₀.Nonempty
    · by_cases hD₁ : D₁.Nonempty
      · have hne₀ : ∀ i, (Ds₀ i).Nonempty := fun i => by
          by_cases hi : i = i₀
          · subst hi; simpa [Ds₀] using hD₀
          · simpa [Ds₀, hi] using hne i
        have hne₁ : ∀ i, (Ds₁ i).Nonempty := fun i => by
          by_cases hi : i = i₀
          · subst hi; simpa [Ds₁] using hD₁
          · simpa [Ds₁, hi] using hne i
        have hl := ih₀ Ds₀ hne₀ htl
        have hr := ih₁ Ds₁ hne₁ htr
        have hprod₀ : ∏ i : Fin r, dtSize (Ds₀ i) (fs i) =
            dtSize D₀ (fs i₀) * ∏ i ∈ Finset.univ.erase i₀, dtSize (Ds i) (fs i) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          congr 1
          · simp [Ds₀]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [Ds₀, hne_i]
        have hprod₁ : ∏ i : Fin r, dtSize (Ds₁ i) (fs i) =
            dtSize D₁ (fs i₀) * ∏ i ∈ Finset.univ.erase i₀, dtSize (Ds i) (fs i) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          congr 1
          · simp [Ds₁]
          · refine Finset.prod_congr rfl fun i hi => ?_
            have hne_i : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            simp [Ds₁, hne_i]
        have hprod : ∏ i : Fin r, dtSize (Ds i) (fs i) =
            dtSize (Ds i₀) (fs i₀) * ∏ i ∈ Finset.univ.erase i₀, dtSize (Ds i) (fs i) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
        rw [hprod₀] at hl
        rw [hprod₁] at hr
        rw [hprod, leafCount]
        have hsplit := dtSize_le_add_of_split (Ds i₀) (fs i₀) v
        calc dtSize (Ds i₀) (fs i₀) * ∏ i ∈ Finset.univ.erase i₀, dtSize (Ds i) (fs i)
            ≤ (dtSize D₀ (fs i₀) + dtSize D₁ (fs i₀)) *
                ∏ i ∈ Finset.univ.erase i₀, dtSize (Ds i) (fs i) :=
              Nat.mul_le_mul_right _ hsplit
          _ = dtSize D₀ (fs i₀) * ∏ i ∈ Finset.univ.erase i₀, dtSize (Ds i) (fs i) +
                dtSize D₁ (fs i₀) * ∏ i ∈ Finset.univ.erase i₀, dtSize (Ds i) (fs i) :=
              Nat.add_mul _ _ _
          _ ≤ t₀.leafCount + t₁.leafCount := Nat.add_le_add hl hr
      · rw [Finset.not_nonempty_iff_eq_empty] at hD₁
        have hD₀_eq : D₀ = Ds i₀ := by
          ext y
          simp only [D₀, Finset.mem_filter, and_iff_left_iff_imp]
          intro hy
          cases hyv : y v
          · rfl
          · exfalso
            have : y ∈ D₁ := Finset.mem_filter.mpr ⟨hy, hyv⟩
            rw [hD₁] at this
            exact Finset.notMem_empty y this
        have hDs₀_eq : Ds₀ = Ds := by
          funext i
          by_cases hi : i = i₀
          · subst hi; simpa [Ds₀] using hD₀_eq
          · simp [Ds₀, hi]
        rw [hDs₀_eq] at htl
        have hl := ih₀ Ds hne htl
        simp only [leafCount]
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hD₀
      have hD₁_eq : D₁ = Ds i₀ := by
        ext y
        simp only [D₁, Finset.mem_filter, and_iff_left_iff_imp]
        intro hy
        cases hyv : y v
        · exfalso
          have : y ∈ D₀ := Finset.mem_filter.mpr ⟨hy, hyv⟩
          rw [hD₀] at this
          exact Finset.notMem_empty y this
        · rfl
      have hDs₁_eq : Ds₁ = Ds := by
        funext i
        by_cases hi : i = i₀
        · subst hi; simpa [Ds₁] using hD₁_eq
        · simp [Ds₁, hi]
      rw [hDs₁_eq] at htr
      have hr := ih₁ Ds hne htr
      simp only [leafCount]
      omega

/-- Multiplicativity of decision tree size under XOR: for nonempty partial domains
`D^(i) ⊆ {0,1}^{n^(i)}`,
`DT(f^(1) ⊕ ⋯ ⊕ f^(r)) = ∏_{i=1}^r DT(f^(i))`. -/
theorem dtSize_xorFun_eq {r : ℕ} {ι : Fin r → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {Ds : ∀ i, Finset (ι i → Bool)} (hD : ∀ i, (Ds i).Nonempty)
    (fs : ∀ i, (ι i → Bool) → Bool) :
    dtSize (prodDom Ds) (xorFun fs) = ∏ i : Fin r, dtSize (Ds i) (fs i) := by
  refine le_antisymm (dtSize_xorFun_le Ds fs) ?_
  obtain ⟨t, ht, hcard⟩ := exists_computesOn_leafCount_eq_dtSize (prodDom Ds) (xorFun fs)
  exact hcard ▸ prod_dtSize_le_leafCount_xorFun fs t Ds hD ht

/-- Homogeneous product-domain upper bound `DT(f^{⊕ r}) ≤ DT(f)^r` on `Fin r × ι → Bool`. -/
theorem dtSize_xorPow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool) (r : ℕ) :
    dtSize (powDom D r) (xorPow f r) ≤ (dtSize D f) ^ r := by
  let e : (Fin r × ι) ≃ (Σ _ : Fin r, ι) := (Equiv.sigmaEquivProd (Fin r) ι).symm
  have heq := dtSize_equiv e (prodDom (fun _ : Fin r => D)) (xorFun (fun _ : Fin r => f))
  have hdom : (prodDom (fun _ : Fin r => D)).map (compEquivEmb e) = powDom D r := by
    ext x
    simp only [Finset.mem_map, mem_prodDom, mem_powDom, compEquivEmb_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      simpa [e] using hy i
    · intro hx
      refine ⟨x ∘ e.symm, fun i => by simpa [e] using hx i, ?_⟩
      funext p
      simp [e]
  have hfn : (fun x => xorFun (fun _ : Fin r => f) (x ∘ e.symm)) = xorPow f r := by
    funext x
    rfl
  rw [hdom, hfn] at heq
  rw [heq]
  simpa using dtSize_xorFun_le (fun _ : Fin r => D) (fun _ : Fin r => f)

/-- Homogeneous multiplicative XOR XOR theorem on nonempty `D`: `DT(f^{⊕ r}) = DT(f)^r`. -/
theorem dtSize_xorPow_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Finset (ι → Bool)} (hD : D.Nonempty) (f : (ι → Bool) → Bool) (r : ℕ) :
    dtSize (powDom D r) (xorPow f r) = (dtSize D f) ^ r := by
  let e : (Fin r × ι) ≃ (Σ _ : Fin r, ι) := (Equiv.sigmaEquivProd (Fin r) ι).symm
  have heq := dtSize_equiv e (prodDom (fun _ : Fin r => D)) (xorFun (fun _ : Fin r => f))
  have hdom : (prodDom (fun _ : Fin r => D)).map (compEquivEmb e) = powDom D r := by
    ext x
    simp only [Finset.mem_map, mem_prodDom, mem_powDom, compEquivEmb_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      simpa [e] using hy i
    · intro hx
      refine ⟨x ∘ e.symm, fun i => by simpa [e] using hx i, ?_⟩
      funext p
      simp [e]
  have hfn : (fun x => xorFun (fun _ : Fin r => f) (x ∘ e.symm)) = xorPow f r := by
    funext x
    rfl
  rw [hdom, hfn] at heq
  rw [heq, dtSize_xorFun_eq (fun _ => hD) (fun _ => f)]
  simp

end SavickyXor

/-! ### Leaf-indexed XOR certificate patch-up -/

section PatchUpXor

variable {ι : Type*}

/-- The `i`-th block domain induced by leaf `ℓ` of a tree `t` on `Fin r × ι`. -/
@[expose] def leafBlockDom [Fintype ι] [DecidableEq ι] {r : ℕ}
    (t : DecisionTree (Fin r × ι) Bool) (D : Finset (ι → Bool)) (ℓ : Fin t.leafCount)
    (i : Fin r) : Finset (ι → Bool) :=
  match leafRestr t ℓ with
  | none => ∅
  | some ρ => restrictDom D (blockRestr ρ i)

/-- Every leaf domain of `powDom D r` splits as the product of its block domains. -/
theorem leafDom_powDom_eq_filter [Fintype ι] [DecidableEq ι] {r : ℕ}
    (t : DecisionTree (Fin r × ι) Bool) (D : Finset (ι → Bool)) (ℓ : Fin t.leafCount) :
    leafDom t (powDom D r) ℓ =
      Finset.univ.filter fun x => ∀ i : Fin r, (fun v => x (i, v)) ∈ leafBlockDom t D ℓ i := by
  cases hρ : leafRestr t ℓ with
  | none =>
    ext x
    simp only [mem_leafDom, Finset.mem_filter, Finset.mem_univ, true_and, leafBlockDom, hρ,
      Finset.notMem_empty]
    constructor
    · rintro ⟨-, hl⟩
      obtain ⟨ρ, hsome, -⟩ := (consistent_leafRestr_iff t ℓ x).mpr hl
      simp [hρ] at hsome
    · intro h
      by_cases hr : r = 0
      · subst hr
        have h0 : leafOf t x = ℓ → False := fun hl => by
          obtain ⟨ρ, hsome, -⟩ := (consistent_leafRestr_iff t ℓ x).mpr hl
          simp [hρ] at hsome
        -- When `r = 0`, `Fin 0 × ι` is empty, so `leafRestr t ℓ` cannot be `none`.
        exfalso
        have : ∀ (u : DecisionTree (Fin 0 × ι) Bool) (k : Fin u.leafCount),
            leafRestr u k ≠ none := by
          intro u
          induction u with
          | leaf => intro k; simp [leafRestr]
          | node q => exact q.1.elim0
        exact this t ℓ hρ
      · exact False.elim (h ⟨0, Nat.pos_of_ne_zero hr⟩)
  | some ρ =>
    rw [leafDom_eq_restrictDom t (powDom D r) hρ, restrictDom_powDom]
    simp [leafBlockDom, hρ]

/-- On any leaf `ℓ` where `leafDom t (powDom D r) ℓ` is nonempty, every block domain is nonempty
and `dtSize` factors as the product of the block `dtSize`s. -/
theorem dtSize_leafDom_xorPow_eq [Fintype ι] [DecidableEq ι] {r : ℕ}
    (t : DecisionTree (Fin r × ι) Bool) (D : Finset (ι → Bool)) (f : (ι → Bool) → Bool)
    (ℓ : Fin t.leafCount) (hne : (leafDom t (powDom D r) ℓ).Nonempty) :
    dtSize (leafDom t (powDom D r) ℓ) (xorPow f r) =
      ∏ i : Fin r, dtSize (leafBlockDom t D ℓ i) f := by
  have hneB : ∀ i : Fin r, (leafBlockDom t D ℓ i).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [leafDom_powDom_eq_filter] at hx
    intro i
    exact ⟨fun v => x (i, v), (Finset.mem_filter.mp hx).2 i⟩
  let e : (Fin r × ι) ≃ (Σ _ : Fin r, ι) := (Equiv.sigmaEquivProd (Fin r) ι).symm
  have heq := dtSize_equiv e (prodDom (leafBlockDom t D ℓ)) (xorFun (fun _ : Fin r => f))
  have hdom : (prodDom (leafBlockDom t D ℓ)).map (compEquivEmb e) = leafDom t (powDom D r) ℓ := by
    rw [leafDom_powDom_eq_filter]
    ext x
    simp only [Finset.mem_map, mem_prodDom, Finset.mem_filter, Finset.mem_univ, true_and,
      compEquivEmb_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩ i
      simpa [e] using hy i
    · intro hx
      refine ⟨x ∘ e.symm, fun i => by simpa [e] using hx i, ?_⟩
      funext p
      simp [e]
  have hfn : (fun x => xorFun (fun _ : Fin r => f) (x ∘ e.symm)) = xorPow f r := by
    funext x
    rfl
  rw [hdom, hfn] at heq
  rw [heq, dtSize_xorFun_eq hneB]

/-- Leaf-indexed XOR patch-up bound: patching every leaf of `t` on which `f^{⊕ r}` is
nonconstant
gives `DT(f^{⊕ r}) ≤ |t| + ∑_{ℓ nonconstant} ∏_i (1 + ∑_{x ∈ D_{ℓ,i}, f x = 1} Cert(f_{ℓ,i}, x))`.
-/
theorem patchup_xor_leaves [Fintype ι] [DecidableEq ι] (D : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) (r : ℕ) (t : DecisionTree (Fin r × ι) Bool) :
    dtSize (powDom D r) (xorPow f r) ≤
      t.leafCount +
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ¬ IsConstOn (leafDom t (powDom D r) ℓ) (xorPow f r)),
          ∏ i : Fin r,
            (1 + ∑ x ∈ (leafBlockDom t D ℓ i).filter (fun x => f x = true),
              certAt (leafBlockDom t D ℓ i) f x) := by
  classical
  let nonconst := Finset.univ.filter
    (fun ℓ : Fin t.leafCount => ¬ IsConstOn (leafDom t (powDom D r) ℓ) (xorPow f r))
  let constL := Finset.univ.filter
    (fun ℓ : Fin t.leafCount => IsConstOn (leafDom t (powDom D r) ℓ) (xorPow f r))
  have hsplit : ∑ ℓ : Fin t.leafCount, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r) =
      (∑ ℓ ∈ constL, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r)) +
        (∑ ℓ ∈ nonconst, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ℓ : Fin t.leafCount => IsConstOn (leafDom t (powDom D r) ℓ) (xorPow f r))]
  have hconst_sum : ∑ ℓ ∈ constL, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r) ≤
      t.leafCount := by
    calc ∑ ℓ ∈ constL, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r)
        = ∑ _ℓ ∈ constL, 1 := Finset.sum_congr rfl fun ℓ hℓ =>
            dtSize_eq_one_iff.mpr (Finset.mem_filter.mp hℓ).2
      _ = constL.card := by simp
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = t.leafCount := by simp
  have hnc_sum : ∑ ℓ ∈ nonconst, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r) ≤
      ∑ ℓ ∈ nonconst, ∏ i : Fin r,
        (1 + ∑ x ∈ (leafBlockDom t D ℓ i).filter (fun x => f x = true),
          certAt (leafBlockDom t D ℓ i) f x) := by
    refine Finset.sum_le_sum fun ℓ hℓ => ?_
    have hnc : ¬ IsConstOn (leafDom t (powDom D r) ℓ) (xorPow f r) :=
      (Finset.mem_filter.mp hℓ).2
    have hne : (leafDom t (powDom D r) ℓ).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnc
      intro x hx
      rw [hempty] at hx
      exact absurd hx (Finset.notMem_empty x)
    rw [dtSize_leafDom_xorPow_eq t D f ℓ hne]
    exact Finset.prod_le_prod fun i _ =>
      dtSize_le_one_add_sum_certAt (leafBlockDom t D ℓ i) f
  calc dtSize (powDom D r) (xorPow f r)
      ≤ ∑ ℓ : Fin t.leafCount, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r) :=
        dtSize_le_sum_leafDom t (powDom D r) (xorPow f r)
    _ = (∑ ℓ ∈ constL, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r)) +
          (∑ ℓ ∈ nonconst, dtSize (leafDom t (powDom D r) ℓ) (xorPow f r)) := hsplit
    _ ≤ t.leafCount +
          ∑ ℓ ∈ nonconst, ∏ i : Fin r,
            (1 + ∑ x ∈ (leafBlockDom t D ℓ i).filter (fun x => f x = true),
              certAt (leafBlockDom t D ℓ i) f x) :=
        Nat.add_le_add hconst_sum hnc_sum

/-- Factor-`2^r` corollary of `patchup_xor_leaves`. -/
theorem patchup_xor_leaves_two_pow [Fintype ι] [DecidableEq ι] (D : Finset (ι → Bool))
    (f : (ι → Bool) → Bool) (r : ℕ) (t : DecisionTree (Fin r × ι) Bool) :
    dtSize (powDom D r) (xorPow f r) ≤
      t.leafCount +
        2 ^ r *
          ∑ ℓ ∈ Finset.univ.filter (fun ℓ => ¬ IsConstOn (leafDom t (powDom D r) ℓ) (xorPow f r)),
            ∏ i : Fin r,
              max 1 (∑ x ∈ (leafBlockDom t D ℓ i).filter (fun x => f x = true),
                certAt (leafBlockDom t D ℓ i) f x) := by
  refine (patchup_xor_leaves D f r t).trans ?_
  apply Nat.add_le_add_left
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have h2 : 2 ^ r = ∏ _i : Fin r, (2 : ℕ) := by simp
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  omega


end PatchUpXor

end CslibFrontier.Computability.DecisionTree
