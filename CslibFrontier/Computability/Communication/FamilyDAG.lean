module

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Family-DAGs, Semantic Refutations, and Propositional Proof-System Simulations

This module formalizes abstract top-down `F`-DAGs (`FDAG`) and bottom-up semantic `G`-refutations
(`GRefutation`) for total search problems, together with the standard feasible-set families and
propositional proof-system bridges:

* `FDAG` and `GRefutation`: exact duality (`FDAG.toGRefutation`, `GRefutation.toFDAG`) under
  complement families (`dualFamily`), plus monotonicity (`FDAG.monoFamily`) and pullback reductions
  (`FDAG.comap`).
* `Rectangles`, `Triangles`, `PartialAssign`, `ConjunctionsOfWidth`, and `LinearThreshold`:
  combinatorial families, rectangle-in-triangle inclusion (`rectangle_mem_triangles`), triangle
  stability under row/column deletion (`triangle_sdiff_rows_cols`), and the subcube binary covering
  dichotomy (`PartialAssign.subcube_subset_union_subcube`).
* `refutableInWidth_iff_exists_conjDAG` and `refutableInSize_iff_exists_conjDAG`: exact
  equivalences between Resolution width/size and conjunction-DAGs for CNF search problems.
* `exists_triDAG_of_cuttingPlanes`: size-preserving simulation of Cutting Planes refutations by
  triangle-DAGs under any variable bipartition (`bipartitionSearch`).
-/

public section

namespace CslibFrontier.Computability.Communication.FamilyDAG

open Finset Cslib.Logic.PL

/-! ### Search problems -/

/-- A search problem is a relation `S ⊆ I × O` between inputs `I` and outputs `O`. -/
abbrev SearchProblem (I O : Type*) := I → O → Prop

/-- A search problem `S` is total if every input `x` admits at least one valid output. -/
@[expose] def IsTotal {I O : Type*} (S : SearchProblem I O) : Prop :=
  ∀ x : I, ∃ o : O, S x o


/-- The CNF search problem `S_F` for a CNF formula `F`: given `z : Fin n → Bool`,
find a clause `D ∈ F` falsified by `z`. -/
@[expose] def cnfSearch {n : ℕ} (F : CNF (Fin n)) :
    SearchProblem (Fin n → Bool) (Clause (Fin n)) :=
  fun z D => D ∈ F ∧ D.eval z = false

/-- For any unsatisfiable CNF formula `F`, the CNF search problem `S_F` is total. -/
theorem isTotal_cnfSearch {n : ℕ} {F : CNF (Fin n)} (hF : ¬ F.Satisfiable) :
    IsTotal (cnfSearch F) := by
  intro z
  have hne : F.eval z ≠ true := fun h => hF ⟨z, h⟩
  by_contra h
  simp only [cnfSearch, not_exists, not_and] at h
  have hall : ∀ c ∈ F, c.eval z = true := fun c hc => by
    cases hcz : c.eval z
    · exact absurd hcz (h c hc)
    · rfl
  exact hne ((CNF.eval_eq_true_iff z F).mpr hall)


/-! ### Top-down `F`-DAGs and bottom-up `G`-refutations -/

/-- Node kind at topological index `j`: either a leaf labeled by `o : O`, or an internal node
with two children at strictly smaller indices (fan-out at most 2). -/
inductive NodeKind (O : Type*) (j : ℕ) where
  | leaf (out : O)
  | internal (left right : Fin j)

/-- A top-down `F`-DAG solving a search problem `S : SearchProblem I O`.
Nodes are ordered in reverse topological order `0, ..., size - 1` so children have strictly
smaller indices than parents. -/
structure FDAG {I O : Type*} (F : Set (Set I)) (S : SearchProblem I O) where
  /-- Number of nodes in the DAG. -/
  size : ℕ
  /-- Distinguished root node. -/
  root : Fin size
  /-- Feasible set `f_v⁻¹(1)` associated with each node `v`. -/
  feasible : Fin size → Set I
  /-- Each node's feasible set belongs to `F`. -/
  mem_family : ∀ v, feasible v ∈ F
  /-- Root feasible set is the entire domain (`f_r ≡ 1`). -/
  root_eq : feasible root = Set.univ
  /-- Leaf label or pair of child indices (`< v`). -/
  kind : (v : Fin size) → NodeKind O v.val
  /-- Internal covering condition: `f_v⁻¹(1) ⊆ f_u⁻¹(1) ∪ f_{u'}⁻¹(1)`. -/
  internal_subset : ∀ (v : Fin size) (l r : Fin v.val),
    kind v = .internal l r →
    feasible v ⊆ feasible ⟨l.val, l.isLt.trans v.isLt⟩ ∪
      feasible ⟨r.val, r.isLt.trans v.isLt⟩
  /-- Leaf correctness condition: `f_v⁻¹(1) ⊆ S⁻¹(o_v)`. -/
  leaf_subset : ∀ (v : Fin size) (o : O),
    kind v = .leaf o → feasible v ⊆ {x | S x o}

/-- Every `FDAG` has positive size because it contains a root node. -/
theorem FDAG.size_pos {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : 0 < D.size :=
  Fin.pos D.root

/-- Every input in the feasible set of a node in an `FDAG` admits a valid solution to `S`. -/
theorem FDAG.exists_solution_of_mem {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : ∀ (v : Fin D.size) {x : I}, x ∈ D.feasible v → ∃ o : O, S x o := by
  intro v
  obtain ⟨k, hk⟩ := v
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx
    cases hkind : D.kind ⟨k, hk⟩ with
    | leaf o => exact ⟨o, D.leaf_subset ⟨k, hk⟩ o hkind hx⟩
    | internal l r =>
      rcases D.internal_subset ⟨k, hk⟩ l r hkind hx with hl | hr
      · exact ih l.val l.isLt (l.isLt.trans hk) hl
      · exact ih r.val r.isLt (r.isLt.trans hk) hr

/-- Any search problem solved by an `FDAG` is total. -/
theorem FDAG.isTotal {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : IsTotal S := by
  intro x
  have hmem : x ∈ D.feasible D.root := by rw [D.root_eq]; trivial
  exact D.exists_solution_of_mem D.root hmem

/-- Enlarging the allowed family `F` preserves `FDAG`s without changing size. -/
@[expose] def FDAG.monoFamily {I O : Type*} {F₁ F₂ : Set (Set I)} {S : SearchProblem I O}
    (hF : F₁ ⊆ F₂) (D : FDAG F₁ S) : FDAG F₂ S where
  size := D.size
  root := D.root
  feasible := D.feasible
  mem_family v := hF (D.mem_family v)
  root_eq := D.root_eq
  kind := D.kind
  internal_subset := D.internal_subset
  leaf_subset := D.leaf_subset

/-- Pulling back an `FDAG` along a reduction `φ : I' → I` and output map `ψ : O → O'`. -/
@[expose] def FDAG.comap {I I' O O' : Type*} {F : Set (Set I)} {F' : Set (Set I')}
    {S : SearchProblem I O} {S' : SearchProblem I' O'}
    (φ : I' → I) (ψ : O → O')
    (hF : ∀ A ∈ F, φ ⁻¹' A ∈ F')
    (hS : ∀ x o, S (φ x) o → S' x (ψ o))
    (D : FDAG F S) : FDAG F' S' where
  size := D.size
  root := D.root
  feasible v := φ ⁻¹' (D.feasible v)
  mem_family v := hF _ (D.mem_family v)
  root_eq := by rw [D.root_eq, Set.preimage_univ]
  kind v := match D.kind v with
    | .leaf o => .leaf (ψ o)
    | .internal l r => .internal l r
  internal_subset v l r hkind := by
    cases hk : D.kind v with
    | leaf o => simp [hk] at hkind
    | internal l' r' =>
      simp only [hk, NodeKind.internal.injEq] at hkind
      rcases hkind with ⟨rfl, rfl⟩
      exact Set.preimage_mono (D.internal_subset v l' r' hk)
  leaf_subset v o hkind := by
    cases hk : D.kind v with
    | leaf o' =>
      simp only [hk, NodeKind.leaf.injEq] at hkind
      subst hkind
      intro x hx
      exact hS x o' (D.leaf_subset v o' hk hx)
    | internal l' r' => simp [hk] at hkind


/-- A bottom-up semantic `G`-refutation of an `n`-variable CNF formula `F`. -/
structure GRefutation {n : ℕ} (G : Set (Set (Fin n → Bool))) (F : CNF (Fin n)) where
  /-- Number of lines in the refutation. -/
  size : ℕ
  /-- Distinguished root line (constant false). -/
  root : Fin size
  /-- Satisfying set `g_v⁻¹(1)` of each line `v`. -/
  line : Fin size → Set (Fin n → Bool)
  /-- Each line belongs to the semantic family `G`. -/
  mem_family : ∀ v, line v ∈ G
  /-- The root line is unsatisfiable (`g_r ≡ 0`). -/
  root_eq : line root = ∅
  /-- Each line is either an axiom leaf (clause of `F`) or derived from two earlier lines. -/
  kind : (v : Fin size) → NodeKind (Clause (Fin n)) v.val
  /-- Soundness of internal inference: `g_u⁻¹(1) ∩ g_{u'}⁻¹(1) ⊆ g_v⁻¹(1)`. -/
  internal_sound : ∀ (v : Fin size) (l r : Fin v.val),
    kind v = .internal l r →
    line ⟨l.val, l.isLt.trans v.isLt⟩ ∩ line ⟨r.val, r.isLt.trans v.isLt⟩ ⊆ line v
  /-- Soundness of axiom leaves: `D ∈ F` and `D⁻¹(1) ⊆ g_v⁻¹(1)`. -/
  leaf_sound : ∀ (v : Fin size) (D : Clause (Fin n)),
    kind v = .leaf D → D ∈ F ∧ {z | D.eval z = true} ⊆ line v


/-! ### Rectangles, triangles, partial assignments, and conjunctions -/

/-- The family of combinatorial rectangles `A × B ⊆ X × Y`. -/
@[expose] def Rectangles (X Y : Type*) : Set (Set (X × Y)) :=
  {R | ∃ (A : Set X) (B : Set Y), R = A ×ˢ B}

/-- The family of combinatorial triangles `{(x, y) | a x < b y} ⊆ X × Y`. -/
@[expose] def Triangles (X Y : Type*) : Set (Set (X × Y)) :=
  {T | ∃ (a : X → ℝ) (b : Y → ℝ), T = {p : X × Y | a p.1 < b p.2}}

/-- Every combinatorial rectangle is a combinatorial triangle. -/
theorem rectangle_mem_triangles {X Y : Type*} {R : Set (X × Y)} (hR : R ∈ Rectangles X Y) :
    R ∈ Triangles X Y := by
  classical
  rcases hR with ⟨A, B, rfl⟩
  refine ⟨fun x => if x ∈ A then 0 else 2, fun y => if y ∈ B then 1 else -1, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_prod, Set.mem_ofPred_eq]
  split_ifs <;> norm_num <;> simp_all

/-- The inclusion `Rectangles X Y ⊆ Triangles X Y`. -/
theorem rectangles_subset_triangles (X Y : Type*) : Rectangles X Y ⊆ Triangles X Y :=
  fun _ hR => rectangle_mem_triangles hR

/-- Removing a set of error rows `X_err` and error columns `Y_err` from a triangle leaves a
triangle. -/
theorem triangle_sdiff_rows_cols {X Y : Type*} {T : Set (X × Y)} (hT : T ∈ Triangles X Y)
    (Xerr : Set X) (Yerr : Set Y) :
    T \ (Xerr ×ˢ Set.univ ∪ Set.univ ×ˢ Yerr) ∈ Triangles X Y := by
  classical
  rcases hT with ⟨a, b, rfl⟩
  -- Map `a` and `b` via `x ↦ x / (1 + |x|)` into `(-1, 1)` to preserve strict order,
  -- then send `Xerr` to `+2` and `Yerr` to `-2`.
  let φ : ℝ → ℝ := fun t => t / (1 + |t|)
  have hφ_lt_one : ∀ t : ℝ, φ t < 1 := fun t => by
    have hpos : 0 < 1 + |t| := by positivity
    rw [div_lt_one hpos]
    linarith [le_abs_self t]
  have hφ_gt_neg_one : ∀ t : ℝ, -1 < φ t := fun t => by
    have hpos : 0 < 1 + |t| := by positivity
    rw [lt_div_iff₀ hpos]
    linarith [neg_abs_le t]
  have hφ_strictMono : StrictMono φ := by
    intro s t hst
    have hs : 0 < 1 + |s| := by positivity
    have ht : 0 < 1 + |t| := by positivity
    rw [div_lt_div_iff₀ hs ht]
    rcases le_or_gt 0 s with hs0 | hs0
    · have ht0 : 0 ≤ t := hs0.trans hst.le
      rw [abs_of_nonneg hs0, abs_of_nonneg ht0]; nlinarith
    · rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_neg hs0, abs_of_nonneg ht0]; nlinarith
      · rw [abs_of_neg hs0, abs_of_neg ht0]; nlinarith
  refine ⟨fun x => if x ∈ Xerr then 2 else φ (a x),
    fun y => if y ∈ Yerr then -2 else φ (b y), ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ,
    and_true, true_and, not_or]
  by_cases hx : x ∈ Xerr <;> by_cases hy : y ∈ Yerr
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceIte, not_true_eq_false, false_and, and_false, false_iff, not_lt]
    linarith [hφ_lt_one (b y)]
  · simp only [hx, hy, ↓reduceIte, not_true_eq_false, and_false, false_iff, not_lt]
    linarith [hφ_gt_neg_one (a x)]
  · simp only [hx, hy, ↓reduceIte, not_false_eq_true, and_true]
    exact hφ_strictMono.lt_iff_lt.symm

/-- A partial assignment `ρ ∈ {0, 1, *}^n`, where `none` represents `*`. -/
abbrev PartialAssign (n : ℕ) := Fin n → Option Bool

namespace PartialAssign

/-- The all-free partial assignment `*ⁿ`. -/
@[expose] def empty (n : ℕ) : PartialAssign n := fun _ => none

/-- The set of free coordinates `free ρ = ρ⁻¹(*)`. -/
@[expose] def free {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  univ.filter fun i => ρ i = none

/-- The set of fixed coordinates `fix ρ = [n] \ free ρ`. -/
@[expose] def fix {n : ℕ} (ρ : PartialAssign n) : Finset (Fin n) :=
  univ.filter fun i => (ρ i).isSome

/-- The width `|fix ρ|` of a partial assignment. -/
@[expose] def width {n : ℕ} (ρ : PartialAssign n) : ℕ :=
  (fix ρ).card

/-- Whether a total assignment `z : Fin n → Bool` is consistent with `ρ`. -/
@[expose] def Consistent {n : ℕ} (ρ : PartialAssign n) (z : Fin n → Bool) : Prop :=
  ∀ i b, ρ i = some b → z i = b

/-- The subcube `C_ρ⁻¹(1) = {z ∈ {0,1}^n | z consistent with ρ}`. -/
@[expose] def subcube {n : ℕ} (ρ : PartialAssign n) : Set (Fin n → Bool) :=
  {z | Consistent ρ z}

/-- Partial assignment `ρ₂` extends `ρ₁` if `ρ₂` agrees with `ρ₁` on every coordinate fixed by
`ρ₁`. -/
@[expose] def Extends {n : ℕ} (ρ₁ ρ₂ : PartialAssign n) : Prop :=
  ∀ i b, ρ₁ i = some b → ρ₂ i = some b

/-- Update `ρ` at coordinate `i` to `v : Option Bool`. -/
@[expose] def set {n : ℕ} (ρ : PartialAssign n) (i : Fin n) (v : Option Bool) :
    PartialAssign n :=
  Function.update ρ i v

@[simp] theorem mem_free {n : ℕ} (ρ : PartialAssign n) (i : Fin n) :
    i ∈ free ρ ↔ ρ i = none := by
  simp [free]

@[simp] theorem mem_fix {n : ℕ} (ρ : PartialAssign n) (i : Fin n) :
    i ∈ fix ρ ↔ (ρ i).isSome := by
  simp [fix]

theorem compl_fix {n : ℕ} (ρ : PartialAssign n) : (fix ρ)ᶜ = free ρ := by
  ext i
  cases h : ρ i <;> simp [fix, free, h]

theorem compl_free {n : ℕ} (ρ : PartialAssign n) : (free ρ)ᶜ = fix ρ := by
  rw [← compl_fix, compl_compl]

theorem disjoint_fix_free {n : ℕ} (ρ : PartialAssign n) : Disjoint (fix ρ) (free ρ) := by
  rw [← compl_fix]
  exact disjoint_compl_right

theorem width_le {n : ℕ} (ρ : PartialAssign n) : width ρ ≤ n := by
  simpa [width] using card_le_univ (fix ρ)

@[simp] theorem fix_empty (n : ℕ) : fix (empty n) = ∅ := by
  ext i; simp [fix, empty]

@[simp] theorem free_empty (n : ℕ) : free (empty n) = univ := by
  ext i; simp [free, empty]

@[simp] theorem width_empty (n : ℕ) : width (empty n) = 0 := by
  simp [width]

@[simp] theorem subcube_empty (n : ℕ) : subcube (empty n) = Set.univ := by
  ext z; simp [subcube, Consistent, empty]

/-- Every subcube `C_ρ⁻¹(1)` is nonempty. -/
theorem subcube_nonempty {n : ℕ} (ρ : PartialAssign n) : (subcube ρ).Nonempty := by
  refine ⟨fun i => (ρ i).getD false, ?_⟩
  intro i b h
  simp [h]

/-- `C_{ρ₂}⁻¹(1) ⊆ C_{ρ₁}⁻¹(1)` if and only if `ρ₂` extends `ρ₁`. -/
theorem subcube_subset_iff {n : ℕ} {ρ₁ ρ₂ : PartialAssign n} :
    subcube ρ₂ ⊆ subcube ρ₁ ↔ Extends ρ₁ ρ₂ := by
  constructor
  · intro h i b h1
    cases h2 : ρ₂ i with
    | some b' =>
      obtain ⟨z, hz⟩ := subcube_nonempty ρ₂
      have hb1 := h hz i b h1
      have hb2 := hz i b' h2
      rw [← hb2, hb1]
    | none =>
      let z : Fin n → Bool := fun j => if j = i then !b else (ρ₂ j).getD false
      have hz : z ∈ subcube ρ₂ := by
        intro j c hj
        by_cases hji : j = i
        · subst hji; rw [h2] at hj; cases hj
        · simp [z, hji, hj]
      have := h hz i b h1
      simp [z] at this
  · intro h z hz i b h1
    exact hz i b (h i b h1)

/-- Equality of subcubes implies equality of partial assignments. -/
theorem subcube_injective {n : ℕ} : Function.Injective (subcube (n := n)) := by
  intro ρ₁ ρ₂ h
  have h12 : Extends ρ₂ ρ₁ := subcube_subset_iff.mp h.subset
  have h21 : Extends ρ₁ ρ₂ := subcube_subset_iff.mp h.symm.subset
  funext i
  cases hi1 : ρ₁ i with
  | none =>
    cases hi2 : ρ₂ i with
    | none => rfl
    | some b => exact absurd (h12 i b hi2) (by rw [hi1]; simp)
  | some b => exact (h21 i b hi1).symm

/-- **Subcube binary covering dichotomy**: if `C_ρ ⊆ C_{ρ₁} ∪ C_{ρ₂}`, then either `C_ρ ⊆ C_{ρ₁}`,
or `C_ρ ⊆ C_{ρ₂}`, or there is a single coordinate `i ∈ free ρ` on which `ρ₁` and `ρ₂` take
opposite values and fix no other coordinates outside `fix ρ`. -/
theorem subcube_subset_union_subcube {n : ℕ} {ρ ρ₁ ρ₂ : PartialAssign n}
    (hcov : subcube ρ ⊆ subcube ρ₁ ∪ subcube ρ₂) :
    subcube ρ ⊆ subcube ρ₁ ∨ subcube ρ ⊆ subcube ρ₂ ∨
      ∃ (i : Fin n) (b : Bool), ρ i = none ∧
        ρ₁ i = some b ∧ ρ₂ i = some (!b) ∧
        (∀ j c, j ≠ i → ρ₁ j = some c → ρ j = some c) ∧
        (∀ j c, j ≠ i → ρ₂ j = some c → ρ j = some c) := by
  by_cases h1 : subcube ρ ⊆ subcube ρ₁
  · exact .inl h1
  by_cases h2 : subcube ρ ⊆ subcube ρ₂
  · exact .inr (.inl h2)
  right; right
  have hcomp1 : ∀ j c₁ c₂, ρ j = some c₁ → ρ₁ j = some c₂ → c₁ = c₂ := by
    intro j c₁ c₂ hj1 hj2
    by_contra hne
    apply h2
    intro z hz
    rcases hcov hz with hz1 | hz2
    · exact absurd ((hz j c₁ hj1).symm.trans (hz1 j c₂ hj2)) hne
    · exact hz2
  have hcomp2 : ∀ j c₁ c₂, ρ j = some c₁ → ρ₂ j = some c₂ → c₁ = c₂ := by
    intro j c₁ c₂ hj1 hj2
    by_contra hne
    apply h1
    intro z hz
    rcases hcov hz with hz1 | hz2
    · exact hz1
    · exact absurd ((hz j c₁ hj1).symm.trans (hz2 j c₂ hj2)) hne
  have hex : ∃ i b, ρ i = none ∧ ρ₁ i = some b ∧ ρ₂ i = some (!b) := by
    by_contra hno
    push Not at hno
    let z : Fin n → Bool := fun j =>
      match ρ j with
      | some c => c
      | none =>
        match ρ₁ j with
        | some c => !c
        | none =>
          match ρ₂ j with
          | some c => !c
          | none => false
    have hz : z ∈ subcube ρ := by
      intro j c hj; simp [z, hj]
    rcases hcov hz with hz1 | hz2
    · apply h1
      rw [subcube_subset_iff]
      intro j c hj1
      cases hj : ρ j with
      | some c' => rw [hcomp1 j c' c hj hj1]
      | none =>
        have := hz1 j c hj1
        simp [z, hj, hj1] at this
    · apply h2
      rw [subcube_subset_iff]
      intro j c hj2
      cases hj : ρ j with
      | some c' => rw [hcomp2 j c' c hj hj2]
      | none =>
        cases hj1 : ρ₁ j with
        | none =>
          have := hz2 j c hj2
          simp [z, hj, hj1, hj2] at this
        | some c₁ =>
          have hne := hno j c₁ hj hj1
          have hc : c₁ = c := by
            cases c₁ <;> cases c <;> simp_all
          subst hc
          have := hz2 j c₁ hj2
          simp [z, hj, hj1] at this
  obtain ⟨i, b, hi, hi1, hi2⟩ := hex
  refine ⟨i, b, hi, hi1, hi2, ?_, ?_⟩
  · intro j c hji hj1
    cases hj : ρ j with
    | some c' => rw [hcomp1 j c' c hj hj1]
    | none =>
      let z : Fin n → Bool := fun k =>
        if k = j then !c
        else if k = i then b
        else (ρ k).getD false
      have hz : z ∈ subcube ρ := by
        intro k d hk
        have hkj : k ≠ j := fun h => by subst h; rw [hj] at hk; cases hk
        have hki : k ≠ i := fun h => by subst h; rw [hi] at hk; cases hk
        simp [z, hkj, hki, hk]
      rcases hcov hz with hz1 | hz2
      · have := hz1 j c hj1; simp [z] at this
      · have := hz2 i (!b) hi2; simp [z, hji.symm] at this
  · intro j c hji hj2
    cases hj : ρ j with
    | some c' => rw [hcomp2 j c' c hj hj2]
    | none =>
      let z : Fin n → Bool := fun k =>
        if k = j then !c
        else if k = i then !b
        else (ρ k).getD false
      have hz : z ∈ subcube ρ := by
        intro k d hk
        have hkj : k ≠ j := fun h => by subst h; rw [hj] at hk; cases hk
        have hki : k ≠ i := fun h => by subst h; rw [hi] at hk; cases hk
        simp [z, hkj, hki, hk]
      rcases hcov hz with hz1 | hz2
      · have := hz1 i b hi1; simp [z, hji.symm] at this
      · have := hz2 j c hj2; simp [z] at this

end PartialAssign

/-- The family of feasible sets of width-`≤ w` conjunctions of literals over `{0, 1}^n`.
Includes `∅` (unsatisfiable conjunctions) and all subcubes `C_ρ⁻¹(1)` with `|fix ρ| ≤ w`. -/
@[expose] def ConjunctionsOfWidth (n w : ℕ) : Set (Set (Fin n → Bool)) :=
  {A | A = ∅ ∨ ∃ ρ : PartialAssign n, ρ.width ≤ w ∧ A = ρ.subcube}

/-- The family of all conjunctions of literals over `{0, 1}^n`. -/
@[expose] def Conjunctions (n : ℕ) : Set (Set (Fin n → Bool)) :=
  ConjunctionsOfWidth n n

theorem conjunctionsOfWidth_mono {n w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) :
    ConjunctionsOfWidth n w₁ ⊆ ConjunctionsOfWidth n w₂ := by
  rintro A (rfl | ⟨ρ, hρ, rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨ρ, hρ.trans hw, rfl⟩

theorem conjunctionsOfWidth_subset_conjunctions (n w : ℕ) :
    ConjunctionsOfWidth n w ⊆ Conjunctions n := by
  rintro A (rfl | ⟨ρ, _, rfl⟩)
  · exact .inl rfl
  · exact .inr ⟨ρ, ρ.width_le, rfl⟩

/-- Feasible set of a syntactic conjunction of literals `c : List (Literal (Fin n))`. -/
@[expose] def conjunctionSet {n : ℕ} (c : List (Literal (Fin n))) : Set (Fin n → Bool) :=
  {z | ∀ l ∈ c, Literal.eval z l = true}

/-- Width of a syntactic conjunction of literals: number of distinct literals. -/
@[expose] def conjunctionLitWidth {n : ℕ} (c : List (Literal (Fin n))) : ℕ :=
  c.toFinset.card

/-- The feasible set of any syntactic conjunction of width `≤ w` belongs to
`ConjunctionsOfWidth n w`. -/
theorem conjunctionSet_mem_conjunctionsOfWidth {n w : ℕ} (c : List (Literal (Fin n)))
    (hw : conjunctionLitWidth c ≤ w) :
    conjunctionSet c ∈ ConjunctionsOfWidth n w := by
  classical
  by_cases hcon : ∃ i : Fin n, (i, true) ∈ c ∧ (i, false) ∈ c
  · left
    ext z
    simp only [conjunctionSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨i, ht, hf⟩ := hcon
    have h1 := (Literal.eval_eq_true_iff z (i, true)).mp (hz _ ht)
    have h2 := (Literal.eval_eq_true_iff z (i, false)).mp (hz _ hf)
    exact Bool.noConfusion (h1.symm.trans h2)
  · right
    push Not at hcon
    let ρ : PartialAssign n := fun i =>
      if (i, true) ∈ c then some true
      else if (i, false) ∈ c then some false
      else none
    have hwidth : ρ.width ≤ conjunctionLitWidth c := by
      have hinj : Set.InjOn (fun i : Fin n => (i, (ρ i).getD false)) (ρ.fix : Set (Fin n)) :=
        fun i _ j _ h => (Prod.mk.inj h).1
      have hmaps : Set.MapsTo (fun i : Fin n => (i, (ρ i).getD false))
          (ρ.fix : Set (Fin n)) (c.toFinset : Set (Literal (Fin n))) := by
        intro i hi
        have hi' : (ρ i).isSome = true := (PartialAssign.mem_fix ρ i).mp hi
        simp only [SetLike.mem_coe, List.mem_toFinset]
        by_cases h1 : (i, true) ∈ c
        · simp [ρ, h1]
        · by_cases h2 : (i, false) ∈ c
          · simp [ρ, h1, h2]
          · simp [ρ, h1, h2] at hi'
      exact card_le_card_of_injOn _ hmaps hinj
    refine ⟨ρ, hwidth.trans hw, ?_⟩
    ext z
    simp only [conjunctionSet, PartialAssign.subcube, PartialAssign.Consistent, Set.mem_ofPred_eq]
    constructor
    · intro hz i b hρ
      dsimp only [ρ] at hρ
      split_ifs at hρ with h1 h2
      · cases hρ
        exact (Literal.eval_eq_true_iff z (i, true)).mp (hz _ h1)
      · cases hρ
        exact (Literal.eval_eq_true_iff z (i, false)).mp (hz _ h2)
    · intro hz ⟨i, b⟩ hl
      rw [Literal.eval_eq_true_iff]
      cases b
      · have hnt : (i, true) ∉ c := fun ht => hcon i ht hl
        exact hz i false (by simp [ρ, hnt, hl])
      · exact hz i true (by simp [ρ, hl])


/-! ### Top-down vs. bottom-up duality and variable bipartitions -/

/-- Complement family `G := {Aᶜ | A ∈ F}` pairing top-down `F`-DAGs with bottom-up
`G`-refutations. -/
@[expose] def dualFamily {I : Type*} (F : Set (Set I)) : Set (Set I) :=
  {A | Aᶜ ∈ F}

/-- Every `FDAG` has a valid output `o : O` at node `0`. -/
theorem FDAG.nonempty_output {I O : Type*} {F : Set (Set I)} {S : SearchProblem I O}
    (D : FDAG F S) : Nonempty O := by
  cases hk : D.kind ⟨0, D.size_pos⟩ with
  | leaf o => exact ⟨o⟩
  | internal l _ => exact Fin.elim0 l

/-- Convert a top-down `F`-DAG solving `cnfSearch F` into a bottom-up `dualFamily F`-refutation
of `F` of the exact same size. Any empty leaf is relabeled to a clause of `F`. -/
noncomputable def FDAG.toGRefutation {n : ℕ} {Ffam : Set (Set (Fin n → Bool))} {F : CNF (Fin n)}
    (D : FDAG Ffam (cnfSearch F)) : GRefutation (dualFamily Ffam) F := by
  classical
  have htot := D.isTotal (fun _ => false)
  let c₀ : Clause (Fin n) := htot.choose
  have hc₀ : c₀ ∈ F := htot.choose_spec.1
  exact {
    size := D.size
    root := D.root
    line := fun v => (D.feasible v)ᶜ
    mem_family := fun v => by
      change ((D.feasible v)ᶜ)ᶜ ∈ Ffam
      rw [compl_compl]
      exact D.mem_family v
    root_eq := by rw [D.root_eq, Set.compl_univ]
    kind := fun v => match D.kind v with
      | .leaf c => .leaf (if c ∈ F then c else c₀)
      | .internal l r => .internal l r
    internal_sound := fun v l r hk z hz => by
      cases hkv : D.kind v with
      | leaf c => simp [hkv] at hk
      | internal l' r' =>
        simp only [hkv, NodeKind.internal.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        intro hmem
        rcases D.internal_subset v l' r' hkv hmem with hl | hr
        · exact hz.1 hl
        · exact hz.2 hr
    leaf_sound := fun v c hk => by
      cases hkv : D.kind v with
      | internal _ _ => simp [hkv] at hk
      | leaf c' =>
        simp only [hkv, NodeKind.leaf.injEq] at hk
        subst hk
        have hleaf := D.leaf_subset v c' hkv
        by_cases hc' : c' ∈ F
        · simp only [hc', ↓reduceIte]
          refine ⟨trivial, fun z hz hmem => ?_⟩
          have hfalse := (hleaf hmem).2
          rw [hz] at hfalse
          cases hfalse
        · simp only [hc', ↓reduceIte]
          refine ⟨hc₀, fun z _ hmem => hc' (hleaf hmem).1⟩
  }

/-- Convert a bottom-up `G`-refutation of `F` into a top-down `dualFamily G`-DAG solving
`cnfSearch F` of the exact same size. -/
def GRefutation.toFDAG {n : ℕ} {G : Set (Set (Fin n → Bool))} {F : CNF (Fin n)}
    (R : GRefutation G F) : FDAG (dualFamily G) (cnfSearch F) where
  size := R.size
  root := R.root
  feasible v := (R.line v)ᶜ
  mem_family v := by
    change ((R.line v)ᶜ)ᶜ ∈ G
    rw [compl_compl]
    exact R.mem_family v
  root_eq := by rw [R.root_eq, Set.compl_empty]
  kind := R.kind
  internal_subset v l r hk z hz := by
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hl : z ∈ R.line ⟨l.val, l.isLt.trans v.isLt⟩ := by simpa using hnot.1
    have hr : z ∈ R.line ⟨r.val, r.isLt.trans v.isLt⟩ := by simpa using hnot.2
    exact hz (R.internal_sound v l r hk ⟨hl, hr⟩)
  leaf_subset v c hk z hz := by
    obtain ⟨hcF, hsub⟩ := R.leaf_sound v c hk
    refine ⟨hcF, ?_⟩
    cases hcz : c.eval z
    · rfl
    · exact absurd (hsub hcz) hz

/-! ### Variable bipartitions -/

/-- Reassemble a bipartitioned assignment `(x, y) ∈ {0, 1}^{n₁} × {0, 1}^{n₂}` along an
equivalence `e : Fin n₁ ⊕ Fin n₂ ≃ Fin n`. -/
@[expose] def bipartitionEquiv {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    ((Fin n₁ → Bool) × (Fin n₂ → Bool)) ≃ (Fin n → Bool) where
  toFun p i := (e.symm i).elim p.1 p.2
  invFun z := (fun i => z (e (.inl i)), fun j => z (e (.inr j)))
  left_inv p := by ext i <;> simp
  right_inv z := by
    funext i
    rcases h : e.symm i with a | b
    · have hi : e (.inl a) = i := by rw [← h, e.apply_symm_apply]
      dsimp only; rw [h]; simpa using congrArg z hi
    · have hi : e (.inr b) = i := by rw [← h, e.apply_symm_apply]
      dsimp only; rw [h]; simpa using congrArg z hi

/-- Two-party version `S'` of an `n`-bit search problem `S` under bipartition
`e : Fin n₁ ⊕ Fin n₂ ≃ Fin n`. -/
@[expose] def bipartitionSearch {n n₁ n₂ : ℕ} {O : Type*} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (S : SearchProblem (Fin n → Bool) O) :
    SearchProblem ((Fin n₁ → Bool) × (Fin n₂ → Bool)) O :=
  fun p o => S (bipartitionEquiv e p) o

theorem isTotal_bipartitionSearch {n n₁ n₂ : ℕ} {O : Type*} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {S : SearchProblem (Fin n → Bool) O} (hS : IsTotal S) :
    IsTotal (bipartitionSearch e S) :=
  fun p => hS (bipartitionEquiv e p)

/-- Pulling back any conjunction along a variable bipartition yields a combinatorial rectangle. -/
theorem conjunction_preimage_mem_rectangles {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {A : Set (Fin n → Bool)} (hA : A ∈ Conjunctions n) :
    (bipartitionEquiv e) ⁻¹' A ∈ Rectangles (Fin n₁ → Bool) (Fin n₂ → Bool) := by
  rcases hA with rfl | ⟨ρ, _, rfl⟩
  · exact ⟨∅, ∅, by simp⟩
  · refine ⟨{x | ∀ (i : Fin n₁) (b : Bool), ρ (e (.inl i)) = some b → x i = b},
      {y | ∀ (j : Fin n₂) (b : Bool), ρ (e (.inr j)) = some b → y j = b}, ?_⟩
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, PartialAssign.subcube, PartialAssign.Consistent, Set.mem_prod,
      Set.mem_ofPred_eq, bipartitionEquiv, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨fun i b hi => ?_, fun j b hj => ?_⟩
      · simpa using h (e (.inl i)) b hi
      · simpa using h (e (.inr j)) b hj
    · rintro ⟨hx, hy⟩ k b hk
      rcases h : e.symm k with i | j
      · have hk' : e (.inl i) = k := by rw [← h, e.apply_symm_apply]
        exact hx i b (hk'.symm ▸ hk)
      · have hk' : e (.inr j) = k := by rw [← h, e.apply_symm_apply]
        exact hy j b (hk'.symm ▸ hk)


/-! ### Resolution equivalence and Cutting Planes simulation -/

/-- The clause whose falsifying assignments form the subcube `ρ.subcube`:
`∨_{i ∈ fix ρ} (x_i ≠ ρ(i))`. -/
noncomputable def clauseOfPartialAssign {n : ℕ} (ρ : PartialAssign n) : Clause (Fin n) :=
  (ρ.fix.toList).map fun i => (i, !((ρ i).getD false))

theorem width_clauseOfPartialAssign {n : ℕ} (ρ : PartialAssign n) :
    (clauseOfPartialAssign ρ).width ≤ ρ.width := by
  calc (clauseOfPartialAssign ρ).width
      ≤ (clauseOfPartialAssign ρ).length := List.toFinset_card_le _
    _ = ρ.width := by simp [clauseOfPartialAssign, PartialAssign.width]

private theorem clause_eval_eq_false_iff {V : Type*} (z : V → Bool) (c : Clause V) :
    c.eval z = false ↔ ∀ l ∈ c, z l.1 = !l.2 := by
  rw [Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  push Not
  refine forall₂_congr fun l _ => ?_
  cases z l.1 <;> cases l.2 <;> decide

theorem eval_clauseOfPartialAssign_eq_false_iff {n : ℕ} (ρ : PartialAssign n)
    (z : Fin n → Bool) :
    (clauseOfPartialAssign ρ).eval z = false ↔ z ∈ ρ.subcube := by
  rw [clause_eval_eq_false_iff]
  simp only [clauseOfPartialAssign, List.mem_map, mem_toList, PartialAssign.mem_fix,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h i b hρi
    have h1 := h i (by simp [hρi])
    simpa [hρi] using h1
  · intro h i hi
    cases hρi : ρ i with
    | none => simp [hρi] at hi
    | some b =>
      have hzi := h i b hρi
      simp [hzi]

theorem mem_clauseOfPartialAssign_iff {n : ℕ} (ρ : PartialAssign n) (l : Literal (Fin n)) :
    l ∈ clauseOfPartialAssign ρ ↔ ρ l.1 = some (!l.2) := by
  simp only [clauseOfPartialAssign, List.mem_map, mem_toList, PartialAssign.mem_fix]
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases l with ⟨j, b⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, hb⟩
    cases hρi : ρ i with
    | none => simp [hρi] at hi
    | some c =>
      simp only [hρi, Option.getD_some] at hb
      have : c = !b := by cases c <;> cases b <;> simp_all
      simp [this]
  · intro h
    refine ⟨l.1, by simp [h], ?_⟩
    rcases l with ⟨j, b⟩
    simp [h]

/-- **Conjunction-DAGs ↔ Resolution (forward: Resolution proof → conjunction-DAG)**:
a Resolution refutation `ls` of `F` yields a conjunction-DAG of size `ls.length` and width
at most `w` (whenever every clause has width `≤ w`, or `n ≤ w`). -/
theorem exists_conjDAG_of_resolution {n w : ℕ} {F : CNF (Fin n)} {ls : List (Clause (Fin n))}
    (hproof : F.IsProof ls) (hnil : [] ∈ ls) (hwidth : ∀ c ∈ ls, c.width ≤ w ∨ n ≤ w) :
    ∃ D : FDAG (ConjunctionsOfWidth n w) (cnfSearch F), D.size = ls.length := by
  classical
  let rev := ls.reverse
  have hrev_len : rev.length = ls.length := List.length_reverse
  have hnil_rev : [] ∈ rev := List.mem_reverse.mpr hnil
  obtain ⟨i_root, hi_root⟩ := List.mem_iff_get.mp hnil_rev
  have hstep : ∀ (j : Fin rev.length),
      (rev.get j ∈ F) ∨
        ∃ (l r : Fin j.val) (v : Fin n),
          (v, true) ∈ rev.get ⟨l.val, l.isLt.trans j.isLt⟩ ∧
          (v, false) ∈ rev.get ⟨r.val, r.isLt.trans j.isLt⟩ ∧
          rev.get j = (rev.get ⟨l.val, l.isLt.trans j.isLt⟩).resolvent
            (rev.get ⟨r.val, r.isLt.trans j.isLt⟩) v := by
    suffices h : ∀ (M : List (Clause (Fin n))), F.IsProof M →
        ∀ (j : Fin M.reverse.length),
          (M.reverse.get j ∈ F) ∨
            ∃ (l r : Fin j.val) (v : Fin n),
              (v, true) ∈ M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩ ∧
              (v, false) ∈ M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩ ∧
              M.reverse.get j = (M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).resolvent
                (M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩) v from h ls hproof
    intro M hM
    induction hM with
    | nil => intro j; exact Fin.elim0 j
    | @mem M c _ hc ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · have hj_eq : (c :: M).reverse.get j = M.reverse.get ⟨j.val, hlast⟩ := by
          simp [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast]
        rw [hj_eq]
        rcases ih ⟨j.val, hlast⟩ with hF | ⟨l, r, v, hv1, hv2, hres⟩
        · exact .inl hF
        · right
          refine ⟨l, r, v, ?_, ?_, ?_⟩
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast)] using hv1
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (r.isLt.trans hlast)] using hv2
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast),
              List.getElem_append_left (r.isLt.trans hlast)] using hres
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (c :: M).reverse.get j = c := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        rw [hget]; exact .inl hc
    | @resolvent M c₁ c₂ v _ h1 h2 hv1 hv2 ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · have hj_eq : (c₁.resolvent c₂ v :: M).reverse.get j = M.reverse.get ⟨j.val, hlast⟩ := by
          simp [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast]
        rw [hj_eq]
        rcases ih ⟨j.val, hlast⟩ with hF | ⟨l, r, u, hu1, hu2, hres⟩
        · exact .inl hF
        · right
          refine ⟨l, r, u, ?_, ?_, ?_⟩
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast)] using hu1
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (r.isLt.trans hlast)] using hu2
          · simpa [List.reverse_cons, List.get_eq_getElem,
              List.getElem_append_left (l.isLt.trans hlast),
              List.getElem_append_left (r.isLt.trans hlast)] using hres
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (c₁.resolvent c₂ v :: M).reverse.get j = c₁.resolvent c₂ v := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr h1)
        obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr h2)
        have hi1_lt : i1.val < (c₁.resolvent c₂ v :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        have hi2_lt : i2.val < (c₁.resolvent c₂ v :: M).reverse.length :=
          (by omega : i2.val < j.val).trans j.isLt
        have heq1 : (c₁.resolvent c₂ v :: M).reverse.get ⟨i1.val, hi1_lt⟩ = c₁ := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        have heq2 : (c₁.resolvent c₂ v :: M).reverse.get ⟨i2.val, hi2_lt⟩ = c₂ := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i2.isLt]
          simpa [List.get_eq_getElem] using hi2
        right
        refine ⟨⟨i1.val, by omega⟩, ⟨i2.val, by omega⟩, v, ?_, ?_, ?_⟩
        · rw [heq1]; exact hv1
        · rw [heq2]; exact hv2
        · rw [hget, heq1, heq2]
  have hmem_conj (c : Clause (Fin n)) (hcw : c.width ≤ w ∨ n ≤ w) :
      {z : Fin n → Bool | c.eval z = false} ∈ ConjunctionsOfWidth n w := by
    let negc : List (Literal (Fin n)) := c.map fun l => (l.1, !l.2)
    have hset : conjunctionSet negc = {z | c.eval z = false} := by
      ext z
      simp only [conjunctionSet, negc, Set.mem_ofPred_eq, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, clause_eval_eq_false_iff, Literal.eval_eq_true_iff]
    rw [← hset]
    rcases hcw with hcw | hnw
    · have hwid : conjunctionLitWidth negc ≤ w := by
        have hsub : negc.toFinset = c.toFinset.image (fun l => (l.1, !l.2)) := by
          ext l; simp [negc]
        exact (hsub ▸ card_image_le).trans hcw
      exact conjunctionSet_mem_conjunctionsOfWidth negc hwid
    · exact conjunctionsOfWidth_mono hnw
        (conjunctionsOfWidth_subset_conjunctions n (conjunctionLitWidth negc)
          (conjunctionSet_mem_conjunctionsOfWidth negc le_rfl))
  let knd : (j : Fin rev.length) → NodeKind (Clause (Fin n)) j.val := fun j =>
    if hF : rev.get j ∈ F then .leaf (rev.get j)
    else
      let hex := (hstep j).resolve_left hF
      .internal hex.choose hex.choose_spec.choose
  refine ⟨{
    size := rev.length
    root := i_root
    feasible := fun j => {z | (rev.get j).eval z = false}
    mem_family := fun j => hmem_conj _ (hwidth _ (List.mem_reverse.mp (List.get_mem rev j)))
    root_eq := by rw [hi_root]; ext z; simp
    kind := knd
    internal_subset := fun j l r hk z hz => by
      by_cases hF : rev.get j ∈ F
      · simp only [knd, hF, ↓reduceDIte] at hk; cases hk
      · simp only [knd, hF, ↓reduceDIte, NodeKind.internal.injEq] at hk
        rcases hk with ⟨rfl, rfl⟩
        let hex := (hstep j).resolve_left hF
        let li : Fin rev.length := ⟨hex.choose.val, hex.choose.isLt.trans j.isLt⟩
        let ri : Fin rev.length :=
          ⟨hex.choose_spec.choose.val, hex.choose_spec.choose.isLt.trans j.isLt⟩
        obtain ⟨v, _, _, hres⟩ := hex.choose_spec.choose_spec
        rw [Set.mem_ofPred_eq, hres] at hz
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        have h1 : (rev.get li).eval z = true := by
          cases he : (rev.get li).eval z
          · exact absurd he hnot.1
          · rfl
        have h2 : (rev.get ri).eval z = true := by
          cases he : (rev.get ri).eval z
          · exact absurd he hnot.2
          · rfl
        have h3 := Clause.eval_resolvent v h1 h2
        rw [hz] at h3; cases h3
    leaf_subset := fun j c hk z hz => by
      by_cases hF : rev.get j ∈ F
      · simp only [knd, hF, ↓reduceDIte, NodeKind.leaf.injEq] at hk
        subst hk; exact ⟨hF, hz⟩
      · simp only [knd, hF, ↓reduceDIte] at hk; cases hk
  }, hrev_len⟩

/-- **Conjunction-DAGs ↔ Resolution (backward: conjunction-DAG → Resolution refutation)**:
a width-`w` conjunction-DAG `D` solving `cnfSearch F` yields a Resolution refutation of `F` of
size at most `D.size` and width at most `w`. -/
theorem exists_resolution_of_conjDAG {n w : ℕ} {F : CNF (Fin n)}
    (D : FDAG (ConjunctionsOfWidth n w) (cnfSearch F)) :
    ∃ ls : List (Clause (Fin n)),
      F.IsProof ls ∧ [] ∈ ls ∧ ls.length ≤ D.size ∧ ∀ c ∈ ls, c.width ≤ w := by
  classical
  have hbuild : ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ ls : List (Clause (Fin n)),
        F.IsProof ls ∧ ls.length ≤ t ∧ (∀ c ∈ ls, c.width ≤ w) ∧
        ∀ (v : Fin D.size), v.val < t → ∀ (ρ : PartialAssign n),
          ρ.width ≤ w → D.feasible v = ρ.subcube →
          ∃ c ∈ ls, ∀ l ∈ c, l ∈ clauseOfPartialAssign ρ := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨[], .nil, le_rfl, by simp, fun _ hv => absurd hv (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨ls, hproof, hlen, hwid, hhas⟩ := ih (Nat.le_of_succ_le ht)
      let v : Fin D.size := ⟨t, ht⟩
      rcases D.mem_family v with hv_emp | ⟨ρv, hwv, hfeas_v⟩
      · refine ⟨ls, hproof, hlen.trans (Nat.le_succ t), hwid, fun v' hv' ρ hρ hfv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hlt | heq
        · exact hhas v' hlt ρ hρ hfv
        · have hv_eq : v' = v := Fin.ext heq; subst hv_eq
          rw [hv_emp] at hfv
          obtain ⟨z, hz⟩ := ρ.subcube_nonempty
          rw [← hfv] at hz; exact hz.elim
      · have hstep : ∃ ls' : List (Clause (Fin n)),
            F.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧ (∀ c ∈ ls, c ∈ ls') ∧
            (∀ c ∈ ls', c.width ≤ w) ∧
            ∃ c ∈ ls', ∀ l ∈ c, l ∈ clauseOfPartialAssign ρv := by
          cases hkv : D.kind v with
          | leaf Dcl =>
            have hleaf := D.leaf_subset v Dcl hkv
            rw [hfeas_v] at hleaf
            obtain ⟨z₀, hz₀⟩ := ρv.subcube_nonempty
            have hDclF : Dcl ∈ F := (hleaf hz₀).1
            have hsub : ∀ l ∈ Dcl, l ∈ clauseOfPartialAssign ρv := by
              rintro ⟨i, b⟩ hl
              rw [mem_clauseOfPartialAssign_iff]
              by_contra hne
              let z : Fin n → Bool := fun j => if j = i then b else (ρv j).getD false
              have hz : z ∈ ρv.subcube := by
                intro j c hj
                by_cases hji : j = i
                · subst hji
                  have hcb : c = b := by cases c <;> cases b <;> simp_all
                  simp [z, hcb]
                · simp [z, hji, hj]
              have htrue : Dcl.eval z = true :=
                (Clause.eval_eq_true_iff z Dcl).mpr ⟨(i, b), hl, by simp [z]⟩
              have hfalse := (hleaf hz).2
              rw [htrue] at hfalse; cases hfalse
            have hDcl_w : Dcl.width ≤ w :=
              (Clause.width_le_width hsub).trans ((width_clauseOfPartialAssign ρv).trans hwv)
            refine ⟨Dcl :: ls, hproof.mem hDclF, by simp, fun c hc => List.mem_cons_of_mem _ hc,
              List.forall_mem_cons.mpr ⟨hDcl_w, hwid⟩, ⟨Dcl, List.mem_cons_self, hsub⟩⟩
          | internal l r =>
            let lv : Fin D.size := ⟨l.val, l.isLt.trans v.isLt⟩
            let rv : Fin D.size := ⟨r.val, r.isLt.trans v.isLt⟩
            have hcov := D.internal_subset v l r hkv
            rw [hfeas_v] at hcov
            have hweak (cv : Fin D.size) (hcv : cv.val < t) (ρc : PartialAssign n)
                (hwc : ρc.width ≤ w) (hfc : D.feasible cv = ρc.subcube)
                (hsub_c : ρv.subcube ⊆ ρc.subcube) :
                ∃ ls' : List (Clause (Fin n)),
                  F.IsProof ls' ∧ ls'.length ≤ ls.length + 1 ∧ (∀ c ∈ ls, c ∈ ls') ∧
                  (∀ c ∈ ls', c.width ≤ w) ∧
                  ∃ c ∈ ls', ∀ l ∈ c, l ∈ clauseOfPartialAssign ρv := by
              obtain ⟨c, hc, hcsub⟩ := hhas cv hcv ρc hwc hfc
              have hext : PartialAssign.Extends ρc ρv :=
                PartialAssign.subcube_subset_iff.mp hsub_c
              refine ⟨ls, hproof, Nat.le_succ _, fun _ h => h, hwid, ⟨c, hc, fun lit hlit => ?_⟩⟩
              rw [mem_clauseOfPartialAssign_iff]
              exact hext _ _ ((mem_clauseOfPartialAssign_iff ρc lit).mp (hcsub lit hlit))
            rcases D.mem_family lv with hle | ⟨ρl, hwl, hfl⟩
            · rw [hle, Set.empty_union] at hcov
              rcases D.mem_family rv with hre | ⟨ρr, hwr, hfr⟩
              · rw [hre] at hcov
                obtain ⟨z, hz⟩ := ρv.subcube_nonempty
                exact False.elim (hcov hz)
              · exact hweak rv r.isLt ρr hwr hfr (hfr ▸ hcov)
            · rcases D.mem_family rv with hre | ⟨ρr, hwr, hfr⟩
              · rw [hre, Set.union_empty] at hcov
                exact hweak lv l.isLt ρl hwl hfl (hfl ▸ hcov)
              · rw [hfl, hfr] at hcov
                rcases PartialAssign.subcube_subset_union_subcube hcov with h1 | h2 |
                    ⟨i, b, hi, hi1, hi2, hall1, hall2⟩
                · exact hweak lv l.isLt ρl hwl hfl h1
                · exact hweak rv r.isLt ρr hwr hfr h2
                · obtain ⟨cl, hcl, hcl_sub⟩ := hhas lv l.isLt ρl hwl hfl
                  obtain ⟨cr, hcr, hcr_sub⟩ := hhas rv r.isLt ρr hwr hfr
                  have hcl_or : ∀ lit ∈ cl, lit ∈ clauseOfPartialAssign ρv ∨ lit = (i, !b) := by
                    intro lit hlit
                    have hm := (mem_clauseOfPartialAssign_iff ρl lit).mp (hcl_sub lit hlit)
                    by_cases hji : lit.1 = i
                    · right
                      rcases lit with ⟨j, c⟩; simp only at hji; subst hji
                      rw [hi1] at hm
                      have hc : c = !b := by cases b <;> cases c <;> simp_all
                      simp [hc]
                    · left; rw [mem_clauseOfPartialAssign_iff]; exact hall1 lit.1 (!lit.2) hji hm
                  have hcr_or : ∀ lit ∈ cr, lit ∈ clauseOfPartialAssign ρv ∨ lit = (i, b) := by
                    intro lit hlit
                    have hm := (mem_clauseOfPartialAssign_iff ρr lit).mp (hcr_sub lit hlit)
                    by_cases hji : lit.1 = i
                    · right
                      rcases lit with ⟨j, c⟩; simp only at hji; subst hji
                      rw [hi2] at hm
                      have hc : c = b := by cases b <;> cases c <;> simp_all
                      simp [hc]
                    · left; rw [mem_clauseOfPartialAssign_iff]; exact hall2 lit.1 (!lit.2) hji hm
                  by_cases hmem_l : (i, !b) ∈ cl
                  · by_cases hmem_r : (i, b) ∈ cr
                    · cases b with
                      | false =>
                        have hres_sub : ∀ lit ∈ cl.resolvent cr i,
                          lit ∈ clauseOfPartialAssign ρv := by
                          intro lit hlit
                          rcases Clause.mem_resolvent.mp hlit with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
                          · exact (hcl_or lit hl1).resolve_right (by simpa using hne1)
                          · exact (hcr_or lit hl2).resolve_right (by simpa using hne2)
                        have hres_w : (cl.resolvent cr i).width ≤ w :=
                          (Clause.width_le_width hres_sub).trans
                            ((width_clauseOfPartialAssign ρv).trans hwv)
                        refine ⟨cl.resolvent cr i :: ls,
                          hproof.resolvent i hcl hcr (by simpa using hmem_l) hmem_r, by simp,
                          fun c hc => List.mem_cons_of_mem _ hc,
                          List.forall_mem_cons.mpr ⟨hres_w, hwid⟩,
                          ⟨cl.resolvent cr i, List.mem_cons_self, hres_sub⟩⟩
                      | true =>
                        have hres_sub : ∀ lit ∈ cr.resolvent cl i,
                          lit ∈ clauseOfPartialAssign ρv := by
                          intro lit hlit
                          rcases Clause.mem_resolvent.mp hlit with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
                          · exact (hcr_or lit hl1).resolve_right (by simpa using hne1)
                          · exact (hcl_or lit hl2).resolve_right (by simpa using hne2)
                        have hres_w : (cr.resolvent cl i).width ≤ w :=
                          (Clause.width_le_width hres_sub).trans
                            ((width_clauseOfPartialAssign ρv).trans hwv)
                        refine ⟨cr.resolvent cl i :: ls,
                          hproof.resolvent i hcr hcl hmem_r (by simpa using hmem_l), by simp,
                          fun c hc => List.mem_cons_of_mem _ hc,
                          List.forall_mem_cons.mpr ⟨hres_w, hwid⟩,
                          ⟨cr.resolvent cl i, List.mem_cons_self, hres_sub⟩⟩
                    · refine ⟨ls, hproof, Nat.le_succ _, fun _ h => h, hwid,
                        ⟨cr, hcr, fun lit hlit => (hcr_or lit hlit).resolve_right
                          fun h => hmem_r (h ▸ hlit)⟩⟩
                  · refine ⟨ls, hproof, Nat.le_succ _, fun _ h => h, hwid,
                      ⟨cl, hcl, fun lit hlit => (hcl_or lit hlit).resolve_right
                        fun h => hmem_l (h ▸ hlit)⟩⟩
        obtain ⟨ls', hproof', hlen', hsub_ls, hwid', ⟨cv, hcv_mem, hcv_sub⟩⟩ := hstep
        refine ⟨ls', hproof', by omega, hwid', fun v' hv' ρ hρ hfv => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hlt | heq
        · obtain ⟨c, hc, hcsub⟩ := hhas v' hlt ρ hρ hfv
          exact ⟨c, hsub_ls c hc, hcsub⟩
        · have hv_eq : v' = v := Fin.ext heq; subst hv_eq
          have hρeq : ρ = ρv := PartialAssign.subcube_injective (hfv.symm.trans hfeas_v)
          subst hρeq
          exact ⟨cv, hcv_mem, hcv_sub⟩
  obtain ⟨ls, hproof, hlen, hwid, hhas⟩ := hbuild D.size le_rfl
  obtain ⟨c_root, hc_root, hsub_root⟩ := hhas D.root D.root.isLt (PartialAssign.empty n) (by simp)
    (by rw [D.root_eq, PartialAssign.subcube_empty])
  have hc_nil : c_root = [] := by
    cases c_root with
    | nil => rfl
    | cons l tl =>
      have hl := hsub_root l List.mem_cons_self
      simp [clauseOfPartialAssign] at hl
  subst hc_nil
  exact ⟨ls, hproof, hc_root, hlen, hwid⟩

/-- **Exact equivalence of Resolution width and conjunction-DAG width**:
`F` has a Resolution refutation of width `≤ w` iff `cnfSearch F` has a width-`w` conjunction-DAG. -/
theorem refutableInWidth_iff_exists_conjDAG {n w : ℕ} {F : CNF (Fin n)} :
    F.RefutableInWidth w ↔ Nonempty (FDAG (ConjunctionsOfWidth n w) (cnfSearch F)) := by
  constructor
  · rintro ⟨ls, hproof, hnil, hwid⟩
    obtain ⟨D, _⟩ := exists_conjDAG_of_resolution hproof hnil fun c hc => .inl (hwid c hc)
    exact ⟨D⟩
  · rintro ⟨D⟩
    obtain ⟨ls, hproof, hnil, _, hwid⟩ := exists_resolution_of_conjDAG D
    exact ⟨ls, hproof, hnil, hwid⟩

/-- **Exact equivalence of Resolution size and conjunction-DAG size**:
`F` has a Resolution refutation of size `≤ s` iff `cnfSearch F` has a conjunction-DAG
of size `≤ s`. -/
theorem refutableInSize_iff_exists_conjDAG {n s : ℕ} {F : CNF (Fin n)} :
    F.RefutableInSize s ↔ ∃ D : FDAG (Conjunctions n) (cnfSearch F), D.size ≤ s := by
  constructor
  · rintro ⟨ls, hproof, hnil, hlen⟩
    obtain ⟨D, hDsize⟩ := exists_conjDAG_of_resolution (w := n) hproof hnil fun _ _ => .inr le_rfl
    exact ⟨D, hDsize.le.trans hlen⟩
  · rintro ⟨D, hDsize⟩
    obtain ⟨ls, hproof, hnil, hlen, _⟩ := exists_resolution_of_conjDAG D
    exact ⟨ls, hproof, hnil, hlen.trans hDsize⟩

/-! ### Linear-threshold DAGs and Cutting Planes simulation -/

/-- The family `L` of linear threshold functions on `{0, 1}^n`: sets of the form
`{z | ∑ i, a i * z_i > b}`. -/
@[expose] def LinearThreshold (n : ℕ) : Set (Set (Fin n → Bool)) :=
  {A | ∃ (a : Fin n → ℝ) (b : ℝ), A = {z | b < ∑ i : Fin n, a i * (if z i then 1 else 0)}}

/-- Pulling back any linear threshold set along a variable bipartition yields a combinatorial
triangle. -/
theorem linearThreshold_preimage_mem_triangles {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {A : Set (Fin n → Bool)} (hA : A ∈ LinearThreshold n) :
    (bipartitionEquiv e) ⁻¹' A ∈ Triangles (Fin n₁ → Bool) (Fin n₂ → Bool) := by
  rcases hA with ⟨a, b, rfl⟩
  refine ⟨fun x => b - ∑ i : Fin n₁, a (e (.inl i)) * (if x i then 1 else 0),
    fun y => ∑ j : Fin n₂, a (e (.inr j)) * (if y j then 1 else 0), ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hsum :
      ∑ k : Fin n, a k * (if bipartitionEquiv e (x, y) k then (1 : ℝ) else 0) =
        (∑ i : Fin n₁, a (e (.inl i)) * (if x i then 1 else 0)) +
        (∑ j : Fin n₂, a (e (.inr j)) * (if y j then 1 else 0)) := by
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1 <;> refine sum_congr rfl fun _ _ => ?_ <;> simp [bipartitionEquiv]
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Any linear-threshold (`L`-)DAG of size `s` solving `S` yields a triangle-DAG of size `s`
solving `bipartitionSearch e S`. -/
def FDAG.ofLinearThreshold {n n₁ n₂ : ℕ} {O : Type*} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {S : SearchProblem (Fin n → Bool) O} (D : FDAG (LinearThreshold n) S) :
    FDAG (Triangles (Fin n₁ → Bool) (Fin n₂ → Bool)) (bipartitionSearch e S) :=
  D.comap (bipartitionEquiv e) id (fun _ hA => linearThreshold_preimage_mem_triangles e hA)
    (fun _ _ h => h)

/-- The negated satisfying set `{z | ¬ I.Holds z}` of an integer linear inequality
`I : Ineq (Fin n)` is a linear threshold function. -/
theorem not_holds_mem_linearThreshold {n : ℕ} (I : Ineq (Fin n)) :
    {z : Fin n → Bool | ¬ I.Holds z} ∈ LinearThreshold n := by
  refine ⟨fun i => - (I.coeff i : ℝ), - (I.bound : ℝ), ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq, Ineq.Holds, not_le]
  rw [Ineq.lhs_eq_sum]
  have hcast : (∑ v : Fin n, I.coeff v * (z v).toInt : ℤ) < I.bound ↔
      ((∑ v : Fin n, I.coeff v * (z v).toInt : ℤ) : ℝ) < (I.bound : ℝ) := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  have hsum : ∑ i : Fin n, -(I.coeff i : ℝ) * (if z i then (1 : ℝ) else 0) =
      -((∑ v : Fin n, I.coeff v * (z v).toInt : ℤ) : ℝ) := by
    push_cast
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    cases z v <;> simp
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- **Cutting Planes refutations → triangle-DAGs**: any Cutting Planes refutation
of `F.toIneqs` of size `≤ s` yields, for every variable bipartition `e : Fin n₁ ⊕ Fin n₂ ≃ Fin n`,
a triangle-DAG solving `bipartitionSearch e (cnfSearch F)` of size `≤ s`. -/
theorem exists_triDAG_of_cuttingPlanes {n n₁ n₂ s : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    {F : CNF (Fin n)} (hcp : CuttingPlanes.RefutableInSize F.toIneqs s) :
    ∃ D : FDAG (Triangles (Fin n₁ → Bool) (Fin n₂ → Bool)) (bipartitionSearch e (cnfSearch F)),
      D.size ≤ s := by
  classical
  have hunsat : ¬ F.Satisfiable := hcp.not_satisfiable
  obtain ⟨c₀, hc₀F, _⟩ := isTotal_cnfSearch hunsat (fun _ => false)
  obtain ⟨ls, hproof, hcontra, hlen⟩ := hcp
  let rev := ls.reverse
  have hrev_len : rev.length = ls.length := List.length_reverse
  obtain ⟨i_root, hi_root⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hcontra)
  have hkind_all : ∀ (M : List (Ineq (Fin n))), CuttingPlanes.IsProof F.toIneqs M →
      ∀ (j : Fin M.reverse.length),
        ∃ knd : NodeKind (Clause (Fin n)) j.val,
          (∀ l r, knd = .internal l r →
            {z | ¬ (M.reverse.get j).Holds z} ⊆
              {z | ¬ (M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).Holds z} ∪
              {z | ¬ (M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩).Holds z}) ∧
          (∀ cl, knd = .leaf cl →
            {z | ¬ (M.reverse.get j).Holds z} ⊆ {z | cnfSearch F z cl}) := by
    have hshift : ∀ (I : Ineq (Fin n)) (M : List (Ineq (Fin n)))
        (ih : ∀ j : Fin M.reverse.length,
          ∃ knd : NodeKind (Clause (Fin n)) j.val,
            (∀ l r, knd = .internal l r →
              {z | ¬ (M.reverse.get j).Holds z} ⊆
                {z | ¬ (M.reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).Holds z} ∪
                {z | ¬ (M.reverse.get ⟨r.val, r.isLt.trans j.isLt⟩).Holds z}) ∧
            (∀ cl, knd = .leaf cl →
              {z | ¬ (M.reverse.get j).Holds z} ⊆ {z | cnfSearch F z cl}))
        (j : Fin (I :: M).reverse.length) (hlast : j.val < M.reverse.length),
        ∃ knd : NodeKind (Clause (Fin n)) j.val,
          (∀ l r, knd = .internal l r →
            {z | ¬ ((I :: M).reverse.get j).Holds z} ⊆
              {z | ¬ ((I :: M).reverse.get ⟨l.val, l.isLt.trans j.isLt⟩).Holds z} ∪
              {z | ¬ ((I :: M).reverse.get ⟨r.val, r.isLt.trans j.isLt⟩).Holds z}) ∧
          (∀ cl, knd = .leaf cl →
            {z | ¬ ((I :: M).reverse.get j).Holds z} ⊆ {z | cnfSearch F z cl}) := by
      intro I M ih j hlast
      obtain ⟨knd, hint, hleaf⟩ := ih ⟨j.val, hlast⟩
      refine ⟨knd, fun l r hk => ?_, fun cl hk => ?_⟩
      · simpa [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast,
          List.getElem_append_left (l.isLt.trans hlast),
          List.getElem_append_left (r.isLt.trans hlast)] using hint l r hk
      · simpa [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left hlast]
          using hleaf cl hk
    intro M hM
    induction hM with
    | nil => intro j; exact Fin.elim0 j
    | @hyp M I _ hI ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift I M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (I :: M).reverse.get j = I := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨cl, hclF, hcleq⟩ := hI
        refine ⟨.leaf cl, ⟨fun _ _ h => (by cases h), fun cl' h => ?_⟩⟩
        cases h
        intro z hz
        rw [Set.mem_ofPred_eq, hget, ← hcleq, Clause.holds_toIneq_iff] at hz
        refine ⟨hclF, ?_⟩
        cases hcz : cl.eval z
        · rfl
        · exact absurd hcz hz
    | @nonneg M _ v ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (Ineq.nonneg v) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (Ineq.nonneg v :: M).reverse.get j = Ineq.nonneg v := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        refine ⟨.leaf c₀, ⟨fun _ _ h => (by cases h), fun _ h => ?_⟩⟩
        cases h
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        exact absurd (Ineq.holds_nonneg z v) hz
    | @leOne M _ v ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (Ineq.leOne v) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (Ineq.leOne v :: M).reverse.get j = Ineq.leOne v := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        refine ⟨.leaf c₀, ⟨fun _ _ h => (by cases h), fun _ h => ?_⟩⟩
        cases h
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        exact absurd (Ineq.holds_leOne z v) hz
    | @add M I J _ hI hJ ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (I + J) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : ((I + J) :: M).reverse.get j = I + J := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hI)
        obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hJ)
        have hi1_lt : i1.val < ((I + J) :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        have hi2_lt : i2.val < ((I + J) :: M).reverse.length :=
          (by omega : i2.val < j.val).trans j.isLt
        refine ⟨.internal ⟨i1.val, by omega⟩ ⟨i2.val, by omega⟩, ⟨fun l r hk => ?_,
          fun _ h => by cases h⟩⟩
        simp only [NodeKind.internal.injEq] at hk; rcases hk with ⟨rfl, rfl⟩
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        have h1 : ((I + J) :: M).reverse.get ⟨i1.val, hi1_lt⟩ = I := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        have h2 : ((I + J) :: M).reverse.get ⟨i2.val, hi2_lt⟩ = J := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i2.isLt]
          simpa [List.get_eq_getElem] using hi2
        rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1, h2]
        by_contra hnot; rw [not_or] at hnot
        exact hz ((not_not.mp hnot.1).add (not_not.mp hnot.2))
    | @smul M I _ c _ hI ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (c • I) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : ((c • I) :: M).reverse.get j = c • I := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hI)
        have hi1_lt : i1.val < ((c • I) :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        refine ⟨.internal ⟨i1.val, by omega⟩ ⟨i1.val, by omega⟩, ⟨fun l r hk => ?_,
          fun _ h => by cases h⟩⟩
        simp only [NodeKind.internal.injEq] at hk; rcases hk with ⟨rfl, rfl⟩
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        have h1 : ((c • I) :: M).reverse.get ⟨i1.val, hi1_lt⟩ = I := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        left; rw [Set.mem_ofPred_eq, h1]
        exact fun h => hz (h.nsmul c)
    | @div M I _ c _ hdvd hI ih =>
      intro j
      by_cases hlast : j.val < M.reverse.length
      · exact hshift (I.div c) M ih j hlast
      · have hjeq : j.val = M.reverse.length := by
          have := j.isLt
          simp only [List.length_reverse, List.length_cons] at this hlast ⊢
          omega
        have hget : (I.div c :: M).reverse.get j = I.div c := by
          simp [List.reverse_cons, List.get_eq_getElem, hjeq]
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp (List.mem_reverse.mpr hI)
        have hi1_lt : i1.val < (I.div c :: M).reverse.length :=
          (by omega : i1.val < j.val).trans j.isLt
        refine ⟨.internal ⟨i1.val, by omega⟩ ⟨i1.val, by omega⟩, ⟨fun l r hk => ?_,
          fun _ h => by cases h⟩⟩
        simp only [NodeKind.internal.injEq] at hk; rcases hk with ⟨rfl, rfl⟩
        intro z hz
        rw [Set.mem_ofPred_eq, hget] at hz
        have h1 : (I.div c :: M).reverse.get ⟨i1.val, hi1_lt⟩ = I := by
          simp only [List.reverse_cons, List.get_eq_getElem, List.getElem_append_left i1.isLt]
          simpa [List.get_eq_getElem] using hi1
        left; rw [Set.mem_ofPred_eq, h1]
        exact fun h => hz (h.div hdvd)
  have hkind_ex := hkind_all ls hproof
  let Dlin : FDAG (LinearThreshold n) (cnfSearch F) := {
    size := rev.length
    root := i_root
    feasible := fun j => {z | ¬ (rev.get j).Holds z}
    mem_family := fun j => not_holds_mem_linearThreshold (rev.get j)
    root_eq := by
      rw [hi_root]; ext z; simp [Ineq.not_holds_contra]
    kind := fun j => (hkind_ex j).choose
    internal_subset := fun j => (hkind_ex j).choose_spec.1
    leaf_subset := fun j => (hkind_ex j).choose_spec.2
  }
  exact ⟨Dlin.ofLinearThreshold e,
    by simpa [Dlin, FDAG.ofLinearThreshold, FDAG.comap, hrev_len] using hlen⟩


end CslibFrontier.Computability.Communication.FamilyDAG
