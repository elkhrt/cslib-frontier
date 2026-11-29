module

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Algorithms.Lean.Matroid.Intersection
import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Safe Linear Subspaces over `𝔽₂`, Closure, and Product-Uniform Satisfaction Bounds

This module develops block-structured linear systems over `𝔽₂ = ZMod 2` on product variable sets
`ι × α`, safety and closure of linear-form subspaces, the matroid-intersection characterization of
block-safe subspaces, affine solving over column-independent variables, and product-uniform
satisfaction probability bounds for dense block distributions.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResolutionLinear.LinearForm`, `LinearEq`, `LinearSystem`:
  linear forms, linear equations, and linear systems over `𝔽₂` with evaluation, satisfaction,
  form span, and rank.
* `CslibFrontier.Logics.Propositional.ResolutionLinear.blockSupportForm`,
  `blockSupportSubspace`, `zeroOutBlocks`, `subspaceSupportedIn`: block-level support and
  restriction operators on linear-form subspaces over `ι × α`.
* `CslibFrontier.Logics.Propositional.ResolutionLinear.IsSafeSubspace`, `subspaceDeficiency`,
  `closureSubspace`: block-safety (`dim(V_S) ≤ |S|` for every block set `S`), integer deficiency
  `dim(V_S) - |S|`, and the unique inclusion-minimal safe closure `Cl(V)`.
* `CslibFrontier.Logics.Propositional.ResolutionLinear.blockProductSet`,
  `blockProductUniformPMF`: Cartesian products of nonempty block subsets and their uniform PMF.

## Main results

* `CslibFrontier.Logics.Propositional.ResolutionLinear.subspaceDeficiency_supermodular`:
  supermodularity of the block deficiency function `φ_V(S) = dim(V_S) - |S|`.
* `CslibFrontier.Logics.Propositional.ResolutionLinear.closureSubspace_subset_of_isSafe`,
  `isSafeSubspace_map_zeroOutBlocks_closureSubspace`, and `eq_closureSubspace_of_minimal`:
  existence, safety, minimality, and uniqueness of the block closure `Cl(V)`.
* `CslibFrontier.Logics.Propositional.ResolutionLinear.safe_dimension_bound`:
  `|Cl(V)| + dim(V[\ Cl(V)]) ≤ dim(V)`.
* `CslibFrontier.Logics.Propositional.ResolutionLinear.isSafeSubspace_iff_col_indep`: a subspace
  `V` over `ι × α` is block-safe iff there exists a set of `dim(V)` variables from pairwise
  distinct blocks whose coefficient columns are linearly independent over `𝔽₂` (proved via
  matroid intersection).
* `CslibFrontier.Logics.Propositional.ResolutionLinear.exists_affine_solve_of_col_indep`:
  expressing a column-independent set of size `rank(Ψ)` as affine functions of the remaining
  variables to satisfy any satisfiable linear system `Ψ`.
* `CslibFrontier.Logics.Propositional.ResolutionLinear.rank_probability_le_three_fourths_pow`:
  for block subsets `A_i ⊆ (α → ZMod 2)` with `|A_i| ≥ (2/3) * 2^|α|`, an independent uniform
  sample satisfies a rank-`r` linear system over `𝔽₂` with probability at most `(3/4)^r`.
-/

public section

noncomputable section

namespace CslibFrontier.Logics.Propositional.ResolutionLinear

open scoped BigOperators

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Linear Forms, Equations, Systems, and Rank over `𝔽₂` -/

section LinearSystems

variable {V : Type*}

/-- A linear form over `𝔽₂ = ZMod 2` on variables `V`. -/
abbrev LinearForm (V : Type*) := V → ZMod 2

/-- Evaluate a linear form `f` at `x : V → ZMod 2`. -/
def LinearForm.eval [Fintype V] (f : LinearForm V) (x : V → ZMod 2) : ZMod 2 :=
  ∑ v : V, f v * x v

/-- Explicit sum formula for `LinearForm.eval`. -/
theorem LinearForm.eval_eq_sum [Fintype V] (f : LinearForm V) (x : V → ZMod 2) :
    f.eval x = ∑ v : V, f v * x v := by rfl

/-- `LinearForm.eval` is additive in the linear form. -/
theorem LinearForm.eval_add [Fintype V] (f g : LinearForm V) (x : V → ZMod 2) :
    (f + g).eval x = f.eval x + g.eval x := by
  simp only [LinearForm.eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `LinearForm.eval` is homogeneous in the linear form. -/
theorem LinearForm.eval_smul [Fintype V] (c : ZMod 2) (f : LinearForm V) (x : V → ZMod 2) :
    (c • f).eval x = c * f.eval x := by
  simp only [LinearForm.eval, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A linear equation `f(x) = a` over `𝔽₂`. -/
abbrev LinearEq (V : Type*) := LinearForm V × ZMod 2

/-- Satisfaction of a linear equation `f(x) = a`. -/
def LinearEq.Holds [Fintype V] (eq : LinearEq V) (x : V → ZMod 2) : Prop :=
  eq.1.eval x = eq.2

/-- A linear system `⋀_i (f_i(x) = a_i)` over `𝔽₂`. -/
abbrev LinearSystem (V : Type*) := List (LinearEq V)

/-- Satisfaction of a linear system: every equation in the list holds. -/
def LinearSystem.Holds [Fintype V] (Ψ : LinearSystem V) (x : V → ZMod 2) : Prop :=
  ∀ eq ∈ Ψ, eq.Holds x

/-- Semantic characterization of `LinearSystem.Holds`. -/
theorem LinearSystem.holds_iff [Fintype V] (Ψ : LinearSystem V) (x : V → ZMod 2) :
    Ψ.Holds x ↔ ∀ eq ∈ Ψ, eq.1.eval x = eq.2 := by rfl

/-- Solution set `{x | Ψ.Holds x}` of a linear system `Ψ`. -/
@[expose]
def LinearSystem.solSet [Fintype V] (Ψ : LinearSystem V) : Set (V → ZMod 2) :=
  {x | Ψ.Holds x}

/-- The `𝔽₂`-linear span of the linear forms appearing in a linear system `Ψ`. -/
def LinearSystem.formSpan (Ψ : LinearSystem V) : Submodule (ZMod 2) (LinearForm V) :=
  Submodule.span (ZMod 2) (Prod.fst '' {eq : LinearEq V | eq ∈ Ψ})

/-- The rank of a linear system `Ψ`: the `𝔽₂`-dimension of its span of linear forms. -/
def LinearSystem.rank (Ψ : LinearSystem V) : ℕ :=
  Module.finrank (ZMod 2) Ψ.formSpan

theorem LinearSystem.rank_eq_finrank (Ψ : LinearSystem V) :
    Ψ.rank = Module.finrank (ZMod 2) Ψ.formSpan := by rfl

theorem LinearSystem.formSpan_map (f : LinearForm V →ₗ[ZMod 2] LinearForm V)
    (c : LinearEq V → ZMod 2) (Ψ : LinearSystem V) :
    LinearSystem.formSpan (Ψ.map fun eq : LinearEq V ↦ ((f eq.1, c eq) : LinearEq V)) =
      Ψ.formSpan.map f := by
  simp only [LinearSystem.formSpan, Submodule.map_span]
  congr 1
  ext g
  simp

/-- Evaluating a linear form at `x` is a linear functional on `LinearForm V`. -/
def LinearForm.evalLinear [Fintype V] (x : V → ZMod 2) : LinearForm V →ₗ[ZMod 2] ZMod 2 where
  toFun f := f.eval x
  map_add' f g := LinearForm.eval_add f g x
  map_smul' c f := by
    simpa [RingHom.id_apply] using LinearForm.eval_smul c f x

@[simp]
theorem LinearForm.evalLinear_apply [Fintype V] (x : V → ZMod 2) (f : LinearForm V) :
    LinearForm.evalLinear x f = f.eval x := by rfl

/-- If `x₀` satisfies `Ψ`, then `x` satisfies `Ψ` iff `f.eval x = f.eval x₀` for all
`f ∈ Ψ.formSpan`. -/
theorem LinearSystem.holds_iff_eq_on_formSpan [Fintype V] {Ψ : LinearSystem V}
    {x₀ : V → ZMod 2} (hx₀ : Ψ.Holds x₀) (x : V → ZMod 2) :
    Ψ.Holds x ↔ ∀ f ∈ Ψ.formSpan, f.eval x = f.eval x₀ := by
  rw [LinearSystem.holds_iff] at hx₀ ⊢
  constructor
  · intro hx f hf
    have hsub :
        Ψ.formSpan ≤ LinearMap.ker (LinearForm.evalLinear x - LinearForm.evalLinear x₀) := by
      rw [LinearSystem.formSpan, Submodule.span_le]
      rintro g ⟨eq, heq, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
        LinearForm.evalLinear_apply, sub_eq_zero]
      exact (hx eq heq).trans (hx₀ eq heq).symm
    have hker := hsub hf
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearForm.evalLinear_apply,
      sub_eq_zero] at hker
    exact hker
  · intro h eq heq
    have hmem : eq.1 ∈ Ψ.formSpan := Submodule.subset_span ⟨eq, heq, rfl⟩
    exact (h eq.1 hmem).trans (hx₀ eq heq)

end LinearSystems

/-! ### Block-Structured Subspaces, Safety, and Closure -/

section SafeSubspaces

/-- The set of blocks on which a linear form `f : ι × α → ZMod 2` has a nonzero coefficient. -/
def blockSupportForm {ι α : Type*} [Fintype ι] (f : LinearForm (ι × α)) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ a : α, f (i, a) ≠ 0

theorem mem_blockSupportForm_iff {ι α : Type*} [Fintype ι] {f : LinearForm (ι × α)} {i : ι} :
    i ∈ blockSupportForm f ↔ ∃ a : α, f (i, a) ≠ 0 := by
  classical
  simp [blockSupportForm]

/-- The set of blocks appearing in at least one linear form of a subspace `V`. -/
def blockSupportSubspace {ι α : Type*} [Fintype ι]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ f ∈ V, ∃ a : α, f (i, a) ≠ 0

theorem mem_blockSupportSubspace_iff {ι α : Type*} [Fintype ι]
    {V : Submodule (ZMod 2) (LinearForm (ι × α))} {i : ι} :
    i ∈ blockSupportSubspace V ↔ ∃ f ∈ V, ∃ a : α, f (i, a) ≠ 0 := by
  classical
  simp [blockSupportSubspace]

/-- Linear map zeroing out all variables belonging to blocks in `S`. -/
def zeroOutBlocks {ι α : Type*} (S : Finset ι) :
    LinearForm (ι × α) →ₗ[ZMod 2] LinearForm (ι × α) := by
  classical
  exact
    { toFun := fun f p ↦ if p.1 ∈ S then 0 else f p
      map_add' := fun f g ↦ by
        funext p
        by_cases hp : p.1 ∈ S <;> simp [hp]
      map_smul' := fun c f ↦ by
        funext p
        by_cases hp : p.1 ∈ S <;> simp [hp] }

theorem zeroOutBlocks_apply {ι α : Type*} [DecidableEq ι] (S : Finset ι)
    (f : LinearForm (ι × α)) (p : ι × α) :
    zeroOutBlocks S f p = if p.1 ∈ S then 0 else f p := by
  by_cases hp : p.1 ∈ S <;> simp [zeroOutBlocks, hp]

theorem mem_ker_zeroOutBlocks_iff {ι α : Type*} {S : Finset ι} {f : LinearForm (ι × α)} :
    f ∈ LinearMap.ker (zeroOutBlocks (α := α) S) ↔ ∀ i ∉ S, ∀ a : α, f (i, a) = 0 := by
  classical
  simp only [LinearMap.mem_ker, funext_iff, Prod.forall, zeroOutBlocks_apply, Pi.zero_apply]
  constructor
  · intro h i hi a
    have := h i a
    simpa [hi] using this
  · intro h i a
    by_cases hi : i ∈ S <;> simp [hi, h]

/-- The subspace `V_S = {f ∈ V | blockSupport(f) ⊆ S}` of forms in `V` supported inside `S`. -/
def subspaceSupportedIn {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α)))
    (S : Finset ι) : Submodule (ZMod 2) (LinearForm (ι × α)) :=
  V ⊓ LinearMap.ker (zeroOutBlocks (α := α) S)

theorem mem_subspaceSupportedIn_iff {ι α : Type*} {V : Submodule (ZMod 2) (LinearForm (ι × α))}
    {S : Finset ι} {f : LinearForm (ι × α)} :
    f ∈ subspaceSupportedIn V S ↔ f ∈ V ∧ ∀ i ∉ S, ∀ a : α, f (i, a) = 0 := by
  rw [subspaceSupportedIn, Submodule.mem_inf, mem_ker_zeroOutBlocks_iff]

theorem subspaceSupportedIn_le {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α)))
    (S : Finset ι) : subspaceSupportedIn V S ≤ V :=
  inf_le_left

theorem subspaceSupportedIn_empty {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    subspaceSupportedIn V ∅ = ⊥ := by
  ext f
  simp only [mem_subspaceSupportedIn_iff, Finset.notMem_empty, not_false_eq_true, forall_const,
    Submodule.mem_bot, funext_iff, Prod.forall, Pi.zero_apply]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by convert V.zero_mem; ext ⟨i, a⟩; exact h i a, h⟩⟩

theorem subspaceSupportedIn_inf {ι α : Type*} [DecidableEq ι]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) (S T : Finset ι) :
    subspaceSupportedIn V S ⊓ subspaceSupportedIn V T = subspaceSupportedIn V (S ∩ T) := by
  ext f
  simp only [Submodule.mem_inf, mem_subspaceSupportedIn_iff, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨⟨hfV, hS⟩, ⟨_, hT⟩⟩
    exact ⟨hfV, fun i hi a ↦ hi.elim (fun h ↦ hS i h a) (fun h ↦ hT i h a)⟩
  · rintro ⟨hfV, hST⟩
    exact ⟨⟨hfV, fun i hi a ↦ hST i (Or.inl hi) a⟩, ⟨hfV, fun i hi a ↦ hST i (Or.inr hi) a⟩⟩

theorem subspaceSupportedIn_sup_le {ι α : Type*} [DecidableEq ι]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) (S T : Finset ι) :
    subspaceSupportedIn V S ⊔ subspaceSupportedIn V T ≤ subspaceSupportedIn V (S ∪ T) := by
  refine sup_le ?_ ?_
  · intro f hf
    rw [mem_subspaceSupportedIn_iff] at hf ⊢
    exact ⟨hf.1, fun i hi a ↦ hf.2 i (fun h ↦ hi (Finset.mem_union_left _ h)) a⟩
  · intro f hf
    rw [mem_subspaceSupportedIn_iff] at hf ⊢
    exact ⟨hf.1, fun i hi a ↦ hf.2 i (fun h ↦ hi (Finset.mem_union_right _ h)) a⟩

/-- Rank-nullity for zeroing out block set `S`: `dim(V[\ S]) + dim(V_S) = dim(V)`. -/
theorem finrank_map_zeroOutBlocks_add {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) (S : Finset ι) :
    Module.finrank (ZMod 2) (V.map (zeroOutBlocks (α := α) S)) +
      Module.finrank (ZMod 2) (subspaceSupportedIn V S) = Module.finrank (ZMod 2) V := by
  let L : V →ₗ[ZMod 2] LinearForm (ι × α) := (zeroOutBlocks (α := α) S).comp V.subtype
  have hrange : LinearMap.range L = V.map (zeroOutBlocks (α := α) S) := by
    ext g
    simp [L, Submodule.mem_map]
  have hker : Nonempty (LinearMap.ker L ≃ₗ[ZMod 2] subspaceSupportedIn V S) := by
    refine ⟨{
      toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
    }⟩
  obtain ⟨e⟩ := hker
  rw [← hrange, ← e.finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker L

/-- Rank-nullity for `V[\ S]` restricted to forms supported inside `T`:
`dim((V[\ S])_T) + dim(V_S) = dim(V_{S ∪ T})`. -/
theorem finrank_subspaceSupportedIn_map_zeroOutBlocks_add {ι α : Type*} [Finite ι] [Finite α]
    [DecidableEq ι] (V : Submodule (ZMod 2) (LinearForm (ι × α))) (S T : Finset ι) :
    Module.finrank (ZMod 2) (subspaceSupportedIn (V.map (zeroOutBlocks (α := α) S)) T) +
      Module.finrank (ZMod 2) (subspaceSupportedIn V S) =
      Module.finrank (ZMod 2) (subspaceSupportedIn V (S ∪ T)) := by
  let W := subspaceSupportedIn V (S ∪ T)
  have hmap : W.map (zeroOutBlocks (α := α) S) =
      subspaceSupportedIn (V.map (zeroOutBlocks (α := α) S)) T := by
    ext g
    simp only [W, Submodule.mem_map, mem_subspaceSupportedIn_iff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨f, ⟨hfV, hfST⟩, rfl⟩
      refine ⟨⟨f, hfV, rfl⟩, fun i hi a ↦ ?_⟩
      by_cases hiS : i ∈ S
      · simp [zeroOutBlocks_apply, hiS]
      · simp [zeroOutBlocks_apply, hiS, hfST i ⟨hiS, hi⟩ a]
    · rintro ⟨⟨f, hfV, rfl⟩, hgT⟩
      refine ⟨f, ⟨hfV, fun i ⟨hiS, hiT⟩ a ↦ ?_⟩, rfl⟩
      have h := hgT i hiT a
      simpa [zeroOutBlocks_apply, hiS] using h
  have hsub : subspaceSupportedIn W S = subspaceSupportedIn V S := by
    ext f
    simp only [W, mem_subspaceSupportedIn_iff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨hfV, _⟩, hfS⟩; exact ⟨hfV, hfS⟩
    · rintro ⟨hfV, hfS⟩; exact ⟨⟨hfV, fun i hi a ↦ hfS i hi.1 a⟩, hfS⟩
  rw [← hmap, ← hsub]
  exact finrank_map_zeroOutBlocks_add W S

/-- A subspace `V` of linear forms on `ι × α` is *block-safe* if every block subset `S` supports a
subspace of dimension at most `|S|`. -/
def IsSafeSubspace {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α))) : Prop :=
  ∀ S : Finset ι, Module.finrank (ZMod 2) (subspaceSupportedIn V S) ≤ S.card

/-- Equivalent characterization of block-safety: no subspace `W ≤ V` has dimension strictly larger
than the number of distinct blocks appearing in `W`. -/
theorem isSafeSubspace_iff_forall_subspace {ι α : Type*} [Fintype ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    IsSafeSubspace V ↔
      ∀ W : Submodule (ZMod 2) (LinearForm (ι × α)), W ≤ V →
        Module.finrank (ZMod 2) W ≤ (blockSupportSubspace W).card := by
  constructor
  · intro hsafe W hWV
    have hle : W ≤ subspaceSupportedIn V (blockSupportSubspace W) := by
      intro f hfW
      rw [mem_subspaceSupportedIn_iff]
      refine ⟨hWV hfW, fun i hi a ↦ ?_⟩
      by_contra hne
      exact hi (mem_blockSupportSubspace_iff.2 ⟨f, hfW, a, hne⟩)
    exact (Submodule.finrank_mono hle).trans (hsafe (blockSupportSubspace W))
  · intro h S
    have hsub : blockSupportSubspace (subspaceSupportedIn V S) ⊆ S := by
      intro i hi
      obtain ⟨f, hf, a, hne⟩ := mem_blockSupportSubspace_iff.1 hi
      by_contra hiS
      exact hne ((mem_subspaceSupportedIn_iff.1 hf).2 i hiS a)
    exact (h _ (subspaceSupportedIn_le V S)).trans (Finset.card_le_card hsub)

/-- Integer deficiency `φ_V(S) = dim(V_S) - |S|` of a block set `S` with respect to `V`. -/
def subspaceDeficiency {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α)))
    (S : Finset ι) : ℤ :=
  (Module.finrank (ZMod 2) (subspaceSupportedIn V S) : ℤ) - (S.card : ℤ)

theorem subspaceDeficiency_empty {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    subspaceDeficiency V ∅ = 0 := by
  rw [subspaceDeficiency, subspaceSupportedIn_empty, finrank_bot]
  simp

/-- Supermodularity of `subspaceDeficiency V`:
`φ_V(S) + φ_V(T) ≤ φ_V(S ∪ T) + φ_V(S ∩ T)`. -/
theorem subspaceDeficiency_supermodular {ι α : Type*} [Finite ι] [Finite α] [DecidableEq ι]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) (S T : Finset ι) :
    subspaceDeficiency V S + subspaceDeficiency V T ≤
      subspaceDeficiency V (S ∪ T) + subspaceDeficiency V (S ∩ T) := by
  have hdim :
      Module.finrank (ZMod 2) (subspaceSupportedIn V S) +
        Module.finrank (ZMod 2) (subspaceSupportedIn V T) ≤
      Module.finrank (ZMod 2) (subspaceSupportedIn V (S ∪ T)) +
        Module.finrank (ZMod 2) (subspaceSupportedIn V (S ∩ T)) := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, subspaceSupportedIn_inf]
    exact Nat.add_le_add_right (Submodule.finrank_mono (subspaceSupportedIn_sup_le V S T)) _
  have hcard : (S ∪ T).card + (S ∩ T).card = S.card + T.card := Finset.card_union_add_card_inter S T
  simp only [subspaceDeficiency]
  omega

/-- `V[\ S]` is block-safe if and only if no superset `U ⊇ S` has strictly larger deficiency than
`S`. -/
theorem isSafeSubspace_map_zeroOutBlocks_iff {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) (S : Finset ι) :
    IsSafeSubspace (V.map (zeroOutBlocks (α := α) S)) ↔
      ∀ U : Finset ι, S ⊆ U → subspaceDeficiency V U ≤ subspaceDeficiency V S := by
  classical
  constructor
  · intro hsafe U hSU
    have hdisj : Disjoint S (U \ S) := disjoint_sdiff_self_right
    have hunion : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset hSU
    have hcard : U.card = S.card + (U \ S).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hrank := finrank_subspaceSupportedIn_map_zeroOutBlocks_add V S (U \ S)
    rw [hunion] at hrank
    have hle := hsafe (U \ S)
    simp only [subspaceDeficiency]
    omega
  · intro hmax T
    have hrank := finrank_subspaceSupportedIn_map_zeroOutBlocks_add V S T
    have hdef := hmax (S ∪ T) Finset.subset_union_left
    have hcard : (S ∪ T).card ≤ S.card + T.card := Finset.card_union_le S T
    simp only [subspaceDeficiency] at hdef
    omega

private def allBlockSubsets (ι : Type*) [Finite ι] : Finset (Finset ι) :=
  (Set.toFinite (Set.univ : Set (Finset ι))).toFinset

private theorem mem_allBlockSubsets {ι : Type*} [Finite ι] (S : Finset ι) :
    S ∈ allBlockSubsets ι := by
  simp [allBlockSubsets]

private theorem allBlockSubsets_nonempty (ι : Type*) [Finite ι] :
    (allBlockSubsets ι).Nonempty :=
  ⟨∅, mem_allBlockSubsets ∅⟩

private def maxDeficiencySets {ι α : Type*} [Finite ι]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) : Finset (Finset ι) := by
  classical
  let M : ℤ := (allBlockSubsets ι).sup' (allBlockSubsets_nonempty ι) (subspaceDeficiency V)
  exact (allBlockSubsets ι).filter fun S ↦ subspaceDeficiency V S = M

private theorem maxDeficiencySets_nonempty {ι α : Type*} [Finite ι]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    (maxDeficiencySets V).Nonempty := by
  classical
  obtain ⟨S, _, hmax⟩ :=
    Finset.exists_max_image (allBlockSubsets ι) (subspaceDeficiency V) (allBlockSubsets_nonempty ι)
  refine ⟨S, Finset.mem_filter.2 ⟨mem_allBlockSubsets S, ?_⟩⟩
  refine le_antisymm
    (Finset.le_sup' (f := subspaceDeficiency V) (mem_allBlockSubsets S))
    (Finset.sup'_le (allBlockSubsets_nonempty ι) _ fun T _ ↦ hmax T (mem_allBlockSubsets T))

private theorem mem_maxDeficiencySets_iff {ι α : Type*} [Finite ι]
    {V : Submodule (ZMod 2) (LinearForm (ι × α))} {S : Finset ι} :
    S ∈ maxDeficiencySets V ↔ ∀ T : Finset ι, subspaceDeficiency V T ≤ subspaceDeficiency V S := by
  classical
  simp only [maxDeficiencySets, Finset.mem_filter, mem_allBlockSubsets, true_and]
  constructor
  · intro h T
    rw [h]
    exact Finset.le_sup' (f := subspaceDeficiency V) (mem_allBlockSubsets T)
  · intro h
    refine le_antisymm
      (Finset.le_sup' (f := subspaceDeficiency V) (mem_allBlockSubsets S))
      (Finset.sup'_le (allBlockSubsets_nonempty ι) _ fun T _ ↦ h T)

private theorem maxDeficiencySets_inter_mem {ι α : Type*} [Finite ι] [Finite α] [DecidableEq ι]
    {V : Submodule (ZMod 2) (LinearForm (ι × α))} {S T : Finset ι}
    (hS : S ∈ maxDeficiencySets V) (hT : T ∈ maxDeficiencySets V) :
    S ∩ T ∈ maxDeficiencySets V := by
  rw [mem_maxDeficiencySets_iff] at hS hT ⊢
  have hsup := subspaceDeficiency_supermodular V S T
  have hU := hS (S ∪ T)
  intro W
  have hW := hT W
  linarith

/-- The block closure `Cl(V)` of a subspace `V` of linear forms: the unique inclusion-minimal set
of blocks `S` such that `V[\ S]` is block-safe, constructed as the intersection of all maximizers
of `subspaceDeficiency V`. -/
def closureSubspace {ι α : Type*} [Finite ι]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) : Finset ι := by
  classical
  exact (maxDeficiencySets V).inf' (maxDeficiencySets_nonempty V) id

private theorem closureSubspace_mem_maxDeficiencySets {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    closureSubspace V ∈ maxDeficiencySets V := by
  classical
  have hgen : ∀ (A : Finset (Finset ι)) (hne : A.Nonempty),
      (∀ S ∈ A, S ∈ maxDeficiencySets V) → A.inf' hne id ∈ maxDeficiencySets V := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro hne; exact absurd rfl hne.ne_empty
    | insert a s ha ih =>
      intro _ hsub
      by_cases hs : s.Nonempty
      · rw [Finset.inf'_insert hs]
        exact maxDeficiencySets_inter_mem (hsub a (Finset.mem_insert_self a s))
          (ih hs fun b hb ↦ hsub b (Finset.mem_insert_of_mem hb))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        simpa using hsub a (Finset.mem_singleton_self a)
  exact hgen (maxDeficiencySets V) (maxDeficiencySets_nonempty V) fun _ h ↦ h

/-- Zeroing out the closure `Cl(V)` yields a block-safe subspace `V[\ Cl(V)]`. -/
theorem isSafeSubspace_map_zeroOutBlocks_closureSubspace {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    IsSafeSubspace (V.map (zeroOutBlocks (α := α) (closureSubspace V))) := by
  rw [isSafeSubspace_map_zeroOutBlocks_iff]
  intro U _
  exact (mem_maxDeficiencySets_iff.1 (closureSubspace_mem_maxDeficiencySets V)) U

/-- Minimality of the closure `Cl(V)`: if `V[\ S]` is block-safe, then `Cl(V) ⊆ S`. -/
theorem closureSubspace_subset_of_isSafe {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) {S : Finset ι}
    (hsafe : IsSafeSubspace (V.map (zeroOutBlocks (α := α) S))) :
    closureSubspace V ⊆ S := by
  classical
  have hCmax := mem_maxDeficiencySets_iff.1 (closureSubspace_mem_maxDeficiencySets V)
  have hSmax := (isSafeSubspace_map_zeroOutBlocks_iff V S).1 hsafe
  have hSC : S ∩ closureSubspace V ∈ maxDeficiencySets V := by
    rw [mem_maxDeficiencySets_iff]
    have hsup := subspaceDeficiency_supermodular V S (closureSubspace V)
    have hU := hSmax (S ∪ closureSubspace V) Finset.subset_union_left
    intro W
    have hW := hCmax W
    linarith
  have hle : closureSubspace V ⊆ S ∩ closureSubspace V := by
    change ((maxDeficiencySets V).inf' (maxDeficiencySets_nonempty V) id) ⊆ _
    exact Finset.inf'_le (f := id) hSC
  exact hle.trans Finset.inter_subset_left

/-- Uniqueness of the closure: any inclusion-minimal `S` making `V[\ S]` block-safe equals
`closureSubspace V`. -/
theorem eq_closureSubspace_of_minimal {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) {S : Finset ι}
    (hsafe : IsSafeSubspace (V.map (zeroOutBlocks (α := α) S)))
    (hmin : ∀ T : Finset ι, IsSafeSubspace (V.map (zeroOutBlocks (α := α) T)) → T ⊆ S → T = S) :
    S = closureSubspace V :=
  (hmin (closureSubspace V) (isSafeSubspace_map_zeroOutBlocks_closureSubspace V)
    (closureSubspace_subset_of_isSafe V hsafe)).symm

/-- Dimension-plus-closure bound: `|Cl(V)| + dim(V[\ Cl(V)]) ≤ dim(V)`. -/
theorem safe_dimension_bound {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    (closureSubspace V).card +
      Module.finrank (ZMod 2) (V.map (zeroOutBlocks (α := α) (closureSubspace V))) ≤
      Module.finrank (ZMod 2) V := by
  have hnonneg : 0 ≤ subspaceDeficiency V (closureSubspace V) := by
    rw [← subspaceDeficiency_empty V]
    exact (mem_maxDeficiencySets_iff.1 (closureSubspace_mem_maxDeficiencySets V)) ∅
  have hcard : (closureSubspace V).card ≤
      Module.finrank (ZMod 2) (subspaceSupportedIn V (closureSubspace V)) := by
    simp only [subspaceDeficiency] at hnonneg
    omega
  have hrank := finrank_map_zeroOutBlocks_add V (closureSubspace V)
  omega

end SafeSubspaces

/-! ### Column-Independence Characterization via Matroid Intersection -/

section SafeCharacterization

private theorem finrank_span_image_eq_ncard {K β W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {v : β → W} {J : Set β} (hJfin : J.Finite) (hJ : LinearIndepOn K v J) :
    Module.finrank K (Submodule.span K (v '' J)) = J.ncard := by
  classical
  have _ : Fintype J := hJfin.fintype
  have hspan : Submodule.span K (v '' J) = Submodule.span K (Set.range fun x : J ↦ v x) := by
    congr 1; ext w; simp
  rw [hspan, finrank_span_eq_card hJ, Set.ncard_eq_toFinset_card J hJfin, hJfin.card_toFinset]

private def finiteLinearMatroid {K β W : Type*} [Field K] [Finite β] [AddCommGroup W] [Module K W]
    [Module.Finite K W] (v : β → W) : Matroid β :=
  (IndepMatroid.ofFinitaryCardAugment
    (E := Set.univ)
    (Indep := fun J ↦ LinearIndepOn K v J)
    (indep_empty := linearIndepOn_empty K v)
    (indep_subset := fun _ _ hJ hIJ ↦ hJ.mono hIJ)
    (indep_aug := fun I J hI hIfin hJ hJfin hlt ↦ by
      by_contra hno
      push Not at hno
      have hsub : Submodule.span K (v '' J) ≤ Submodule.span K (v '' I) := by
        rw [Submodule.span_le]
        rintro _ ⟨e, heJ, rfl⟩
        by_cases heI : e ∈ I
        · exact Submodule.subset_span ⟨e, heI, rfl⟩
        · have hdep := hno e heJ heI
          rw [linearIndepOn_insert heI] at hdep
          push Not at hdep
          exact hdep hI
      have hle := Submodule.finrank_mono hsub
      rw [finrank_span_image_eq_ncard hJfin hJ, finrank_span_image_eq_ncard hIfin hI] at hle
      omega)
    (indep_compact := fun J h ↦ h J Set.Subset.rfl (Set.toFinite J))
    (subset_ground := fun _ _ ↦ Set.subset_univ _)).matroid

private theorem finiteLinearMatroid_indep_iff {K β W : Type*} [Field K] [Finite β]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (v : β → W) (J : Set β) :
    (finiteLinearMatroid (K := K) v).Indep J ↔ LinearIndepOn K v J := Iff.rfl

private theorem finiteLinearMatroid_eRk_toNat {K β W : Type*} [Field K] [Finite β]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (v : β → W) (U : Set β) :
    ((finiteLinearMatroid (K := K) v).eRk U).toNat =
      Module.finrank K (Submodule.span K (v '' U)) := by
  have hUsub : U ⊆ (finiteLinearMatroid (K := K) v).E := Set.subset_univ U
  obtain ⟨B, hB⟩ := (finiteLinearMatroid (K := K) v).exists_isBasis U hUsub
  have hBfin : B.Finite := Set.toFinite B
  have hBindep : LinearIndepOn K v B := (finiteLinearMatroid_indep_iff v B).1 hB.indep
  have hspan_eq : Submodule.span K (v '' U) = Submodule.span K (v '' B) := by
    refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono hB.subset))
    rw [Submodule.span_le]
    rintro _ ⟨e, heU, rfl⟩
    by_cases heB : e ∈ B
    · exact Submodule.subset_span ⟨e, heB, rfl⟩
    · have hdep : ¬ (finiteLinearMatroid (K := K) v).Indep (insert e B) := by
        intro hins
        exact heB (hB.mem_of_insert_indep heU hins)
      rw [finiteLinearMatroid_indep_iff, linearIndepOn_insert heB] at hdep
      push Not at hdep
      exact hdep hBindep
  rw [hB.eRk_eq_encard, hspan_eq, finrank_span_image_eq_ncard hBfin hBindep,
    hBfin.encard_eq_coe_toFinset_card, ENat.toNat_natCast, Set.ncard_eq_toFinset_card B hBfin]

/-- The column functional of variable `p : ι × α` in the coefficient matrix of subspace `V`. -/
def coeffCol {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α))) (p : ι × α) :
    Module.Dual (ZMod 2) V :=
  (LinearMap.proj p).comp V.subtype

@[simp]
theorem coeffCol_apply {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α)))
    (p : ι × α) (f : V) : coeffCol V p f = f.1 p := by rfl

/-- Restriction of forms in `V` to the variable set `U`. -/
def restrictToVars {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α)))
    (U : Finset (ι × α)) : V →ₗ[ZMod 2] (U → ZMod 2) where
  toFun f u := f.1 u.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem restrictToVars_apply {ι α : Type*} (V : Submodule (ZMod 2) (LinearForm (ι × α)))
    (U : Finset (ι × α)) (f : V) (u : U) : restrictToVars V U f u = f.1 u.1 := by rfl

/-- Rank of the column subspace spanned by `U` equals `dim(V) - dim(ker (restrictToVars V U))`. -/
theorem finrank_span_coeffCol_add_ker {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) (U : Finset (ι × α)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (coeffCol V '' (U : Set (ι × α)))) +
      Module.finrank (ZMod 2) (LinearMap.ker (restrictToVars V U)) =
      Module.finrank (ZMod 2) V := by
  let W : Submodule (ZMod 2) (Module.Dual (ZMod 2) V) :=
    Submodule.span (ZMod 2) (coeffCol V '' (U : Set (ι × α)))
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Subspace.dual_finrank_eq] at hann
  have hker_eq : Nonempty (LinearMap.ker (restrictToVars V U) ≃ₗ[ZMod 2] W.dualAnnihilator) := by
    let ev := Module.evalEquiv (ZMod 2) V
    have hmem : ∀ f : V, f ∈ LinearMap.ker (restrictToVars V U) ↔ ev f ∈ W.dualAnnihilator := by
      intro f
      rw [Submodule.mem_dualAnnihilator]
      constructor
      · intro hf φ hφ
        have hle : W ≤ LinearMap.ker (ev f) := by
          rw [Submodule.span_le]
          rintro _ ⟨p, hpU, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, ev, Module.evalEquiv_apply,
            Module.Dual.eval_apply, coeffCol_apply]
          have := congrFun (LinearMap.mem_ker.1 hf) ⟨p, hpU⟩
          simpa using this
        exact hle hφ
      · intro h
        rw [LinearMap.mem_ker]
        funext ⟨p, hpU⟩
        have hmemW : coeffCol V p ∈ W := Submodule.subset_span ⟨p, hpU, rfl⟩
        simpa [ev, Module.evalEquiv_apply, Module.Dual.eval_apply] using h _ hmemW
    refine ⟨{
      toFun := fun x ↦ ⟨ev x.1, (hmem x.1).1 x.2⟩
      invFun := fun y ↦ ⟨ev.symm y.1, (hmem (ev.symm y.1)).2 (by simp)⟩
      map_add' := fun x y ↦ Subtype.ext (ev.map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (ev.map_smul c x.1)
      left_inv := fun x ↦ Subtype.ext (ev.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ev.apply_symm_apply y.1)
    }⟩
  obtain ⟨e⟩ := hker_eq
  rw [e.finrank_eq]
  exact hann

/-- Matroid-intersection characterization of block-safe subspaces: a subspace `V` of linear forms
over `𝔽₂` on `ι × α` is block-safe if and only if there exists a set `J : Finset (ι × α)` of
`dim(V)` variables, no two from the same block (`Set.InjOn Prod.fst J`), whose coefficient columns
`coeffCol V` are linearly independent over `𝔽₂`. -/
theorem isSafeSubspace_iff_col_indep {ι α : Type*} [Finite ι] [Finite α]
    (V : Submodule (ZMod 2) (LinearForm (ι × α))) :
    IsSafeSubspace V ↔
      ∃ J : Finset (ι × α),
        J.card = Module.finrank (ZMod 2) V ∧
        Set.InjOn Prod.fst (J : Set (ι × α)) ∧
        LinearIndepOn (ZMod 2) (coeffCol V) (J : Set (ι × α)) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Fintype α := Fintype.ofFinite α
  let M₁ := finiteLinearMatroid (K := ZMod 2) (coeffCol V)
  let M₂ := Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid (Prod.fst : ι × α → ι)
  constructor
  · intro hsafe
    obtain ⟨J, U, -, hmax, hcard⟩ :=
      Cslib.Algorithms.Lean.Matroid.exists_commonIndep_card_eq_rk_add_rk M₁ M₂ Finset.univ
    have hJ1 : LinearIndepOn (ZMod 2) (coeffCol V) (J : Set (ι × α)) :=
      (finiteLinearMatroid_indep_iff (coeffCol V) _).1 hmax.2.1.1
    have hJ2 : Set.InjOn Prod.fst (J : Set (ι × α)) :=
      Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff.1 hmax.2.1.2
    let S : Finset ι := (Finset.univ \ U).image Prod.fst
    have hrk1 : (M₁.eRk (U : Set (ι × α))).toNat =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (coeffCol V '' (U : Set (ι × α)))) :=
      finiteLinearMatroid_eRk_toNat (coeffCol V) (U : Set (ι × α))
    have hrk2 : (M₂.eRk ((Finset.univ \ U : Finset (ι × α)) : Set (ι × α))).toNat = S.card := by
      rw [Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_eRk, ← Finset.coe_image,
        Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
    have hker_le : Module.finrank (ZMod 2) (LinearMap.ker (restrictToVars V U)) ≤
        Module.finrank (ZMod 2) (subspaceSupportedIn V S) := by
      let emb : LinearMap.ker (restrictToVars V U) →ₗ[ZMod 2] subspaceSupportedIn V S := {
        toFun := fun x ↦ ⟨x.1.1, by
          rw [mem_subspaceSupportedIn_iff]
          refine ⟨x.1.2, fun i hiS a ↦ ?_⟩
          have hpU : (i, a) ∈ U := by
            by_contra hp
            exact hiS (Finset.mem_image.2 ⟨(i, a), Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hp⟩, rfl⟩)
          have h := congrFun (LinearMap.mem_ker.1 x.2) ⟨(i, a), hpU⟩
          simpa using h⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
      }
      have hinj : Function.Injective emb := by
        intro x y hxy
        exact Subtype.ext (Subtype.ext (congrArg (fun z : subspaceSupportedIn V S ↦ z.1) hxy))
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hJ_ge : Module.finrank (ZMod 2) V ≤ J.card := by
      have hcol := finrank_span_coeffCol_add_ker V U
      have hS := hsafe S
      omega
    have hJ_le : J.card ≤ Module.finrank (ZMod 2) V := by
      have hspan_le : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (coeffCol V '' (J : Set (ι × α)))) ≤
          Module.finrank (ZMod 2) (Module.Dual (ZMod 2) V) := Submodule.finrank_le _
      rw [finrank_span_image_eq_ncard J.finite_toSet hJ1, Set.ncard_coe_finset,
        Subspace.dual_finrank_eq] at hspan_le
      exact hspan_le
    exact ⟨J, le_antisymm hJ_le hJ_ge, hJ2, hJ1⟩
  · rintro ⟨J, hJcard, hJinj, hJindep⟩ S
    let U : Finset (ι × α) := Finset.univ.filter fun p ↦ p.1 ∉ S
    have hcomm : Cslib.Algorithms.Lean.Matroid.IsCommonIndep M₁ M₂ J :=
      ⟨(finiteLinearMatroid_indep_iff (coeffCol V) _).2 hJindep,
        Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_indep_iff.2 hJinj⟩
    have hweak := hcomm.card_le_eRk_add_eRk (Finset.subset_univ J) U
    have hfin1 : M₁.eRk (U : Set (ι × α)) ≠ ⊤ :=
      ((M₁.eRk_le_encard _).trans_lt (Set.Finite.encard_lt_top U.finite_toSet)).ne
    have hfin2 : M₂.eRk ((Finset.univ \ U : Finset (ι × α)) : Set (ι × α)) ≠ ⊤ :=
      ((M₂.eRk_le_encard _).trans_lt (Set.Finite.encard_lt_top (Finset.finite_toSet _))).ne
    have hweak_nat : J.card ≤ (M₁.eRk (U : Set (ι × α))).toNat +
        (M₂.eRk ((Finset.univ \ U : Finset (ι × α)) : Set (ι × α))).toNat := by
      have hcoe : ((J.card : ℕ) : ℕ∞) ≤
          (((M₁.eRk (U : Set (ι × α))).toNat +
            (M₂.eRk ((Finset.univ \ U : Finset (ι × α)) : Set (ι × α))).toNat : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, ENat.natCast_toNat hfin1, ENat.natCast_toNat hfin2]
        exact hweak
      exact Nat.cast_le.1 hcoe
    have hrk1 : (M₁.eRk (U : Set (ι × α))).toNat =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (coeffCol V '' (U : Set (ι × α)))) :=
      finiteLinearMatroid_eRk_toNat (coeffCol V) (U : Set (ι × α))
    have hrk2 : (M₂.eRk ((Finset.univ \ U : Finset (ι × α)) : Set (ι × α))).toNat ≤ S.card := by
      rw [Cslib.Algorithms.Lean.Matroid.unitPartitionMatroid_eRk, ← Finset.coe_image]
      simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast]
      refine Finset.card_le_card fun i hi ↦ ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_not, U] at hp
      exact hp
    have hsub_le_ker : Module.finrank (ZMod 2) (subspaceSupportedIn V S) ≤
        Module.finrank (ZMod 2) (LinearMap.ker (restrictToVars V U)) := by
      let emb : subspaceSupportedIn V S →ₗ[ZMod 2] LinearMap.ker (restrictToVars V U) := {
        toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, by
          rw [LinearMap.mem_ker]
          funext ⟨p, hpU⟩
          have hpS : p.1 ∉ S := (Finset.mem_filter.1 hpU).2
          exact (mem_subspaceSupportedIn_iff.1 x.2).2 p.1 hpS p.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
      }
      have hinj : Function.Injective emb := by
        intro x y hxy
        exact Subtype.ext (congrArg (fun z : LinearMap.ker (restrictToVars V U) ↦ z.1.1) hxy)
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hcol := finrank_span_coeffCol_add_ker V U
    omega

/-- Affine solver for a column-independent variable set: given a satisfiable linear system `Ψ` and
a set of variables `J` of size `Ψ.rank` whose columns in `Ψ.formSpan` are linearly independent,
there exist affine coefficients `(c, A)` expressing each variable in `J` solely in terms of
variables outside `J` so that substituting `J` always produces a solution to `Ψ`. -/
theorem exists_affine_solve_of_col_indep {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    {Ψ : LinearSystem (ι × α)} (hsat : ∃ x₀, Ψ.Holds x₀) {J : Finset (ι × α)}
    (hJcard : J.card = Ψ.rank)
    (hJindep : LinearIndepOn (ZMod 2) (coeffCol Ψ.formSpan) (J : Set (ι × α))) :
    ∃ (c : J → ZMod 2) (A : J → (ι × α) → ZMod 2),
      (∀ u : J, ∀ p ∈ J, A u p = 0) ∧
      ∀ z : (ι × α) → ZMod 2,
        Ψ.Holds (fun p ↦
          if hp : p ∈ J then c ⟨p, hp⟩ + ∑ q : ι × α, A ⟨p, hp⟩ q * z q else z p) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hsat
  let V := Ψ.formSpan
  have hker_zero : Module.finrank (ZMod 2) (LinearMap.ker (restrictToVars V J)) = 0 := by
    have hcol := finrank_span_coeffCol_add_ker V J
    rw [finrank_span_image_eq_ncard J.finite_toSet hJindep, Set.ncard_coe_finset] at hcol
    change J.card + Module.finrank (ZMod 2) (LinearMap.ker (restrictToVars V J)) = Ψ.rank at hcol
    omega
  have hinj : Function.Injective (restrictToVars V J) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.1 hker_zero
  have hdim_eq : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (J → ZMod 2) := by
    rw [Module.finrank_pi, Fintype.card_coe]
    exact hJcard.symm
  have hsurj : Function.Surjective (restrictToVars V J) := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hr := LinearMap.finrank_range_add_finrank_ker (restrictToVars V J)
    omega
  let e : V ≃ₗ[ZMod 2] (J → ZMod 2) :=
    LinearEquiv.ofBijective (restrictToVars V J) ⟨hinj, hsurj⟩
  refine ⟨fun u ↦ (e.symm (Pi.single u 1)).1.eval x₀,
    fun u q ↦ if q ∈ J then 0 else (e.symm (Pi.single u 1)).1 q,
    fun u p hp ↦ by simp [hp], fun z ↦ ?_⟩
  rw [LinearSystem.holds_iff_eq_on_formSpan hx₀]
  intro f hfV
  let fv : V := ⟨f, hfV⟩
  let x : (ι × α) → ZMod 2 := fun p ↦
    if hp : p ∈ J then (e.symm (Pi.single ⟨p, hp⟩ 1)).1.eval x₀ +
      ∑ q : ι × α, (if q ∈ J then 0 else (e.symm (Pi.single ⟨p, hp⟩ 1)).1 q) * z q
    else z p
  have hdecomp : fv = ∑ u : J, f u.1 • e.symm (Pi.single u 1) := by
    apply e.injective
    rw [map_sum]
    funext v
    simp only [Finset.sum_apply, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single v]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro u _ huv; simp [huv.symm]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hsplit : f.eval x = (∑ p ∈ J, f p * x p) + ∑ p ∈ Finset.univ \ J, f p * z p := by
    have huniv : (Finset.univ : Finset (ι × α)) = J ∪ (Finset.univ \ J) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ J)).symm
    rw [LinearForm.eval_eq_sum]
    conv_lhs => rw [huniv]
    rw [Finset.sum_union Finset.disjoint_sdiff]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpJ : p ∉ J := (Finset.mem_sdiff.1 hp).2
    simp [x, hpJ]
  have hx_eq : (fun p ↦
      if hp : p ∈ J then (e.symm (Pi.single ⟨p, hp⟩ 1)).1.eval x₀ +
        ∑ q : ι × α, (if q ∈ J then 0 else (e.symm (Pi.single ⟨p, hp⟩ 1)).1 q) * z q
      else z p) = x := by
    funext p
    by_cases hp : p ∈ J <;> simp [x, hp]
  rw [hx_eq, hsplit]
  have hsumJ : ∑ p ∈ J, f p * x p =
      (∑ u : J, f u.1 * (e.symm (Pi.single u 1)).1.eval x₀) +
      ∑ u : J, f u.1 * ∑ q ∈ Finset.univ \ J, (e.symm (Pi.single u 1)).1 q * z q := by
    rw [← Finset.sum_attach J, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hxq : ∑ q : ι × α, (if q ∈ J then (0 : ZMod 2) else (e.symm (Pi.single u 1)).1 q) * z q =
        ∑ q ∈ Finset.univ \ J, (e.symm (Pi.single u 1)).1 q * z q := by
      rw [Finset.sdiff_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hq : q ∈ J <;> simp [hq]
    simp only [x, u.2, ↓reduceDIte, hxq, mul_add]
  have heval1 : ∑ u : J, f u.1 * (e.symm (Pi.single u 1)).1.eval x₀ = f.eval x₀ := by
    let evL : V →ₗ[ZMod 2] ZMod 2 := (LinearForm.evalLinear x₀).comp V.subtype
    have h := congrArg evL hdecomp
    rw [map_sum] at h
    simp only [map_smul, smul_eq_mul, evL, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearForm.evalLinear_apply] at h
    exact h.symm
  have heval2 : ∑ u : J, f u.1 * ∑ q ∈ Finset.univ \ J, (e.symm (Pi.single u 1)).1 q * z q =
      ∑ q ∈ Finset.univ \ J, f q * z q := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    let prL : V →ₗ[ZMod 2] ZMod 2 := (LinearMap.proj q).comp V.subtype
    have hq := congrArg prL hdecomp
    rw [map_sum] at hq
    simp only [map_smul, smul_eq_mul, prL, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply] at hq
    change f q = ∑ u : J, f u.1 * (e.symm (Pi.single u 1)).1 q at hq
    change (∑ u : J, f u.1 * ((e.symm (Pi.single u 1)).1 q * z q)) = f q * z q
    rw [hq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hsumJ, heval1, heval2, add_assoc]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [h2, add_zero]

end SafeCharacterization

/-! ### Product-Uniform Linear System Satisfaction Bound -/

section RankProbability

/-- The finite Cartesian product `{x : ι × α → ZMod 2 | ∀ i, x_i ∈ A i}`. -/
def blockProductSet {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (A : ι → Finset (α → ZMod 2)) : Finset (ι × α → ZMod 2) :=
  Finset.univ.filter fun x ↦ ∀ i : ι, (fun a ↦ x (i, a)) ∈ A i

theorem mem_blockProductSet_iff {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] {A : ι → Finset (α → ZMod 2)} {x : ι × α → ZMod 2} :
    x ∈ blockProductSet A ↔ ∀ i : ι, (fun a ↦ x (i, a)) ∈ A i := by
  simp [blockProductSet]

theorem blockProductSet_nonempty {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] {A : ι → Finset (α → ZMod 2)}
    (hA : ∀ i, (A i).Nonempty) : (blockProductSet A).Nonempty := by
  refine ⟨fun p ↦ (hA p.1).choose p.2, mem_blockProductSet_iff.2 fun i ↦ ?_⟩
  exact (hA i).choose_spec

/-- Uniform distribution over the Cartesian product `∏ i, A i` of nonempty block subsets `A i`. -/
def blockProductUniformPMF {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (A : ι → Finset (α → ZMod 2)) (hA : ∀ i, (A i).Nonempty) : PMF (ι × α → ZMod 2) :=
  Cslib.Probability.PMF.uniformOfFinset (blockProductSet A) (blockProductSet_nonempty hA)

/-- Pointwise mass of `blockProductUniformPMF`. -/
theorem blockProductUniformPMF_apply {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (A : ι → Finset (α → ZMod 2))
    (hA : ∀ i, (A i).Nonempty) (x : ι × α → ZMod 2) :
    blockProductUniformPMF A hA x =
      if x ∈ blockProductSet A then ((blockProductSet A).card : ENNReal)⁻¹ else 0 := by
  rw [blockProductUniformPMF, Cslib.Probability.PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ blockProductSet A <;> simp [hx]

/-- Event probability under `blockProductUniformPMF` as a filtered cardinality ratio. -/
theorem blockProductUniformPMF_toOuterMeasure_toReal {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (A : ι → Finset (α → ZMod 2))
    (hA : ∀ i, (A i).Nonempty) (E : Set (ι × α → ZMod 2)) [DecidablePred (· ∈ E)] :
    ((blockProductUniformPMF A hA).toOuterMeasure E).toReal =
      (((blockProductSet A).filter (· ∈ E)).card : ℝ) / ((blockProductSet A).card : ℝ) := by
  rw [blockProductUniformPMF, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]

/-- The cardinality of `blockProductSet A` is `∏ i, (A i).card`. -/
theorem card_blockProductSet {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (A : ι → Finset (α → ZMod 2)) :
    (blockProductSet A).card = ∏ i : ι, (A i).card := by
  classical
  let e : (ι × α → ZMod 2) ≃ (∀ i : ι, α → ZMod 2) := Equiv.curry ι α (ZMod 2)
  have hcard : (blockProductSet A).card =
      (Finset.univ.filter fun f : ∀ i : ι, α → ZMod 2 ↦ ∀ i : ι, f i ∈ A i).card := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      rw [mem_blockProductSet_iff] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hx
    · intro x₁ _ x₂ _ h; exact e.injective h
    · intro f hf
      refine ⟨e.symm f, ?_, e.apply_symm_apply f⟩
      rw [mem_blockProductSet_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact hf
  rw [hcard]
  have hpi : (Finset.univ.filter fun f : ∀ i : ι, α → ZMod 2 ↦ ∀ i : ι, f i ∈ A i) =
      Fintype.piFinset A := by
    ext f; simp
  rw [hpi, Fintype.card_piFinset]

private def dotEquiv (α : Type*) [Fintype α] [DecidableEq α] :
    (α → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (α → ZMod 2) := by
  let L : (α → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (α → ZMod 2) := {
    toFun := fun w ↦ {
      toFun := fun u ↦ ∑ a : α, u a * w a
      map_add' := fun u v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [mul_assoc, Finset.mul_sum]
    }
    map_add' := fun w₁ w₂ ↦ by ext u; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c w ↦ by ext u; simp [mul_left_comm, Finset.mul_sum]
  }
  have hinj : Function.Injective L := by
    intro w₁ w₂ h
    funext a
    have ha := LinearMap.congr_fun h (Pi.single a 1)
    simpa [L, Pi.single_apply] using ha
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hr := LinearMap.finrank_range_add_finrank_ker L
    have hker : Module.finrank (ZMod 2) (LinearMap.ker L) = 0 := by
      rw [LinearMap.ker_eq_bot.2 hinj, finrank_bot]
    rw [Subspace.dual_finrank_eq]
    omega
  exact LinearEquiv.ofBijective L ⟨hinj, hsurj⟩

private theorem card_orth_mul_pow_finrank {α : Type*} [Fintype α] [DecidableEq α]
    (W : Submodule (ZMod 2) (α → ZMod 2))
    [DecidablePred fun w : α → ZMod 2 ↦ ∀ u ∈ W, (∑ a : α, u a * w a) = 0] :
    (Finset.univ.filter fun w : α → ZMod 2 ↦ ∀ u ∈ W, (∑ a : α, u a * w a) = 0).card *
      2 ^ Module.finrank (ZMod 2) W = Fintype.card (α → ZMod 2) := by
  classical
  let K : Submodule (ZMod 2) (α → ZMod 2) :=
    W.dualAnnihilator.comap (dotEquiv α).toLinearMap
  have hK_mem : ∀ w : α → ZMod 2, w ∈ K ↔ ∀ u ∈ W, (∑ a : α, u a * w a) = 0 := by
    intro w
    change (dotEquiv α w) ∈ W.dualAnnihilator ↔ _
    rw [Submodule.mem_dualAnnihilator]
    rfl
  have hK_card : (Finset.univ.filter fun w : α → ZMod 2 ↦
      ∀ u ∈ W, (∑ a : α, u a * w a) = 0).card = Fintype.card K := by
    rw [Fintype.card_subtype]
    congr 1; ext w
    simp [hK_mem w]
  have hK_dim : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) W.dualAnnihilator := by
    let eK : K ≃ₗ[ZMod 2] W.dualAnnihilator := {
      toFun := fun x ↦ ⟨dotEquiv α x.1, x.2⟩
      invFun := fun y ↦ ⟨(dotEquiv α).symm y.1, by simp [K]⟩
      map_add' := fun x y ↦ Subtype.ext ((dotEquiv α).map_add x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext ((dotEquiv α).map_smul c x.1)
      left_inv := fun x ↦ Subtype.ext ((dotEquiv α).symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext ((dotEquiv α).apply_symm_apply y.1)
    }
    exact eK.finrank_eq
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
    simpa using h
  have hcardAll : Fintype.card (α → ZMod 2) = 2 ^ Module.finrank (ZMod 2) (α → ZMod 2) := by
    have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := α → ZMod 2)
    simp at h ⊢
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [hK_card, hcardK, hK_dim, ← pow_add, add_comm, hann, hcardAll]

private theorem card_subspace_solutions_le {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α] (A : ι → Finset (α → ZMod 2))
    (hA : ∀ i, 2 * Fintype.card (α → ZMod 2) ≤ 3 * (A i).card) (S : Finset ι) :
    ∀ (V : Submodule (ZMod 2) (LinearForm (ι × α))),
      V ≤ LinearMap.ker (zeroOutBlocks (α := α) S) →
      ∀ (x₀ : ι × α → ZMod 2), by
      classical
      exact ((Finset.univ.filter fun x : ι → (α → ZMod 2) ↦
          (∀ i ∉ S, x i = 0) ∧
          (∀ i ∈ S, x i ∈ A i) ∧
          ∀ f ∈ V, (∑ i ∈ S, ∑ a : α, f (i, a) * x i a) = f.eval x₀).card : ℝ) ≤
        (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) V * ∏ i ∈ S, ((A i).card : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro V hV x₀
    have hbot : V = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro f hf
      rw [Submodule.mem_bot]
      funext ⟨i, a⟩
      exact (mem_ker_zeroOutBlocks_iff.1 (hV hf)) i (Finset.notMem_empty i) a
    rw [hbot, finrank_bot, pow_zero, Finset.prod_empty, one_mul]
    have hcard : (Finset.univ.filter fun x : ι → (α → ZMod 2) ↦
        (∀ i ∉ (∅ : Finset ι), x i = 0) ∧
        (∀ i ∈ (∅ : Finset ι), x i ∈ A i) ∧
        ∀ f ∈ (⊥ : Submodule (ZMod 2) (LinearForm (ι × α))),
          (∑ i ∈ (∅ : Finset ι), ∑ a : α, f (i, a) * x i a) = f.eval x₀).card ≤ 1 := by
      refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
      have hx0 := (Finset.mem_filter.1 hx).2.1
      have hy0 := (Finset.mem_filter.1 hy).2.1
      funext i
      rw [hx0 i (Finset.notMem_empty i), hy0 i (Finset.notMem_empty i)]
    exact_mod_cast hcard
  | insert i₀ S' hi₀ ih =>
    intro V hV x₀
    let V' := subspaceSupportedIn V S'
    let Vi := V.map (zeroOutBlocks (α := α) S')
    have hrank : Module.finrank (ZMod 2) Vi + Module.finrank (ZMod 2) V' =
        Module.finrank (ZMod 2) V := finrank_map_zeroOutBlocks_add V S'
    have hV'le : V' ≤ LinearMap.ker (zeroOutBlocks (α := α) S') := inf_le_right
    let goodFull := Finset.univ.filter fun x : ι → (α → ZMod 2) ↦
      (∀ i ∉ insert i₀ S', x i = 0) ∧
      (∀ i ∈ insert i₀ S', x i ∈ A i) ∧
      ∀ f ∈ V, (∑ i ∈ insert i₀ S', ∑ a : α, f (i, a) * x i a) = f.eval x₀
    let goodS' := Finset.univ.filter fun y : ι → (α → ZMod 2) ↦
      (∀ i ∉ S', y i = 0) ∧
      (∀ i ∈ S', y i ∈ A i) ∧
      ∀ f ∈ V', (∑ i ∈ S', ∑ a : α, f (i, a) * y i a) = f.eval x₀
    let drop : (ι → (α → ZMod 2)) → (ι → (α → ZMod 2)) := fun x ↦ Function.update x i₀ 0
    have hdrop_mem : ∀ x ∈ goodFull, drop x ∈ goodS' := by
      intro x hx
      rcases (Finset.mem_filter.1 hx).2 with ⟨hzero, hAx, hVx⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro i hiS'
        by_cases hi : i = i₀
        · subst hi; simp [drop]
        · simp only [drop, Function.update_of_ne hi]
          exact hzero i (by simp [hi, hiS'])
      · intro i hiS'
        have hi : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiS')
        simp only [drop, Function.update_of_ne hi]
        exact hAx i (Finset.mem_insert_of_mem hiS')
      · intro f hfV'
        have hfV : f ∈ V := hfV'.1
        have hfi₀ : ∀ a : α, f (i₀, a) = 0 := (mem_subspaceSupportedIn_iff.1 hfV').2 i₀ hi₀
        have hsum := hVx f hfV
        rw [Finset.sum_insert hi₀] at hsum
        have hzero0 : ∑ a : α, f (i₀, a) * x i₀ a = 0 := by
          simp [hfi₀]
        rw [hzero0, zero_add] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun i hiS' ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        have hi : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiS')
        simp [drop, Function.update_of_ne hi]
    let blockProj : LinearForm (ι × α) →ₗ[ZMod 2] (α → ZMod 2) := {
      toFun := fun g a ↦ g (i₀, a)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
    }
    let Wblock : Submodule (ZMod 2) (α → ZMod 2) := Vi.map blockProj
    have hWblock_dim : Module.finrank (ZMod 2) Wblock = Module.finrank (ZMod 2) Vi := by
      let L : Vi →ₗ[ZMod 2] Wblock := {
        toFun := fun g ↦ ⟨blockProj g.1, Submodule.mem_map.2 ⟨g.1, g.2, rfl⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
      }
      have hinj : Function.Injective L := by
        intro g₁ g₂ h
        apply Subtype.ext
        funext ⟨i, a⟩
        by_cases hi : i = i₀
        · subst hi
          exact congrFun (congrArg Subtype.val h) a
        · have hg0 : ∀ g ∈ Vi, g (i, a) = 0 := by
            intro g hg
            obtain ⟨f, hfV, rfl⟩ := Submodule.mem_map.1 hg
            by_cases hiS' : i ∈ S'
            · simp [zeroOutBlocks_apply, hiS']
            · simp only [zeroOutBlocks_apply, hiS', ↓reduceIte]
              exact (mem_ker_zeroOutBlocks_iff.1 (hV hfV)) i (by simp [hi, hiS']) a
          rw [hg0 g₁.1 g₁.2, hg0 g₂.1 g₂.2]
      have hsurj : Function.Surjective L := by
        rintro ⟨w, hw⟩
        obtain ⟨g, hgVi, rfl⟩ := Submodule.mem_map.1 hw
        exact ⟨⟨g, hgVi⟩, rfl⟩
      exact (LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).finrank_eq.symm
    have hfiber : ∀ y ∈ goodS',
        ((goodFull.filter fun x ↦ drop x = y).card : ℝ) ≤
          (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi * ((A i₀).card : ℝ) := by
      intro y _
      let fib := goodFull.filter fun x ↦ drop x = y
      by_cases hne : fib.Nonempty
      · obtain ⟨x₁, hx₁⟩ := hne
        have hfib_le_A : fib.card ≤ (A i₀).card := by
          refine Finset.card_le_card_of_injOn (fun x ↦ x i₀) ?_ ?_
          · intro x hx
            exact (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2.2.1 i₀
              (Finset.mem_insert_self i₀ S')
          · intro x hx x' hx' hxi₀
            have hdx := (Finset.mem_filter.1 hx).2
            have hdx' := (Finset.mem_filter.1 hx').2
            funext i
            by_cases hi : i = i₀
            · subst hi; exact hxi₀
            · have h1 := congrFun hdx i
              have h2 := congrFun hdx' i
              simp only [drop, Function.update_of_ne hi] at h1 h2
              exact h1.trans h2.symm
        by_cases hr0 : Module.finrank (ZMod 2) Vi = 0
        · rw [hr0, pow_zero, one_mul]
          exact_mod_cast hfib_le_A
        · have hr1 : 1 ≤ Module.finrank (ZMod 2) Vi := Nat.pos_of_ne_zero hr0
          let orth := Finset.univ.filter fun w : α → ZMod 2 ↦
            ∀ u ∈ Wblock, (∑ a : α, u a * w a) = 0
          have hfib_le_orth : fib.card ≤ orth.card := by
            refine Finset.card_le_card_of_injOn (fun x ↦ x i₀ - x₁ i₀) ?_ ?_
            · intro x hx
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun u hu ↦ ?_⟩
              obtain ⟨g, hgVi, rfl⟩ := Submodule.mem_map.1 hu
              obtain ⟨f, hfV, rfl⟩ := Submodule.mem_map.1 hgVi
              have hfx := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).2.2.2 f hfV
              have hfx₁ := (Finset.mem_filter.1 (Finset.mem_filter.1 hx₁).1).2.2.2 f hfV
              rw [Finset.sum_insert hi₀] at hfx hfx₁
              have hdx := (Finset.mem_filter.1 hx).2
              have hdx₁ := (Finset.mem_filter.1 hx₁).2
              have hrest : (∑ i ∈ S', ∑ a : α, f (i, a) * x i a) =
                  ∑ i ∈ S', ∑ a : α, f (i, a) * x₁ i a := by
                refine Finset.sum_congr rfl fun i hiS' ↦ Finset.sum_congr rfl fun a _ ↦ ?_
                have hi : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hiS')
                have h1 := congrFun hdx i
                have h2 := congrFun hdx₁ i
                simp only [drop, Function.update_of_ne hi] at h1 h2
                rw [h1, h2]
              rw [hrest] at hfx
              have hblock : (∑ a : α, f (i₀, a) * x i₀ a) = ∑ a : α, f (i₀, a) * x₁ i₀ a :=
                add_right_cancel (hfx.trans hfx₁.symm)
              have heq : (∑ a : α, blockProj (zeroOutBlocks S' f) a * (x i₀ - x₁ i₀) a) =
                  (∑ a : α, f (i₀, a) * x i₀ a) - ∑ a : α, f (i₀, a) * x₁ i₀ a := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                simp [blockProj, zeroOutBlocks_apply, hi₀, mul_sub]
              rw [heq, hblock, sub_self]
            · intro x hx x' hx' hsub
              have hxi₀ : x i₀ = x' i₀ := sub_left_inj.1 hsub
              have hdx := (Finset.mem_filter.1 hx).2
              have hdx' := (Finset.mem_filter.1 hx').2
              funext i
              by_cases hi : i = i₀
              · subst hi; exact hxi₀
              · have h1 := congrFun hdx i
                have h2 := congrFun hdx' i
                simp only [drop, Function.update_of_ne hi] at h1 h2
                exact h1.trans h2.symm
          have horth_eq := card_orth_mul_pow_finrank Wblock
          rw [hWblock_dim] at horth_eq
          have hA_r : 2 * (Fintype.card (α → ZMod 2) : ℝ) ≤ 3 * ((A i₀).card : ℝ) := by
            exact_mod_cast hA i₀
          have hfib_r : (fib.card : ℝ) ≤ (orth.card : ℝ) := by exact_mod_cast hfib_le_orth
          have horth_r : (orth.card : ℝ) * (2 : ℝ) ^ Module.finrank (ZMod 2) Vi =
              (Fintype.card (α → ZMod 2) : ℝ) := by exact_mod_cast horth_eq
          have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Module.finrank (ZMod 2) Vi := by positivity
          have hpow32 : (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ Module.finrank (ZMod 2) Vi := by
            calc (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (3 / 2 : ℝ) ^ Module.finrank (ZMod 2) Vi :=
                pow_le_pow_right₀ (by norm_num) hr1
          have hratio : (3 / 2 : ℝ) / (2 : ℝ) ^ Module.finrank (ZMod 2) Vi ≤
              (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi := by
            rw [div_le_iff₀ hpow_pos]
            calc (3 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ Module.finrank (ZMod 2) Vi := hpow32
              _ = (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi *
                  (2 : ℝ) ^ Module.finrank (ZMod 2) Vi := by
                rw [← mul_pow]; norm_num
          calc (fib.card : ℝ) ≤ (orth.card : ℝ) := hfib_r
            _ = (Fintype.card (α → ZMod 2) : ℝ) / (2 : ℝ) ^ Module.finrank (ZMod 2) Vi := by
              rw [eq_div_iff hpow_pos.ne']; exact horth_r
            _ ≤ ((3 / 2 : ℝ) * ((A i₀).card : ℝ)) / (2 : ℝ) ^ Module.finrank (ZMod 2) Vi := by
              apply div_le_div_of_nonneg_right _ hpow_pos.le
              linarith
            _ = ((3 / 2 : ℝ) / (2 : ℝ) ^ Module.finrank (ZMod 2) Vi) * ((A i₀).card : ℝ) := by
              ring
            _ ≤ (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi * ((A i₀).card : ℝ) :=
              mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        change (fib.card : ℝ) ≤ _
        rw [hne, Finset.card_empty, Nat.cast_zero]
        positivity
    have hcard_sum : goodFull.card =
        ∑ y ∈ goodS', (goodFull.filter fun x ↦ drop x = y).card :=
      Finset.card_eq_sum_card_fiberwise hdrop_mem
    have hih := ih V' hV'le x₀
    calc (goodFull.card : ℝ)
        = ∑ y ∈ goodS', ((goodFull.filter fun x ↦ drop x = y).card : ℝ) := by
          rw [hcard_sum, Nat.cast_sum]
      _ ≤ ∑ _y ∈ goodS', (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi * ((A i₀).card : ℝ) :=
          Finset.sum_le_sum hfiber
      _ = (goodS'.card : ℝ) * ((3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi * ((A i₀).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 / 4 : ℝ) ^ Module.finrank (ZMod 2) V' * ∏ i ∈ S', ((A i).card : ℝ)) *
          ((3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi * ((A i₀).card : ℝ)) :=
          mul_le_mul_of_nonneg_right hih (by positivity)
      _ = ((3 / 4 : ℝ) ^ Module.finrank (ZMod 2) Vi * (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) V') *
          (((A i₀).card : ℝ) * ∏ i ∈ S', ((A i).card : ℝ)) := by ring
      _ = (3 / 4 : ℝ) ^ Module.finrank (ZMod 2) V * ∏ i ∈ insert i₀ S', ((A i).card : ℝ) := by
          rw [← pow_add, hrank, Finset.prod_insert hi₀]

/-- Product-uniform satisfaction probability bound for `𝔽₂` linear systems: if `Ψ` has rank `r`
on `ι × α` and each block subset `A i ⊆ (α → ZMod 2)` satisfies `|A i| ≥ (2/3) * 2^|α|`, then
sampling `x_i` independently and uniformly from `A i` satisfies `Ψ` with probability at most
`(3/4)^r`. -/
theorem rank_probability_le_three_fourths_pow {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq ι] [DecidableEq α]
    (Ψ : LinearSystem (ι × α)) (A : ι → Finset (α → ZMod 2))
    (hA : ∀ i, 2 * Fintype.card (α → ZMod 2) ≤ 3 * (A i).card)
    (hAne : ∀ i, (A i).Nonempty) :
    ((blockProductUniformPMF A hAne).toOuterMeasure Ψ.solSet).toReal ≤
      (3 / 4 : ℝ) ^ Ψ.rank := by
  classical
  let prodSet := blockProductSet A
  have hprod_card : prodSet.card = ∏ i : ι, (A i).card := card_blockProductSet A
  have hprod_pos : (0 : ℝ) < (prodSet.card : ℝ) := by
    rw [hprod_card, Nat.cast_prod]
    exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 (Finset.Nonempty.card_pos (hAne i))
  have hprob : ((blockProductUniformPMF A hAne).toOuterMeasure Ψ.solSet).toReal =
      ((prodSet.filter fun x ↦ Ψ.Holds x).card : ℝ) / (prodSet.card : ℝ) := by
    rw [blockProductUniformPMF_toOuterMeasure_toReal]
    rfl
  rw [hprob, div_le_iff₀ hprod_pos]
  by_cases hsat : ∃ x₀, Ψ.Holds x₀
  · obtain ⟨x₀, hx₀⟩ := hsat
    have hVle : Ψ.formSpan ≤ LinearMap.ker (zeroOutBlocks (α := α) Finset.univ) := by
      intro f _
      rw [mem_ker_zeroOutBlocks_iff]
      intro i hi; exact absurd (Finset.mem_univ i) hi
    have hbound := card_subspace_solutions_le A hA Finset.univ Ψ.formSpan hVle x₀
    have hbij : (prodSet.filter fun x ↦ Ψ.Holds x).card =
        (Finset.univ.filter fun x : ι → (α → ZMod 2) ↦
          (∀ i ∉ (Finset.univ : Finset ι), x i = 0) ∧
          (∀ i ∈ (Finset.univ : Finset ι), x i ∈ A i) ∧
          ∀ f ∈ Ψ.formSpan, (∑ i ∈ (Finset.univ : Finset ι), ∑ a : α, f (i, a) * x i a) =
            f.eval x₀).card := by
      let e := Equiv.curry ι α (ZMod 2)
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.1 hx with ⟨hxp, hxH⟩
        have hAx := mem_blockProductSet_iff.1 hxp
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
          fun i hi ↦ absurd (Finset.mem_univ i) hi,
          fun i _ ↦ hAx i, fun f hf ↦ ?_⟩
        rw [← (LinearSystem.holds_iff_eq_on_formSpan hx₀ x).1 hxH f hf, LinearForm.eval_eq_sum,
          Fintype.sum_prod_type]
        rfl
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro y hy
        rcases (Finset.mem_filter.1 hy).2 with ⟨_, hAy, hVy⟩
        refine ⟨e.symm y, Finset.mem_filter.2 ⟨mem_blockProductSet_iff.2
          fun i ↦ hAy i (Finset.mem_univ i), ?_⟩, e.apply_symm_apply y⟩
        rw [LinearSystem.holds_iff_eq_on_formSpan hx₀]
        intro f hf
        rw [LinearForm.eval_eq_sum, Fintype.sum_prod_type]
        exact hVy f hf
    rw [hbij, hprod_card, Nat.cast_prod]
    exact hbound
  · have hempty : prodSet.filter (fun x ↦ Ψ.Holds x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hsat ⟨x, hx⟩
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

end RankProbability

end CslibFrontier.Logics.Propositional.ResolutionLinear
