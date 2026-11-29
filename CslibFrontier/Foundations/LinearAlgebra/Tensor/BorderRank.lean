module

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tensor Rank, Border Rank, Waring Rank, and the Matrix Multiplication Exponent

This module develops foundational notions of algebraic complexity for 3-way tensors
`T : Cslib.Tensor 𝕜 X Y Z` (`X → Y → Z → 𝕜`) over normed and complex fields:
exact tensor rank, topological border rank, algebraic border rank (via polynomial degenerations),
symmetric (Waring) rank and Waring border rank, the matrix multiplication exponent `ω`,
Bini's conversion theorem, and Schönhage's equal-size asymptotic sum inequality.

All results are proved under standard Lean axioms.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.tensorRank`: exact tensor rank of a 3-way tensor.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.HasBorderRankLe`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.borderRank`: topological border rank
  (closure of tensors of rank at most `r`).
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.HasAlgBorderRankLe`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.algBorderRank`: algebraic border rank
  via polynomial degenerations `Cslib.Tensor.IsDegen`.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.IsSymmetric`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.HasWaringRankLe`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.waringRank`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.HasWaringBorderRankLe`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.waringBorderRank`: symmetric tensor
  Waring rank and border rank.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.borderMatrixMulExponent`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.exactMatrixMulExponent`:
  the exponent `ω` of matrix multiplication via border rank and via exact rank.

## Main results

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.hasBorderRankLe_of_isDegen`: polynomial
  degeneration implies topological
  border rank.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.borderRank_tprod_le`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.borderRank_tpow_le`: submultiplicativity
  of border rank under Kronecker product and Kronecker powers.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.hasWaringBorderRankLe_of_polyDegen`: polynomial
  Waring degenerations yield
  Waring border rank bounds.
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.schonhage_border_sum_inequality`: Schönhage's
  equal-size asymptotic sum
  inequality for topological border rank (`s * n ^ ω ≤ R`).
* `CslibFrontier.Foundations.LinearAlgebra.Tensor.schonhage_algBorder_sum_inequality`: Schönhage's
  equal-size asymptotic sum
  inequality for exact-rank `ω` from algebraic border rank.

-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Tensor

open Cslib.Tensor Filter Topology
open scoped Matrix

section RankBasics

variable {R : Type*} [CommSemiring R]
variable {X Y Z X' Y' Z' : Type*}

/-- Every finite 3-way tensor has rank at most `Fintype.card X * Fintype.card Y`. -/
theorem rank_le_card_mul [Fintype X] [Fintype Y] (T : Cslib.Tensor R X Y Z) :
    Cslib.Tensor.Rank (Fintype.card X * Fintype.card Y) T := by
  classical
  let e : X × Y ≃ Fin (Fintype.card X * Fintype.card Y) :=
    (Fintype.equivFin (X × Y)).trans (finCongr (Fintype.card_prod X Y))
  refine ⟨Matrix.of fun k x => if (e.symm k).1 = x then 1 else 0,
    Matrix.of fun k y => if (e.symm k).2 = y then 1 else 0,
    Matrix.of fun z k => T (e.symm k).1 (e.symm k).2 z, ?_⟩
  funext x y z
  rw [restrict_unit]
  refine (Fintype.sum_equiv e.symm _ (fun p : X × Y =>
    (if p.1 = x then (1 : R) else 0) * (if p.2 = y then 1 else 0) * T p.1 p.2 z)
    fun _ => rfl).trans ?_
  simp [Fintype.sum_prod_type]

/-- Exact tensor rank of a 3-way tensor: the least `r` such that `Cslib.Tensor.Rank r T`. -/
noncomputable def tensorRank (T : Cslib.Tensor R X Y Z) : ℕ :=
  sInf {r : ℕ | Cslib.Tensor.Rank r T}

/-- The set of valid rank upper bounds is nonempty for finite index types. -/
theorem exists_rank [Finite X] [Finite Y] (T : Cslib.Tensor R X Y Z) :
    ∃ r : ℕ, Cslib.Tensor.Rank r T := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  exact ⟨Fintype.card X * Fintype.card Y, rank_le_card_mul T⟩

/-- `T` realizes its own exact tensor rank. -/
theorem rank_tensorRank [Finite X] [Finite Y] (T : Cslib.Tensor R X Y Z) :
    Cslib.Tensor.Rank (tensorRank T) T :=
  Nat.sInf_mem (show {r : ℕ | Cslib.Tensor.Rank r T}.Nonempty from exists_rank T)

/-- `tensorRank T ≤ r` iff `T` has rank at most `r`. -/
theorem tensorRank_le_iff [Finite X] [Finite Y] {T : Cslib.Tensor R X Y Z} {r : ℕ} :
    tensorRank T ≤ r ↔ Cslib.Tensor.Rank r T :=
  ⟨fun h => (rank_tensorRank T).mono h, fun h => Nat.sInf_le h⟩

/-- Restriction does not increase tensor rank. -/
theorem tensorRank_le_of_isRestriction [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Cslib.Tensor R X Y Z} {S : Cslib.Tensor R X' Y' Z'} (h : IsRestriction T S) :
    tensorRank T ≤ tensorRank S :=
  Nat.sInf_le (h.trans (rank_tensorRank S))

/-- Tensor rank is submultiplicative under Kronecker product. -/
theorem tensorRank_tprod_le [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (T : Cslib.Tensor R X Y Z) (T' : Cslib.Tensor R X' Y' Z') :
    tensorRank (tprod T T') ≤ tensorRank T * tensorRank T' :=
  Nat.sInf_le ((rank_tensorRank T).tprod (rank_tensorRank T'))

/-- Tensor rank is submultiplicative under Kronecker powers. -/
theorem tensorRank_tpow_le [Finite X] [Finite Y] (T : Cslib.Tensor R X Y Z) (d : ℕ) :
    tensorRank (tpow d T) ≤ tensorRank T ^ d :=
  Nat.sInf_le ((rank_tensorRank T).tpow d)

/-- Tensor rank is invariant under reindexing. -/
theorem tensorRank_reindex [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Cslib.Tensor R X Y Z) :
    tensorRank (reindex e₁ e₂ e₃ T) = tensorRank T := by
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ((rank_tensorRank T).reindex e₁ e₂ e₃)
  · have hr := (rank_tensorRank (reindex e₁ e₂ e₃ T)).reindex e₁.symm e₂.symm e₃.symm
    rw [reindex_symm_reindex] at hr
    exact Nat.sInf_le hr

/-- Algebraic border rank at most `r`: there exists a polynomial degeneration from `unit r`. -/
def HasAlgBorderRankLe {K : Type*} [CommRing K] (r : ℕ) (T : Cslib.Tensor K X Y Z) : Prop :=
  ∃ h : ℕ, IsDegen h T (unit r)

/-- Construct an algebraic border rank upper bound from a polynomial degeneration of order `h`. -/
theorem hasAlgBorderRankLe_of_isDegen {K : Type*} [CommRing K] {h r : ℕ}
    {T : Cslib.Tensor K X Y Z} (hd : IsDegen h T (unit r)) : HasAlgBorderRankLe r T :=
  ⟨h, hd⟩

/-- Algebraic border rank of a tensor over a commutative ring. -/
noncomputable def algBorderRank {K : Type*} [CommRing K] (T : Cslib.Tensor K X Y Z) : ℕ :=
  sInf {r : ℕ | HasAlgBorderRankLe r T}

/-- Every exact rank bound gives an algebraic border rank bound of order `0`. -/
theorem hasAlgBorderRankLe_of_rank {K : Type*} [CommRing K] {r : ℕ}
    {T : Cslib.Tensor K X Y Z} (h : Cslib.Tensor.Rank r T) : HasAlgBorderRankLe r T :=
  ⟨0, IsDegen.of_isRestriction h⟩

/-- Monotonicity of algebraic border rank bounds. -/
theorem HasAlgBorderRankLe.mono {K : Type*} [CommRing K] {r r' : ℕ}
    {T : Cslib.Tensor K X Y Z} (h : HasAlgBorderRankLe r T) (hr : r ≤ r') :
    HasAlgBorderRankLe r' T := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, hd.trans_isRestriction (isRestriction_unit_of_le hr)⟩

/-- `T` realizes its algebraic border rank. -/
theorem hasAlgBorderRankLe_algBorderRank {K : Type*} [CommRing K] [Finite X] [Finite Y]
    (T : Cslib.Tensor K X Y Z) : HasAlgBorderRankLe (algBorderRank T) T := by
  obtain ⟨r, hr⟩ := exists_rank T
  exact Nat.sInf_mem (show {r : ℕ | HasAlgBorderRankLe r T}.Nonempty from
    ⟨r, hasAlgBorderRankLe_of_rank hr⟩)

/-- `algBorderRank T ≤ r` iff `HasAlgBorderRankLe r T`. -/
theorem algBorderRank_le_iff {K : Type*} [CommRing K] [Finite X] [Finite Y]
    {T : Cslib.Tensor K X Y Z} {r : ℕ} :
    algBorderRank T ≤ r ↔ HasAlgBorderRankLe r T :=
  ⟨fun h => (hasAlgBorderRankLe_algBorderRank T).mono h, fun h => Nat.sInf_le h⟩

end RankBasics

section BorderRank

variable {𝕜 : Type*} [NormedField 𝕜]
variable {X Y Z X' Y' Z' : Type*}

/-- Topological border rank at most `r`: `T` lies in the closure of the set of tensors of rank
at most `r` in the product topology on `X → Y → Z → 𝕜`. -/
def HasBorderRankLe (r : ℕ) (T : Cslib.Tensor 𝕜 X Y Z) : Prop :=
  T ∈ closure {S : Cslib.Tensor 𝕜 X Y Z | Cslib.Tensor.Rank r S}

/-- Topological border rank of a 3-way tensor over a normed field. -/
noncomputable def borderRank (T : Cslib.Tensor 𝕜 X Y Z) : ℕ :=
  sInf {r : ℕ | HasBorderRankLe r T}

/-- Exact rank at most `r` implies border rank at most `r`. -/
theorem hasBorderRankLe_of_rank {r : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    (h : Cslib.Tensor.Rank r T) : HasBorderRankLe r T :=
  subset_closure h

/-- Characterization of `HasBorderRankLe` as membership in the closure of rank-`≤ r` tensors. -/
theorem hasBorderRankLe_iff_mem_closure {r : ℕ} {T : Cslib.Tensor 𝕜 X Y Z} :
    HasBorderRankLe r T ↔ T ∈ closure {S : Cslib.Tensor 𝕜 X Y Z | Cslib.Tensor.Rank r S} :=
  Iff.rfl

/-- Any closed property of tensors holding on all tensors of rank at most `r` also holds on all
tensors with `HasBorderRankLe r T`. -/
theorem HasBorderRankLe.of_closed_of_rank {r : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    {P : Cslib.Tensor 𝕜 X Y Z → Prop} (hT : HasBorderRankLe r T)
    (hclosed : IsClosed {S : Cslib.Tensor 𝕜 X Y Z | P S})
    (hrank : ∀ S, Cslib.Tensor.Rank r S → P S) : P T :=
  (closure_minimal (fun _ hS => hrank _ hS) hclosed) hT

/-- Monotonicity of border rank bounds. -/
theorem HasBorderRankLe.mono {r r' : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    (h : HasBorderRankLe r T) (hr : r ≤ r') : HasBorderRankLe r' T :=
  closure_mono (fun _ hS => Cslib.Tensor.Rank.mono hS hr) h

/-- `T` realizes its own border rank. -/
theorem hasBorderRankLe_borderRank [Finite X] [Finite Y] (T : Cslib.Tensor 𝕜 X Y Z) :
    HasBorderRankLe (borderRank T) T := by
  obtain ⟨r, hr⟩ := exists_rank T
  exact Nat.sInf_mem (show {r : ℕ | HasBorderRankLe r T}.Nonempty from
    ⟨r, hasBorderRankLe_of_rank hr⟩)

/-- `borderRank T ≤ r` iff `HasBorderRankLe r T`. -/
theorem borderRank_le_iff [Finite X] [Finite Y] {T : Cslib.Tensor 𝕜 X Y Z} {r : ℕ} :
    borderRank T ≤ r ↔ HasBorderRankLe r T :=
  ⟨fun h => (hasBorderRankLe_borderRank T).mono h, fun h => Nat.sInf_le h⟩

/-- Border rank is at most exact tensor rank. -/
theorem borderRank_le_tensorRank [Finite X] [Finite Y] (T : Cslib.Tensor 𝕜 X Y Z) :
    borderRank T ≤ tensorRank T :=
  Nat.sInf_le (hasBorderRankLe_of_rank (rank_tensorRank T))

/-- Restriction is continuous in the source tensor. -/
@[fun_prop]
theorem continuous_restrict [Fintype X'] [Fintype Y'] [Fintype Z']
    (α : Matrix X' X 𝕜) (β : Matrix Y' Y 𝕜) (γ : Matrix Z Z' 𝕜) :
    Continuous (fun S : Cslib.Tensor 𝕜 X' Y' Z' ↦ restrict α β γ S) := by
  refine continuous_pi fun x => continuous_pi fun y => continuous_pi fun z => ?_
  unfold restrict
  fun_prop

/-- Kronecker product of two tensors is jointly continuous. -/
@[fun_prop]
theorem continuous_tprod :
    Continuous (fun p : Cslib.Tensor 𝕜 X Y Z × Cslib.Tensor 𝕜 X' Y' Z' ↦ tprod p.1 p.2) := by
  refine continuous_pi fun x => continuous_pi fun y => continuous_pi fun z => ?_
  have h1 : Continuous (fun p : Cslib.Tensor 𝕜 X Y Z × Cslib.Tensor 𝕜 X' Y' Z' ↦
      p.1 x.1 y.1 z.1) := by fun_prop
  have h2 : Continuous (fun p : Cslib.Tensor 𝕜 X Y Z × Cslib.Tensor 𝕜 X' Y' Z' ↦
      p.2 x.2 y.2 z.2) := by fun_prop
  exact h1.mul h2

/-- Finite Kronecker product of tensors is continuous. -/
@[fun_prop]
theorem continuous_tprodPi {ι : Type*} [Fintype ι] :
    Continuous (fun T : ι → Cslib.Tensor 𝕜 X Y Z ↦ tprodPi T) := by
  refine continuous_pi fun x => continuous_pi fun y => continuous_pi fun z => ?_
  refine continuous_finsetProd Finset.univ fun i _ => ?_
  fun_prop

/-- Kronecker power of a tensor is continuous. -/
@[fun_prop]
theorem continuous_tpow (d : ℕ) :
    Continuous (fun T : Cslib.Tensor 𝕜 X Y Z ↦ tpow d T) := by
  refine continuous_pi fun x => continuous_pi fun y => continuous_pi fun z => ?_
  refine continuous_finsetProd (Finset.univ : Finset (Fin d)) fun i _ => ?_
  fun_prop

/-- Restriction preserves border rank upper bounds. -/
theorem HasBorderRankLe.of_isRestriction [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Cslib.Tensor 𝕜 X Y Z} {S : Cslib.Tensor 𝕜 X' Y' Z'} {r : ℕ}
    (h : IsRestriction T S) (hS : HasBorderRankLe r S) : HasBorderRankLe r T := by
  obtain ⟨α, β, γ, rfl⟩ := h
  have hmem : restrict α β γ S ∈ closure (restrict α β γ '' {U | Cslib.Tensor.Rank r U}) :=
    image_closure_subset_closure_image (continuous_restrict α β γ) (Set.mem_image_of_mem _ hS)
  refine closure_mono ?_ hmem
  rintro _ ⟨U, hU, rfl⟩
  exact Cslib.Tensor.Rank.of_isRestriction ⟨α, β, γ, rfl⟩ hU

/-- Border rank is monotone under tensor restriction. -/
theorem borderRank_le_of_isRestriction [Fintype X'] [Fintype Y'] [Fintype Z']
    {T : Cslib.Tensor 𝕜 X Y Z} {S : Cslib.Tensor 𝕜 X' Y' Z'}
    (h : IsRestriction T S) : borderRank T ≤ borderRank S :=
  Nat.sInf_le ((hasBorderRankLe_borderRank S).of_isRestriction h)

/-- Topological degeneration: `T'` lies in the closure of all restrictions of `T`. -/
def IsTopDegeneration [Fintype X'] [Fintype Y'] [Fintype Z']
    (T' : Cslib.Tensor 𝕜 X Y Z) (T : Cslib.Tensor 𝕜 X' Y' Z') : Prop :=
  T' ∈ closure {U : Cslib.Tensor 𝕜 X Y Z | IsRestriction U T}

/-- Upper semicontinuity of border rank under topological degeneration. -/
theorem HasBorderRankLe.of_isTopDegeneration [Fintype X'] [Fintype Y'] [Fintype Z']
    {T' : Cslib.Tensor 𝕜 X Y Z} {T : Cslib.Tensor 𝕜 X' Y' Z'} {r : ℕ}
    (h : IsTopDegeneration T' T) (hT : HasBorderRankLe r T) : HasBorderRankLe r T' := by
  have hsub : {U : Cslib.Tensor 𝕜 X Y Z | IsRestriction U T} ⊆
      closure {S : Cslib.Tensor 𝕜 X Y Z | Cslib.Tensor.Rank r S} :=
    fun _ hU => hT.of_isRestriction hU
  exact (closure_minimal hsub isClosed_closure) h

/-- Border rank does not increase under topological degeneration. -/
theorem borderRank_le_of_isTopDegeneration [Fintype X'] [Fintype Y'] [Fintype Z']
    {T' : Cslib.Tensor 𝕜 X Y Z} {T : Cslib.Tensor 𝕜 X' Y' Z'}
    (h : IsTopDegeneration T' T) : borderRank T' ≤ borderRank T :=
  Nat.sInf_le ((hasBorderRankLe_borderRank T).of_isTopDegeneration h)

/-- Border rank is submultiplicative under Kronecker product. -/
theorem HasBorderRankLe.tprod {r r' : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    {T' : Cslib.Tensor 𝕜 X' Y' Z'} (h : HasBorderRankLe r T) (h' : HasBorderRankLe r' T') :
    HasBorderRankLe (r * r') (tprod T T') := by
  have hp : (T, T') ∈ closure ({S | Cslib.Tensor.Rank r S} ×ˢ {S' | Cslib.Tensor.Rank r' S'}) := by
    rw [closure_prod_eq]
    exact ⟨h, h'⟩
  have hmem := image_closure_subset_closure_image (continuous_tprod (𝕜 := 𝕜)
    (X := X) (Y := Y) (Z := Z) (X' := X') (Y' := Y') (Z' := Z')) (Set.mem_image_of_mem _ hp)
  refine closure_mono ?_ hmem
  rintro _ ⟨⟨S, S'⟩, ⟨hS, hS'⟩, rfl⟩
  exact hS.tprod hS'

/-- Border rank is submultiplicative under Kronecker product. -/
theorem borderRank_tprod_le [Finite X] [Finite Y] [Finite X'] [Finite Y']
    (T : Cslib.Tensor 𝕜 X Y Z) (T' : Cslib.Tensor 𝕜 X' Y' Z') :
    borderRank (tprod T T') ≤ borderRank T * borderRank T' :=
  Nat.sInf_le ((hasBorderRankLe_borderRank T).tprod (hasBorderRankLe_borderRank T'))

/-- Border rank is submultiplicative under Kronecker powers. -/
theorem HasBorderRankLe.tpow {r : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    (h : HasBorderRankLe r T) (d : ℕ) : HasBorderRankLe (r ^ d) (tpow d T) := by
  have hmem := image_closure_subset_closure_image (continuous_tpow (𝕜 := 𝕜) (X := X) (Y := Y)
    (Z := Z) d) (Set.mem_image_of_mem _ h)
  refine closure_mono ?_ hmem
  rintro _ ⟨S, hS, rfl⟩
  exact hS.tpow d

/-- Border rank is submultiplicative under Kronecker powers. -/
theorem borderRank_tpow_le [Finite X] [Finite Y] (T : Cslib.Tensor 𝕜 X Y Z) (d : ℕ) :
    borderRank (tpow d T) ≤ borderRank T ^ d :=
  Nat.sInf_le ((hasBorderRankLe_borderRank T).tpow d)

/-- Reindexing preserves border rank. -/
theorem borderRank_reindex [Finite X] [Finite Y] [Finite Z]
    [Finite X'] [Finite Y'] [Finite Z']
    (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Cslib.Tensor 𝕜 X Y Z) :
    borderRank (reindex e₁ e₂ e₃ T) = borderRank T := by
  cases nonempty_fintype X; cases nonempty_fintype Y; cases nonempty_fintype Z
  cases nonempty_fintype X'; cases nonempty_fintype Y'; cases nonempty_fintype Z'
  exact le_antisymm (borderRank_le_of_isRestriction (isRestriction_reindex e₁ e₂ e₃ T))
    (borderRank_le_of_isRestriction (isRestriction_of_reindex e₁ e₂ e₃ T))

/-- Swapping legs 1 and 2 preserves border rank upper bounds. -/
theorem HasBorderRankLe.swap12 {r : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    (h : HasBorderRankLe r T) : HasBorderRankLe r (Cslib.Tensor.swap12 T) := by
  have hcont : Continuous (fun S : Cslib.Tensor 𝕜 X Y Z ↦ Cslib.Tensor.swap12 S) :=
    continuous_pi fun y => continuous_pi fun x => continuous_pi fun z => by
      change Continuous (fun S : Cslib.Tensor 𝕜 X Y Z ↦ S x y z)
      fun_prop
  refine closure_mono (fun _ hmem => ?_) (image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem _ h))
  rcases hmem with ⟨S, hS, rfl⟩
  exact hS.swap12

/-- Swapping legs 2 and 3 preserves border rank upper bounds. -/
theorem HasBorderRankLe.swap23 {r : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    (h : HasBorderRankLe r T) : HasBorderRankLe r (Cslib.Tensor.swap23 T) := by
  have hcont : Continuous (fun S : Cslib.Tensor 𝕜 X Y Z ↦ Cslib.Tensor.swap23 S) :=
    continuous_pi fun x => continuous_pi fun z => continuous_pi fun y => by
      change Continuous (fun S : Cslib.Tensor 𝕜 X Y Z ↦ S x y z)
      fun_prop
  refine closure_mono (fun _ hmem => ?_) (image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem _ h))
  rcases hmem with ⟨S, hS, rfl⟩
  exact hS.swap23

/-- Swapping legs 1 and 3 preserves border rank upper bounds. -/
theorem HasBorderRankLe.swap13 {r : ℕ} {T : Cslib.Tensor 𝕜 X Y Z}
    (h : HasBorderRankLe r T) : HasBorderRankLe r (Cslib.Tensor.swap13 T) := by
  have hcont : Continuous (fun S : Cslib.Tensor 𝕜 X Y Z ↦ Cslib.Tensor.swap13 S) :=
    continuous_pi fun z => continuous_pi fun y => continuous_pi fun x => by
      change Continuous (fun S : Cslib.Tensor 𝕜 X Y Z ↦ S x y z)
      fun_prop
  refine closure_mono (fun _ hmem => ?_) (image_closure_subset_closure_image hcont
    (Set.mem_image_of_mem _ h))
  rcases hmem with ⟨S, hS, rfl⟩
  exact hS.swap13

/-- Swapping legs 1 and 2 preserves border rank. -/
theorem borderRank_swap12 [Finite X] [Finite Y] (T : Cslib.Tensor 𝕜 X Y Z) :
    borderRank (swap12 T) = borderRank T :=
  le_antisymm (Nat.sInf_le (hasBorderRankLe_borderRank T).swap12)
    (Nat.sInf_le (by simpa [swap12_swap12] using (hasBorderRankLe_borderRank (swap12 T)).swap12))

/-- Swapping legs 2 and 3 preserves border rank. -/
theorem borderRank_swap23 [Finite X] [Finite Y] [Finite Z] (T : Cslib.Tensor 𝕜 X Y Z) :
    borderRank (swap23 T) = borderRank T :=
  le_antisymm (Nat.sInf_le (hasBorderRankLe_borderRank T).swap23)
    (Nat.sInf_le (by simpa [swap23_swap23] using (hasBorderRankLe_borderRank (swap23 T)).swap23))

/-- Swapping legs 1 and 3 preserves border rank. -/
theorem borderRank_swap13 [Finite X] [Finite Y] [Finite Z] (T : Cslib.Tensor 𝕜 X Y Z) :
    borderRank (swap13 T) = borderRank T :=
  le_antisymm (Nat.sInf_le (hasBorderRankLe_borderRank T).swap13)
    (Nat.sInf_le (by simpa [swap13_swap13] using (hasBorderRankLe_borderRank (swap13 T)).swap13))

/-- Helper: `((n : ℂ) + 1)⁻¹ → 0` as `n → ∞`. -/
private theorem tendsto_inv_nat_add_one_complex :
    Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
  have hR : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hC : Tendsto (fun n : ℕ => Complex.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hR
  convert hC using 1
  funext n
  simp

/-- A polynomial degeneration over `ℂ` implies a topological degeneration. -/
theorem isTopDegeneration_of_isDegen [Fintype X'] [Fintype Y'] [Fintype Z']
    {h : ℕ} {T : Cslib.Tensor ℂ X Y Z} {S : Cslib.Tensor ℂ X' Y' Z'}
    (hd : IsDegen h T S) : IsTopDegeneration T S := by
  obtain ⟨α, β, γ, E, hE⟩ := hd
  let t : ℕ → ℂ := fun n => ((n : ℂ) + 1)⁻¹
  have ht_ne : ∀ n, t n ≠ 0 := fun n => inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℂ)) := tendsto_inv_nat_add_one_complex
  let seq : ℕ → Cslib.Tensor ℂ X Y Z := fun n =>
    restrict (α.map (Polynomial.evalRingHom (t n))) (β.map (Polynomial.evalRingHom (t n)))
      (((t n) ^ h)⁻¹ • γ.map (Polynomial.evalRingHom (t n))) S
  have hseq_mem : ∀ n, IsRestriction (seq n) S := fun n => ⟨_, _, _, rfl⟩
  have hseq_eq : ∀ n x y z, seq n x y z = T x y z + t n * (E x y z).eval (t n) := by
    intro n x y z
    have hmap := congrFun (congrFun (congrFun (map_restrict (Polynomial.evalRingHom (t n))
      α β γ (S.map Polynomial.C)) x) y) z
    have hS : (S.map Polynomial.C).map (Polynomial.evalRingHom (t n)) = S := by
      funext a b c
      simp [Cslib.Tensor.map]
    rw [hS] at hmap
    have h1 : seq n x y z = ((t n) ^ h)⁻¹ *
        (restrict α β γ (S.map Polynomial.C) x y z).eval (t n) := by
      have hLHS : seq n x y z = ((t n) ^ h)⁻¹ *
          restrict (α.map (Polynomial.evalRingHom (t n))) (β.map (Polynomial.evalRingHom (t n)))
            (γ.map (Polynomial.evalRingHom (t n))) S x y z := by
        simp only [seq, restrict, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => by ring
      rw [hLHS, ← hmap]
      rfl
    rw [h1, hE]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hpow : (t n) ^ h ≠ 0 := pow_ne_zero h (ht_ne n)
    field_simp [hpow]
    ring
  refine mem_closure_of_tendsto (b := atTop) ?_ (Eventually.of_forall hseq_mem)
  rw [tendsto_pi_nhds]; intro x
  rw [tendsto_pi_nhds]; intro y
  rw [tendsto_pi_nhds]; intro z
  have heval : Tendsto (fun n => (E x y z).eval (t n)) atTop (𝓝 ((E x y z).eval 0)) :=
    ((E x y z).continuous_aeval.continuousAt).tendsto.comp ht_lim
  have hprod : Tendsto (fun n => T x y z + t n * (E x y z).eval (t n)) atTop
      (𝓝 (T x y z + 0 * (E x y z).eval 0)) :=
    tendsto_const_nhds.add (ht_lim.mul heval)
  simpa [hseq_eq] using hprod

/-- Polynomial degeneration from `unit r` over `ℂ` implies topological border rank at most `r`. -/
theorem hasBorderRankLe_of_isDegen {h r : ℕ} {T : Cslib.Tensor ℂ X Y Z}
    (hd : IsDegen h T (unit r)) : HasBorderRankLe r T :=
  (hasBorderRankLe_of_rank
    (IsRestriction.refl (unit r : Cslib.Tensor ℂ _ _ _))).of_isTopDegeneration
      (isTopDegeneration_of_isDegen hd)

/-- Topological border rank is at most algebraic border rank over `ℂ`. -/
theorem borderRank_le_algBorderRank [Finite X] [Finite Y] (T : Cslib.Tensor ℂ X Y Z) :
    borderRank T ≤ algBorderRank T := by
  obtain ⟨h, hd⟩ := hasAlgBorderRankLe_algBorderRank T
  exact Nat.sInf_le (hasBorderRankLe_of_isDegen hd)

end BorderRank

section WaringRank

variable {R : Type*} [CommSemiring R] {X : Type*}

/-- A 3-way tensor `T : Cslib.Tensor R X X X` is symmetric if it is invariant under all
permutations of its three arguments. -/
def IsSymmetric (T : Cslib.Tensor R X X X) : Prop :=
  (∀ x y z, T x y z = T y x z) ∧ (∀ x y z, T x y z = T x z y)

omit [CommSemiring R] in
/-- Constructor for `IsSymmetric`. -/
theorem isSymmetric_mk {T : Cslib.Tensor R X X X}
    (h12 : ∀ x y z, T x y z = T y x z) (h23 : ∀ x y z, T x y z = T x z y) :
    IsSymmetric T :=
  ⟨h12, h23⟩

/-- A symmetric tensor has Waring rank at most `r` if it is a sum of `r` symmetric cubes
`a_k ⊗ a_k ⊗ a_k`. -/
def HasWaringRankLe (r : ℕ) (T : Cslib.Tensor R X X X) : Prop :=
  ∃ a : Fin r → X → R, ∀ x y z, T x y z = ∑ k, a k x * a k y * a k z

/-- Constructor for `HasWaringRankLe`. -/
theorem hasWaringRankLe_mk {r : ℕ} {T : Cslib.Tensor R X X X}
    (a : Fin r → X → R) (ha : ∀ x y z, T x y z = ∑ k, a k x * a k y * a k z) :
    HasWaringRankLe r T :=
  ⟨a, ha⟩

/-- Waring rank of a symmetric 3-way tensor. -/
noncomputable def waringRank (T : Cslib.Tensor R X X X) : ℕ :=
  sInf {r : ℕ | HasWaringRankLe r T}

/-- `HasWaringRankLe r T` implies `waringRank T ≤ r`. -/
theorem waringRank_le_of_hasWaringRankLe {r : ℕ} {T : Cslib.Tensor R X X X}
    (h : HasWaringRankLe r T) : waringRank T ≤ r :=
  Nat.sInf_le h

/-- Every Waring rank bound implies an ordinary tensor rank bound. -/
theorem rank_of_hasWaringRankLe {r : ℕ} {T : Cslib.Tensor R X X X}
    (h : HasWaringRankLe r T) : Cslib.Tensor.Rank r T := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Matrix.of fun k x => a k x, Matrix.of fun k y => a k y,
    Matrix.of fun z k => a k z, ?_⟩
  funext x y z
  rw [restrict_unit, ha x y z]
  rfl

/-- Waring rank bounds are monotone in `r`. -/
theorem HasWaringRankLe.mono {r r' : ℕ} {T : Cslib.Tensor R X X X}
    (h : HasWaringRankLe r T) (hr : r ≤ r') : HasWaringRankLe r' T := by
  classical
  obtain ⟨a, ha⟩ := h
  refine ⟨fun k x => if hk : k.val < r then a ⟨k.val, hk⟩ x else 0, fun x y z => ?_⟩
  rw [ha x y z]
  have hsum : ∑ k : Fin r', (if hk : k.val < r then a ⟨k.val, hk⟩ x else 0) *
      (if hk : k.val < r then a ⟨k.val, hk⟩ y else 0) *
      (if hk : k.val < r then a ⟨k.val, hk⟩ z else 0) =
      ∑ k : Fin r', if hk : k.val < r then a ⟨k.val, hk⟩ x * a ⟨k.val, hk⟩ y * a ⟨k.val, hk⟩ z
        else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [hsum]
  have hfilt : (∑ k : Fin r',
      if hk : k.val < r then a ⟨k.val, hk⟩ x * a ⟨k.val, hk⟩ y * a ⟨k.val, hk⟩ z else 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin r' => k.val < r),
        if hk : k.val < r then a ⟨k.val, hk⟩ x * a ⟨k.val, hk⟩ y * a ⟨k.val, hk⟩ z else 0 := by
    refine (Finset.sum_filter_of_ne fun k _ hne => ?_).symm
    by_contra hlt
    exact hne (by simp [hlt])
  rw [hfilt]
  refine Finset.sum_bij (fun k _ => Fin.castLE hr k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.is_lt]
  · intro k₁ _ k₂ _ h12
    exact Fin.ext (by simpa using congrArg Fin.val h12)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨⟨b.val, hb⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro k _
    simp

/-- Waring border rank at most `r`: `T` lies in the closure of tensors of Waring rank `≤ r`. -/
def HasWaringBorderRankLe {𝕜 : Type*} [NormedField 𝕜] (r : ℕ)
    (T : Cslib.Tensor 𝕜 X X X) : Prop :=
  T ∈ closure {S : Cslib.Tensor 𝕜 X X X | HasWaringRankLe r S}

/-- Waring border rank of a 3-way tensor over a normed field. -/
noncomputable def waringBorderRank {𝕜 : Type*} [NormedField 𝕜]
    (T : Cslib.Tensor 𝕜 X X X) : ℕ :=
  sInf {r : ℕ | HasWaringBorderRankLe r T}

/-- `HasWaringBorderRankLe r T` implies `waringBorderRank T ≤ r`. -/
theorem waringBorderRank_le_of_hasWaringBorderRankLe {𝕜 : Type*} [NormedField 𝕜] {r : ℕ}
    {T : Cslib.Tensor 𝕜 X X X} (h : HasWaringBorderRankLe r T) : waringBorderRank T ≤ r :=
  Nat.sInf_le h

/-- Waring rank at most `r` implies Waring border rank at most `r`. -/
theorem hasWaringBorderRankLe_of_hasWaringRankLe {𝕜 : Type*} [NormedField 𝕜] {r : ℕ}
    {T : Cslib.Tensor 𝕜 X X X} (h : HasWaringRankLe r T) : HasWaringBorderRankLe r T :=
  subset_closure h

/-- Waring border rank at most `r` implies ordinary border rank at most `r`. -/
theorem hasBorderRankLe_of_hasWaringBorderRankLe {𝕜 : Type*} [NormedField 𝕜] {r : ℕ}
    {T : Cslib.Tensor 𝕜 X X X} (h : HasWaringBorderRankLe r T) : HasBorderRankLe r T :=
  closure_mono (fun _ hS => rank_of_hasWaringRankLe hS) h

/-- A polynomial Waring degeneration over `ℂ` implies `HasWaringBorderRankLe r T`.
Specifically, if `∑ k, c_k * L_k(t)_x * L_k(t)_y * L_k(t)_z = γ * t^h * T x y z + t^(h+1) * E`
with `γ ≠ 0`, then `T` has Waring border rank at most `r` over `ℂ`. -/
theorem hasWaringBorderRankLe_of_polyDegen {r h : ℕ} {T : Cslib.Tensor ℂ X X X}
    (lam : Fin r → ℂ) (L : Fin r → X → Polynomial ℂ) (E : Cslib.Tensor (Polynomial ℂ) X X X)
    (γ : ℂ) (hγ : γ ≠ 0)
    (hpoly : ∀ x y z, ∑ k, Polynomial.C (lam k) * L k x * L k y * L k z =
      Polynomial.C γ * Polynomial.X ^ h * Polynomial.C (T x y z) +
        Polynomial.X ^ (h + 1) * E x y z) :
    HasWaringBorderRankLe r T := by
  let t : ℕ → ℂ := fun n => ((n : ℂ) + 1)⁻¹
  have ht_ne : ∀ n, t n ≠ 0 := fun n => inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℂ)) := tendsto_inv_nat_add_one_complex
  have exists_cbrt : ∀ w : ℂ, ∃ z : ℂ, z ^ 3 = w := fun w => by
    by_cases hw : w = 0
    · exact ⟨0, by simp [hw]⟩
    · refine ⟨Complex.exp (Complex.log w / 3), ?_⟩
      rw [← Complex.exp_nat_mul]
      have : (3 : ℕ) * (Complex.log w / 3) = Complex.log w := by push_cast; ring
      rw [this, Complex.exp_log hw]
  choose μ hμ using fun (n : ℕ) (k : Fin r) => exists_cbrt (lam k / (γ * (t n) ^ h))
  let seq : ℕ → Cslib.Tensor ℂ X X X := fun n x y z =>
    ∑ k, (μ n k * (L k x).eval (t n)) * (μ n k * (L k y).eval (t n)) *
      (μ n k * (L k z).eval (t n))
  have hseq_mem : ∀ n, HasWaringRankLe r (seq n) := fun n =>
    ⟨fun k x => μ n k * (L k x).eval (t n), fun _ _ _ => rfl⟩
  have hseq_eq : ∀ n x y z, seq n x y z = T x y z + t n * ((E x y z).eval (t n) / γ) := by
    intro n x y z
    have hmul : ∀ k : Fin r,
        (μ n k * (L k x).eval (t n)) * (μ n k * (L k y).eval (t n)) *
          (μ n k * (L k z).eval (t n)) =
        (lam k / (γ * (t n) ^ h)) *
          ((L k x).eval (t n) * (L k y).eval (t n) * (L k z).eval (t n)) := by
      intro k
      calc (μ n k * (L k x).eval (t n)) * (μ n k * (L k y).eval (t n)) *
            (μ n k * (L k z).eval (t n))
          = (μ n k) ^ 3 * ((L k x).eval (t n) * (L k y).eval (t n) * (L k z).eval (t n)) := by
              ring
        _ = (lam k / (γ * (t n) ^ h)) *
            ((L k x).eval (t n) * (L k y).eval (t n) * (L k z).eval (t n)) := by
              rw [hμ n k]
    have hev := congrArg (Polynomial.evalRingHom (t n)) (hpoly x y z)
    simp only [map_sum, map_add, map_mul, map_pow, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X] at hev
    simp only [seq, hmul]
    have hdiv : (∑ k : Fin r, lam k / (γ * (t n) ^ h) *
        ((L k x).eval (t n) * (L k y).eval (t n) * (L k z).eval (t n))) =
        (∑ k : Fin r, lam k * (L k x).eval (t n) * (L k y).eval (t n) *
          (L k z).eval (t n)) / (γ * (t n) ^ h) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hdiv, hev]
    have hth : (t n) ^ h ≠ 0 := pow_ne_zero h (ht_ne n)
    field_simp [hγ, hth]
    ring
  refine mem_closure_of_tendsto (b := atTop) ?_ (Eventually.of_forall hseq_mem)
  rw [tendsto_pi_nhds]; intro x
  rw [tendsto_pi_nhds]; intro y
  rw [tendsto_pi_nhds]; intro z
  have heval : Tendsto (fun n => (E x y z).eval (t n) / γ) atTop (𝓝 ((E x y z).eval 0 / γ)) :=
    (((E x y z).continuous_aeval.continuousAt).tendsto.comp ht_lim).div_const γ
  have hprod := tendsto_const_nhds (x := T x y z) |>.add (ht_lim.mul heval)
  simpa [hseq_eq] using hprod

end WaringRank

section MatrixMultiplicationExponent

/-- The exponent `ω` of matrix multiplication defined via border rank:
`ω = inf { τ : ℝ | ∃ C > 0, ∀ n ≥ 1, borderRank (mm n n n) ≤ C * n ^ τ }`. -/
noncomputable def borderMatrixMulExponent : ℝ :=
  sInf {τ : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) ≤ C * (n : ℝ) ^ τ}

/-- The exponent `ω` of matrix multiplication defined via exact tensor rank:
`ω_exact = inf { τ : ℝ | ∃ C > 0, ∀ n ≥ 1, tensorRank (mm n n n) ≤ C * n ^ τ }`. -/
noncomputable def exactMatrixMulExponent : ℝ :=
  sInf {τ : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (tensorRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) ≤ C * (n : ℝ) ^ τ}

/-- The exponent of matrix multiplication defined via algebraic border rank. -/
noncomputable def algBorderMatrixMulExponent : ℝ :=
  sInf {τ : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (algBorderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) ≤ C * (n : ℝ) ^ τ}

/-- Matrix flattening of a 3-way tensor in the first mode: entry `(x, (y, z))` is `T x y z`. -/
def flattenA {R X Y Z : Type*} (T : Cslib.Tensor R X Y Z) : Matrix X (Y × Z) R :=
  Matrix.of fun x p => T x p.1 p.2

/-- The `A`-flattening of a tensor of rank at most `r` has matrix rank at most `r`. -/
theorem rank_flattenA_le_of_rank {K X Y Z : Type*} [Field K] [Fintype Y] [Fintype Z]
    {r : ℕ} {T : Cslib.Tensor K X Y Z} (h : Cslib.Tensor.Rank r T) :
    (flattenA T).rank ≤ r := by
  obtain ⟨α, β, γ, rfl⟩ := h
  let L : Matrix X (Fin r) K := αᵀ
  let R : Matrix (Fin r) (Y × Z) K := Matrix.of fun k p => β k p.1 * γ p.2 k
  have hfac : flattenA (restrict α β γ (unit r)) = L * R := by
    ext x ⟨y, z⟩
    simp only [flattenA, Matrix.of_apply, restrict_unit, Matrix.mul_apply, L, R,
      Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L |>.trans_eq
    (Fintype.card_fin r))

/-- The `A`-flattening of `mm n n n` has matrix rank `n ^ 2`. -/
theorem rank_flattenA_mm {K : Type*} [Field K] (n : ℕ) :
    (flattenA (Cslib.Tensor.mm n n n : Cslib.Tensor K _ _ _)).rank = n ^ 2 := by
  classical
  let A := flattenA (Cslib.Tensor.mm n n n : Cslib.Tensor K _ _ _)
  refine le_antisymm ?_ ?_
  · calc A.rank ≤ Fintype.card (Fin n × Fin n) := Matrix.rank_le_card_height A
      _ = n ^ 2 := by simp [sq]
  · by_cases hn : n = 0
    · subst hn; simp
    · let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      let B : Matrix ((Fin n × Fin n) × (Fin n × Fin n)) (Fin n × Fin n) K :=
        Matrix.of fun p a => if p = ((a.2, z0), (a.1, z0)) then 1 else 0
      have hAB : A * B = 1 := by
        ext ⟨i, j⟩ ⟨i', j'⟩
        simp only [Matrix.mul_apply, A, B, flattenA, Matrix.of_apply, mm_apply, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Prod.mk.injEq]
        by_cases h : i = i' ∧ j = j'
        · simp [h]
        · simp [h]
      calc n ^ 2 = Fintype.card (Fin n × Fin n) := by simp [sq]
        _ = (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) K).rank := Matrix.rank_one.symm
        _ = (A * B).rank := by rw [hAB]
        _ ≤ A.rank := Matrix.rank_mul_le_left A B

/-- The `A`-flattening map is continuous. -/
@[fun_prop]
private theorem continuous_flattenA {𝕜 X Y Z : Type*} [TopologicalSpace 𝕜] :
    Continuous (fun T : Cslib.Tensor 𝕜 X Y Z ↦ flattenA T) := by
  refine continuous_matrix fun x p => ?_
  change Continuous (fun T : Cslib.Tensor 𝕜 X Y Z ↦ T x p.1 p.2)
  fun_prop

private theorem linearIndependent_row_iff_det_submatrix_ne_zero {K m n : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Finite n] {A : Matrix m n K} :
    LinearIndependent K A.row ↔ ∃ e : m ↪ n, (A.submatrix id e).det ≠ 0 := by
  have : Fintype n := Fintype.ofFinite n
  refine ⟨fun h => ?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : Fintype.card m = Fintype.card κ := by
      rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
        ← Matrix.rank_eq_finrank_span_cols, h.rank_matrix]
    let e : m ↪ n := (Fintype.equivOfCardEq hcard).toEmbedding.trans ⟨a, ha⟩
    have hcol : LinearIndependent K (A.submatrix id e).col :=
      hli.comp _ (Fintype.equivOfCardEq hcard).injective
    exact ⟨e, ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_col_iff_isUnit.1 hcol)).ne_zero⟩
  · exact LinearIndependent.of_comp (LinearMap.funLeft K K e)
      (Matrix.linearIndependent_rows_of_det_ne_zero he)

/-- Over a field, a matrix has rank at least `p` iff some `p × p` minor is nonzero. -/
theorem le_rank_iff_exists_det_submatrix_ne_zero {K m n : Type*} [Field K] [Finite m] [Fintype n]
    {A : Matrix m n K} {p : ℕ} :
    p ≤ A.rank ↔ ∃ (r : Fin p ↪ m) (c : Fin p ↪ n), (A.submatrix r c).det ≠ 0 := by
  refine ⟨fun hp => ?_, fun ⟨r, c, h⟩ => ?_⟩
  · obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
    have : Finite κ := Finite.of_injective a ha
    have : Fintype κ := Fintype.ofFinite κ
    have hcard : A.rank = Fintype.card κ := by
      rw [linearIndependent_iff_card_eq_finrank_span.1 hli, Set.finrank, hspan,
        Matrix.rank_eq_finrank_span_row]
    let r : Fin p ↪ m :=
      ((Fin.castLEEmb (hcard ▸ hp)).trans (Fintype.equivFin κ).symm.toEmbedding).trans ⟨a, ha⟩
    have hr : LinearIndependent K (A.submatrix r id).row :=
      hli.comp _ (Fin.castLEEmb _ |>.trans (Fintype.equivFin κ).symm.toEmbedding).injective
    obtain ⟨c, hc⟩ := linearIndependent_row_iff_det_submatrix_ne_zero.1 hr
    exact ⟨r, c, by rwa [Matrix.submatrix_submatrix] at hc⟩
  · classical
    simpa [Matrix.rank_of_det_ne_zero h] using Matrix.rank_submatrix_le A r c

/-- Over a field, a matrix has rank at most `p` iff every `(p + 1) × (p + 1)` minor vanishes. -/
theorem rank_le_iff_forall_det_submatrix_eq_zero {K m n : Type*} [Field K] [Finite m] [Fintype n]
    {A : Matrix m n K} {p : ℕ} :
    A.rank ≤ p ↔ ∀ (r : Fin (p + 1) ↪ m) (c : Fin (p + 1) ↪ n), (A.submatrix r c).det = 0 := by
  rw [← not_lt, Nat.lt_iff_add_one_le, le_rank_iff_exists_det_submatrix_ne_zero]
  simp only [not_exists, ne_eq, not_not]

/-- Closedness of `{ M : Matrix m n 𝕜 | M.rank ≤ r }` over any Hausdorff topological field. -/
theorem isClosed_matrix_rank_le {𝕜 m n : Type*} [Field 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] [T2Space 𝕜] [Finite m] [Fintype n] (r : ℕ) :
    IsClosed {M : Matrix m n 𝕜 | M.rank ≤ r} := by
  have hchar : {M : Matrix m n 𝕜 | M.rank ≤ r} =
      ⋂ (f : Fin (r + 1) ↪ m) (g : Fin (r + 1) ↪ n),
        {M : Matrix m n 𝕜 | (M.submatrix f g).det = 0} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, rank_le_iff_forall_det_submatrix_eq_zero]
  rw [hchar]
  refine isClosed_iInter fun f => isClosed_iInter fun g => ?_
  exact isClosed_eq ((continuous_id.matrix_submatrix f g).matrix_det) continuous_const

/-- Matrix flattening lower bound for topological border rank. -/
theorem rank_flattenA_le_borderRank {𝕜 X Y Z : Type*} [NormedField 𝕜]
    [Finite X] [Fintype Y] [Fintype Z] (T : Cslib.Tensor 𝕜 X Y Z) :
    (flattenA T).rank ≤ borderRank T := by
  have hcl : IsClosed {S : Cslib.Tensor 𝕜 X Y Z | (flattenA S).rank ≤ borderRank T} :=
    (isClosed_matrix_rank_le (𝕜 := 𝕜) (borderRank T)).preimage continuous_flattenA
  have hsub : {S : Cslib.Tensor 𝕜 X Y Z | Cslib.Tensor.Rank (borderRank T) S} ⊆
      {S : Cslib.Tensor 𝕜 X Y Z | (flattenA S).rank ≤ borderRank T} :=
    fun _ hS => rank_flattenA_le_of_rank hS
  exact (closure_minimal hsub hcl) (hasBorderRankLe_borderRank T)

/-- Border rank of `n × n` matrix multiplication is at least `n ^ 2`. -/
theorem sq_le_borderRank_mm {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) :
    n ^ 2 ≤ borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor 𝕜 _ _ _) := by
  have h := rank_flattenA_le_borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor 𝕜 _ _ _)
  rwa [rank_flattenA_mm (K := 𝕜)] at h

/-- Helper: any exponent `τ` bounding `n ^ 2 ≤ C * n ^ τ` for all `n ≥ 1` satisfies `2 ≤ τ`. -/
private theorem two_le_of_sq_le_mul_rpow {τ C : ℝ}
    (hb : ∀ n : ℕ, 1 ≤ n → ((n ^ 2 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ τ) : 2 ≤ τ := by
  by_contra hlt
  push Not at hlt
  have hδ : 0 < 2 - τ := by linarith
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 - τ)) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend (max C 1 + 1)).exists_forall_of_atTop
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have h1 : (m : ℝ) ^ (2 : ℝ) ≤ C * (m : ℝ) ^ τ := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa [Nat.cast_pow] using hb m hm1
  have h2 : C < (m : ℝ) ^ (2 - τ) := by
    have := hN m (le_max_left N 1)
    linarith [le_max_left C 1]
  have h3 : C * (m : ℝ) ^ τ < (m : ℝ) ^ (2 : ℝ) := by
    calc C * (m : ℝ) ^ τ < (m : ℝ) ^ (2 - τ) * (m : ℝ) ^ τ :=
          mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hm_pos τ)
      _ = (m : ℝ) ^ ((2 - τ) + τ) := (Real.rpow_add hm_pos _ _).symm
      _ = (m : ℝ) ^ (2 : ℝ) := by ring_nf
  linarith

private theorem two_le_of_mem_borderExpSet {τ : ℝ}
    (hτ : τ ∈ {τ : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) ≤ C * (n : ℝ) ^ τ}) :
    2 ≤ τ := by
  rcases hτ with ⟨_, _, hb⟩
  exact two_le_of_sq_le_mul_rpow fun n hn =>
    (show ((n ^ 2 : ℕ) : ℝ) ≤ (borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) by
      exact_mod_cast sq_le_borderRank_mm (𝕜 := ℂ) n).trans (hb n hn)

private theorem bddBelow_borderExpSet :
    BddBelow {τ : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) ≤ C * (n : ℝ) ^ τ} :=
  ⟨2, fun _ hτ => two_le_of_mem_borderExpSet hτ⟩

private theorem bddBelow_exactExpSet :
    BddBelow {τ : ℝ | ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (tensorRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) ≤ C * (n : ℝ) ^ τ} :=
  ⟨2, fun _ ⟨_, _, hb⟩ => two_le_of_sq_le_mul_rpow fun n hn =>
    (show ((n ^ 2 : ℕ) : ℝ) ≤ (tensorRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) by
      exact_mod_cast (sq_le_borderRank_mm (𝕜 := ℂ) n).trans
        (borderRank_le_tensorRank _)).trans (hb n hn)⟩

/-- `2 ≤ borderMatrixMulExponent`. -/
theorem two_le_borderMatrixMulExponent : 2 ≤ borderMatrixMulExponent := by
  refine le_csInf ?_ (fun _ hτ => two_le_of_mem_borderExpSet hτ)
  refine ⟨3, 1, one_pos, fun n _ => ?_⟩
  have h1 : borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) ≤ n * n * n :=
    (borderRank_le_tensorRank _).trans (Nat.sInf_le (rank_mm n n n))
  calc (borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ)
      ≤ ((n * n * n : ℕ) : ℝ) := by exact_mod_cast h1
    _ = 1 * (n : ℝ) ^ (3 : ℝ) := by
        rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        push_cast; ring

/-- `borderMatrixMulExponent ≤ exactMatrixMulExponent`. -/
theorem borderMatrixMulExponent_le_exact : borderMatrixMulExponent ≤ exactMatrixMulExponent := by
  refine csInf_le_csInf bddBelow_borderExpSet ?_ ?_
  · refine ⟨3, 1, one_pos, fun n _ => ?_⟩
    have h1 : tensorRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) ≤ n * n * n :=
      Nat.sInf_le (rank_mm n n n)
    calc (tensorRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ)
        ≤ ((n * n * n : ℕ) : ℝ) := by exact_mod_cast h1
      _ = 1 * (n : ℝ) ^ (3 : ℝ) := by
        rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        push_cast; ring
  · rintro τ ⟨C, hC, hb⟩
    refine ⟨C, hC, fun n hn => ?_⟩
    have hbr : (borderRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) ≤
        (tensorRank (Cslib.Tensor.mm n n n : Cslib.Tensor ℂ _ _ _) : ℝ) := by
      exact_mod_cast borderRank_le_tensorRank _
    exact hbr.trans (hb n hn)

/-- Helper: grouping `L` unit summands into `⌈L / s⌉` blocks of `s` gives a restriction
`unit L ≤ tprod (unit ((L + s - 1) / s)) (unit s)`. -/
private theorem isRestriction_unit_tprod_ceil {K : Type*} [CommSemiring K] (L s : ℕ) (hs : 1 ≤ s) :
    IsRestriction (unit L : Cslib.Tensor K _ _ _)
      (tprod (unit ((L + s - 1) / s)) (unit s)) := by
  have hle : L ≤ ((L + s - 1) / s) * s := by
    have hdiv := Nat.div_add_mod (L + s - 1) s
    have hmod : (L + s - 1) % s < s := Nat.mod_lt _ (by omega)
    have hcomm : s * ((L + s - 1) / s) = ((L + s - 1) / s) * s := mul_comm _ _
    omega
  rw [tprod_unit_unit]
  exact (isRestriction_unit_of_le hle).trans (isRestriction_of_reindex _ _ _ _)

/-- Recursive border-rank step for Schönhage's equal-size asymptotic sum inequality:
if `s` independent copies of `mm n n n` have border rank at most `R`, then for every `m`,
`borderRank (mm (m * n)) ≤ ((borderRank (mm m) + s - 1) / s) * R`. -/
theorem hasBorderRankLe_mm_mul {s n R : ℕ} (hs : 1 ≤ s)
    (hSR : HasBorderRankLe R (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _)))
    (m : ℕ) :
    HasBorderRankLe (((borderRank (mm m m m : Cslib.Tensor ℂ _ _ _) + s - 1) / s) * R)
      (mm (m * n) (m * n) (m * n) : Cslib.Tensor ℂ _ _ _) := by
  let L := borderRank (mm m m m : Cslib.Tensor ℂ _ _ _)
  let q := (L + s - 1) / s
  have h_mm_prod : IsRestriction (mm (m * n) (m * n) (m * n) : Cslib.Tensor ℂ _ _ _)
      (tprod (mm m m m) (mm n n n)) := by
    rw [tprod_mm_mm]
    exact isRestriction_of_reindex _ _ _ _
  refine HasBorderRankLe.of_isRestriction h_mm_prod ?_
  rw [HasBorderRankLe, mem_closure_iff]
  intro U hUopen hUmem
  have hcontA : Continuous (fun A : Cslib.Tensor ℂ (Fin m × Fin m) (Fin m × Fin m) (Fin m × Fin m) ↦
      tprod A (mm n n n : Cslib.Tensor ℂ _ _ _)) := by
    change Continuous (fun A : Cslib.Tensor ℂ (Fin m × Fin m) (Fin m × Fin m) (Fin m × Fin m) ↦
      (fun p : Cslib.Tensor ℂ (Fin m × Fin m) (Fin m × Fin m) (Fin m × Fin m) ×
          Cslib.Tensor ℂ (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n) ↦ tprod p.1 p.2)
        (A, mm n n n))
    exact (continuous_tprod (𝕜 := ℂ)).comp (continuous_id.prodMk continuous_const)
  obtain ⟨A, hAU, hARank⟩ := (mem_closure_iff.mp (hasBorderRankLe_borderRank
    (mm m m m : Cslib.Tensor ℂ _ _ _))) _ (hUopen.preimage hcontA) hUmem
  have h1 : IsRestriction (tprod A (mm n n n : Cslib.Tensor ℂ _ _ _))
      (tprod (tprod (unit q) (unit s)) (mm n n n)) :=
    IsRestriction.tprod (hARank.trans (isRestriction_unit_tprod_ceil L s hs))
      (IsRestriction.refl _)
  have h2 : IsRestriction (tprod (tprod (unit q) (unit s)) (mm n n n : Cslib.Tensor ℂ _ _ _))
      (tprod (unit q) (dsum fun _ : Fin s => mm n n n)) := by
    rw [dsum_const, tprod_assoc]
    exact isRestriction_reindex _ _ _ _
  have hbr_A : HasBorderRankLe (q * R) (tprod A (mm n n n : Cslib.Tensor ℂ _ _ _)) :=
    ((hasBorderRankLe_of_rank (IsRestriction.refl (unit q))).tprod hSR).of_isRestriction
      (h1.trans h2)
  exact (mem_closure_iff.mp hbr_A) U hUopen hAU

/-- Recursive exact-rank step for Schönhage's equal-size asymptotic sum inequality:
if `s` independent copies of `mm n n n` have exact rank at most `R`, then for every `m`,
`tensorRank (mm (m * n)) ≤ ((tensorRank (mm m) + s - 1) / s) * R`. -/
theorem rank_mm_mul {s n R : ℕ} (hs : 1 ≤ s)
    (hSR : Cslib.Tensor.Rank R (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _)))
    (m : ℕ) :
    Cslib.Tensor.Rank (((tensorRank (mm m m m : Cslib.Tensor ℂ _ _ _) + s - 1) / s) * R)
      (mm (m * n) (m * n) (m * n) : Cslib.Tensor ℂ _ _ _) := by
  let L := tensorRank (mm m m m : Cslib.Tensor ℂ _ _ _)
  let q := (L + s - 1) / s
  have h_mm_prod : IsRestriction (mm (m * n) (m * n) (m * n) : Cslib.Tensor ℂ _ _ _)
      (tprod (mm m m m) (mm n n n)) := by
    rw [tprod_mm_mm]
    exact isRestriction_of_reindex _ _ _ _
  have h1 : IsRestriction (tprod (mm m m m : Cslib.Tensor ℂ _ _ _) (mm n n n))
      (tprod (tprod (unit q) (unit s)) (mm n n n)) :=
    IsRestriction.tprod ((rank_tensorRank _).trans (isRestriction_unit_tprod_ceil L s hs))
      (IsRestriction.refl _)
  have h2 : IsRestriction (tprod (tprod (unit q) (unit s)) (mm n n n : Cslib.Tensor ℂ _ _ _))
      (tprod (unit q) (dsum fun _ : Fin s => mm n n n)) := by
    rw [dsum_const, tprod_assoc]
    exact isRestriction_reindex _ _ _ _
  have hrk : Cslib.Tensor.Rank (q * R)
      (tprod (unit q : Cslib.Tensor ℂ _ _ _) (dsum fun _ : Fin s => mm n n n)) :=
    Cslib.Tensor.Rank.tprod (IsRestriction.refl (unit q)) hSR
  exact hrk.of_isRestriction (h_mm_prod.trans (h1.trans h2))

/-- Helper: flattening rank of `s` disjoint copies of `mm n n n` is at least `s * n ^ 2`. -/
private theorem mul_sq_le_rank_flattenA_dsum_mm (s n : ℕ) (hn : 1 ≤ n) :
    s * n ^ 2 ≤
      (flattenA (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _))).rank := by
  classical
  let z0 : Fin n := ⟨0, by omega⟩
  let A := flattenA (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _))
  let B : Matrix ((Fin s × (Fin n × Fin n)) × (Fin s × (Fin n × Fin n)))
      (Fin s × (Fin n × Fin n)) ℂ :=
    Matrix.of fun p a =>
      if p = ((a.1, (a.2.2, z0)), (a.1, (a.2.1, z0))) then 1 else 0
  have hAB : A * B = 1 := by
    ext ⟨i, ⟨a₁, a₂⟩⟩ ⟨j, ⟨b₁, b₂⟩⟩
    simp only [Matrix.mul_apply, A, B, flattenA, Matrix.of_apply, dsum_apply, mm_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Prod.mk.injEq]
    by_cases h : i = j ∧ a₁ = b₁ ∧ a₂ = b₂
    · rcases h with ⟨rfl, rfl, rfl⟩; simp
    · split_ifs <;> simp_all
  calc s * n ^ 2 = Fintype.card (Fin s × (Fin n × Fin n)) := by simp [sq]
    _ = (1 : Matrix (Fin s × (Fin n × Fin n)) (Fin s × (Fin n × Fin n)) ℂ).rank :=
          Matrix.rank_one.symm
    _ = (A * B).rank := by rw [hAB]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B

/-- Helper: from a monotone `f : ℕ → ℕ` satisfying `f 1 ≤ 1` and
`f (m * n) ≤ ((f m + s - 1) / s) * R` (with `1 ≤ s`, `2 ≤ n`, `s * n ^ 2 ≤ R`),
we have `f N ≤ C * N ^ (logb n (R / s))` for all `N ≥ 1`. -/
private theorem schonhage_recurrence_bound {f : ℕ → ℕ} {s n R : ℕ}
    (hs : 1 ≤ s) (hn : 2 ≤ n) (hR_lb : s * n ^ 2 ≤ R)
    (hf1 : f 1 ≤ 1) (hf_mono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (hf_step : ∀ m, f (m * n) ≤ ((f m + s - 1) / s) * R) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (f N : ℝ) ≤ C * (N : ℝ) ^ Real.logb (n : ℝ) ((R : ℝ) / (s : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := by linarith
  let α : ℝ := (R : ℝ) / (s : ℝ)
  have hα_ge : (4 : ℝ) ≤ α := by
    rw [le_div_iff₀ hs_pos]
    have hn2 : 4 ≤ n ^ 2 := by nlinarith
    have h4 : 4 * s ≤ s * n ^ 2 := by
      calc 4 * s = s * 4 := mul_comm _ _
        _ ≤ s * n ^ 2 := Nat.mul_le_mul_left s hn2
    exact_mod_cast h4.trans hR_lb
  have hα_pos : 0 < α := by linarith
  let C0 : ℝ := 1 + (R : ℝ) / (α - 1)
  have hC0_pos : 0 < C0 := by
    have : 0 ≤ (R : ℝ) / (α - 1) := div_nonneg (Nat.cast_nonneg R) (by linarith)
    linarith
  have hind : ∀ k : ℕ, (f (n ^ k) : ℝ) ≤ C0 * α ^ k - (R : ℝ) / (α - 1) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one, C0]
      have : (f 1 : ℝ) ≤ 1 := by exact_mod_cast hf1
      linarith
    | succ k ih =>
      have hstep : (f (n ^ (k + 1)) : ℝ) ≤ (((f (n ^ k) + s - 1) / s : ℕ) : ℝ) * R := by
        rw [pow_succ]
        exact_mod_cast hf_step (n ^ k)
      have hceil : (((f (n ^ k) + s - 1) / s : ℕ) : ℝ) ≤ (f (n ^ k) : ℝ) / s + 1 := by
        have hnat : ((f (n ^ k) + s - 1) / s) * s ≤ f (n ^ k) + s := by
          have := Nat.div_mul_le_self (f (n ^ k) + s - 1) s
          omega
        have hreal : (((f (n ^ k) + s - 1) / s : ℕ) : ℝ) * s ≤ (f (n ^ k) : ℝ) + s := by
          exact_mod_cast hnat
        have hdiv := (le_div_iff₀ hs_pos).mpr hreal
        rwa [add_div, div_self hs_pos.ne'] at hdiv
      calc (f (n ^ (k + 1)) : ℝ)
          ≤ (((f (n ^ k) + s - 1) / s : ℕ) : ℝ) * R := hstep
        _ ≤ ((f (n ^ k) : ℝ) / s + 1) * R := mul_le_mul_of_nonneg_right hceil (Nat.cast_nonneg R)
        _ = α * (f (n ^ k) : ℝ) + R := by simp only [α]; field_simp [hs_pos.ne']
        _ ≤ α * (C0 * α ^ k - (R : ℝ) / (α - 1)) + R := by nlinarith
        _ = C0 * α ^ (k + 1) - (R : ℝ) / (α - 1) := by
              have hne : α - 1 ≠ 0 := by linarith
              field_simp [hne]
              ring
  refine ⟨C0 * α, mul_pos hC0_pos hα_pos, fun N hN => ?_⟩
  let k : ℕ := Nat.log n N
  have hk_le : n ^ k ≤ N := Nat.pow_log_le_self n (by omega)
  have hN_lt : N < n ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) N
  have hmono : (f N : ℝ) ≤ (f (n ^ (k + 1)) : ℝ) := by exact_mod_cast hf_mono hN_lt.le
  have hpow_eq : (n : ℝ) ^ (k : ℝ) = ((n ^ k : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  have hlog_eq : (n : ℝ) ^ Real.logb (n : ℝ) α = α :=
    Real.rpow_logb hn_pos hn_gt1.ne' hα_pos
  have hτ_nonneg : 0 ≤ Real.logb (n : ℝ) α :=
    Real.logb_nonneg hn_gt1 (by linarith)
  have hN_ge : ((n ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk_le
  have hrpow_le : α ^ k ≤ (N : ℝ) ^ Real.logb (n : ℝ) α := by
    calc α ^ k = ((n : ℝ) ^ Real.logb (n : ℝ) α) ^ k := by rw [hlog_eq]
      _ = (n : ℝ) ^ (Real.logb (n : ℝ) α * (k : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      _ = ((n : ℝ) ^ (k : ℝ)) ^ Real.logb (n : ℝ) α := by
            rw [mul_comm, Real.rpow_mul hn_pos.le]
      _ = ((n ^ k : ℕ) : ℝ) ^ Real.logb (n : ℝ) α := by rw [hpow_eq]
      _ ≤ (N : ℝ) ^ Real.logb (n : ℝ) α :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hN_ge hτ_nonneg
  have hsub_nonneg : 0 ≤ (R : ℝ) / (α - 1) := div_nonneg (Nat.cast_nonneg R) (by linarith)
  calc (f N : ℝ) ≤ (f (n ^ (k + 1)) : ℝ) := hmono
    _ ≤ C0 * α ^ (k + 1) - (R : ℝ) / (α - 1) := hind (k + 1)
    _ ≤ C0 * α ^ (k + 1) := by linarith
    _ = C0 * α * α ^ k := by rw [pow_succ]; ring
    _ ≤ C0 * α * (N : ℝ) ^ Real.logb (n : ℝ) α :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_pos hC0_pos hα_pos).le

/-- **Schönhage's equal-size asymptotic sum inequality** for topological border rank:
if `s ≥ 1` disjoint copies of `n × n` matrix multiplication (`n ≥ 2`) have border rank at most `R`,
then `s * n ^ borderMatrixMulExponent ≤ R`. -/
theorem schonhage_border_sum_inequality {s n R : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n)
    (hSR : HasBorderRankLe R (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _))) :
    (s : ℝ) * (n : ℝ) ^ borderMatrixMulExponent ≤ (R : ℝ) := by
  have hR_lb : s * n ^ 2 ≤ R :=
    (mul_sq_le_rank_flattenA_dsum_mm s n (by omega)).trans
      ((rank_flattenA_le_borderRank _).trans (Nat.sInf_le hSR))
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hα_pos : (0 : ℝ) < (R : ℝ) / (s : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < R by nlinarith)) hs_pos
  have hbound := schonhage_recurrence_bound (f := fun m => borderRank (mm m m m :
      Cslib.Tensor ℂ _ _ _)) hs hn hR_lb
    (Nat.sInf_le (hasBorderRankLe_of_rank (by simpa using rank_mm (R := ℂ) 1 1 1)))
    (fun hle => borderRank_le_of_isRestriction (isRestriction_mm_of_le hle))
    (fun m => Nat.sInf_le (hasBorderRankLe_mm_mul hs hSR m))
  have hω_le : borderMatrixMulExponent ≤ Real.logb (n : ℝ) ((R : ℝ) / (s : ℝ)) :=
    csInf_le bddBelow_borderExpSet hbound
  calc (s : ℝ) * (n : ℝ) ^ borderMatrixMulExponent
      ≤ (s : ℝ) * (n : ℝ) ^ Real.logb (n : ℝ) ((R : ℝ) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_gt1.le hω_le) hs_pos.le
    _ = (s : ℝ) * ((R : ℝ) / (s : ℝ)) := by rw [Real.rpow_logb hn_pos hn_gt1.ne' hα_pos]
    _ = (R : ℝ) := mul_div_cancel₀ (R : ℝ) hs_pos.ne'

/-- **Schönhage's equal-size asymptotic sum inequality** for exact tensor rank:
if `s ≥ 1` disjoint copies of `n × n` matrix multiplication (`n ≥ 2`) have exact rank at most `R`,
then `s * n ^ exactMatrixMulExponent ≤ R`. -/
theorem schonhage_exact_sum_inequality {s n R : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n)
    (hSR : Cslib.Tensor.Rank R (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _))) :
    (s : ℝ) * (n : ℝ) ^ exactMatrixMulExponent ≤ (R : ℝ) := by
  have hR_lb : s * n ^ 2 ≤ R :=
    (mul_sq_le_rank_flattenA_dsum_mm s n (by omega)).trans (rank_flattenA_le_of_rank hSR)
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : (0 : ℝ) < n := by linarith
  have hα_pos : (0 : ℝ) < (R : ℝ) / (s : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < R by nlinarith)) hs_pos
  have hbound := schonhage_recurrence_bound (f := fun m => tensorRank (mm m m m :
      Cslib.Tensor ℂ _ _ _)) hs hn hR_lb
    (Nat.sInf_le (by simpa using rank_mm (R := ℂ) 1 1 1))
    (fun hle => tensorRank_le_of_isRestriction (isRestriction_mm_of_le hle))
    (fun m => Nat.sInf_le (rank_mm_mul hs hSR m))
  have hω_le : exactMatrixMulExponent ≤ Real.logb (n : ℝ) ((R : ℝ) / (s : ℝ)) :=
    csInf_le bddBelow_exactExpSet hbound
  calc (s : ℝ) * (n : ℝ) ^ exactMatrixMulExponent
      ≤ (s : ℝ) * (n : ℝ) ^ Real.logb (n : ℝ) ((R : ℝ) / (s : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_gt1.le hω_le) hs_pos.le
    _ = (s : ℝ) * ((R : ℝ) / (s : ℝ)) := by rw [Real.rpow_logb hn_pos hn_gt1.ne' hα_pos]
    _ = (R : ℝ) := mul_div_cancel₀ (R : ℝ) hs_pos.ne'

/-- **Schönhage's equal-size asymptotic sum inequality** for exact-rank `ω` from an
algebraic border rank bound (via Bini's conversion `Cslib.Tensor.IsDegen.exists_rank_tpow`). -/
theorem schonhage_algBorder_sum_inequality {s n R : ℕ} (hs : 1 ≤ s) (hn : 2 ≤ n)
    (hSR : HasAlgBorderRankLe R (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _))) :
    (s : ℝ) * (n : ℝ) ^ exactMatrixMulExponent ≤ (R : ℝ) := by
  obtain ⟨h, hd⟩ := hSR
  obtain ⟨D, hD⟩ := hd.exists_rank_tpow
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR_lb : s * n ^ 2 ≤ R :=
    (mul_sq_le_rank_flattenA_dsum_mm s n (by omega)).trans
      ((rank_flattenA_le_borderRank _).trans (Nat.sInf_le (hasBorderRankLe_of_isDegen hd)))
  have hR_pos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by nlinarith)
  have hpow_ineq : ∀ m : ℕ, 1 ≤ m →
      ((s : ℝ) * (n : ℝ) ^ exactMatrixMulExponent) ^ m ≤ ((D * m + 1 : ℕ) : ℝ) * (R : ℝ) ^ m := by
    intro m hm
    have hrest : IsRestriction
        (dsum fun _ : Fin (s ^ m) => (mm (n ^ m) (n ^ m) (n ^ m) : Cslib.Tensor ℂ _ _ _))
        (tpow m (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _))) := by
      rw [dsum_const]
      have h1 : IsRestriction
          (tprod (unit (s ^ m) : Cslib.Tensor ℂ _ _ _) (mm (n ^ m) (n ^ m) (n ^ m)))
          (tprod (tpow m (unit s)) (tpow m (mm n n n))) := by
        refine IsRestriction.tprod ?_ (isRestriction_mm_pow_tpow n m)
        let e : (Fin m → Fin s) ≃ Fin (s ^ m) := finFunctionFinEquiv
        have hu : (unit (s ^ m) : Cslib.Tensor ℂ _ _ _) = reindex e e e (tpow m (unit s)) := by
          funext a b c
          simp only [unit_apply, reindex_apply, tpow_apply, Fintype.prod_ite_zero,
            Finset.prod_const_one]
          exact if_congr (by simp only [forall_and, ← funext_iff, EmbeddingLike.apply_eq_iff_eq])
            rfl rfl
        rw [hu]
        exact isRestriction_reindex e e e _
      have h2 : IsRestriction (tprod (tpow m (unit s : Cslib.Tensor ℂ _ _ _)) (tpow m (mm n n n)))
          (tpow m (dsum fun _ : Fin s => (mm n n n : Cslib.Tensor ℂ _ _ _))) := by
        simp only [dsum_const]
        let e1 : (Fin m → Fin s × (Fin n × Fin n)) ≃ (Fin m → Fin s) × (Fin m → Fin n × Fin n) :=
          Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin s) (fun _ => Fin n × Fin n)
        have htp : tprod (tpow m (unit s : Cslib.Tensor ℂ _ _ _)) (tpow m (mm n n n)) =
            reindex e1 e1 e1 (tpow m (tprod (unit s) (mm n n n))) := by
          funext x y z
          simp only [tprod_apply, reindex_apply, tpow_apply, e1,
            Equiv.arrowProdEquivProdArrow_symm_apply]
          rw [← Finset.prod_mul_distrib]
        rw [htp]
        exact isRestriction_reindex e1 e1 e1 _
      exact h1.trans h2
    have hrk : Cslib.Tensor.Rank ((D * m + 1) * R ^ m)
        (dsum fun _ : Fin (s ^ m) => (mm (n ^ m) (n ^ m) (n ^ m) : Cslib.Tensor ℂ _ _ _)) :=
      (hD m).of_isRestriction hrest
    have hsm : 1 ≤ s ^ m := Nat.one_le_pow m s (by omega)
    have hnm : 2 ≤ n ^ m :=
      (by omega : 2 ≤ n).trans (Nat.le_self_pow (by omega) n)
    have hineq := schonhage_exact_sum_inequality hsm hnm hrk
    have hlhs : ((s ^ m : ℕ) : ℝ) * ((n ^ m : ℕ) : ℝ) ^ exactMatrixMulExponent =
        ((s : ℝ) * (n : ℝ) ^ exactMatrixMulExponent) ^ m := by
      push_cast
      rw [mul_pow, ← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_mul hn_pos.le,
        mul_comm (m : ℝ), Real.rpow_mul hn_pos.le, Real.rpow_natCast]
    have hrhs : (((D * m + 1) * R ^ m : ℕ) : ℝ) = ((D * m + 1 : ℕ) : ℝ) * (R : ℝ) ^ m := by
      push_cast; rfl
    rwa [hlhs, hrhs] at hineq
  by_contra hgt
  push Not at hgt
  let q : ℝ := (s : ℝ) * (n : ℝ) ^ exactMatrixMulExponent / (R : ℝ)
  have hq : 1 < q := (one_lt_div hR_pos).mpr hgt
  have hδ : 0 < q - 1 := by linarith
  have hquad : ∀ m : ℕ, 1 ≤ m → ((D * m + 1 : ℕ) : ℝ) ≥ q ^ m := by
    intro m hm
    have h1 := hpow_ineq m hm
    have hdiv : (((s : ℝ) * (n : ℝ) ^ exactMatrixMulExponent) / (R : ℝ)) ^ m ≤
        ((D * m + 1 : ℕ) : ℝ) := by
      rw [div_pow, div_le_iff₀ (pow_pos hR_pos m)]
      linarith
    exact hdiv
  have htwo : ∀ m : ℕ, (1 + (m : ℝ) * (q - 1) +
      ((m * (m - 1) / 2 : ℕ) : ℝ) * (q - 1) ^ 2) ≤ q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hk : ((k + 1) * k / 2 : ℕ) = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ j =>
          have h1 : (j + 2) * (j + 1) = (j + 1) * j + 2 * (j + 1) := by ring
          simp only [Nat.add_sub_cancel]
          rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      have hcast : (((k + 1) * ((k + 1) - 1) / 2 : ℕ) : ℝ) =
          ((k * (k - 1) / 2 : ℕ) : ℝ) + (k : ℝ) := by
        simp only [Nat.add_sub_cancel, hk, Nat.cast_add]
      rw [hcast, pow_succ q k]
      have hmul := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ q)
      have hexp : (1 + (k : ℝ) * (q - 1) + ((k * (k - 1) / 2 : ℕ) : ℝ) * (q - 1) ^ 2) * q =
          1 + ((k + 1 : ℕ) : ℝ) * (q - 1) +
            (((k * (k - 1) / 2 : ℕ) : ℝ) + (k : ℝ)) * (q - 1) ^ 2 +
            ((k * (k - 1) / 2 : ℕ) : ℝ) * (q - 1) ^ 3 := by
        push_cast; ring
      have hcub : 0 ≤ ((k * (k - 1) / 2 : ℕ) : ℝ) * (q - 1) ^ 3 := by positivity
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (D : ℝ) + 4) / (q - 1) ^ 2 + 2)
  have hm2 : 2 ≤ m := by
    have : (0 : ℝ) ≤ (2 * (D : ℝ) + 4) / (q - 1) ^ 2 := by positivity
    have : (2 : ℝ) < m := by linarith
    exact_mod_cast this.le
  have h1 := hquad m (by omega)
  have h2 := htwo m
  have heven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
  have htri_eq : ((m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have hmul : 2 * (m * (m - 1) / 2) = m * (m - 1) := Nat.mul_div_cancel' heven
    have hcast : (2 : ℝ) * ((m * (m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
      have : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [← this]; exact_mod_cast hmul
    linarith
  have hm_big : (2 * (D : ℝ) + 4) < ((m : ℝ) - 1) * (q - 1) ^ 2 := by
    have hpos : 0 < (q - 1) ^ 2 := sq_pos_of_pos hδ
    have : (2 * (D : ℝ) + 4) / (q - 1) ^ 2 < (m : ℝ) - 1 := by linarith
    exact (div_lt_iff₀ hpos).mp this
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcontr : ((D * m + 1 : ℕ) : ℝ) < q ^ m := by
    rw [htri_eq] at h2
    have h3 : (D : ℝ) * m + 2 * m < (m : ℝ) * ((m : ℝ) - 1) / 2 * (q - 1) ^ 2 := by
      nlinarith
    have h4 : ((D * m + 1 : ℕ) : ℝ) = (D : ℝ) * m + 1 := by push_cast; ring
    have h5 : (0 : ℝ) ≤ (m : ℝ) * (q - 1) := by positivity
    linarith
  linarith

end MatrixMultiplicationExponent

end CslibFrontier.Foundations.LinearAlgebra.Tensor
