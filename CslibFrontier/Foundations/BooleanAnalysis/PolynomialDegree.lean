module

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Polynomial Representations and Algebraic Degree Bounds

This module develops multilinear polynomial representations and algebraic degree lower bounds for
functions on the finite Boolean hypercube `(ι → Bool) → R` over a commutative ring `R`, building on
`CslibFrontier.Foundations.BooleanAnalysis.*`.

## Main definitions

* `CslibFrontier.BooleanAnalysis.boolIndicator`: indicator bitstring `1_T : ι → Bool` of a finite
  subset `T : Finset ι`.
* `CslibFrontier.BooleanAnalysis.mobiusCoeff`: multilinear monomial coefficient `f↓(S)` of a
  Boolean function `f : (ι → Bool) → R` via subset Möbius inversion.
* `CslibFrontier.BooleanAnalysis.restrictFun`: subcube restriction `f_{J | z}` obtained by fixing
  all coordinates outside `J : Finset ι` to `z`.
* `CslibFrontier.BooleanAnalysis.IsBoolFunAut`, `IsTransitiveBoolFun`, `autOrbit`,
  `IsFullySymmetricBoolFun`: coordinate permutation automorphisms, transitivity, orbits, and full
  symmetry on the Boolean hypercube.

## Main results

* `multilinearExtension_eq_sum_mobiusCoeff`, `totalDegree_eq_totalDegree_multilinearExtension`:
  monomial expansion of the multilinear extension and equality of its polynomial total degree with
  `Cslib.BitString.totalDegree`.
* `mobiusCoeff_restrictFun`, `totalDegree_restrictFun_le`: exact Möbius expansion of a subcube
  restriction and monotonicity of degree under restriction.
* `poly_basis_change`: affine coordinate equivalence between Fourier and multilinear expansions.
* `card_support_ge_two_pow_sub_totalDegree`: multilinear Schwartz–Zippel lower bound
  `2 ^ (|ι| - deg f) ≤ |supp f|` for nonzero Boolean functions over any commutative ring.
* `mobiusCoeff_univ_ne_zero_of_transitive_prime_pow`,
  `totalDegree_eq_card_of_transitive_prime_pow`: every transitive `ZMod p`-valued Boolean function
  on `p ^ r` coordinates with `f 0 ≠ f 1` has full degree `p ^ r`.
* `totalDegree_ge_prime_sub_one_of_fullySymmetric`: every non-constant fully symmetric
  `{0, 1}`-valued real Boolean function has degree at least `p - 1` for every prime `p ≤ |ι| + 1`.
* `mobiusCoeff_mul`: union-convolution formula for Möbius coefficients of pointwise products.
* `totalDegree_comp_le_mul_card_image_sub_one`: degree bound `deg (τ ∘ f) ≤ deg f · (|im f| - 1)`
  for post-composition over a field via Lagrange interpolation.
-/

public section

namespace CslibFrontier.BooleanAnalysis

open Finset Cslib.BitString
open scoped BigOperators

section BooleanPolyBasics

variable {ι κ R S : Type*}

/-- Indicator bitstring `1_T : ι → Bool` of a finite subset `T : Finset ι`. -/
def boolIndicator [DecidableEq ι] (T : Finset ι) : ι → Bool :=
  fun i => decide (i ∈ T)

/-- Evaluation of `boolIndicator` at a coordinate `i`. -/
theorem boolIndicator_apply [DecidableEq ι] (T : Finset ι) (i : ι) :
    boolIndicator T i = decide (i ∈ T) := by
  rfl

/-- The multilinear monomial coefficient `f↓(S)` of a Boolean function `f : (ι → Bool) → R`,
defined via `Cslib.BitString.subsetMobius`. -/
def mobiusCoeff [CommRing R] [DecidableEq ι] (f : (ι → Bool) → R) (S : Finset ι) : R :=
  subsetMobius (fun T => f (boolIndicator T)) S

/-- Explicit alternating-sum formula for `mobiusCoeff f S`. -/
theorem mobiusCoeff_eq_sum [CommRing R] [DecidableEq ι] (f : (ι → Bool) → R) (S : Finset ι) :
    mobiusCoeff f S =
      ∑ T ∈ S.powerset, (-1 : R) ^ (S.card - T.card) * f (boolIndicator T) := by
  unfold mobiusCoeff subsetMobius
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Cumulative subset sum of Möbius coefficients recovers `f (boolIndicator T)`. -/
theorem sum_powerset_mobiusCoeff [CommRing R] [DecidableEq ι] (f : (ι → Bool) → R)
    (T : Finset ι) : ∑ S ∈ T.powerset, mobiusCoeff f S = f (boolIndicator T) :=
  sum_powerset_subsetMobius (fun U => f (boolIndicator U)) T

/-- The constant Möbius coefficient `mobiusCoeff f ∅` equals `f` at the all-false input. -/
theorem mobiusCoeff_empty [CommRing R] [DecidableEq ι] (f : (ι → Bool) → R) :
    mobiusCoeff f ∅ = f (fun _ => false) := by
  rw [mobiusCoeff_eq_sum]
  have h0 : boolIndicator (∅ : Finset ι) = fun _ => false := by
    funext i; simp [boolIndicator]
  simp [h0]

/-- The sum of all Möbius coefficients equals `f` at the all-true input. -/
theorem sum_mobiusCoeff [CommRing R] [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → R) :
    ∑ S : Finset ι, mobiusCoeff f S = f (fun _ => true) := by
  have h := sum_powerset_mobiusCoeff f (Finset.univ : Finset ι)
  rw [Finset.powerset_univ] at h
  have h1 : boolIndicator (Finset.univ : Finset ι) = fun _ => true := by
    funext i; simp [boolIndicator]
  rwa [h1] at h

/-- Ring homomorphisms commute with Möbius coefficients. -/
theorem mobiusCoeff_map [CommRing R] [CommRing S] [DecidableEq ι] (φ : R →+* S)
    (f : (ι → Bool) → R) (U : Finset ι) :
    mobiusCoeff (fun x => φ (f x)) U = φ (mobiusCoeff f U) := by
  rw [mobiusCoeff_eq_sum, mobiusCoeff_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_mul, map_pow, map_neg, map_one]

/-- The degree of a Boolean function over `R` is at most `D` iff its Möbius coefficients vanish
on all subsets of size `> D`. -/
theorem totalDegree_le_iff_mobiusCoeff_eq_zero [CommRing R] [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → R} {D : ℕ} :
    totalDegree f ≤ D ↔ ∀ S : Finset ι, D < S.card → mobiusCoeff f S = 0 :=
  totalDegree_le_iff_mem_lowDegree.trans mem_lowDegree_iff_subsetMobius_eq_zero

/-- Any nonzero Möbius coefficient `f↓(S) ≠ 0` gives `|S| ≤ deg(f)`. -/
theorem card_le_totalDegree_of_mobiusCoeff_ne_zero [CommRing R] [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → R} {S : Finset ι} (hS : mobiusCoeff f S ≠ 0) :
    S.card ≤ totalDegree f :=
  not_lt.mp fun hlt => hS (totalDegree_le_iff_mobiusCoeff_eq_zero.mp le_rfl S hlt)

/-- Every nonzero Boolean function attains its total degree at some subset `S` with
`mobiusCoeff f S ≠ 0`. -/
theorem exists_card_eq_totalDegree_mobiusCoeff_ne_zero [CommRing R] [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → R} (hf : f ≠ 0) :
    ∃ S : Finset ι, S.card = totalDegree f ∧ mobiusCoeff f S ≠ 0 := by
  by_cases hd : totalDegree f = 0
  · refine ⟨∅, by simp [hd], ?_⟩
    intro h0
    apply hf
    refine eq_zero_of_subsetMobius_eq_zero fun S => ?_
    by_cases hS : S = ∅
    · subst hS; exact h0
    · have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      exact totalDegree_le_iff_mobiusCoeff_eq_zero.mp le_rfl S (hd.symm ▸ hpos)
  · have hlt : ¬totalDegree f ≤ totalDegree f - 1 := by omega
    rw [totalDegree_le_iff_mobiusCoeff_eq_zero] at hlt
    push Not at hlt
    obtain ⟨S, hS, hne⟩ := hlt
    exact ⟨S, le_antisymm (card_le_totalDegree_of_mobiusCoeff_ne_zero hne) (by omega), hne⟩

/-- Ring homomorphisms cannot increase the polynomial degree of a Boolean function. -/
theorem totalDegree_map_le [CommRing R] [CommRing S] [Finite ι] (φ : R →+* S)
    (f : (ι → Bool) → R) :
    totalDegree (fun x => φ (f x)) ≤ totalDegree f := by
  classical
  rw [totalDegree_le_iff_mobiusCoeff_eq_zero]
  intro U hU
  rw [mobiusCoeff_map, totalDegree_le_iff_mobiusCoeff_eq_zero.mp le_rfl U hU, map_zero]

/-- Expansion of `Cslib.BitString.indicatorPoly` in the monomial basis. -/
private theorem indicatorPoly_eq_sum_superset [CommRing R] [Fintype ι] [DecidableEq ι]
    (T : Finset ι) :
    (indicatorPoly (boolIndicator T) : MvPolynomial ι R) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (T ⊆ ·),
        MvPolynomial.C ((-1 : R) ^ (S.card - T.card)) * ∏ i ∈ S, MvPolynomial.X i := by
  unfold indicatorPoly
  have hsplit : (Finset.univ : Finset ι) = T ∪ Tᶜ := by
    ext i; simp
  have hdisj : Disjoint T Tᶜ := disjoint_compl_right
  rw [hsplit, Finset.prod_union hdisj]
  have h1 : (∏ i ∈ T, if boolIndicator T i then (MvPolynomial.X i : MvPolynomial ι R)
      else 1 - MvPolynomial.X i) = ∏ i ∈ T, MvPolynomial.X i :=
    Finset.prod_congr rfl fun i hi => by simp [boolIndicator, hi]
  have h2 : (∏ i ∈ Tᶜ, if boolIndicator T i then (MvPolynomial.X i : MvPolynomial ι R)
      else 1 - MvPolynomial.X i) = ∏ i ∈ Tᶜ, (1 + (-MvPolynomial.X i : MvPolynomial ι R)) :=
    Finset.prod_congr rfl fun i hi => by
      have hni : i ∉ T := Finset.mem_compl.mp hi
      simp [boolIndicator, hni, sub_eq_add_neg]
  rw [h1, h2, Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_nbij' (fun U => T ∪ U) (fun S => S \ T) ?_ ?_ ?_ ?_ ?_
  · intro U _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩
  · intro S hS
    rw [Finset.mem_powerset]
    intro i hi
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  · intro U hU
    have hdisjU : Disjoint T U := disjoint_of_subset_right (Finset.mem_powerset.mp hU) hdisj
    exact Finset.union_sdiff_cancel_left hdisjU
  · intro S hS
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2
  · intro U hU
    have hdisjU : Disjoint T U := disjoint_of_subset_right (Finset.mem_powerset.mp hU) hdisj
    have hcard : (T ∪ U).card - T.card = U.card := by
      rw [Finset.card_union_of_disjoint hdisjU]
      omega
    rw [hcard, Finset.prod_union hdisjU, Finset.prod_neg]
    have hpow : (-1 : MvPolynomial ι R) ^ U.card = MvPolynomial.C ((-1 : R) ^ U.card) := by
      simp
    rw [hpow]
    ring

/-- Monomial expansion of the multilinear extension:
`multilinearExtension f = ∑_{S ⊆ ι} f↓(S) · ∏_{i ∈ S} X_i`. -/
theorem multilinearExtension_eq_sum_mobiusCoeff [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → R) :
    multilinearExtension f =
      ∑ S : Finset ι, MvPolynomial.C (mobiusCoeff f S) * ∏ i ∈ S, MvPolynomial.X i := by
  unfold multilinearExtension
  have hequiv : (∑ a : ι → Bool, MvPolynomial.C (f a) * (indicatorPoly a : MvPolynomial ι R)) =
      ∑ T : Finset ι, MvPolynomial.C (f (boolIndicator T)) *
        (indicatorPoly (boolIndicator T) : MvPolynomial ι R) := by
    refine Fintype.sum_equiv
      { toFun := fun a => Finset.univ.filter fun i => a i = true
        invFun := boolIndicator
        left_inv := fun a => by funext i; simp [boolIndicator]
        right_inv := fun T => by ext i; simp [boolIndicator] } _ _ fun a => ?_
    have ha : boolIndicator (Finset.univ.filter fun i => a i = true) = a := by
      funext i; simp [boolIndicator]
    dsimp only [Equiv.coe_fn_mk]
    rw [ha]
  rw [hequiv]
  simp_rw [indicatorPoly_eq_sum_superset, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun S => S.powerset)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [mobiusCoeff_eq_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_mul]
    ring
  · intro T S
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_powerset, and_true]

/-- The total degree of `f` equals the polynomial `totalDegree` of `multilinearExtension f`. -/
theorem totalDegree_eq_totalDegree_multilinearExtension [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → R) :
    totalDegree f = (multilinearExtension f).totalDegree := by
  apply le_antisymm
  · have hev :
        (fun x => MvPolynomial.eval (fun i => bitVal R (x i)) (multilinearExtension f)) = f :=
      funext (eval_multilinearExtension f)
    have hmem := eval_mem_lowDegree (multilinearExtension f) le_rfl
    rw [hev] at hmem
    exact totalDegree_le_of_mem_lowDegree hmem
  · rw [multilinearExtension_eq_sum_mobiusCoeff]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
    by_cases hS : mobiusCoeff f S = 0
    · simp [hS]
    · have hcard : S.card ≤ totalDegree f := card_le_totalDegree_of_mobiusCoeff_ne_zero hS
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ S, (MvPolynomial.X i : MvPolynomial ι R).totalDegree
          ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ =>
            (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
        _ = S.card := by simp
        _ ≤ totalDegree f := hcard

/-- Subset Möbius inversion recovers `h0` from its cumulative subset sums `U ↦ ∑_{B ⊆ U} h0 B`. -/
private theorem subsetMobius_sum_powerset [CommRing R] [Finite ι]
    (h0 : Finset ι → R) (A : Finset ι) :
    subsetMobius (fun U => ∑ B ∈ U.powerset, h0 B) A = h0 A := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have h1 : ∀ U : Finset ι,
      (fun x : ι → Bool => ∑ B ∈ (Finset.univ.filter fun j => x j = true).powerset, h0 B)
        (boolIndicator U) = ∑ B ∈ U.powerset, h0 B := by
    intro U
    refine Finset.sum_congr (congrArg Finset.powerset ?_) fun _ _ => rfl
    ext j; simp [boolIndicator]
  have h2 : (fun x : ι → Bool => ∑ B : Finset ι, h0 B * monomial R B x) =
      fun x => ∑ B ∈ (Finset.univ.filter fun j => x j = true).powerset, h0 B := by
    funext x
    simp only [monomial_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext B; simp [Finset.subset_iff]
  have h3 : subsetMobius (fun U => ∑ B ∈ U.powerset, h0 B) A =
      subsetMobius (fun U => ∑ B : Finset ι, h0 B * monomial R B (boolIndicator U)) A := by
    congr 1; funext U; rw [← h1 U, ← h2]
  rw [h3, subsetMobius_sum]
  rw [Finset.sum_eq_single A]
  · rw [subsetMobius_const_mul]
    have hm : subsetMobius (fun U => monomial R A (boolIndicator U)) A = 1 := by
      unfold boolIndicator
      rw [subsetMobius_monomial, ite_eq_left rfl]
    rw [hm, mul_one]
  · intro B _ hBA
    rw [subsetMobius_const_mul]
    have hm : subsetMobius (fun U => monomial R B (boolIndicator U)) A = 0 := by
      unfold boolIndicator
      rw [subsetMobius_monomial, ite_eq_right hBA]
    rw [hm, mul_zero]
  · simp

/-! ### Subcube Restriction and Basis Change -/

/-- The subcube restriction `f_{J | z} : (J → Bool) → R` obtained by fixing coordinates outside
`J` to `z`. -/
def restrictFun [DecidableEq ι] (f : (ι → Bool) → R) (J : Finset ι) (z : ι → Bool) :
    (J → Bool) → R :=
  fun y => f (fun i => if h : i ∈ J then y ⟨i, h⟩ else z i)

/-- Evaluation of `restrictFun` at an input `y : J → Bool`. -/
theorem restrictFun_apply [DecidableEq ι] (f : (ι → Bool) → R) (J : Finset ι)
    (z : ι → Bool) (y : J → Bool) :
    restrictFun f J z y = f (fun i => if h : i ∈ J then y ⟨i, h⟩ else z i) := by
  rfl

/-- The Möbius coefficient of a subcube restriction is
`(f_{J | z})↓(S) = ∑_{T ⊆ Jᶜ} f↓(S ∪ T) · ∏_{j ∈ T} bitVal R (z j)`. -/
theorem mobiusCoeff_restrictFun [CommRing R] [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → R) (J : Finset ι) (z : ι → Bool) (S : Finset J) :
    mobiusCoeff (restrictFun f J z) S =
      ∑ T ∈ Jᶜ.powerset,
        mobiusCoeff f (S.map (Function.Embedding.subtype _) ∪ T) *
          ∏ j ∈ T, bitVal R (z j) := by
  let Z : Finset ι := Jᶜ.filter fun j => z j = true
  have hrec (U : Finset J) :
      restrictFun f J z (boolIndicator U) =
        ∑ W ∈ (U.map (Function.Embedding.subtype _) ∪ Z).powerset, mobiusCoeff f W := by
    have hpt : (fun i => if h : i ∈ J then boolIndicator U ⟨i, h⟩ else z i) =
        boolIndicator (U.map (Function.Embedding.subtype _) ∪ Z) := by
      funext i
      by_cases hi : i ∈ J
      · simp [hi, boolIndicator, Z]
      · simp [hi, boolIndicator, Z]
    rw [restrictFun, hpt, ← sum_powerset_mobiusCoeff f]
  let g (A : Finset J) : R :=
    ∑ T ∈ Jᶜ.powerset,
      mobiusCoeff f (A.map (Function.Embedding.subtype _) ∪ T) * ∏ j ∈ T, bitVal R (z j)
  have hg (U : Finset J) : ∑ A ∈ U.powerset, g A = restrictFun f J z (boolIndicator U) := by
    rw [hrec U]
    have hprod (T : Finset ι) (hT : T ⊆ Jᶜ) :
        (∏ j ∈ T, bitVal R (z j)) = if T ⊆ Z then 1 else 0 := by
      have : (∏ j ∈ T, bitVal R (z j)) = monomial R T z := rfl
      rw [this, monomial_apply]
      by_cases hTZ : T ⊆ Z
      · rw [ite_eq_left hTZ]
        exact ite_eq_left fun j hj => (Finset.mem_filter.mp (hTZ hj)).2
      · rw [ite_eq_right hTZ]
        refine ite_eq_right fun h => hTZ fun j hj => Finset.mem_filter.mpr ⟨hT hj, h j hj⟩
    have hsimp : ∑ A ∈ U.powerset, g A =
        ∑ A ∈ U.powerset, ∑ T ∈ Z.powerset,
          mobiusCoeff f (A.map (Function.Embedding.subtype _) ∪ T) := by
      refine Finset.sum_congr rfl fun A _ => ?_
      calc ∑ T ∈ Jᶜ.powerset,
              mobiusCoeff f (A.map (Function.Embedding.subtype _) ∪ T) * ∏ j ∈ T, bitVal R (z j)
          = ∑ T ∈ Jᶜ.powerset,
              if T ⊆ Z then mobiusCoeff f (A.map (Function.Embedding.subtype _) ∪ T) else 0 := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [hprod T (Finset.mem_powerset.mp hT)]
            split_ifs <;> simp
        _ = ∑ T ∈ Jᶜ.powerset.filter (· ⊆ Z),
              mobiusCoeff f (A.map (Function.Embedding.subtype _) ∪ T) := by
            rw [Finset.sum_filter]
        _ = ∑ T ∈ Z.powerset, mobiusCoeff f (A.map (Function.Embedding.subtype _) ∪ T) := by
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext T
            simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
    rw [hsimp, ← Finset.sum_product']
    refine Finset.sum_nbij'
      (fun p => p.1.map (Function.Embedding.subtype _) ∪ p.2)
      (fun W => (W.subtype (· ∈ J), W ∩ Jᶜ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, T⟩ hAT
      rcases Finset.mem_product.mp hAT with ⟨hA, hT⟩
      rw [Finset.mem_powerset] at hA hT ⊢
      exact Finset.union_subset_union (Finset.map_subset_map.mpr hA) hT
    · intro W hW
      rw [Finset.mem_powerset] at hW
      refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩
      · intro x hx
        have hxW : x.1 ∈ W := Finset.mem_subtype.mp hx
        rcases Finset.mem_union.mp (hW hxW) with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨y, hy, hyx⟩
          have : y = x := Subtype.ext hyx
          exact this ▸ hy
        · exact absurd x.2 (Finset.mem_compl.mp (Finset.filter_subset _ _ h2))
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxW, hxJc⟩
        rcases Finset.mem_union.mp (hW hxW) with h1 | h2
        · rcases Finset.mem_map.mp h1 with ⟨y, _, rfl⟩
          exact absurd y.2 (Finset.mem_compl.mp hxJc)
        · exact h2
    · rintro ⟨A, T⟩ hAT
      rcases Finset.mem_product.mp hAT with ⟨_, hT⟩
      have hTJc : T ⊆ Jᶜ := (Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _)
      ext x
      · simp only [Finset.mem_subtype, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro (⟨_, hxA⟩ | hxT)
          · exact hxA
          · exact absurd x.2 (Finset.mem_compl.mp (hTJc hxT))
        · intro hxA; exact Or.inl ⟨x.2, hxA⟩
      · simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨(⟨hxJ, _⟩ | hxT), hxJc⟩
          · exact absurd hxJ (Finset.mem_compl.mp hxJc)
          · exact hxT
        · intro hxT; exact ⟨Or.inr hxT, hTJc hxT⟩
    · intro W _
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_subtype,
        Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right,
        Finset.mem_inter, Finset.mem_compl]
      by_cases hx : x ∈ J <;> simp [hx]
    · intro _ _; rfl
  change mobiusCoeff (restrictFun f J z) S = g S
  rw [← subsetMobius_sum_powerset g S]
  unfold mobiusCoeff
  congr 1
  funext U
  exact (hg U).symm

/-- Subcube restriction cannot increase polynomial degree. -/
theorem totalDegree_restrictFun_le [CommRing R] [Finite ι] [DecidableEq ι]
    (f : (ι → Bool) → R) (J : Finset ι) (z : ι → Bool) :
    totalDegree (restrictFun f J z) ≤ totalDegree f := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [totalDegree_le_iff_mobiusCoeff_eq_zero]
  intro S hS
  rw [mobiusCoeff_restrictFun]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hdisj : Disjoint (S.map (Function.Embedding.subtype _)) T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    rcases Finset.mem_map.mp hxS with ⟨y, _, rfl⟩
    exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hxT)) y.2
  have hcard : totalDegree f < (S.map (Function.Embedding.subtype _) ∪ T).card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
    omega
  rw [totalDegree_le_iff_mobiusCoeff_eq_zero.mp le_rfl _ hcard, zero_mul]

/-- If `(f_{J | z})↓(S) ≠ 0`, then `f↓(S ∪ T) ≠ 0` for some `T ⊆ Jᶜ`. -/
theorem exists_mobiusCoeff_ne_zero_of_restrictFun [CommRing R] [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → R} {J : Finset ι} {z : ι → Bool} {S : Finset J}
    (hS : mobiusCoeff (restrictFun f J z) S ≠ 0) :
    ∃ T : Finset ι, T ⊆ Jᶜ ∧ mobiusCoeff f (S.map (Function.Embedding.subtype _) ∪ T) ≠ 0 := by
  rw [mobiusCoeff_restrictFun] at hS
  obtain ⟨T, hT, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
  exact ⟨T, Finset.mem_powerset.mp hT, left_ne_zero_of_mul hne⟩

/-- Affine coordinate change between the Fourier expansion and the multilinear extension:
`∑_S f̂(S) χ_S(x)` equals `multilinearExtension f` evaluated at `((1 - (-1)^{x_i}) / 2)_i`. -/
theorem poly_basis_change [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S : Finset ι, fourierCoeff f S * chi ℝ S x =
      MvPolynomial.eval (fun i => (1 - (-1 : ℝ) ^ (x i).toNat) / 2) (multilinearExtension f) := by
  rw [sum_fourierCoeff_mul_chi]
  have hpt : (fun i => (1 - (-1 : ℝ) ^ (x i).toNat) / 2) = fun i => bitVal ℝ (x i) := by
    funext i
    cases x i <;> norm_num [bitVal]
  rw [hpt, eval_multilinearExtension]

/-! ### Multilinear Schwartz–Zippel Support Bound -/

/-- Multilinear Schwartz–Zippel lower bound: for any nonzero Boolean function
`f : (ι → Bool) → R` over a commutative ring `R`,
`2 ^ (|ι| - deg f) ≤ |{a ∈ {0, 1}^ι | f a ≠ 0}|`. -/
theorem card_support_ge_two_pow_sub_totalDegree [CommRing R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] {f : (ι → Bool) → R} (hf : f ≠ 0) :
    2 ^ (Fintype.card ι - totalDegree f) ≤
      (Finset.univ.filter fun a : ι → Bool => f a ≠ 0).card := by
  classical
  obtain ⟨S, hScard, hSne⟩ := exists_card_eq_totalDegree_mobiusCoeff_ne_zero hf
  let extBit (z : {i : ι // i ∉ S} → Bool) : ι → Bool :=
    fun i => if h : i ∈ S then false else z ⟨i, h⟩
  have hexists (z : {i : ι // i ∉ S} → Bool) : ∃ y : S →
    Bool, restrictFun f S (extBit z) y ≠ 0 := by
    by_contra! hall
    have hg0 : restrictFun f S (extBit z) = 0 := funext hall
    have hm : mobiusCoeff (restrictFun f S (extBit z)) Finset.univ = 0 := by
      rw [hg0, mobiusCoeff_eq_sum]
      simp
    rw [mobiusCoeff_restrictFun] at hm
    have hsum : ∑ T ∈ Sᶜ.powerset,
          mobiusCoeff f ((Finset.univ : Finset S).map (Function.Embedding.subtype _) ∪ T) *
            ∏ j ∈ T, bitVal R (extBit z j) = mobiusCoeff f S := by
      rw [Finset.sum_eq_single ∅]
      · have hSmap : (Finset.univ : Finset S).map (Function.Embedding.subtype _) = S := by
          ext i; simp
        rw [Finset.union_empty, hSmap, Finset.prod_empty, mul_one]
      · intro T hT hTne
        have hdisj : Disjoint ((Finset.univ : Finset S).map (Function.Embedding.subtype _)) T := by
          rw [Finset.disjoint_left]
          intro x hxS hxT
          rcases Finset.mem_map.mp hxS with ⟨y, _, rfl⟩
          exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hT hxT)) y.2
        have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTne)
        have hgt : totalDegree f <
            ((Finset.univ : Finset S).map (Function.Embedding.subtype _) ∪ T).card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
            Fintype.card_coe, hScard]
          omega
        rw [totalDegree_le_iff_mobiusCoeff_eq_zero.mp le_rfl _ hgt, zero_mul]
      · simp
    rw [hsum] at hm
    exact hSne hm
  let pick (z : {i : ι // i ∉ S} → Bool) : ι → Bool :=
    fun i => if h : i ∈ S then (hexists z).choose ⟨i, h⟩ else z ⟨i, h⟩
  have hpick_mem (z : {i : ι // i ∉ S} → Bool) :
      pick z ∈ Finset.univ.filter fun a : ι → Bool => f a ≠ 0 := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hspec := (hexists z).choose_spec
    unfold restrictFun at hspec
    have heq : pick z = fun i => if h : i ∈ S then (hexists z).choose ⟨i, h⟩ else extBit z i := by
      funext i
      dsimp only [pick, extBit]
      split_ifs <;> rfl
    rwa [heq]
  have hpick_inj : Function.Injective pick := by
    intro z₁ z₂ hEq
    funext ⟨i, hi⟩
    have hi' := congrFun hEq i
    simpa [pick, hi] using hi'
  have hcard_dom : Fintype.card ({i : ι // i ∉ S} →
    Bool) = 2 ^ (Fintype.card ι - totalDegree f) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe, hScard]
  rw [← hcard_dom, ← Finset.card_univ, ← Finset.card_image_of_injective Finset.univ hpick_inj]
  exact Finset.card_le_card fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨z, _, rfl⟩
    exact hpick_mem z

/-! ### Transitive Prime-Power Boolean Functions -/

/-- `σ ∈ Sym(ι)` is a coordinate automorphism of `f : (ι → Bool) → R` if `f (x ∘ σ) = f x` for
all `x`. -/
def IsBoolFunAut (f : (ι → Bool) → R) (σ : Equiv.Perm ι) : Prop :=
  ∀ x : ι → Bool, f (x ∘ σ) = f x

/-- Characterization of `IsBoolFunAut`. -/
theorem isBoolFunAut_iff {f : (ι → Bool) → R} {σ : Equiv.Perm ι} :
    IsBoolFunAut f σ ↔ ∀ x : ι → Bool, f (x ∘ σ) = f x := by
  rfl

/-- `f` is coordinate-transitive if its automorphism group acts transitively on `ι`. -/
def IsTransitiveBoolFun (f : (ι → Bool) → R) : Prop :=
  ∀ i j : ι, ∃ σ : Equiv.Perm ι, IsBoolFunAut f σ ∧ σ i = j

/-- Characterization of `IsTransitiveBoolFun`. -/
theorem isTransitiveBoolFun_iff {f : (ι → Bool) → R} :
    IsTransitiveBoolFun f ↔ ∀ i j : ι, ∃ σ : Equiv.Perm ι, IsBoolFunAut f σ ∧ σ i = j := by
  rfl

/-- Transporting a Boolean function along a coordinate equivalence `e : ι ≃ κ` transports its
Möbius coefficients along `S ↦ S.map e.toEmbedding`. -/
theorem mobiusCoeff_comp_equiv [CommRing R] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ)
    (f : (ι → Bool) → R) (S : Finset ι) :
    mobiusCoeff (fun y : κ → Bool => f (fun i => y (e i))) (S.map e.toEmbedding) =
      mobiusCoeff f S := by
  rw [mobiusCoeff_eq_sum, mobiusCoeff_eq_sum]
  symm
  refine Finset.sum_nbij' (fun T => T.map e.toEmbedding) (fun T => T.map e.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    rcases Finset.mem_map.mp (hT hj) with ⟨k, hk, hkj⟩
    have : k = e.symm j := by simpa using congrArg e.symm hkj
    exact this ▸ hk
  · intro T _; ext i; simp
  · intro T _; ext j; simp
  · intro T _
    rw [Finset.card_map, Finset.card_map]
    congr 1
    have hcomp : (fun i => boolIndicator (T.map e.toEmbedding) (e i)) = boolIndicator T := by
      funext i; simp [boolIndicator]
    rw [hcomp]

/-- The identity permutation is an automorphism of every Boolean function. -/
theorem isBoolFunAut_refl (f : (ι → Bool) → R) : IsBoolFunAut f 1 :=
  fun _ => rfl

/-- Automorphisms of a Boolean function are closed under inversion. -/
theorem isBoolFunAut_symm {f : (ι → Bool) → R} {σ : Equiv.Perm ι} (h : IsBoolFunAut f σ) :
    IsBoolFunAut f σ⁻¹ := by
  intro x
  have hx := h (x ∘ ⇑(σ⁻¹))
  have hcomp : (x ∘ ⇑(σ⁻¹)) ∘ ⇑σ = x := by
    funext i; simp
  rw [hcomp] at hx
  exact hx.symm

/-- Automorphisms of a Boolean function are closed under composition. -/
theorem isBoolFunAut_mul {f : (ι → Bool) → R} {σ τ : Equiv.Perm ι} (hσ : IsBoolFunAut f σ)
    (hτ : IsBoolFunAut f τ) : IsBoolFunAut f (σ * τ) := by
  intro x
  calc f (x ∘ ⇑(σ * τ)) = f ((x ∘ σ) ∘ τ) := rfl
    _ = f (x ∘ σ) := hτ (x ∘ σ)
    _ = f x := hσ x

/-- Möbius coefficients are constant on orbits of the automorphism group:
for every `S ⊆ ι` and automorphism `σ` of `f`, `mobiusCoeff f (S.map σ) = mobiusCoeff f S`. -/
theorem mobiusCoeff_map_of_isBoolFunAut [CommRing R] [DecidableEq ι] {f : (ι → Bool) → R}
    {σ : Equiv.Perm ι} (hσ : IsBoolFunAut f σ) (S : Finset ι) :
    mobiusCoeff f (S.map σ.toEmbedding) = mobiusCoeff f S := by
  rw [mobiusCoeff_eq_sum, mobiusCoeff_eq_sum]
  symm
  refine Finset.sum_nbij' (fun T => T.map σ.toEmbedding) (fun T => T.map σ⁻¹.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hT))
  · intro T hT
    rw [Finset.mem_powerset] at hT ⊢
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
    rcases Finset.mem_map.mp (hT hj) with ⟨k, hk, hkj⟩
    have : k = (σ⁻¹) j := by
      have := congrArg (⇑(σ⁻¹)) hkj
      simpa using this
    exact this ▸ hk
  · intro T _
    ext i; simp [Equiv.Perm.inv_def]
  · intro T _
    ext i; simp [Equiv.Perm.inv_def]
  · intro T _
    rw [Finset.card_map, Finset.card_map]
    congr 1
    have hcomp : boolIndicator (T.map σ.toEmbedding) ∘ σ = boolIndicator T := by
      funext i; simp [boolIndicator]
    rw [← hcomp, hσ]

/-- The orbit of `S : Finset ι` under the coordinate automorphism group of `f`. -/
noncomputable def autOrbit [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → R) (S : Finset ι) :
    Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun S' => ∃ σ : Equiv.Perm ι, IsBoolFunAut f σ ∧ S.map σ.toEmbedding = S'

/-- Membership characterization for `autOrbit`. -/
theorem mem_autOrbit_iff [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → R} {S S' : Finset ι} :
    S' ∈ autOrbit f S ↔ ∃ σ : Equiv.Perm ι, IsBoolFunAut f σ ∧ S.map σ.toEmbedding = S' := by
  classical
  simp [autOrbit]

/-- For a transitive Boolean function on `p ^ r` coordinates (`p` prime), every proper nonempty
subset `S` has orbit size divisible by `p`. -/
theorem prime_dvd_card_autOrbit [Fintype ι] [DecidableEq ι] {p r : ℕ} (hp : p.Prime)
    (hcard : Fintype.card ι = p ^ r) {f : (ι → Bool) → R} (htrans : IsTransitiveBoolFun f)
    {S : Finset ι} (hSne : S.Nonempty) (hSlt : S ≠ Finset.univ) :
    p ∣ (autOrbit f S).card := by
  classical
  have hi0 : Nonempty ι := ⟨hSne.choose⟩
  obtain ⟨i₀⟩ := hi0
  let O := autOrbit f S
  have hrow : ∑ S' ∈ O, S'.card = S.card * O.card := by
    have hsame : ∀ S' ∈ O, S'.card = S.card := by
      intro S' hS'
      rcases mem_autOrbit_iff.mp hS' with ⟨σ, _, rfl⟩
      exact Finset.card_map _
    rw [Finset.sum_congr rfl hsame, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcol_eq (i : ι) : (O.filter (i ∈ ·)).card = (O.filter (i₀ ∈ ·)).card := by
    obtain ⟨σ, hσ, hσi⟩ := htrans i₀ i
    refine Finset.card_nbij' (fun S' => S'.map σ⁻¹.toEmbedding) (fun S' => S'.map σ.toEmbedding)
      ?_ ?_ ?_ ?_
    · intro S' hS'
      rcases Finset.mem_filter.mp hS' with ⟨hO, hiS'⟩
      rcases mem_autOrbit_iff.mp hO with ⟨τ, hτ, rfl⟩
      refine Finset.mem_filter.mpr ⟨mem_autOrbit_iff.mpr ⟨σ⁻¹ * τ,
        isBoolFunAut_mul (isBoolFunAut_symm hσ) hτ, ?_⟩, ?_⟩
      · ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨τ a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, rfl⟩
      · rcases Finset.mem_map.mp hiS' with ⟨a, ha, hai⟩
        exact Finset.mem_map.mpr ⟨i, Finset.mem_map.mpr ⟨a, ha, hai⟩, by simp [← hσi]⟩
    · intro S' hS'
      rcases Finset.mem_filter.mp hS' with ⟨hO, hiS'⟩
      rcases mem_autOrbit_iff.mp hO with ⟨τ, hτ, rfl⟩
      refine Finset.mem_filter.mpr ⟨mem_autOrbit_iff.mpr ⟨σ * τ, isBoolFunAut_mul hσ hτ, ?_⟩, ?_⟩
      · ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨τ a, ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, rfl⟩
      · rcases Finset.mem_map.mp hiS' with ⟨a, ha, hai⟩
        exact Finset.mem_map.mpr ⟨i₀, Finset.mem_map.mpr ⟨a, ha, hai⟩, hσi⟩
    · intro S' _; ext x; simp [Equiv.Perm.inv_def]
    · intro S' _; ext x; simp [Equiv.Perm.inv_def]
  have hcol : ∑ S' ∈ O, S'.card = Fintype.card ι * (O.filter (i₀ ∈ ·)).card := by
    calc ∑ S' ∈ O, S'.card
        = ∑ S' ∈ O, ∑ i : ι, if i ∈ S' then 1 else 0 := by
          refine Finset.sum_congr rfl fun S' _ => ?_
          simp
      _ = ∑ i : ι, ∑ S' ∈ O, if i ∈ S' then 1 else 0 := Finset.sum_comm
      _ = ∑ i : ι, (O.filter (i ∈ ·)).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
      _ = ∑ _i : ι, (O.filter (i₀ ∈ ·)).card := Finset.sum_congr rfl fun i _ => hcol_eq i
      _ = Fintype.card ι * (O.filter (i₀ ∈ ·)).card := by simp
  have heq : S.card * O.card = p ^ r * (O.filter (i₀ ∈ ·)).card := by
    rw [← hrow, hcol, hcard]
  have hS_lt : S.card < p ^ r := by
    rw [← hcard, ← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hSlt)
  have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
  have hndvd : ¬ p ^ r ∣ S.card := Nat.not_dvd_of_pos_of_lt hS_pos hS_lt
  by_contra hpndvd
  have hcop : Nat.Coprime (p ^ r) O.card :=
    Nat.Coprime.pow_left r ((hp.coprime_iff_not_dvd).mpr hpndvd)
  have hdvd : p ^ r ∣ S.card := by
    have : p ^ r ∣ S.card * O.card := ⟨(O.filter (i₀ ∈ ·)).card, heq⟩
    exact hcop.dvd_of_dvd_mul_right this
  exact hndvd hdvd

/-- If `p` is prime, `|ι| = p ^ r`, and `f : (ι → Bool) → ZMod p` is coordinate-transitive with
`f (fun _ => false) ≠ f (fun _ => true)`, then its top Möbius coefficient `mobiusCoeff f univ` is
nonzero. -/
theorem mobiusCoeff_univ_ne_zero_of_transitive_prime_pow [Fintype ι] [DecidableEq ι] {p r : ℕ}
    (hp : p.Prime) (hcard : Fintype.card ι = p ^ r) {f : (ι → Bool) → ZMod p}
    (htrans : IsTransitiveBoolFun f) (hne : f (fun _ => false) ≠ f (fun _ => true)) :
    mobiusCoeff f Finset.univ ≠ 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let orbitRel : Setoid (Finset ι) :=
    { r := fun S T => T ∈ autOrbit f S
      iseqv :=
        ⟨fun S => mem_autOrbit_iff.mpr
            ⟨1, isBoolFunAut_refl f, by ext x; simp [Equiv.Perm.one_def]⟩,
         fun {S T} h => by
           rcases mem_autOrbit_iff.mp h with ⟨σ, hσ, rfl⟩
           exact mem_autOrbit_iff.mpr
             ⟨σ⁻¹, isBoolFunAut_symm hσ, by ext x; simp [Equiv.Perm.inv_def]⟩,
         fun {S T U} h1 h2 => by
           rcases mem_autOrbit_iff.mp h1 with ⟨σ, hσ, rfl⟩
           rcases mem_autOrbit_iff.mp h2 with ⟨τ, hτ, rfl⟩
           refine mem_autOrbit_iff.mpr ⟨τ * σ, isBoolFunAut_mul hτ hσ, ?_⟩
           ext x
           simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul,
             Function.comp_apply]
           constructor
           · rintro ⟨a, ha, rfl⟩; exact ⟨σ a, ⟨a, ha, rfl⟩, rfl⟩
           · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩⟩ }
  let Q := Quotient orbitRel
  have : Fintype Q := Quotient.fintype orbitRel
  have hfib_eq (S : Finset ι) :
      Finset.univ.filter (fun T : Finset ι => Quotient.mk orbitRel T = Quotient.mk orbitRel S) =
        autOrbit f S := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
    exact ⟨fun h => orbitRel.symm h, fun h => orbitRel.symm h⟩
  have hsum_all : ∑ S : Finset ι, mobiusCoeff f S =
      ∑ q : Q, ∑ T ∈ Finset.univ.filter (fun T : Finset ι => Quotient.mk orbitRel T = q),
        mobiusCoeff f T := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Finset ι)) (Quotient.mk orbitRel)]
  have horbit_zero (S : Finset ι) (hSne : S.Nonempty) (hSlt : S ≠ Finset.univ) :
      ∑ T ∈ autOrbit f S, mobiusCoeff f T = 0 := by
    have hconst : ∀ T ∈ autOrbit f S, mobiusCoeff f T = mobiusCoeff f S := by
      intro T hT
      rcases mem_autOrbit_iff.mp hT with ⟨σ, hσ, rfl⟩
      exact mobiusCoeff_map_of_isBoolFunAut hσ S
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hdvd := prime_dvd_card_autOrbit hp hcard htrans hSne hSlt
    have hcast : ((autOrbit f S).card : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hcast, zero_mul]
  have hzero_rest : ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter
      (fun S => S ≠ ∅ ∧ S ≠ Finset.univ), mobiusCoeff f S = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk orbitRel)
      (t := (Finset.univ : Finset Q)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun q _ => ?_
    induction q using Quotient.inductionOn with
    | _ S =>
      by_cases hS0 : S = ∅
      · refine Finset.sum_eq_zero fun T hT => ?_
        rcases Finset.mem_filter.mp hT with ⟨hT', hq⟩
        rcases Finset.mem_filter.mp hT' with ⟨_, hTne, _⟩
        have hmem : T ∈ autOrbit f S := by
          have := hfib_eq S
          exact this ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hq⟩)
        rcases mem_autOrbit_iff.mp hmem with ⟨σ, _, rfl⟩
        exact absurd (by simp [hS0]) hTne
      · by_cases hSu : S = Finset.univ
        · refine Finset.sum_eq_zero fun T hT => ?_
          rcases Finset.mem_filter.mp hT with ⟨hT', hq⟩
          rcases Finset.mem_filter.mp hT' with ⟨_, _, hTnu⟩
          have hmem : T ∈ autOrbit f S := by
            have := hfib_eq S
            exact this ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hq⟩)
          rcases mem_autOrbit_iff.mp hmem with ⟨σ, _, rfl⟩
          have huniv : (Finset.univ : Finset ι).map σ.toEmbedding = Finset.univ := by
            ext x; simp
          exact absurd (by rw [hSu, huniv]) hTnu
        · have hset : ((Finset.univ : Finset (Finset ι)).filter
              (fun T => T ≠ ∅ ∧ T ≠ Finset.univ)).filter
              (fun T => Quotient.mk orbitRel T = Quotient.mk orbitRel S) = autOrbit f S := by
            ext T
            rw [Finset.mem_filter, Finset.mem_filter, ← hfib_eq S, Finset.mem_filter]
            constructor
            · exact fun h => ⟨Finset.mem_univ _, h.2⟩
            · rintro ⟨_, hq⟩
              have hmem : T ∈ autOrbit f S :=
                hfib_eq S ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ T, hq⟩
              rcases mem_autOrbit_iff.mp hmem with ⟨σ, _, rfl⟩
              refine ⟨⟨Finset.mem_univ _, ?_, ?_⟩, hq⟩
              · intro he; exact hS0 (by simpa using he)
              · intro hu
                apply hSu
                ext x
                have : σ x ∈ S.map σ.toEmbedding := by rw [hu]; exact Finset.mem_univ _
                simpa using this
          rw [hset]
          exact horbit_zero S (Finset.nonempty_iff_ne_empty.mpr hS0) hSu
  have hne_eu : (∅ : Finset ι) ≠ Finset.univ := by
    intro h
    have h0 : Fintype.card ι = 0 := by rw [← Finset.card_univ, ← h]; simp
    have hpos : 0 < p ^ r := pow_pos hp.pos r
    omega
  have hdecomp : ∑ S : Finset ι, mobiusCoeff f S =
      mobiusCoeff f ∅ + mobiusCoeff f Finset.univ +
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S ≠ ∅ ∧ S ≠ Finset.univ),
        mobiusCoeff f S := by
    have hsplit : (Finset.univ : Finset (Finset ι)) =
        {∅, Finset.univ} ∪
          (Finset.univ : Finset (Finset ι)).filter (fun S => S ≠ ∅ ∧ S ≠ Finset.univ) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, true_and, true_iff]
      tauto
    have hdisj : Disjoint ({∅, Finset.univ} : Finset (Finset ι))
        ((Finset.univ : Finset (Finset ι)).filter (fun S => S ≠ ∅ ∧ S ≠ Finset.univ)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      tauto
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj, Finset.sum_pair hne_eu]
  rw [sum_mobiusCoeff, mobiusCoeff_empty, hzero_rest, add_zero] at hdecomp
  intro h0
  rw [h0, add_zero] at hdecomp
  exact hne hdecomp.symm

/-- Every coordinate-transitive `ZMod p`-valued Boolean function on `p ^ r` variables distinguishing
the all-false and all-true inputs has full multilinear degree `|ι|`. -/
theorem totalDegree_eq_card_of_transitive_prime_pow [Fintype ι] {p r : ℕ}
    (hp : p.Prime) (hcard : Fintype.card ι = p ^ r) {f : (ι → Bool) → ZMod p}
    (htrans : IsTransitiveBoolFun f) (hne : f (fun _ => false) ≠ f (fun _ => true)) :
    totalDegree f = Fintype.card ι := by
  classical
  apply le_antisymm (totalDegree_le_card f)
  have h := card_le_totalDegree_of_mobiusCoeff_ne_zero
    (mobiusCoeff_univ_ne_zero_of_transitive_prime_pow hp hcard htrans hne)
  simpa using h

/-! ### Fully Symmetric Boolean Functions -/

/-- A Boolean function `f : (ι → Bool) → R` is *fully symmetric* if it is invariant under all
coordinate permutations. -/
def IsFullySymmetricBoolFun (f : (ι → Bool) → R) : Prop :=
  ∀ σ : Equiv.Perm ι, IsBoolFunAut f σ

/-- A Boolean function is fully symmetric iff it depends only on the Hamming weight `weight x`. -/
theorem isFullySymmetricBoolFun_iff_weight [Fintype ι] {f : (ι → Bool) → R} :
    IsFullySymmetricBoolFun f ↔ ∀ x y : ι → Bool, weight x = weight y → f x = f y := by
  classical
  constructor
  · intro hsym x y hxy
    let Sx : Finset ι := Finset.univ.filter fun i => x i = true
    let Sy : Finset ι := Finset.univ.filter fun i => y i = true
    have hcard : Sx.card = Sy.card := hxy
    have hcardc : Sxᶜ.card = Syᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hcard]
    let e1 : {i // i ∈ Sx} ≃ {i // i ∈ Sy} := Fintype.equivOfCardEq (by simpa using hcard)
    let e2 : {i // i ∉ Sx} ≃ {i // i ∉ Sy} := Fintype.equivOfCardEq (by
      simpa [Finset.card_compl] using hcardc)
    let σ : Equiv.Perm ι :=
      { toFun := fun i => if h : i ∈ Sx then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
        invFun := fun j => if h : j ∈ Sy then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, h⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ Sx
          · simp [h, (e1 ⟨i, h⟩).2]
          · simp [h, (e2 ⟨i, h⟩).2]
        right_inv := fun j => by
          by_cases h : j ∈ Sy
          · simp [h, (e1.symm ⟨j, h⟩).2]
          · simp [h, (e2.symm ⟨j, h⟩).2] }
    have hcomp : y ∘ σ = x := by
      funext i
      by_cases h : i ∈ Sx
      · have hxi : x i = true := (Finset.mem_filter.mp h).2
        have hyi : y (σ i) = true := by
          have hm : σ i ∈ Sy := by simp [σ, h]
          exact (Finset.mem_filter.mp hm).2
        simp [hxi, hyi]
      · have hxi : x i = false := by
          cases hx : x i
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩) h
        have hyi : y (σ i) = false := by
          have hm : σ i ∉ Sy := by simpa [σ, h] using (e2 ⟨i, h⟩).2
          cases hy : y (σ i)
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (σ i), hy⟩) hm
        simp [hxi, hyi]
    rw [← hcomp]
    exact hsym σ y
  · intro hw σ x
    apply hw
    unfold weight
    refine Finset.card_nbij' (fun i => σ i) (fun j => σ⁻¹ j) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply] at hi ⊢
      exact hi
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply] at hj ⊢
      simpa using hj
    · intro i _; simp
    · intro j _; simp

/-- Every non-constant fully symmetric `{0, 1}`-valued Boolean function `f : (ι → Bool) → ℝ` has
total degree at least `p - 1` for every prime `p ≤ |ι| + 1`. -/
theorem totalDegree_ge_prime_sub_one_of_fullySymmetric [Fintype ι]
    {f : (ι → Bool) → ℝ} (h01 : ∀ x, f x = 0 ∨ f x = 1)
    (hsym : IsFullySymmetricBoolFun f) (hnc : ∃ x y, f x ≠ f y)
    {p : ℕ} (hp : p.Prime) (hpm : p ≤ Fintype.card ι + 1) :
    p - 1 ≤ totalDegree f := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_contra hlt
  push Not at hlt
  set d := totalDegree f
  set m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin ι
  have hpowerset_sum : ∀ (A : Finset ι) (F : Finset ι → ℝ),
      ∑ T ∈ A.powerset, F T = ∑ j ∈ Finset.range (A.card + 1), ∑ T ∈ A.powersetCard j, F T := by
    intro A F
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (A.card + 1))
      (fun T hT => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  let pref (t : ℕ) : Finset ι := Finset.univ.filter fun i => (e i).1 < t
  have hpref_card {t : ℕ} (ht : t ≤ m) : (pref t).card = t := by
    have hbij : (pref t).card = (Finset.univ.filter fun j : Fin m => j.1 < t).card := by
      refine Finset.card_nbij' e e.symm ?_ ?_ ?_ ?_
      · intro i hi; simpa [pref] using hi
      · intro j hj; simpa [pref] using hj
      · intro i _; simp
      · intro j _; simp
    rw [hbij]
    have hfin : (Finset.univ.filter fun j : Fin m => j.1 < t).card = (Finset.range t).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j₁ _ j₂ _ hEq
        exact Fin.ext hEq
      · intro n hn
        have hn' : n < t := Finset.mem_range.mp hn
        exact ⟨⟨n, lt_of_lt_of_le hn' ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
    rw [hfin, Finset.card_range]
  have hweight_ind (T : Finset ι) : weight (boolIndicator T) = T.card := by
    unfold weight
    congr 1
    ext i; simp [boolIndicator]
  have hweight_le (x : ι → Bool) : weight x ≤ m := by
    simpa [m, weight] using Finset.card_le_univ (Finset.univ.filter fun i => x i = true)
  let g (t : ℕ) : ℕ := if f (boolIndicator (pref t)) = 1 then 1 else 0
  have hg_cast {t : ℕ} : (g t : ℝ) = f (boolIndicator (pref t)) := by
    rcases h01 (boolIndicator (pref t)) with h0 | h1
    · simp [g, h0]
    · simp [g, h1]
  have hg_le (t : ℕ) : g t ≤ 1 := by
    dsimp [g]; split_ifs <;> omega
  have hf_eq_g (x : ι → Bool) : f x = (g (weight x) : ℝ) := by
    rw [hg_cast]
    apply (isFullySymmetricBoolFun_iff_weight.mp hsym)
    rw [hweight_ind, hpref_card (hweight_le x)]
  let c (s : ℕ) : ℤ :=
    ∑ j ∈ Finset.range (s + 1), (-1 : ℤ) ^ (s - j) * (s.choose j : ℤ) * (g j : ℤ)
  have hc_cast {s : ℕ} (hs : s ≤ m) : (c s : ℝ) = mobiusCoeff f (pref s) := by
    rw [mobiusCoeff_eq_sum]
    have hgroup : ∑ T ∈ (pref s).powerset,
          (-1 : ℝ) ^ ((pref s).card - T.card) * f (boolIndicator T) =
        ∑ j ∈ Finset.range (s + 1),
          ∑ T ∈ (pref s).powersetCard j, (-1 : ℝ) ^ (s - j) * (g j : ℝ) := by
      rw [hpowerset_sum (pref s), hpref_card hs]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun T hT => ?_
      have hTj : T.card = j := (Finset.mem_powersetCard.mp hT).2
      rw [hTj, hf_eq_g, hweight_ind, hTj]
    rw [hgroup]
    simp only [c, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_const, Finset.card_powersetCard, hpref_card hs, nsmul_eq_mul]
    ring
  have hc_zero {s : ℕ} (hs : s ≤ m) (hgt : d < s) : c s = 0 := by
    have hr : (c s : ℝ) = 0 := by
      rw [hc_cast hs]
      exact totalDegree_le_iff_mobiusCoeff_eq_zero.mp le_rfl (pref s)
        (by rw [hpref_card hs]; exact hgt)
    exact_mod_cast hr
  have hmob_eq_c (T : Finset ι) : mobiusCoeff f T = (c T.card : ℝ) := by
    have hTm : T.card ≤ m := by simpa [m] using Finset.card_le_univ T
    rw [hc_cast hTm]
    have hbij : ∃ σ : Equiv.Perm ι, (pref T.card).map σ.toEmbedding = T := by
      have hc : (pref T.card).card = T.card := hpref_card hTm
      have hcc : (pref T.card)ᶜ.card = Tᶜ.card := by
        rw [Finset.card_compl, Finset.card_compl, hc]
      let e1 : {i // i ∈ pref T.card} ≃ {i // i ∈ T} := Fintype.equivOfCardEq (by simpa using hc)
      let e2 : {i // i ∉ pref T.card} ≃ {i // i ∉ T} :=
        Fintype.equivOfCardEq (by simpa [Finset.card_compl] using hcc)
      refine ⟨{
        toFun := fun i => if h : i ∈ pref T.card then (e1 ⟨i, h⟩).1 else (e2 ⟨i, h⟩).1
        invFun := fun j => if h : j ∈ T then (e1.symm ⟨j, h⟩).1 else (e2.symm ⟨j, h⟩).1
        left_inv := fun i => by
          by_cases h : i ∈ pref T.card
          · simp [h, (e1 ⟨i, h⟩).2]
          · simp [h, (e2 ⟨i, h⟩).2]
        right_inv := fun j => by
          by_cases h : j ∈ T
          · simp [h, (e1.symm ⟨j, h⟩).2]
          · simp [h, (e2.symm ⟨j, h⟩).2] }, ?_⟩
      ext j
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
      constructor
      · rintro ⟨i, hi, rfl⟩; simp [hi]
      · intro hj
        refine ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, ?_⟩
        simp [(e1.symm ⟨j, hj⟩).2]
    obtain ⟨σ, hσ⟩ := hbij
    conv_lhs => rw [← hσ]
    exact mobiusCoeff_map_of_isBoolFunAut (hsym σ) (pref T.card)
  have hg_int {t : ℕ} (ht : t ≤ m) :
      (g t : ℤ) = ∑ i ∈ Finset.range (d + 1), (t.choose i : ℤ) * c i := by
    have hr : (g t : ℝ) = ∑ i ∈ Finset.range (d + 1), (t.choose i : ℝ) * (c i : ℝ) := by
      rw [hg_cast, ← sum_powerset_mobiusCoeff f (pref t), hpowerset_sum (pref t), hpref_card ht]
      have h1 : ∑ i ∈ Finset.range (t + 1), ∑ S ∈ (pref t).powersetCard i, mobiusCoeff f S =
          ∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ) * (c i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hconst : ∀ S ∈ (pref t).powersetCard i, mobiusCoeff f S = (c i : ℝ) := by
          intro S hS
          rw [hmob_eq_c S, (Finset.mem_powersetCard.mp hS).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
          hpref_card ht, nsmul_eq_mul]
      rw [h1]
      have hzero_right : ∀ i, d < i → i ≤ t → (t.choose i : ℝ) * (c i : ℝ) = 0 := by
        intro i hi hit
        rw [hc_zero (hit.trans ht) hi]; simp
      have hzero_left : ∀ i, t < i → (t.choose i : ℝ) * (c i : ℝ) = 0 := by
        intro i hi
        rw [Nat.choose_eq_zero_of_lt hi]; simp
      by_cases htd : t ≤ d
      · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ htd)) fun i hi hni => ?_
        exact hzero_left i (by simp only [Finset.mem_range] at hi hni; omega)
      · symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun i hi hni => ?_
        simp only [Finset.mem_range] at hi hni
        exact hzero_right i (by omega) (by omega)
    exact_mod_cast hr
  let P : Polynomial (ZMod p) :=
    ∑ i ∈ Finset.range (d + 1),
      Polynomial.C ((c i : ZMod p) * ((i.factorial : ZMod p)⁻¹)) * descPochhammer (ZMod p) i
  have hP_deg : P.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree _ _).trans_le hid)
  have hP_eval {t : ℕ} (ht : t ≤ m) : P.eval (t : ZMod p) = (g t : ZMod p) := by
    rw [Polynomial.eval_finsetSum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (Polynomial.C ((c i : ZMod p) * (i.factorial : ZMod p)⁻¹) *
          descPochhammer (ZMod p) i).eval (t : ZMod p) =
          (t.choose i : ZMod p) * (c i : ZMod p) := by
      intro i hi
      have hip : i < p := by
        have := Finset.mem_range.mp hi; omega
      have hfac_ne : (i.factorial : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        have hndvd : ∀ n < p, ¬ p ∣ n.factorial := by
          intro n
          induction n with
          | zero => intro _; simpa using hp.not_dvd_one
          | succ n ih =>
            intro hnp hdiv
            rw [Nat.factorial_succ] at hdiv
            rcases hp.dvd_mul.mp hdiv with h1 | h2
            · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hnp h1
            · exact ih (by omega) h2
        exact hndvd i hip
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      calc (c i : ZMod p) * (i.factorial : ZMod p)⁻¹ *
            ((i.factorial : ZMod p) * (t.choose i : ZMod p))
          = (c i : ZMod p) * ((i.factorial : ZMod p)⁻¹ * (i.factorial : ZMod p)) *
            (t.choose i : ZMod p) := by ring
        _ = (t.choose i : ZMod p) * (c i : ZMod p) := by
            rw [inv_mul_cancel₀ hfac_ne, mul_one, mul_comm]
    rw [Finset.sum_congr rfl hterm]
    have hz := congrArg (Int.castRingHom (ZMod p)) (hg_int ht)
    simpa only [map_natCast, map_sum, map_mul, map_intCast, eq_intCast] using hz.symm
  have hsumP : ∑ x : ZMod p, P.eval x = 0 := by
    have hcoeff : ∀ x : ZMod p,
        P.eval x = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * x ^ j :=
      fun x => Polynomial.eval_eq_sum_range x
    simp_rw [hcoeff]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.mul_sum]
    have hjp : j < Fintype.card (ZMod p) - 1 := by
      rw [ZMod.card p]
      have := Finset.mem_range.mp hj
      omega
    rw [FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) j hjp, mul_zero]
  have hsum_g_zmod : ((∑ t ∈ Finset.range p, g t : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sum]
    have hbij : ∑ t ∈ Finset.range p, (g t : ZMod p) = ∑ x : ZMod p, P.eval x := by
      refine Finset.sum_nbij' (fun t => (t : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro t ht; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)
      · intro x _; exact ZMod.natCast_zmod_val x
      · intro t ht
        have htm : t ≤ m := by have := Finset.mem_range.mp ht; omega
        exact (hP_eval htm).symm
    rw [hbij, hsumP]
  have hp_dvd : p ∣ ∑ t ∈ Finset.range p, g t := (ZMod.natCast_eq_zero_iff _ _).mp hsum_g_zmod
  have hsum_le : ∑ t ∈ Finset.range p, g t ≤ p := by
    calc ∑ t ∈ Finset.range p, g t ≤ ∑ _t ∈ Finset.range p, 1 :=
          Finset.sum_le_sum fun t _ => hg_le t
      _ = p := by simp
  have hconst_p : ∃ a : ℕ, ∀ t ∈ Finset.range p, g t = a := by
    rcases hp_dvd with ⟨q, hq⟩
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · refine ⟨0, fun t ht => ?_⟩
      rw [mul_zero] at hq
      exact (Finset.sum_eq_zero_iff.mp hq) t ht
    · have hq1 : q = 1 := by
        have : p * q ≤ p * 1 := by simpa using hq ▸ hsum_le
        have := Nat.le_of_mul_le_mul_left this hp.pos
        omega
      subst hq1
      rw [mul_one] at hq
      refine ⟨1, fun t ht => ?_⟩
      by_contra hne1
      have hgt0 : g t = 0 := by have := hg_le t; omega
      have hltp : ∑ s ∈ Finset.range p, g s < p := by
        calc ∑ s ∈ Finset.range p, g s
            = g t + ∑ s ∈ (Finset.range p).erase t, g s := (Finset.add_sum_erase _ _ ht).symm
          _ ≤ 0 + ∑ _s ∈ (Finset.range p).erase t, 1 := by
              rw [hgt0]
              exact Nat.add_le_add_left (Finset.sum_le_sum fun s _ => hg_le s) 0
          _ = p - 1 := by simp [Finset.card_erase_of_mem ht]
          _ < p := Nat.sub_lt hp.pos Nat.one_pos
      omega
  obtain ⟨a, ha⟩ := hconst_p
  let Q : Polynomial ℝ :=
    ∑ i ∈ Finset.range (d + 1),
      Polynomial.C ((c i : ℝ) / (i.factorial : ℝ)) * descPochhammer ℝ i
  have hQ_deg : Q.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree _ _).trans_le hid)
  have hQ_eval {t : ℕ} (ht : t ≤ m) : Q.eval (t : ℝ) = (g t : ℝ) := by
    rw [Polynomial.eval_finsetSum]
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (Polynomial.C ((c i : ℝ) / (i.factorial : ℝ)) * descPochhammer ℝ i).eval (t : ℝ) =
          (t.choose i : ℝ) * (c i : ℝ) := by
      intro i _
      have hfac_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      field_simp
    rw [Finset.sum_congr rfl hterm]
    have hr := congrArg (Int.castRingHom ℝ) (hg_int ht)
    simpa only [map_natCast, map_sum, map_mul, map_intCast, eq_intCast] using hr.symm
  have hQ_eq : Q = Polynomial.C (a : ℝ) := by
    have hsub_deg : (Q - Polynomial.C (a : ℝ)).degree <
        ((Finset.range p).image (Nat.cast : ℕ → ℝ)).card := by
      have hcard_img : ((Finset.range p).image (Nat.cast : ℕ → ℝ)).card = p := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      rw [hcard_img]
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      have hnat : (Q - Polynomial.C (a : ℝ)).natDegree < p := by
        have hle : (Q - Polynomial.C (a : ℝ)).natDegree ≤ d :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le hQ_deg (by simp))
        omega
      exact Nat.cast_lt.mpr hnat
    have hzero : Q - Polynomial.C (a : ℝ) = 0 :=
      Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hsub_deg fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htm : t ≤ m := by have := Finset.mem_range.mp ht; omega
        rw [Polynomial.eval_sub, Polynomial.eval_C, hQ_eval htm, ha t ht, sub_self]
    exact sub_eq_zero.mp hzero
  obtain ⟨x, y, hxy⟩ := hnc
  apply hxy
  rw [hf_eq_g x, hf_eq_g y, ← hQ_eval (hweight_le x), ← hQ_eval (hweight_le y), hQ_eq]
  simp

/-! ### Pointwise Product Convolution and Small-Image Relabeling Degree -/

/-- Pointwise product Möbius convolution:
`(f * g)↓(S) = ∑_{T₁, T₂ ⊆ S, T₁ ∪ T₂ = S} f↓(T₁) · g↓(T₂)`. -/
theorem mobiusCoeff_mul [CommRing R] [Finite ι] [DecidableEq ι] (f g : (ι → Bool) → R)
    (S : Finset ι) :
    mobiusCoeff (f * g) S =
      ∑ T₁ ∈ S.powerset, ∑ T₂ ∈ S.powerset,
        if T₁ ∪ T₂ = S then mobiusCoeff f T₁ * mobiusCoeff g T₂ else 0 := by
  let conv (A : Finset ι) : R :=
    ∑ T₁ ∈ A.powerset, ∑ T₂ ∈ A.powerset,
      if T₁ ∪ T₂ = A then mobiusCoeff f T₁ * mobiusCoeff g T₂ else 0
  have hsum_conv (U : Finset ι) : ∑ A ∈ U.powerset, conv A = (f * g) (boolIndicator U) := by
    have hstep1 : ∑ A ∈ U.powerset, conv A =
        ∑ A ∈ U.powerset, ∑ T₁ ∈ U.powerset, ∑ T₂ ∈ U.powerset,
          if T₁ ∪ T₂ = A then mobiusCoeff f T₁ * mobiusCoeff g T₂ else 0 := by
      refine Finset.sum_congr rfl fun A hA => ?_
      have hAU : A.powerset ⊆ U.powerset := Finset.powerset_mono.mpr (Finset.mem_powerset.mp hA)
      calc conv A
          = ∑ T₁ ∈ A.powerset, ∑ T₂ ∈ U.powerset,
              if T₁ ∪ T₂ = A then mobiusCoeff f T₁ * mobiusCoeff g T₂ else 0 := by
            refine Finset.sum_congr rfl fun T₁ _ => ?_
            refine Finset.sum_subset hAU fun T₂ _ hT₂ => ?_
            rw [ite_eq_right]
            intro heq
            exact hT₂ (Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_right))
        _ = ∑ T₁ ∈ U.powerset, ∑ T₂ ∈ U.powerset,
              if T₁ ∪ T₂ = A then mobiusCoeff f T₁ * mobiusCoeff g T₂ else 0 := by
            refine Finset.sum_subset hAU fun T₁ _ hT₁ => Finset.sum_eq_zero fun T₂ _ => ?_
            rw [ite_eq_right]
            intro heq
            exact hT₁ (Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_left))
    rw [hstep1, Finset.sum_comm]
    have hstep2 : ∑ T₁ ∈ U.powerset, ∑ A ∈ U.powerset, ∑ T₂ ∈ U.powerset,
          (if T₁ ∪ T₂ = A then mobiusCoeff f T₁ * mobiusCoeff g T₂ else 0) =
        ∑ T₁ ∈ U.powerset, ∑ T₂ ∈ U.powerset, mobiusCoeff f T₁ * mobiusCoeff g T₂ := by
      refine Finset.sum_congr rfl fun T₁ hT₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T₂ hT₂ => ?_
      have hunion : T₁ ∪ T₂ ∈ U.powerset :=
        Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hT₁)
          (Finset.mem_powerset.mp hT₂))
      simp [hunion]
    rw [hstep2, ← Finset.sum_mul_sum, sum_powerset_mobiusCoeff, sum_powerset_mobiusCoeff]
    rfl
  change mobiusCoeff (f * g) S = conv S
  rw [← subsetMobius_sum_powerset conv S]
  unfold mobiusCoeff
  congr 1
  funext U
  exact (hsum_conv U).symm

/-- Small-image composition degree bound via Lagrange interpolation: for any field `F`,
`f : (ι → Bool) → F`, and `τ : F → F`,
`deg_F (τ ∘ f) ≤ deg_F f · (|im f| - 1)`. -/
theorem totalDegree_comp_le_mul_card_image_sub_one {F : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → F) (τ : F → F) :
    totalDegree (fun x => τ (f x)) ≤
      totalDegree f * ((Finset.univ.image f).card - 1) := by
  classical
  let I : Finset F := Finset.univ.image f
  let p : Polynomial F := Lagrange.interpolate I id τ
  have hp_deg : p.natDegree ≤ I.card - 1 :=
    Polynomial.natDegree_le_of_degree_le
      (Lagrange.degree_interpolate_le τ Function.injective_id.injOn)
  have hp_eval (x : ι → Bool) : p.eval (f x) = τ (f x) :=
    Lagrange.eval_interpolate_at_node τ Function.injective_id.injOn
      (Finset.mem_image_of_mem f (Finset.mem_univ x))
  have hfun : (fun x => τ (f x)) =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (f ^ j) := by
    funext x
    rw [← hp_eval x, Polynomial.eval_eq_sum_range]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  rw [totalDegree_le_iff_mem_lowDegree, hfun]
  refine sum_mem_lowDegree _ fun j hj => ?_
  have hj_le : j ≤ I.card - 1 := by
    have := Finset.mem_range.mp hj
    omega
  refine Submodule.smul_mem _ _
    (lowDegree_mono ?_ (pow_mem_lowDegree (mem_lowDegree_totalDegree f) j))
  calc j * totalDegree f ≤ (I.card - 1) * totalDegree f := Nat.mul_le_mul_right _ hj_le
    _ = totalDegree f * (I.card - 1) := Nat.mul_comm _ _

end BooleanPolyBasics

end CslibFrontier.BooleanAnalysis
