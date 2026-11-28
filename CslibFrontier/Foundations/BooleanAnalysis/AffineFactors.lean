module

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Factors, Straightening, and Weight Bounds for Low-Degree $\mathrm{GF}[2]$ Polynomials

This module develops affine geometry and satisfaction-weight tools for low-degree Boolean
polynomials over $\mathrm{GF}[2]$ (`ZMod 2`):

1. **Satisfaction weight (`gf2Weight`)**: uniform fraction of cube points where a `ZMod 2`-valued
   function takes value `1`, together with inclusion-exclusion, monotonicity, slice averaging, and
   invariance under cube bijections.
2. **Affine transformations and multi-form straightening**: affine maps (`IsAffineMap`), affine
   equivalences (`IsAffineEquiv`), single-coordinate involutions (`affineSwapEquiv`), and
   simultaneous straightening of any collection of linearly independent affine forms to distinct
   coordinate projections (`exists_affineEquiv_coords`).
3. **Affine factor characterization**: over $\mathrm{GF}[2]$, a non-constant affine form $A$
   divides a degree-$\le d + 1$ polynomial $f$ (with quotient of degree $\le d$) if and only if
   $f(x) = 1 \implies A(x) = 1$ for all $x$ (`affine_divides_iff`).
4. **Schwartz–Zippel lower bound over $\mathrm{GF}[2]$**: every nonzero polynomial of degree at
   most $d$ over $\mathrm{GF}[2]$ takes value `1` on at least a $2^{-d}$ fraction of the cube
   (`gf2Weight_ge_inv_two_pow`).
5. **Affine flat indicators**: indicators of codimension-$k$ affine flats have exact weight
   $2^{-k}$ and degree at most $k$ (`gf2Weight_of_isAffineFlatIndicator`).

## Main definitions

* `CslibFrontier.BitString.AffineFactors.gf2Weight`: uniform satisfaction fraction on `ι → Bool`.
* `CslibFrontier.BitString.AffineFactors.IsAffine`,
  `CslibFrontier.BitString.AffineFactors.linearPart`,
  `CslibFrontier.BitString.AffineFactors.IsNonConstAffine`: affine functions over `ZMod 2` and
  their linear parts.
* `CslibFrontier.BitString.AffineFactors.IsAffineMap`,
  `CslibFrontier.BitString.AffineFactors.IsAffineEquiv`,
  `CslibFrontier.BitString.AffineFactors.affineSwapEquiv`: affine maps and straightening
  equivalences of the Boolean cube.
* `CslibFrontier.BitString.AffineFactors.HasAffineFactor`,
  `CslibFrontier.BitString.AffineFactors.NoAffineFactor`: existence and absence of a non-constant
  affine factor.
* `CslibFrontier.BitString.AffineFactors.IsAffineFlatIndicator`: indicator of a codimension-$k$
  affine flat as a product of $k$ linearly independent affine forms.

## Main results

* `CslibFrontier.BitString.AffineFactors.exists_affineEquiv_coords`: simultaneous affine
  straightening of linearly independent affine forms to coordinates.
* `CslibFrontier.BitString.AffineFactors.affine_divides_iff`: equivalence between pointwise
  implication and polynomial divisibility by an affine form over $\mathrm{GF}[2]$.
* `CslibFrontier.BitString.AffineFactors.gf2Weight_ge_inv_two_pow`: Schwartz–Zippel lower bound
  $2^{-d}$ for nonzero degree-$\le d$ polynomials over $\mathrm{GF}[2]$.
* `CslibFrontier.BitString.AffineFactors.gf2Weight_of_isAffineFlatIndicator`: exact weight
  $2^{-k}$ for codimension-$k$ affine flat indicators.
-/

public section

namespace CslibFrontier.BitString.AffineFactors

open Finset Cslib.BitString
open scoped BigOperators

/-! ### `ZMod 2` bit helpers and satisfaction weight -/

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by decide +revert

private theorem bitVal_zmod2_bitEquiv (z : ZMod 2) : bitVal (ZMod 2) (bitEquiv z) = z := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private theorem bitEquiv_bitVal_zmod2 (b : Bool) : bitEquiv (bitVal (ZMod 2) b) = b := by
  cases b <;> decide

private theorem bitVal_real_bitEquiv_zmod2 (b : Bool) :
    bitVal ℝ (bitEquiv (bitVal (ZMod 2) b)) = bitVal ℝ b := by
  rw [bitEquiv_bitVal_zmod2]

private theorem zmodBit_zero : bitVal ℝ (bitEquiv (0 : ZMod 2)) = 0 := by
  change bitVal ℝ false = 0; simp [bitVal]

private theorem zmodBit_one : bitVal ℝ (bitEquiv (1 : ZMod 2)) = 1 := by
  change bitVal ℝ true = 1; simp [bitVal]

private theorem zmodBit_nonneg (z : ZMod 2) : 0 ≤ bitVal ℝ (bitEquiv z) := by
  rcases zmod2_cases z with rfl | rfl
  · rw [zmodBit_zero]
  · rw [zmodBit_one]; norm_num

private theorem zmodBit_le_one (z : ZMod 2) : bitVal ℝ (bitEquiv z) ≤ 1 := by
  rcases zmod2_cases z with rfl | rfl
  · rw [zmodBit_zero]; norm_num
  · rw [zmodBit_one]

private theorem zmodBit_add_eq (a b : ZMod 2) :
    bitVal ℝ (bitEquiv (a + b)) =
      bitVal ℝ (bitEquiv a) + bitVal ℝ (bitEquiv b) - 2 * bitVal ℝ (bitEquiv (a * b)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [zero_add, add_zero, mul_zero, mul_one, zmod2_add_self,
      zmodBit_zero, zmodBit_one] <;> norm_num

private theorem zmodBit_mul_le_left (a b : ZMod 2) :
    bitVal ℝ (bitEquiv (a * b)) ≤ bitVal ℝ (bitEquiv a) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [mul_zero, mul_one, zmodBit_zero, zmodBit_one] <;> norm_num

private theorem zmodBit_mul_le_right (a b : ZMod 2) :
    bitVal ℝ (bitEquiv (a * b)) ≤ bitVal ℝ (bitEquiv b) := by
  rw [mul_comm]; exact zmodBit_mul_le_left b a

/-- The satisfaction fraction (weight) of a `ZMod 2`-valued function `f` on `ι → Bool`:
the uniform expectation of `1[f x = 1]`. -/
@[expose] noncomputable def gf2Weight {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ZMod 2) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  𝔼 x : ι → Bool, bitVal ℝ (bitEquiv (f x))

/-- For a Boolean predicate `P`, `gf2Weight` of `bitVal (ZMod 2) ∘ P` equals the uniform
expectation of `bitVal ℝ ∘ P`. -/
theorem gf2Weight_bitVal {ι : Type*} [Fintype ι] [DecidableEq ι] (P : (ι → Bool) → Bool) :
    gf2Weight (fun x => bitVal (ZMod 2) (P x)) = 𝔼 x : ι → Bool, bitVal ℝ (P x) := by
  unfold gf2Weight
  convert Finset.expect_congr rfl fun x _ => bitVal_real_bitEquiv_zmod2 (P x)

/-- `gf2Weight` is always nonnegative. -/
theorem gf2Weight_nonneg {ι : Type*} [Fintype ι] (f : (ι → Bool) → ZMod 2) :
    0 ≤ gf2Weight f := by
  classical
  exact Finset.expect_nonneg fun x _ => zmodBit_nonneg (f x)

/-- `gf2Weight` is at most `1`. -/
theorem gf2Weight_le_one {ι : Type*} [Fintype ι] (f : (ι → Bool) → ZMod 2) :
    gf2Weight f ≤ 1 := by
  classical
  calc gf2Weight f ≤ 𝔼 _x : ι → Bool, (1 : ℝ) :=
        Finset.expect_le_expect fun x _ => zmodBit_le_one (f x)
    _ = 1 := Fintype.expect_const (ι := ι → Bool) (1 : ℝ)

/-- `gf2Weight 0 = 0`. -/
@[simp] theorem gf2Weight_zero {ι : Type*} [Fintype ι] :
    gf2Weight (0 : (ι → Bool) → ZMod 2) = 0 := by
  classical
  simp [gf2Weight, Bool.zero_eq_false, bitVal]

/-- `gf2Weight 1 = 1`. -/
@[simp] theorem gf2Weight_one {ι : Type*} [Fintype ι] :
    gf2Weight (1 : (ι → Bool) → ZMod 2) = 1 := by
  classical
  simp [gf2Weight, Bool.one_eq_true, bitVal]

/-- `gf2Weight f = 0` iff `f = 0`. -/
theorem gf2Weight_eq_zero_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → ZMod 2} :
    gf2Weight f = 0 ↔ f = 0 := by
  classical
  constructor
  · intro h
    rw [gf2Weight, Fintype.expect_eq_sum_div_card] at h
    have hcard : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by positivity
    have hsum : ∑ x : ι → Bool, bitVal ℝ (bitEquiv (f x)) = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hcard
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ => zmodBit_nonneg (f x))] at hsum
    funext x
    have hx := hsum x (Finset.mem_univ x)
    rcases zmod2_cases (f x) with h0 | h1
    · exact h0
    · rw [h1, zmodBit_one] at hx; norm_num at hx
  · rintro rfl; exact gf2Weight_zero

/-- Any bijection of the Boolean cube preserves `gf2Weight`. -/
theorem gf2Weight_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : (κ → Bool) ≃ (ι → Bool)) (f : (ι → Bool) → ZMod 2) :
    gf2Weight (f ∘ e) = gf2Weight f := by
  classical
  exact Fintype.expect_equiv e (fun x => bitVal ℝ (bitEquiv (f (e x))))
    (fun y => bitVal ℝ (bitEquiv (f y))) (fun _ => rfl)

/-- Inclusion-exclusion identity for `gf2Weight (f + g)`. -/
theorem gf2Weight_add_eq {ι : Type*} [Fintype ι] (f g : (ι → Bool) → ZMod 2) :
    gf2Weight (f + g) = gf2Weight f + gf2Weight g - 2 * gf2Weight (f * g) := by
  classical
  simp only [gf2Weight, Pi.add_apply, Pi.mul_apply, zmodBit_add_eq,
    Finset.expect_sub_distrib, Finset.expect_add_distrib, ← Finset.mul_expect]

/-- Triangle inequality for `gf2Weight`. -/
theorem gf2Weight_add_le {ι : Type*} [Fintype ι] (f g : (ι → Bool) → ZMod 2) :
    gf2Weight (f + g) ≤ gf2Weight f + gf2Weight g := by
  linarith [gf2Weight_add_eq f g, gf2Weight_nonneg (f * g)]

/-- Product monotonicity for `gf2Weight`. -/
theorem gf2Weight_mul_le_left {ι : Type*} [Fintype ι] (f g : (ι → Bool) → ZMod 2) :
    gf2Weight (f * g) ≤ gf2Weight f := by
  classical
  exact Finset.expect_le_expect fun x _ => zmodBit_mul_le_left (f x) (g x)

/-- Product monotonicity on the right for `gf2Weight`. -/
theorem gf2Weight_mul_le_right {ι : Type*} [Fintype ι] (f g : (ι → Bool) → ZMod 2) :
    gf2Weight (f * g) ≤ gf2Weight g := by
  classical
  exact Finset.expect_le_expect fun x _ => zmodBit_mul_le_right (f x) (g x)

/-- Pointwise implication `f = 1 → g = 1` implies `gf2Weight f ≤ gf2Weight g`. -/
theorem gf2Weight_le_of_imp {ι : Type*} [Fintype ι] {f g : (ι → Bool) → ZMod 2}
    (h : ∀ x, f x = 1 → g x = 1) : gf2Weight f ≤ gf2Weight g := by
  classical
  refine Finset.expect_le_expect fun x _ => ?_
  rcases zmod2_cases (f x) with hf | hf
  · rw [hf, zmodBit_zero]; exact zmodBit_nonneg _
  · rw [hf, h x hf]

/-! ### Affine functions, linear parts, and affine equivalences -/

/-- A function `A : (ι → Bool) → ZMod 2` is affine iff it has degree at most `1`. -/
@[expose] def IsAffine {ι : Type*} (A : (ι → Bool) → ZMod 2) : Prop :=
  A ∈ lowDegree (ZMod 2) ι 1

/-- The linear part (gradient) of a function `A : (ι → Bool) → ZMod 2`. -/
@[expose] def linearPart {ι : Type*} [DecidableEq ι]
    (A : (ι → Bool) → ZMod 2) (i : ι) : ZMod 2 :=
  A (Function.update (fun _ => false) i true) + A (fun _ => false)

/-- A non-constant affine function over `ZMod 2`. -/
@[expose] def IsNonConstAffine {ι : Type*} [DecidableEq ι]
    (A : (ι → Bool) → ZMod 2) : Prop :=
  IsAffine A ∧ linearPart A ≠ 0

/-- An affine map between Boolean cubes: every output coordinate is an affine function. -/
@[expose] def IsAffineMap {κ ι : Type*} (T : (κ → Bool) → (ι → Bool)) : Prop :=
  ∀ i : ι, IsAffine (fun x => bitVal (ZMod 2) (T x i))

/-- An invertible affine transformation of the Boolean cube. -/
@[expose] def IsAffineEquiv {κ ι : Type*} (e : (κ → Bool) ≃ (ι → Bool)) : Prop :=
  IsAffineMap e ∧ IsAffineMap e.symm

/-- Constant functions are affine. -/
theorem isAffine_const {ι : Type*} (c : ZMod 2) : IsAffine (fun _ : ι → Bool => c) :=
  const_mem_lowDegree 1 c

/-- Coordinate functions are affine. -/
theorem isAffine_coord {ι : Type*} (i : ι) :
    IsAffine (fun x : ι → Bool => bitVal (ZMod 2) (x i)) :=
  bitVal_mem_lowDegree i

/-- Sums of affine functions are affine. -/
theorem isAffine_add {ι : Type*} {A B : (ι → Bool) → ZMod 2}
    (hA : IsAffine A) (hB : IsAffine B) : IsAffine (A + B) :=
  Submodule.add_mem _ hA hB

/-- Scalar multiples of affine functions are affine. -/
theorem isAffine_smul {ι : Type*} (c : ZMod 2) {A : (ι → Bool) → ZMod 2}
    (hA : IsAffine A) : IsAffine (c • A) :=
  Submodule.smul_mem _ c hA

/-- `linearPart` is additive. -/
theorem linearPart_add {ι : Type*} [DecidableEq ι] (A B : (ι → Bool) → ZMod 2) :
    linearPart (A + B) = linearPart A + linearPart B := by
  funext i
  simp only [linearPart, Pi.add_apply]
  ring

/-- `linearPart` commutes with scalar multiplication. -/
theorem linearPart_smul {ι : Type*} [DecidableEq ι] (c : ZMod 2)
    (A : (ι → Bool) → ZMod 2) :
    linearPart (c • A) = c • linearPart A := by
  funext i
  simp only [linearPart, Pi.smul_apply, smul_eq_mul]
  ring

/-- `linearPart` of a constant function is `0`. -/
theorem linearPart_const {ι : Type*} [DecidableEq ι] (c : ZMod 2) :
    linearPart (fun _ : ι → Bool => c) = 0 := by
  funext i
  simp only [linearPart, Pi.zero_apply, zmod2_add_self]

/-- `linearPart` of a single coordinate `j` is `Pi.single j 1`. -/
theorem linearPart_coord {ι : Type*} [DecidableEq ι] (j : ι) :
    linearPart (fun x : ι → Bool => bitVal (ZMod 2) (x j)) = Pi.single j 1 := by
  funext i
  simp only [linearPart, Function.update_apply, bitVal_false, add_zero, Pi.single_apply]
  by_cases h : i = j
  · subst h; simp [bitVal_true]
  · simp [h, Ne.symm h, bitVal_false]

/-- Canonical expansion of an affine function over `ZMod 2`. -/
theorem eq_const_add_sum_linearPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsAffine A) (x : ι → Bool) :
    A x = A (fun _ => false) + ∑ i : ι, linearPart A i * bitVal (ZMod 2) (x i) := by
  induction hA using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    rcases Finset.card_le_one.mp hS |> fun h => S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp only [monomial_empty, Pi.one_apply]
      have hlin : linearPart (1 : (ι → Bool) → ZMod 2) = 0 := linearPart_const 1
      rw [hlin]
      simp
    · have hSj : S = {j} := by
        ext k
        simp only [Finset.mem_singleton]
        exact ⟨fun hk => Finset.card_le_one.mp hS k hk j hj, fun h => h ▸ hj⟩
      subst hSj
      simp only [monomial_singleton, linearPart_coord, bitVal_false, zero_add]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro hj'; exact (hj' (Finset.mem_univ j)).elim
  | zero =>
    have h0 : linearPart (0 : (ι → Bool) → ZMod 2) = 0 := linearPart_const 0
    simp [h0]
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, linearPart_add, add_mul, Finset.sum_add_distrib]
    rw [ih₁, ih₂]
    ring
  | smul c g _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, linearPart_smul, mul_assoc, ← Finset.mul_sum]
    rw [ih]
    ring

/-- Composing a degree-`≤ d` function with an affine map preserves degree `≤ d`. -/
theorem comp_mem_lowDegree_of_isAffineMap {κ ι : Type*} {d : ℕ}
    {f : (ι → Bool) → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) ι d)
    {T : (κ → Bool) → (ι → Bool)} (hT : IsAffineMap T) :
    (f ∘ T) ∈ lowDegree (ZMod 2) κ d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hcomp : (monomial (ZMod 2) S ∘ T) =
        ∏ i ∈ S, (fun x : κ → Bool => bitVal (ZMod 2) (T x i)) := by
      funext x
      simp [monomial, Finset.prod_apply]
    rw [hcomp]
    exact lowDegree_mono (by simpa using hS)
      (prod_mem_lowDegree S fun i _ => hT i)
  | zero => exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih => exact Submodule.smul_mem _ c ih

/-- Composition of affine maps is affine. -/
theorem isAffineMap_comp {α β γ : Type*} {T₁ : (α → Bool) → (β → Bool)}
    {T₂ : (β → Bool) → (γ → Bool)} (h₁ : IsAffineMap T₁) (h₂ : IsAffineMap T₂) :
    IsAffineMap (T₂ ∘ T₁) :=
  fun i => comp_mem_lowDegree_of_isAffineMap (h₂ i) h₁

/-- Composition of affine equivalences is an affine equivalence. -/
theorem isAffineEquiv_trans {α β γ : Type*} {e₁ : (α → Bool) ≃ (β → Bool)}
    {e₂ : (β → Bool) ≃ (γ → Bool)} (h₁ : IsAffineEquiv e₁) (h₂ : IsAffineEquiv e₂) :
    IsAffineEquiv (e₁.trans e₂) :=
  ⟨fun i => comp_mem_lowDegree_of_isAffineMap (h₂.1 i) h₁.1,
    fun i => comp_mem_lowDegree_of_isAffineMap (h₁.2 i) h₂.2⟩

/-- Identity equivalence is affine. -/
theorem isAffineEquiv_refl (ι : Type*) : IsAffineEquiv (Equiv.refl (ι → Bool)) :=
  ⟨fun i => isAffine_coord i, fun i => isAffine_coord i⟩

/-- Symmetry of affine equivalences. -/
theorem isAffineEquiv_symm {κ ι : Type*} {e : (κ → Bool) ≃ (ι → Bool)}
    (he : IsAffineEquiv e) : IsAffineEquiv e.symm :=
  ⟨he.2, he.1⟩

/-- If `A` is affine with `linearPart A = 0`, then `A` is constant. -/
theorem eq_const_of_linearPart_eq_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsAffine A) (hlin : linearPart A = 0) :
    A = fun _ => A (fun _ => false) := by
  have := Fintype.ofFinite ι
  funext x
  rw [eq_const_add_sum_linearPart hA x, hlin]
  simp

/-- A non-constant affine function `A` is non-constant iff `∃ x y, A x ≠ A y`. -/
theorem isNonConstAffine_iff_exists_ne {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsAffine A) :
    IsNonConstAffine A ↔ ∃ x y, A x ≠ A y := by
  constructor
  · rintro ⟨_, hlin⟩
    have hex : ∃ i, linearPart A i ≠ 0 := by
      by_contra h
      push Not at h
      exact hlin (funext h)
    obtain ⟨i, hi⟩ := hex
    refine ⟨Function.update (fun _ => false) i true, fun _ => false, fun heq => hi ?_⟩
    simp [linearPart, heq, zmod2_add_self]
  · rintro ⟨x, y, hxy⟩
    refine ⟨hA, fun hlin => hxy ?_⟩
    have hc := eq_const_of_linearPart_eq_zero hA hlin
    rw [hc]

/-- Composition with an affine equivalence preserves `IsNonConstAffine`. -/
theorem isNonConstAffine_comp_equiv {κ ι : Type*} [Finite κ] [DecidableEq κ]
    [Finite ι] [DecidableEq ι] {e : (κ → Bool) ≃ (ι → Bool)} (he : IsAffineEquiv e)
    {A : (ι → Bool) → ZMod 2} (hA : IsNonConstAffine A) :
    IsNonConstAffine (A ∘ e) := by
  have hAff : IsAffine (A ∘ e) := comp_mem_lowDegree_of_isAffineMap hA.1 he.1
  rw [isNonConstAffine_iff_exists_ne hAff]
  obtain ⟨x, y, hxy⟩ := (isNonConstAffine_iff_exists_ne hA.1).mp hA
  exact ⟨e.symm x, e.symm y, by simpa using hxy⟩

/-- Composition with an affine equivalence preserves `LinearIndependent` of `linearPart`s. -/
theorem linearIndependent_linearPart_comp_equiv {κ ι α : Type*} [Finite κ] [DecidableEq κ]
    [DecidableEq ι] {e : (κ → Bool) ≃ (ι → Bool)} (he : IsAffineEquiv e)
    {A : α → (ι → Bool) → ZMod 2} (hAff : ∀ j, IsAffine (A j))
    (hli : LinearIndependent (ZMod 2) (fun j => linearPart (A j))) :
    LinearIndependent (ZMod 2) (fun j => linearPart (A j ∘ e)) := by
  rw [linearIndependent_iff'] at hli ⊢
  intro s c hsum j hj
  have hcomb_aff : IsAffine (∑ k ∈ s, c k • A k) :=
    Submodule.sum_mem _ fun k _ => isAffine_smul (c k) (hAff k)
  have hcomp_aff : IsAffine ((∑ k ∈ s, c k • A k) ∘ e) :=
    comp_mem_lowDegree_of_isAffineMap hcomb_aff he.1
  have hlin_sum : ∀ (t : Finset α) (f : α → (κ → Bool) → ZMod 2),
      linearPart (∑ k ∈ t, c k • f k) = ∑ k ∈ t, c k • linearPart (f k) := by
    intro t f
    induction t using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact linearPart_const (0 : ZMod 2)
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, linearPart_add, linearPart_smul, ih]
  have hlin_sum' : ∀ (t : Finset α) (f : α → (ι → Bool) → ZMod 2),
      linearPart (∑ k ∈ t, c k • f k) = ∑ k ∈ t, c k • linearPart (f k) := by
    intro t f
    induction t using Finset.cons_induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact linearPart_const (0 : ZMod 2)
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, linearPart_add, linearPart_smul, ih]
  have hcomp_eq : ((∑ k ∈ s, c k • A k) ∘ e) = ∑ k ∈ s, c k • (A k ∘ e) := by
    funext x; simp [Finset.sum_apply]
  have hlin0 : linearPart ((∑ k ∈ s, c k • A k) ∘ e) = 0 := by
    rw [hcomp_eq, hlin_sum]; exact hsum
  have hconst_comp := eq_const_of_linearPart_eq_zero hcomp_aff hlin0
  have hconst : ∀ x y : ι → Bool, (∑ k ∈ s, c k • A k) x = (∑ k ∈ s, c k • A k) y := by
    intro x y
    have hx := congrFun hconst_comp (e.symm x)
    have hy := congrFun hconst_comp (e.symm y)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hx hy
    exact hx.trans hy.symm
  have hlin_orig : ∑ k ∈ s, c k • linearPart (A k) = 0 := by
    rw [← hlin_sum' s A]
    funext i
    simp only [linearPart, Pi.zero_apply, hconst (Function.update (fun _ => false) i true)
      (fun _ => false), zmod2_add_self]
  exact hli s c hlin_orig j hj

/-- Explicit affine involution sending coordinate `i₀` to `bitEquiv (A x)` when
`linearPart A i₀ = 1`. -/
@[expose] def affineSwap {ι : Type*} [DecidableEq ι]
    (A : (ι → Bool) → ZMod 2) (i₀ : ι) (x : ι → Bool) : ι → Bool :=
  Function.update x i₀ (bitEquiv (A x))

private theorem affineSwap_eval' {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsAffine A) {i₀ : ι} (hi₀ : linearPart A i₀ = 1)
    (x : ι → Bool) :
    A (affineSwap A i₀ x) = bitVal (ZMod 2) (x i₀) := by
  have := Fintype.ofFinite ι
  have h1 := eq_const_add_sum_linearPart hA (affineSwap A i₀ x)
  have h2 := eq_const_add_sum_linearPart hA x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h1 h2
  have hsum_eq :
      ∑ j ∈ Finset.univ.erase i₀, linearPart A j * bitVal (ZMod 2) (affineSwap A i₀ x j) =
      ∑ j ∈ Finset.univ.erase i₀, linearPart A j * bitVal (ZMod 2) (x j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [affineSwap, Finset.ne_of_mem_erase hj]
  rw [hsum_eq] at h1
  simp only [affineSwap, Function.update_self, bitVal_zmod2_bitEquiv, hi₀, one_mul] at h1
  rw [hi₀, one_mul] at h2
  set c := A (fun _ => false)
  set s := ∑ j ∈ Finset.univ.erase i₀, linearPart A j * bitVal (ZMod 2) (x j)
  change A (Function.update x i₀ (bitEquiv (A x))) = bitVal (ZMod 2) (x i₀)
  rw [h1, h2]
  have hadd (u v w : ZMod 2) : u + ((u + (w + v)) + v) = w := by
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
      rcases zmod2_cases w with rfl | rfl <;> decide
  exact hadd c s (bitVal (ZMod 2) (x i₀))

/-- `affineSwap A i₀` is an involution when `linearPart A i₀ = 1`. -/
theorem affineSwap_involutive {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsAffine A) {i₀ : ι} (hi₀ : linearPart A i₀ = 1) :
    Function.Involutive (affineSwap A i₀) := by
  intro x
  funext j
  by_cases hj : j = i₀
  · rw [hj]
    simp only [affineSwap, Function.update_self]
    exact (congrArg bitEquiv (affineSwap_eval' hA hi₀ x)).trans (bitEquiv_bitVal_zmod2 (x i₀))
  · simp [affineSwap, hj]

/-- Explicit affine equivalence straightening `A` to coordinate `i₀`. -/
@[expose] def affineSwapEquiv {ι : Type*} [Finite ι] [DecidableEq ι]
    (A : (ι → Bool) → ZMod 2) (hA : IsAffine A) (i₀ : ι) (hi₀ : linearPart A i₀ = 1) :
    (ι → Bool) ≃ (ι → Bool) :=
  (affineSwap_involutive hA hi₀).toPerm

/-- `affineSwapEquiv` is an affine equivalence. -/
theorem isAffineEquiv_affineSwapEquiv {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsAffine A) {i₀ : ι} (hi₀ : linearPart A i₀ = 1) :
    IsAffineEquiv (affineSwapEquiv A hA i₀ hi₀) := by
  have hmap : IsAffineMap (affineSwap A i₀) := by
    intro j
    by_cases hj : j = i₀
    · rw [hj]
      have heq : (fun x => bitVal (ZMod 2) (affineSwap A i₀ x i₀)) = A := by
        funext x; simp [affineSwap, bitVal_zmod2_bitEquiv]
      rw [heq]; exact hA
    · have heq : (fun x => bitVal (ZMod 2) (affineSwap A i₀ x j)) =
          (fun x => bitVal (ZMod 2) (x j)) := by
        funext x; simp [affineSwap, hj]
      rw [heq]; exact isAffine_coord j
  exact ⟨hmap, hmap⟩

/-- `A ∘ affineSwapEquiv A hA i₀ hi₀` equals the coordinate function at `i₀`. -/
theorem comp_affineSwapEquiv {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsAffine A) {i₀ : ι} (hi₀ : linearPart A i₀ = 1)
    (x : ι → Bool) :
    A (affineSwapEquiv A hA i₀ hi₀ x) = bitVal (ZMod 2) (x i₀) :=
  affineSwap_eval' hA hi₀ x

/-- Straightening `r` linearly independent affine forms simultaneously to distinct coordinate
functions via an affine equivalence. -/
theorem exists_affineEquiv_coords {ι : Type*} [Finite ι] [DecidableEq ι] {r : ℕ}
    (A : Fin r → (ι → Bool) → ZMod 2) (hAff : ∀ j, IsAffine (A j))
    (hli : LinearIndependent (ZMod 2) (fun j => linearPart (A j))) :
    ∃ (e : (ι → Bool) ≃ (ι → Bool)) (σ : Fin r ↪ ι),
      IsAffineEquiv e ∧ ∀ j x, A j (e x) = bitVal (ZMod 2) (x (σ j)) := by
  induction r with
  | zero =>
    exact ⟨Equiv.refl _, ⟨Fin.elim0, fun a => a.elim0⟩, isAffineEquiv_refl ι, fun j => j.elim0⟩
  | succ r ih =>
    have hli_init : LinearIndependent (ZMod 2)
        (fun j : Fin r => linearPart (A j.castSucc)) :=
      hli.comp Fin.castSucc (Fin.castSucc_injective r)
    obtain ⟨e₁, σ₁, he₁, hcoord₁⟩ := ih (fun j => A j.castSucc) (fun j => hAff _) hli_init
    let B : (ι → Bool) → ZMod 2 := A (Fin.last r) ∘ e₁
    have hB : IsAffine B := comp_mem_lowDegree_of_isAffineMap (hAff (Fin.last r)) he₁.1
    have hli_e₁ := linearIndependent_linearPart_comp_equiv he₁ hAff hli
    have hex_coord : ∃ i₀ : ι, i₀ ∉ Set.range σ₁ ∧ linearPart B i₀ = 1 := by
      by_contra h
      push Not at h
      have hzero_out : ∀ i : ι, i ∉ Set.range σ₁ → linearPart B i = 0 := by
        intro i hi
        rcases zmod2_cases (linearPart B i) with h0 | h1
        · exact h0
        · exact absurd h1 (h i hi)
      have hcomb : linearPart B =
          ∑ j : Fin r, (linearPart B (σ₁ j)) • linearPart (A j.castSucc ∘ e₁) := by
        funext i
        have hcoord_lin : ∀ j : Fin r, linearPart (A j.castSucc ∘ e₁) = Pi.single (σ₁ j) 1 := by
          intro j
          have heq : A j.castSucc ∘ e₁ = fun x => bitVal (ZMod 2) (x (σ₁ j)) :=
            funext (hcoord₁ j)
          rw [heq, linearPart_coord]
        simp_rw [hcoord_lin]
        rw [Finset.sum_apply]
        by_cases hi : i ∈ Set.range σ₁
        · obtain ⟨j₀, rfl⟩ := hi
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hjj₀
            simp [Pi.single_eq_of_ne (fun h => hjj₀ (σ₁.injective h.symm))]
          · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
        · rw [hzero_out i hi, Finset.sum_eq_zero]
          intro j _
          have hne : i ≠ σ₁ j := fun heq => hi ⟨j, heq.symm⟩
          simp [Pi.single_eq_of_ne hne]
      rw [linearIndependent_iff'] at hli_e₁
      let c : Fin (r + 1) → ZMod 2 :=
        Fin.snoc (fun j => linearPart B (σ₁ j)) (1 : ZMod 2)
      have hsum0 : ∑ k : Fin (r + 1), c k • linearPart (A k ∘ e₁) = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [c, Fin.snoc_castSucc, Fin.snoc_last, one_smul]
        change (∑ j : Fin r, linearPart B (σ₁ j) • linearPart (A j.castSucc ∘ e₁)) +
          linearPart B = 0
        rw [← hcomb]
        funext i; exact zmod2_add_self _
      have h10 := hli_e₁ Finset.univ c hsum0 (Fin.last r) (Finset.mem_univ _)
      simp [c] at h10
    obtain ⟨i₀, hi₀_not_mem, hi₀_one⟩ := hex_coord
    let e₂ := affineSwapEquiv B hB i₀ hi₀_one
    have he₂ := isAffineEquiv_affineSwapEquiv hB hi₀_one
    let σFun : Fin (r + 1) → ι := Fin.snoc σ₁ i₀
    have hσ_inj : Function.Injective σFun := by
      intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
        intro hab
      · rfl
      · simp only [σFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hi₀_not_mem ⟨b', hab.symm⟩).elim
      · simp only [σFun, Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hi₀_not_mem ⟨a', hab⟩).elim
      · simp only [σFun, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (σ₁.injective hab)
    refine ⟨e₂.trans e₁, ⟨σFun, hσ_inj⟩, isAffineEquiv_trans he₂ he₁, fun j x => ?_⟩
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Equiv.trans_apply, Function.Embedding.coeFn_mk, σFun, Fin.snoc_last]
      exact comp_affineSwapEquiv hB hi₀_one x
    · simp only [Equiv.trans_apply, Function.Embedding.coeFn_mk, σFun, Fin.snoc_castSucc,
        hcoord₁ j']
      have hne : σ₁ j' ≠ i₀ := fun heq => hi₀_not_mem ⟨j', heq⟩
      change bitVal (ZMod 2) (affineSwap B i₀ x (σ₁ j')) = bitVal (ZMod 2) (x (σ₁ j'))
      simp [affineSwap, hne]

/-! ### Coordinate slices, derivatives, and affine factors -/

/-- Insert bit `b` at coordinate `i₀` into a point `y` on the remaining coordinates. -/
@[expose] def insertCoord {ι : Type*} [DecidableEq ι] (i₀ : ι) (b : Bool)
    (y : {j : ι // j ≠ i₀} → Bool) : ι → Bool :=
  fun j => if h : j = i₀ then b else y ⟨j, h⟩

/-- Equivalence splitting off a single coordinate `i₀` from `ι → Bool`. -/
@[expose] def splitCoordEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    (Bool × ({j : ι // j ≠ i₀} → Bool)) ≃ (ι → Bool) where
  toFun p := insertCoord i₀ p.1 p.2
  invFun x := (x i₀, fun j => x j.1)
  left_inv p := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp [insertCoord]
    · simp [insertCoord, j.2]
  right_inv x := by
    funext j
    by_cases h : j = i₀
    · subst h; simp [insertCoord]
    · simp [insertCoord, h]

/-- `insertCoord i₀ b` is an affine map. -/
theorem isAffineMap_insertCoord {ι : Type*} [DecidableEq ι] (i₀ : ι) (b : Bool) :
    IsAffineMap (insertCoord i₀ b) := by
  intro j
  by_cases h : j = i₀
  · rw [h]
    have heq : (fun y : {k : ι // k ≠ i₀} → Bool =>
        bitVal (ZMod 2) (insertCoord i₀ b y i₀)) = fun _ => bitVal (ZMod 2) b := by
      funext y; simp [insertCoord]
    rw [heq]; exact isAffine_const _
  · have heq : (fun y : {k : ι // k ≠ i₀} → Bool =>
        bitVal (ZMod 2) (insertCoord i₀ b y j)) =
        fun y => bitVal (ZMod 2) (y ⟨j, h⟩) := by
      funext y; simp [insertCoord, h]
    rw [heq]; exact isAffine_coord (⟨j, h⟩ : {k : ι // k ≠ i₀})

/-- Restriction (slice) of `f` obtained by setting coordinate `i₀` to `b`. -/
@[expose] def coordSlice {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ZMod 2)
    (i₀ : ι) (b : Bool) (y : {j : ι // j ≠ i₀} → Bool) : ZMod 2 :=
  f (insertCoord i₀ b y)

/-- Coordinate derivative `f|_{x_{i₀}=0} + f|_{x_{i₀}=1}` on the remaining coordinates. -/
@[expose] def coordDeriv {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → ZMod 2)
    (i₀ : ι) : ({j : ι // j ≠ i₀} → Bool) → ZMod 2 :=
  coordSlice f i₀ false + coordSlice f i₀ true

/-- `coordSlice` preserves `lowDegree d`. -/
theorem coordSlice_mem_lowDegree {ι : Type*} [DecidableEq ι] {d : ℕ}
    {f : (ι → Bool) → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) ι d) (i₀ : ι) (b : Bool) :
    coordSlice f i₀ b ∈ lowDegree (ZMod 2) {j : ι // j ≠ i₀} d :=
  comp_mem_lowDegree_of_isAffineMap hf (isAffineMap_insertCoord i₀ b)

/-- `coordDeriv` drops the degree by at least `1`. -/
theorem coordDeriv_mem_lowDegree {ι : Type*} [DecidableEq ι] {d : ℕ}
    {f : (ι → Bool) → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) ι (d + 1)) (i₀ : ι) :
    coordDeriv f i₀ ∈ lowDegree (ZMod 2) {j : ι // j ≠ i₀} d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    by_cases hi₀ : i₀ ∈ S
    · let S' : Finset {j : ι // j ≠ i₀} :=
        (S.erase i₀).attach.map ⟨fun j => ⟨j.1, Finset.ne_of_mem_erase j.2⟩,
          fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
      have hcard : #S' ≤ d := by
        simp only [S', Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hi₀]
        have hS_le : #S ≤ d + 1 := hS
        omega
      have heq : coordDeriv (monomial (ZMod 2) S) i₀ = monomial (ZMod 2) S' := by
        funext y
        simp only [coordDeriv, Pi.add_apply, coordSlice, monomial_apply]
        have hfalse : ¬∀ j ∈ S, insertCoord i₀ false y j = true := by
          intro h
          have := h i₀ hi₀
          simp [insertCoord] at this
        rw [ite_eq_right hfalse, zero_add]
        refine if_congr ?_ rfl rfl
        constructor
        · intro h j hj
          simp only [S', Finset.mem_map, Finset.mem_attach, true_and] at hj
          obtain ⟨⟨k, hk⟩, hkj⟩ := hj
          have hkS : k ∈ S := Finset.mem_of_mem_erase hk
          have hk_ne : k ≠ i₀ := Finset.ne_of_mem_erase hk
          have := h k hkS
          simp only [insertCoord, hk_ne, ↓reduceDIte] at this
          rwa [← hkj]
        · intro h j hj
          by_cases hji : j = i₀
          · simp [insertCoord, hji]
          · simp only [insertCoord, hji, ↓reduceDIte]
            apply h ⟨j, hji⟩
            simp only [S', Finset.mem_map, Finset.mem_attach, true_and]
            exact ⟨⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩, rfl⟩
      rw [heq]
      exact monomial_mem_lowDegree hcard
    · have heq : coordDeriv (monomial (ZMod 2) S) i₀ = 0 := by
        funext y
        have h1 : coordSlice (monomial (ZMod 2) S) i₀ false y =
            coordSlice (monomial (ZMod 2) S) i₀ true y := by
          simp only [coordSlice, monomial_apply, insertCoord]
          refine if_congr (forall₂_congr fun j hj => ?_) rfl rfl
          have hne : j ≠ i₀ := fun heq => hi₀ (heq ▸ hj)
          simp [hne]
        simp [coordDeriv, h1, zmod2_add_self]
      rw [heq]
      exact Submodule.zero_mem _
  | zero =>
    have h0 : coordDeriv (0 : (ι → Bool) → ZMod 2) i₀ = 0 := by
      funext y; simp [coordDeriv, coordSlice]
    rw [h0]; exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have hadd : coordDeriv (g₁ + g₂) i₀ = coordDeriv g₁ i₀ + coordDeriv g₂ i₀ := by
      funext y; simp only [coordDeriv, coordSlice, Pi.add_apply]; ring
    rw [hadd]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    have hsmul : coordDeriv (c • g) i₀ = c • coordDeriv g i₀ := by
      funext y; simp only [coordDeriv, coordSlice, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul]; exact Submodule.smul_mem _ c ih

/-- `gf2Weight f` is the average of the weights of its two slices at `i₀`. -/
theorem gf2Weight_eq_avg_coordSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ZMod 2) (i₀ : ι) :
    gf2Weight f = (gf2Weight (coordSlice f i₀ false) + gf2Weight (coordSlice f i₀ true)) / 2 := by
  have h1 : gf2Weight f =
      𝔼 p : Bool × ({j : ι // j ≠ i₀} → Bool),
        bitVal ℝ (bitEquiv (f (insertCoord i₀ p.1 p.2))) := by
    unfold gf2Weight
    convert (Fintype.expect_equiv (splitCoordEquiv i₀)
      (fun p => bitVal ℝ (bitEquiv (f (insertCoord i₀ p.1 p.2))))
      (fun x => bitVal ℝ (bitEquiv (f x))) (fun _ => rfl)).symm
  have h2 (b : Bool) : gf2Weight (coordSlice f i₀ b) =
      𝔼 y : {j : ι // j ≠ i₀} → Bool, bitVal ℝ (bitEquiv (f (insertCoord i₀ b y))) := by
    unfold gf2Weight coordSlice
    convert rfl
  rw [h1, h2 false, h2 true, Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type,
    Fintype.card_prod, Fintype.card_bool, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  simp only [Fintype.sum_bool, Nat.cast_mul, Nat.cast_ofNat]
  have hcard : (Fintype.card ({j : ι // j ≠ i₀} → Bool) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `gf2Weight f` is at least half the weight of any coordinate derivative `coordDeriv f i₀`. -/
theorem gf2Weight_ge_half_coordDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ZMod 2) (i₀ : ι) :
    gf2Weight (coordDeriv f i₀) / 2 ≤ gf2Weight f := by
  rw [gf2Weight_eq_avg_coordSlice f i₀]
  have hle : gf2Weight (coordDeriv f i₀) ≤
      gf2Weight (coordSlice f i₀ false) + gf2Weight (coordSlice f i₀ true) := by
    rw [coordDeriv]
    exact gf2Weight_add_le _ _
  linarith

/-- If every coordinate derivative of `f` vanishes, then `f` is constant. -/
theorem eq_const_of_coordDeriv_eq_zero {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → Bool) → ZMod 2} (h : ∀ i, coordDeriv f i = 0) (x y : ι → Bool) :
    f x = f y := by
  have := Fintype.ofFinite ι
  have hstep : ∀ (z : ι → Bool) (i : ι) (b : Bool), f (Function.update z i b) = f z := by
    intro z i b
    have hi := congrFun (h i) (fun j => z j.1)
    simp only [coordDeriv, Pi.add_apply, Pi.zero_apply, coordSlice] at hi
    have hft : f (insertCoord i false fun j => z j.1) = f (insertCoord i true fun j => z j.1) := by
      have := congrArg (· + f (insertCoord i true fun j => z j.1)) hi
      simpa [add_assoc, zmod2_add_self] using this
    have hz : z = insertCoord i (z i) (fun j => z j.1) := by
      funext j; by_cases hj : j = i <;> simp [insertCoord, hj]
    have hupd : Function.update z i b = insertCoord i b (fun j => z j.1) := by
      funext j; by_cases hj : j = i <;> simp [insertCoord, hj]
    rw [hupd]
    conv_rhs => rw [hz]
    cases b <;> cases z i <;> simp [hft]
  let S : Finset ι := Finset.univ.filter fun i => x i ≠ y i
  have hrec : ∀ (T : Finset ι) (u : ι → Bool),
      (∀ i ∉ T, u i = y i) → f u = f y := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro u hu
      have huy : u = y := funext fun i => hu i (Finset.notMem_empty i)
      rw [huy]
    | insert a T ha ih =>
      intro u hu
      rw [← hstep u a (y a)]
      apply ih
      intro i hi
      by_cases hia : i = a
      · subst hia; simp
      · simp only [Function.update_of_ne hia]
        exact hu i (by simp [hi, hia])
  exact hrec S x fun i hi => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    exact hi

/-- A function of degree `0` is constant. -/
theorem eq_const_of_mem_lowDegree_zero {ι : Type*} {f : (ι → Bool) → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) ι 0) (x y : ι → Bool) : f x = f y := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := hg
    have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    subst hSe; simp
  | zero => rfl
  | add g₁ g₂ _ _ ih₁ ih₂ => simp only [Pi.add_apply, ih₁, ih₂]
  | smul c g _ ih => simp only [Pi.smul_apply, smul_eq_mul, ih]

/-- Every non-constant affine function has weight `1 / 2`. -/
theorem gf2Weight_of_isNonConstAffine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : (ι → Bool) → ZMod 2} (hA : IsNonConstAffine A) :
    gf2Weight A = 1 / 2 := by
  have hex : ∃ i₀, linearPart A i₀ = 1 := by
    by_contra h
    push Not at h
    exact hA.2 (funext fun i => (zmod2_cases (linearPart A i)).resolve_right (h i))
  obtain ⟨i₀, hi₀⟩ := hex
  rw [← gf2Weight_comp_equiv (affineSwapEquiv A hA.1 i₀ hi₀) A]
  have hcomp : (A ∘ affineSwapEquiv A hA.1 i₀ hi₀) = fun x => bitVal (ZMod 2) (x i₀) :=
    funext (comp_affineSwapEquiv hA.1 hi₀)
  rw [hcomp, gf2Weight_eq_avg_coordSlice _ i₀]
  have h0 : coordSlice (fun x : ι → Bool => bitVal (ZMod 2) (x i₀)) i₀ false = 0 := by
    funext y; simp [coordSlice, insertCoord, bitVal_false]
  have h1 : coordSlice (fun x : ι → Bool => bitVal (ZMod 2) (x i₀)) i₀ true = 1 := by
    funext y; simp [coordSlice, insertCoord, bitVal_true]
  rw [h0, h1, gf2Weight_zero, gf2Weight_one]
  norm_num

/-- Characterization of affine factors over $\mathrm{GF}[2]$: for a non-constant affine form `A`
and `f ∈ lowDegree (ZMod 2) ι (d + 1)`, `A` is an implied affine condition
(`∀ x, f x = 1 → A x = 1`) iff `f = A * Q` for some `Q` of degree `≤ d`. -/
theorem affine_divides_iff {ι : Type*} [Finite ι] [DecidableEq ι] {d : ℕ}
    {f : (ι → Bool) → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) ι (d + 1))
    {A : (ι → Bool) → ZMod 2} (hA : IsNonConstAffine A) :
    (∀ x, f x = 1 → A x = 1) ↔ ∃ Q ∈ lowDegree (ZMod 2) ι d, f = A * Q := by
  constructor
  · intro himp
    have hex : ∃ i₀, linearPart A i₀ = 1 := by
      by_contra h
      push Not at h
      exact hA.2 (funext fun i => (zmod2_cases (linearPart A i)).resolve_right (h i))
    obtain ⟨i₀, hi₀⟩ := hex
    let e := affineSwapEquiv A hA.1 i₀ hi₀
    have he := isAffineEquiv_affineSwapEquiv hA.1 hi₀
    let g : (ι → Bool) → ZMod 2 := f ∘ e
    have hg : g ∈ lowDegree (ZMod 2) ι (d + 1) :=
      comp_mem_lowDegree_of_isAffineMap hf he.1
    have hg0 : coordSlice g i₀ false = 0 := by
      funext y
      change f (e (insertCoord i₀ false y)) = 0
      rcases zmod2_cases (f (e (insertCoord i₀ false y))) with h0 | h1
      · exact h0
      · have hAe := himp _ h1
        rw [comp_affineSwapEquiv hA.1 hi₀] at hAe
        simp [insertCoord, bitVal_false] at hAe
    have hd_mem : coordDeriv g i₀ ∈ lowDegree (ZMod 2) {j : ι // j ≠ i₀} d :=
      coordDeriv_mem_lowDegree hg i₀
    let proj : (ι → Bool) → ({j : ι // j ≠ i₀} → Bool) := fun x j => x j.1
    have hproj : IsAffineMap proj := fun j => isAffine_coord j.1
    let Q₀ : (ι → Bool) → ZMod 2 := coordDeriv g i₀ ∘ proj
    have hQ₀ : Q₀ ∈ lowDegree (ZMod 2) ι d :=
      comp_mem_lowDegree_of_isAffineMap hd_mem hproj
    refine ⟨Q₀ ∘ e.symm, comp_mem_lowDegree_of_isAffineMap hQ₀ he.2, ?_⟩
    funext x
    have hx : f x = g (e.symm x) := by simp [g]
    rw [hx]
    set u := e.symm x
    have hAx : A x = bitVal (ZMod 2) (u i₀) := by
      have := comp_affineSwapEquiv hA.1 hi₀ u
      simpa [u, e] using this
    rw [Pi.mul_apply, hAx, Function.comp_apply]
    have hu : u = insertCoord i₀ (u i₀) (proj u) := by
      funext j; by_cases hj : j = i₀ <;> simp [insertCoord, proj, hj]
    conv_lhs => rw [hu]
    cases hb : u i₀
    · have := congrFun hg0 (proj u)
      simpa [coordSlice, bitVal_false] using this
    · have h0u : g (insertCoord i₀ false (proj u)) = 0 := by
        simpa [coordSlice] using congrFun hg0 (proj u)
      simp only [Q₀, Function.comp_apply, coordDeriv, Pi.add_apply, coordSlice, bitVal_true,
        one_mul]
      rw [h0u, zero_add]
  · rintro ⟨Q, _, rfl⟩ x hx
    simp only [Pi.mul_apply] at hx
    rcases zmod2_cases (A x) with h0 | h1
    · rw [h0, zero_mul] at hx; exact absurd hx (by decide)
    · exact h1

/-- `f` has a non-constant affine factor (equivalently, an implied affine condition). -/
@[expose] def HasAffineFactor {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → ZMod 2) : Prop :=
  ∃ A : (ι → Bool) → ZMod 2, IsNonConstAffine A ∧ ∀ x, f x = 1 → A x = 1

/-- `f` has no non-constant affine factor. -/
@[expose] def NoAffineFactor {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → ZMod 2) : Prop :=
  ¬HasAffineFactor f

/-- `NoAffineFactor` is preserved under affine equivalences. -/
theorem noAffineFactor_comp_equiv {κ ι : Type*} [Finite κ] [DecidableEq κ]
    [Finite ι] [DecidableEq ι] {e : (κ → Bool) ≃ (ι → Bool)} (he : IsAffineEquiv e)
    {f : (ι → Bool) → ZMod 2} (hf : NoAffineFactor f) :
    NoAffineFactor (f ∘ e) := by
  rintro ⟨A, hA, himp⟩
  apply hf
  refine ⟨A ∘ e.symm, isNonConstAffine_comp_equiv (isAffineEquiv_symm he) hA, fun x hx => ?_⟩
  exact himp (e.symm x) (by simpa using hx)

/-! ### Schwartz–Zippel / DeMillo–Lipton weight lower bound over $\mathrm{GF}[2]$ -/

/-- Any nonzero polynomial of degree at most `d` over $\mathrm{GF}[2]$ takes the value `1` on at
least a `2 ^ (-d)` fraction of the Boolean cube. -/
theorem gf2Weight_ge_inv_two_pow {ι : Type*} [Fintype ι] {d : ℕ}
    {f : (ι → Bool) → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) ι d) (hne : f ≠ 0) :
    (2 : ℝ)⁻¹ ^ d ≤ gf2Weight f := by
  classical
  induction d generalizing ι with
  | zero =>
    have hc : f = 1 := by
      funext x
      have hx : ∃ y, f y ≠ 0 := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨y, hy⟩ := hx
      have hy1 : f y = 1 := (zmod2_cases (f y)).resolve_left hy
      rw [eq_const_of_mem_lowDegree_zero hf x y, hy1]; rfl
    rw [hc, gf2Weight_one, pow_zero]
  | succ d ih =>
    by_cases hder : ∃ i₀ : ι, coordDeriv f i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hder
      have hsub := ih (coordDeriv_mem_lowDegree hf i₀) hi₀
      have hge := gf2Weight_ge_half_coordDeriv f i₀
      rw [pow_succ, mul_comm, ← div_eq_inv_mul]
      linarith
    · push Not at hder
      have hconst := eq_const_of_coordDeriv_eq_zero hder
      have hf1 : f = 1 := by
        funext x
        have hx : ∃ y, f y ≠ 0 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨y, hy⟩ := hx
        rw [hconst x y, (zmod2_cases (f y)).resolve_left hy]; rfl
      rw [hf1, gf2Weight_one]
      exact pow_le_one₀ (by norm_num) (by norm_num)

/-! ### Affine flat indicators (products of linearly independent affine forms) -/

/-- Indicator of a codimension-`k` affine flat: a product of `k` affine forms with linearly
independent linear parts. -/
@[expose] def IsAffineFlatIndicator {ι : Type*} [DecidableEq ι] (k : ℕ)
    (f : (ι → Bool) → ZMod 2) : Prop :=
  ∃ A : Fin k → (ι → Bool) → ZMod 2,
    (∀ j, IsAffine (A j)) ∧ LinearIndependent (ZMod 2) (fun j => linearPart (A j)) ∧
      f = ∏ j : Fin k, A j

/-- A product of `k` distinct coordinate functions has weight `(2 : ℝ)⁻¹ ^ k`. -/
theorem gf2Weight_prod_coords {ι : Type*} [Fintype ι] {k : ℕ}
    (σ : Fin k ↪ ι) :
    gf2Weight (fun x : ι → Bool => ∏ j : Fin k, bitVal (ZMod 2) (x (σ j))) =
      (2 : ℝ)⁻¹ ^ k := by
  classical
  induction k generalizing ι with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
    exact gf2Weight_one
  | succ k ih =>
    let i₀ := σ (Fin.last k)
    rw [gf2Weight_eq_avg_coordSlice _ i₀]
    have h0 : coordSlice (fun x : ι → Bool => ∏ j : Fin (k + 1), bitVal (ZMod 2) (x (σ j)))
        i₀ false = 0 := by
      funext y
      simp only [coordSlice, Pi.zero_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last k)) ?_
      simp [i₀, insertCoord, bitVal_false]
    let σ' : Fin k ↪ {j : ι // j ≠ i₀} :=
      ⟨fun j => ⟨σ j.castSucc, fun h => Fin.castSucc_ne_last j (σ.injective h)⟩,
        fun a b h => Fin.castSucc_injective k (σ.injective (congrArg Subtype.val h))⟩
    have h1 : coordSlice (fun x : ι → Bool => ∏ j : Fin (k + 1), bitVal (ZMod 2) (x (σ j)))
        i₀ true = fun y => ∏ j : Fin k, bitVal (ZMod 2) (y (σ' j)) := by
      funext y
      simp only [coordSlice, Fin.prod_univ_castSucc, insertCoord, i₀, ↓reduceDIte, bitVal_true,
        mul_one]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hne : σ j.castSucc ≠ σ (Fin.last k) :=
        fun h => Fin.castSucc_ne_last j (σ.injective h)
      simp only [hne, ↓reduceDIte]
      rfl
    rw [h0, h1, gf2Weight_zero, zero_add, ih σ', pow_succ]
    ring

/-- Every codimension-`k` affine flat indicator has weight `2 ^ (-k)`. -/
theorem gf2Weight_of_isAffineFlatIndicator {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → Bool) → ZMod 2} (hf : IsAffineFlatIndicator k f) :
    gf2Weight f = (2 : ℝ)⁻¹ ^ k := by
  obtain ⟨A, hAff, hli, rfl⟩ := hf
  obtain ⟨e, σ, _, hcoord⟩ := exists_affineEquiv_coords A hAff hli
  rw [← gf2Weight_comp_equiv e]
  have hcomp : ((∏ j : Fin k, A j) ∘ e) =
      fun x => ∏ j : Fin k, bitVal (ZMod 2) (x (σ j)) := by
    funext x
    simp only [Function.comp_apply, Finset.prod_apply, hcoord]
  rw [hcomp]
  exact gf2Weight_prod_coords σ

/-- Every codimension-`k` affine flat indicator has degree at most `k` and is nonzero. -/
theorem isAffineFlatIndicator_mem_lowDegree {ι : Type*} [Finite ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → Bool) → ZMod 2} (hf : IsAffineFlatIndicator k f) :
    f ∈ lowDegree (ZMod 2) ι k ∧ f ≠ 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨A, hAff, _, rfl⟩ := hf
  refine ⟨?_, ?_⟩
  · have hprod := prod_mem_lowDegree (Finset.univ : Finset (Fin k)) fun j _ => hAff j
    simpa using hprod
  · intro h0
    have hw := gf2Weight_of_isAffineFlatIndicator ⟨A, hAff, ‹_›, rfl⟩
    rw [h0, gf2Weight_zero] at hw
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ k := by positivity
    linarith

/-- `IsAffineFlatIndicator` is preserved under affine equivalences. -/
theorem isAffineFlatIndicator_comp_equiv {κ ι : Type*} [Finite κ] [DecidableEq κ]
    [DecidableEq ι] {k : ℕ} {e : (κ → Bool) ≃ (ι → Bool)} (he : IsAffineEquiv e)
    {f : (ι → Bool) → ZMod 2} (hf : IsAffineFlatIndicator k f) :
    IsAffineFlatIndicator k (f ∘ e) := by
  obtain ⟨A, hAff, hli, rfl⟩ := hf
  refine ⟨fun j => A j ∘ e, fun j => comp_mem_lowDegree_of_isAffineMap (hAff j) he.1,
    linearIndependent_linearPart_comp_equiv he hAff hli, ?_⟩
  funext x; simp [Finset.prod_apply]

end CslibFrontier.BitString.AffineFactors
