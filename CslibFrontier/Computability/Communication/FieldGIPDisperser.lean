module

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime-field generalized inner product disperser and NOF discrepancy bounds

This module proves Fourier-analytic disperser and multiparty discrepancy bounds for the
generalized inner product `gipField q r k (x) = ∑_{j ∈ Fin r} ∏_{i ∈ Fin k} x i j` over a prime
field `ZMod q`.

## Main definitions

* `CslibFrontier.Computability.Communication.gipField`: generalized inner product over `ZMod q`.
* `CslibFrontier.Computability.Communication.gipMod2`: parity of the canonical residue of
  `gipField`.
* `CslibFrontier.Computability.Communication.addCharField`: additive characters on `ZMod q`.

## Main results

* `CslibFrontier.Computability.Communication.gip_character_expect_pow_le`: Cauchy–Schwarz
  cylinder-elimination bound for additive character sums of `gipField` over cylinder intersections.
* `CslibFrontier.Computability.Communication.gip_disperser_sharp`,
  `CslibFrontier.Computability.Communication.gip_disperser`: every large cylinder intersection
  (`|S| ≥ q ^ (r * k - 1)`) with `r ≥ 2 ^ (k + 1)` hits every value in `ZMod q` with frequency
  close to `1 / q`.
* `CslibFrontier.Computability.Communication.discrepancy_gipMod2_le`: uniform NOF discrepancy
  bound `2 / q` for `gipMod2` when `q` is an odd prime with `(k - 1) ^ 2 ≤ q` and
  `r ≥ 2 ^ (k + 1)`.
* `CslibFrontier.Computability.Communication.randomized_nof_gipMod2_lower_bound`,
  `CslibFrontier.Computability.Communication.gipMod2_randomized_nof_lower_bound`:
  `Ω(n / 2 ^ (k + 1))` public-coin randomized NOF lower bound for `gipMod2` up to
  `k ≤ log₂ n - 5 log₂ log₂ n`.
-/

public section

namespace CslibFrontier.Computability.Communication

open Finset Function
open scoped BigOperators
open Cslib (BitString)
open Cslib.Communication
open Cslib.Probability

/-- Generalized inner product over `ZMod q`:
`GIP_{q,r}^k(x₁, …, xₖ) = ∑_{j ∈ Fin r} ∏_{i ∈ Fin k} x_{i,j}`. -/
def gipField (q r k : ℕ) (x : Fin k → Fin r → ZMod q) : ZMod q :=
  ∑ j : Fin r, ∏ i : Fin k, x i j

/-- Pointwise formula for `gipField`. -/
theorem gipField_apply (q r k : ℕ) (x : Fin k → Fin r → ZMod q) :
    gipField q r k x = ∑ j : Fin r, ∏ i : Fin k, x i j := by rfl

/-- `gipField q r k` is surjective whenever `k ≥ 1` and `r ≥ 1`. -/
theorem surjective_gipField {q r k : ℕ} (hk : 0 < k) (hr : 0 < r) :
    Function.Surjective (gipField q r k) := by
  intro v
  let x : Fin k → Fin r → ZMod q := fun i j =>
    if j.val = 0 then (if i.val = 0 then v else 1) else 0
  refine ⟨x, ?_⟩
  simp only [gipField]
  rw [Finset.sum_eq_single ⟨0, hr⟩]
  · rw [Finset.prod_eq_single ⟨0, hk⟩]
    · simp [x]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [x, hne]
    · intro h; exact absurd (mem_univ _) h
  · intro j _ hj
    have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
    exact Finset.prod_eq_zero (mem_univ ⟨0, hk⟩) (by simp [x, hne])
  · intro h; exact absurd (mem_univ _) h

/-- Parity of the prime-field generalized inner product:
`G(x₁, …, xₖ) = GIP(x₁, …, xₖ).val mod 2`. -/
def gipMod2 (q r k : ℕ) (x : Fin k → Fin r → ZMod q) : Bool :=
  decide ((gipField q r k x).val % 2 = 1)

/-- Pointwise formula for `gipMod2`. -/
theorem gipMod2_apply (q r k : ℕ) (x : Fin k → Fin r → ZMod q) :
    gipMod2 q r k x = decide ((gipField q r k x).val % 2 = 1) := by rfl


/-! ## Additive characters over prime fields `ZMod q` -/

section AddCharHelpers

variable {q : ℕ} [Fact (Nat.Prime q)]

private lemma neZero_of_prime : NeZero q :=
  ⟨(Fact.out : Nat.Prime q).ne_zero⟩

/-- Additive character `χ_α(z) = exp(2 π i α z / q)` on `ZMod q`. -/
noncomputable def addCharField (α z : ZMod q) : ℂ :=
  have : NeZero q := neZero_of_prime (q := q)
  ZMod.stdAddChar (α * z)

private lemma addCharField_zero (α : ZMod q) : addCharField α 0 = 1 := by
  have : NeZero q := neZero_of_prime (q := q)
  simp [addCharField]

private lemma addCharField_add (α a b : ZMod q) :
    addCharField α (a + b) = addCharField α a * addCharField α b := by
  have : NeZero q := neZero_of_prime (q := q)
  simp [addCharField, mul_add, AddChar.map_add_eq_mul]

private lemma addCharField_sum {ι : Type*} (s : Finset ι) (α : ZMod q) (f : ι → ZMod q) :
    addCharField α (∑ i ∈ s, f i) = ∏ i ∈ s, addCharField α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [addCharField_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, addCharField_add, ih]

private lemma norm_addCharField (α z : ZMod q) : ‖addCharField α z‖ = 1 := by
  have : NeZero q := neZero_of_prime (q := q)
  simp [addCharField, ZMod.stdAddChar_apply]

private lemma star_addCharField (α z : ZMod q) :
    star (addCharField α z) = addCharField α (-z) := by
  have : NeZero q := neZero_of_prime (q := q)
  simp only [addCharField, ZMod.stdAddChar_apply, mul_neg]
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, Complex.star_def]

private lemma sum_addCharField_eq_zero {α : ZMod q} (hα : α ≠ 0) :
    ∑ z : ZMod q, addCharField α z = 0 := by
  have : NeZero q := neZero_of_prime (q := q)
  have h1 : addCharField α 1 ≠ 1 := by
    simp only [addCharField, mul_one]
    intro h
    have h0 : α = 0 := ZMod.injective_stdAddChar (h.trans (ZMod.stdAddChar.map_zero_eq_one).symm)
    exact hα h0
  have hshift : addCharField α 1 * ∑ z : ZMod q, addCharField α z =
      ∑ z : ZMod q, addCharField α z := by
    rw [Finset.mul_sum]
    calc ∑ z : ZMod q, addCharField α 1 * addCharField α z
        = ∑ z : ZMod q, addCharField α (1 + z) :=
          Finset.sum_congr rfl fun z _ => (addCharField_add α 1 z).symm
      _ = ∑ z : ZMod q, addCharField α z :=
          Fintype.sum_equiv (Equiv.addLeft (1 : ZMod q)) _ _ fun _ => rfl
  have hmul : (addCharField α 1 - 1) * ∑ z : ZMod q, addCharField α z = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1)

private lemma expect_addCharField_mul_eq {α c : ZMod q} (hα : α ≠ 0) :
    𝔼 z : ZMod q, addCharField α (c * z) = if c = 0 then (1 : ℂ) else 0 := by
  have : NeZero q := neZero_of_prime (q := q)
  by_cases hc : c = 0
  · subst hc
    simp [addCharField_zero]
  · simp only [hc, ↓reduceIte]
    rw [Fintype.expect_eq_sum_div_card]
    have hsum : ∑ z : ZMod q, addCharField α (c * z) = 0 := by
      have hne : α * c ≠ 0 := mul_ne_zero hα hc
      have heq : (∑ z : ZMod q, addCharField α (c * z)) =
          ∑ z : ZMod q, addCharField (α * c) z :=
        Finset.sum_congr rfl fun z _ => by simp only [addCharField, mul_assoc]
      rw [heq, sum_addCharField_eq_zero hne]
    simp [hsum]

private lemma indicator_eq_sum_addCharField (z : ZMod q) :
    (if z = 0 then (1 : ℂ) else 0) = (1 / (q : ℂ)) * ∑ α : ZMod q, addCharField α z := by
  have : NeZero q := neZero_of_prime (q := q)
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, addCharField_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one, one_div]
    exact (inv_mul_cancel₀ hq0).symm
  · simp only [hz, ↓reduceIte]
    have hsum : ∑ α : ZMod q, addCharField α z = 0 := by
      have heq : (∑ α : ZMod q, addCharField α z) = ∑ α : ZMod q, addCharField z α :=
        Finset.sum_congr rfl fun α _ => by simp only [addCharField, mul_comm]
      rw [heq, sum_addCharField_eq_zero hz]
    simp [hsum]

end AddCharHelpers

/-! ## Complex Cauchy–Schwarz cylinder elimination for prime-field GIP -/

section CylinderElimination

variable {q r : ℕ} [Fact (Nat.Prime q)]

/-- Coordinate-wise collision weight `p(c, m)`: `1` if `c = 0`, else `1 - (1 - 1 / q) ^ m`. -/
private noncomputable def coordWeight (q : ℕ) (c : ZMod q) (m : ℕ) : ℝ :=
  if c = 0 then 1 else 1 - (1 - (1 : ℝ) / q) ^ m

private lemma coordWeight_nonneg (c : ZMod q) (m : ℕ) : 0 ≤ coordWeight q c m := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast (Fact.out : Nat.Prime q).one_lt.le
  unfold coordWeight
  split_ifs
  · exact zero_le_one
  · have h1 : (0 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hq
    have h2 : 1 - 1 / (q : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity]
    linarith [pow_le_one₀ h1 h2 (n := m)]

private lemma expect_coordWeight_sub (c : ZMod q) (m : ℕ) :
    𝔼 a : ZMod q, 𝔼 b : ZMod q, coordWeight q (c * (a - b)) m = coordWeight q c (m + 1) := by
  have : NeZero q := neZero_of_prime (q := q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  by_cases hc : c = 0
  · subst hc
    simp [coordWeight]
  · simp only [coordWeight, hc, ↓reduceIte]
    have hinner : ∀ a : ZMod q,
        𝔼 b : ZMod q, (if c * (a - b) = 0 then (1 : ℝ) else 1 - (1 - 1 / (q : ℝ)) ^ m) =
          1 - (1 - 1 / (q : ℝ)) ^ (m + 1) := by
      intro a
      have hiff : ∀ b : ZMod q, c * (a - b) = 0 ↔ b = a := fun b => by
        rw [mul_eq_zero, sub_eq_zero]
        exact ⟨fun h => (h.resolve_left hc).symm, fun h => Or.inr h.symm⟩
      rw [Fintype.expect_eq_sum_div_card, ZMod.card]
      have hsum' : ∑ b : ZMod q,
          (if c * (a - b) = 0 then (1 : ℝ) else 1 - (1 - 1 / (q : ℝ)) ^ m) =
          1 + ((q : ℝ) - 1) * (1 - (1 - 1 / (q : ℝ)) ^ m) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [sub_self, mul_zero, ↓reduceIte]
        congr 1
        have hcongr : ∑ b ∈ Finset.univ.erase a,
            (if c * (a - b) = 0 then (1 : ℝ) else 1 - (1 - 1 / (q : ℝ)) ^ m) =
            ∑ _b ∈ Finset.univ.erase a, (1 - (1 - 1 / (q : ℝ)) ^ m) :=
          Finset.sum_congr rfl fun b hb => by
            have hne : c * (a - b) ≠ 0 := mt (hiff b).mp (Finset.ne_of_mem_erase hb)
            simp only [hne, ↓reduceIte]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, ZMod.card, nsmul_eq_mul,
          Nat.cast_sub (Fact.out : Nat.Prime q).one_lt.le, Nat.cast_one]
      rw [hsum', pow_succ]
      field_simp
      ring
    rw [Finset.expect_congr rfl fun a _ => hinner a, Fintype.expect_const]

/-- Complex norm-squared of a finite uniform average equals the real part of the double average
of `h u * star (h v)`. -/
private lemma norm_expect_sq_eq_re_expect_mul_star {α : Type*} [Fintype α] (h : α → ℂ) :
    ‖𝔼 u : α, h u‖ ^ 2 = (𝔼 u : α, 𝔼 v : α, h u * star (h v)).re := by
  have h1 : (‖𝔼 u : α, h u‖ : ℝ) ^ 2 = ((𝔼 u : α, h u) * star (𝔼 u : α, h u)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h1]
  congr 1
  have hstar : star (𝔼 u : α, h u) = 𝔼 v : α, star (h v) := by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Complex.star_def, map_div₀,
      map_sum, map_natCast]
  rw [hstar, Finset.expect_mul_expect]

/-- Real part of a finite uniform average equals the average of the real parts. -/
private lemma re_expect {α : Type*} [Fintype α] (h : α → ℂ) :
    (𝔼 u : α, h u).re = 𝔼 u : α, (h u).re := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re, Complex.re_sum]

/-- Norm of a finite uniform average is at most the average of the norms. -/
private lemma norm_expect_le_expect_norm {α : Type*} [Fintype α] (h : α → ℂ) :
    ‖𝔼 u : α, h u‖ ≤ 𝔼 u : α, ‖h u‖ := by
  rcases isEmpty_or_nonempty α with hempty | hne
  · simp
  · rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, norm_div,
      Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

/-- **Core inductive cylinder-elimination lemma**:
for any finite player set `ι`, distinguished player `i₀`, subset `T` avoiding `i₀`, weights
`coeff : Fin r → ZMod q`, nontrivial character `α ≠ 0`, function `g₀` independent of `x i₀` with
`‖g₀ x‖ ≤ 1`, and functions `g i` (`i ∈ T`) independent of `x i` with `‖g i x‖ ≤ 1`,
`‖𝔼 x, g₀ x * (∏ i ∈ T, g i x) * χ_α(∑ j, coeff j * x i₀ j * ∏ i ∈ T, x i j)‖ ^ (2 ^ #T)
  ≤ ∏ j, coordWeight q (coeff j) #T`. -/
private theorem cylinder_elim_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (T : Finset ι) (hi₀ : i₀ ∉ T) {α : ZMod q} (hα : α ≠ 0)
    (coeff : Fin r → ZMod q)
    (g₀ : (ι → Fin r → ZMod q) → ℂ)
    (hg₀_indep : ∀ x u, g₀ (Function.update x i₀ u) = g₀ x)
    (hg₀_le : ∀ x, ‖g₀ x‖ ≤ 1)
    (g : ι → (ι → Fin r → ZMod q) → ℂ)
    (hg_indep : ∀ i ∈ T, ∀ x u, g i (Function.update x i u) = g i x)
    (hg_le : ∀ i ∈ T, ∀ x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x : ι → Fin r → ZMod q,
        g₀ x * (∏ i ∈ T, g i x) *
          addCharField α (∑ j : Fin r, coeff j * x i₀ j * ∏ i ∈ T, x i j)‖ ^ (2 ^ #T) ≤
      ∏ j : Fin r, coordWeight q (coeff j) #T := by
  have : NeZero q := neZero_of_prime (q := q)
  induction T using Finset.induction_on generalizing coeff g₀ g with
  | empty =>
    simp only [Finset.card_empty, pow_zero, pow_one, Finset.prod_empty, mul_one]
    -- Resample `x i₀` and factor out `g₀ x`.
    have hres : 𝔼 x : ι → Fin r → ZMod q,
        g₀ x * addCharField α (∑ j : Fin r, coeff j * x i₀ j) =
        𝔼 x : ι → Fin r → ZMod q, g₀ x *
          𝔼 u : Fin r → ZMod q, addCharField α (∑ j : Fin r, coeff j * u j) := by
      rw [← Fintype.expect_expect_update _ i₀]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun u _ => ?_
      rw [hg₀_indep x u, Function.update_self]
    have hchar : 𝔼 u : Fin r → ZMod q, addCharField α (∑ j : Fin r, coeff j * u j) =
        ∏ j : Fin r, (if coeff j = 0 then (1 : ℂ) else 0) := by
      have hprod : ∀ u : Fin r → ZMod q,
          addCharField α (∑ j : Fin r, coeff j * u j) =
            ∏ j : Fin r, addCharField α (coeff j * u j) := fun u =>
        addCharField_sum Finset.univ α (fun j => coeff j * u j)
      rw [Finset.expect_congr rfl fun u _ => hprod u,
        ← Fintype.prod_expect (fun j a => addCharField α (coeff j * a))]
      exact Finset.prod_congr rfl fun j _ => expect_addCharField_mul_eq hα
    rw [hres, hchar]
    calc ‖𝔼 x : ι → Fin r → ZMod q, g₀ x * ∏ j : Fin r, (if coeff j = 0 then (1 : ℂ) else 0)‖
        ≤ 𝔼 x : ι → Fin r → ZMod q, ‖g₀ x * ∏ j : Fin r, (if coeff j = 0 then (1 : ℂ) else 0)‖ :=
          norm_expect_le_expect_norm _
      _ ≤ 𝔼 _x : ι → Fin r → ZMod q,
            ‖∏ j : Fin r, (if coeff j = 0 then (1 : ℂ) else 0)‖ := by
          refine Finset.expect_le_expect fun x _ => ?_
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hg₀_le x)
      _ = ‖∏ j : Fin r, (if coeff j = 0 then (1 : ℂ) else 0)‖ := Fintype.expect_const _
      _ = ∏ j : Fin r, coordWeight q (coeff j) 0 := by
          rw [norm_prod]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hc : coeff j = 0 <;> simp [coordWeight, hc]
  | @insert m T hm ih =>
    have hmi₀ : m ≠ i₀ := fun h => hi₀ (h ▸ Finset.mem_insert_self m T)
    have hi₀T : i₀ ∉ T := fun h => hi₀ (Finset.mem_insert_of_mem h)
    rw [Finset.card_insert_of_notMem hm, pow_succ', pow_mul]
    -- Define the inner average over `u = x m` for fixed other coordinates `x`.
    let H (x : ι → Fin r → ZMod q) (u : Fin r → ZMod q) : ℂ :=
      g₀ (Function.update x m u) * (∏ i ∈ T, g i (Function.update x m u)) *
        addCharField α (∑ j : Fin r, coeff j * u j * x i₀ j * ∏ i ∈ T, x i j)
    -- Step 1: resample `x m`, factor out `g m x`, apply `‖g m x‖ ≤ 1` and Cauchy–Schwarz.
    have hres : 𝔼 x : ι → Fin r → ZMod q,
        g₀ x * (∏ i ∈ insert m T, g i x) *
          addCharField α (∑ j : Fin r, coeff j * x i₀ j * ∏ i ∈ insert m T, x i j) =
        𝔼 x : ι → Fin r → ZMod q, g m x * 𝔼 u : Fin r → ZMod q, H x u := by
      rw [← Fintype.expect_expect_update _ m]
      refine Finset.expect_congr rfl fun x _ => ?_
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun u _ => ?_
      simp only [H, Finset.prod_insert hm, hg_indep m (Finset.mem_insert_self m T) x u]
      have hsum_eq : (∑ j : Fin r, coeff j * Function.update x m u i₀ j *
            (Function.update x m u m j * ∏ i ∈ T, Function.update x m u i j)) =
          ∑ j : Fin r, coeff j * u j * x i₀ j * ∏ i ∈ T, x i j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Function.update_of_ne hmi₀.symm, Function.update_self]
        have hprodT : ∏ i ∈ T, Function.update x m u i j = ∏ i ∈ T, x i j :=
          Finset.prod_congr rfl fun i hi => by
            rw [Function.update_of_ne (fun h : i = m => hm (h ▸ hi))]
        rw [hprodT]
        ring
      rw [hsum_eq]
      ring
    have hcs : ‖𝔼 x : ι → Fin r → ZMod q, g m x * 𝔼 u : Fin r → ZMod q, H x u‖ ^ 2 ≤
        𝔼 x : ι → Fin r → ZMod q, ‖𝔼 u : Fin r → ZMod q, H x u‖ ^ 2 := by
      have h1 : ‖𝔼 x : ι → Fin r → ZMod q, g m x * 𝔼 u : Fin r → ZMod q, H x u‖ ≤
          𝔼 x : ι → Fin r → ZMod q, ‖𝔼 u : Fin r → ZMod q, H x u‖ := by
        calc _ ≤ 𝔼 x : ι → Fin r → ZMod q, ‖g m x * 𝔼 u : Fin r → ZMod q, H x u‖ :=
              norm_expect_le_expect_norm _
          _ ≤ 𝔼 x : ι → Fin r → ZMod q, ‖𝔼 u : Fin r → ZMod q, H x u‖ :=
              Finset.expect_le_expect fun x _ => by
                rw [norm_mul]
                exact mul_le_of_le_one_left (norm_nonneg _)
                  (hg_le m (Finset.mem_insert_self m T) x)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sq_expect_le_expect_sq _ _)
    -- Step 2: expand `‖𝔼 u, H x u‖ ^ 2` and commute `𝔼 x` inside `𝔼 u, 𝔼 v`.
    let g₀' (u v : Fin r → ZMod q) (x : ι → Fin r → ZMod q) : ℂ :=
      g₀ (Function.update x m u) * star (g₀ (Function.update x m v))
    let g' (u v : Fin r → ZMod q) (i : ι) (x : ι → Fin r → ZMod q) : ℂ :=
      g i (Function.update x m u) * star (g i (Function.update x m v))
    let coeff' (u v : Fin r → ZMod q) (j : Fin r) : ZMod q := coeff j * (u j - v j)
    have hHmul : ∀ x u v, H x u * star (H x v) =
        g₀' u v x * (∏ i ∈ T, g' u v i x) *
          addCharField α (∑ j : Fin r, coeff' u v j * x i₀ j * ∏ i ∈ T, x i j) := by
      intro x u v
      simp only [H, g₀', g', coeff', star_mul', star_prod, star_addCharField]
      have hchar_mul : addCharField α (∑ j : Fin r, coeff j * u j * x i₀ j * ∏ i ∈ T, x i j) *
          addCharField α (-(∑ j : Fin r, coeff j * v j * x i₀ j * ∏ i ∈ T, x i j)) =
          addCharField α (∑ j : Fin r, coeff j * (u j - v j) * x i₀ j * ∏ i ∈ T, x i j) := by
        rw [← addCharField_add, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.prod_mul_distrib]
      linear_combination (g₀ (Function.update x m u) * star (g₀ (Function.update x m v)) *
        (∏ i ∈ T, g i (Function.update x m u)) * (∏ i ∈ T, star (g i (Function.update x m v)))) *
        hchar_mul
    have hexp : 𝔼 x : ι → Fin r → ZMod q, ‖𝔼 u : Fin r → ZMod q, H x u‖ ^ 2 ≤
        𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
          ‖𝔼 x : ι → Fin r → ZMod q,
            g₀' u v x * (∏ i ∈ T, g' u v i x) *
              addCharField α (∑ j : Fin r, coeff' u v j * x i₀ j * ∏ i ∈ T, x i j)‖ := by
      calc 𝔼 x : ι → Fin r → ZMod q, ‖𝔼 u : Fin r → ZMod q, H x u‖ ^ 2
          = 𝔼 x : ι → Fin r → ZMod q, (𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
              H x u * star (H x v)).re :=
            Finset.expect_congr rfl fun x _ => norm_expect_sq_eq_re_expect_mul_star (H x)
        _ = (𝔼 x : ι → Fin r → ZMod q, 𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
              H x u * star (H x v)).re := (re_expect _).symm
        _ = (𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q, 𝔼 x : ι → Fin r → ZMod q,
              H x u * star (H x v)).re := by
            congr 1
            rw [Finset.expect_comm]
            exact Finset.expect_congr rfl fun u _ => Finset.expect_comm _ _ _
        _ = 𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
              (𝔼 x : ι → Fin r → ZMod q, H x u * star (H x v)).re := by
            rw [re_expect]
            exact Finset.expect_congr rfl fun u _ => re_expect _
        _ ≤ 𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
              ‖𝔼 x : ι → Fin r → ZMod q, H x u * star (H x v)‖ :=
            Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ =>
              Complex.re_le_norm _
        _ = _ := Finset.expect_congr rfl fun u _ => Finset.expect_congr rfl fun v _ => by
            congr 1
            exact Finset.expect_congr rfl fun x _ => hHmul x u v
    -- Step 3: apply `pow_two_pow_expect_le_expect_pow_two_pow`, `ih`, and `Fintype.prod_expect`.
    have hih : ∀ u v : Fin r → ZMod q,
        ‖𝔼 x : ι → Fin r → ZMod q,
          g₀' u v x * (∏ i ∈ T, g' u v i x) *
            addCharField α (∑ j : Fin r, coeff' u v j * x i₀ j * ∏ i ∈ T, x i j)‖ ^ (2 ^ #T) ≤
        ∏ j : Fin r, coordWeight q (coeff' u v j) #T := by
      intro u v
      refine ih hi₀T (coeff' u v) (g₀' u v) ?_ ?_ (g' u v) ?_ ?_
      · intro x w
        simp only [g₀', Function.update_comm hmi₀.symm, hg₀_indep]
      · intro x
        simp only [g₀', norm_mul, norm_star]
        exact (mul_le_mul (hg₀_le _) (hg₀_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · intro i hi x w
        have him : i ≠ m := fun h => hm (h ▸ hi)
        simp only [g', Function.update_comm him, hg_indep i (Finset.mem_insert_of_mem hi)]
      · intro i hi x
        simp only [g', norm_mul, norm_star]
        have h1 := hg_le i (Finset.mem_insert_of_mem hi)
        exact (mul_le_mul (h1 _) (h1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hprod_step : 𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
        ∏ j : Fin r, coordWeight q (coeff' u v j) #T =
        ∏ j : Fin r, coordWeight q (coeff j) (#T + 1) := by
      calc 𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
            ∏ j : Fin r, coordWeight q (coeff j * (u j - v j)) #T
          = 𝔼 u : Fin r → ZMod q, ∏ j : Fin r,
              𝔼 b : ZMod q, coordWeight q (coeff j * (u j - b)) #T :=
            Finset.expect_congr rfl fun u _ =>
              (Fintype.prod_expect (fun j b => coordWeight q (coeff j * (u j - b)) #T)).symm
        _ = ∏ j : Fin r, 𝔼 a : ZMod q, 𝔼 b : ZMod q,
              coordWeight q (coeff j * (a - b)) #T :=
            (Fintype.prod_expect
              (fun j a => 𝔼 b : ZMod q, coordWeight q (coeff j * (a - b)) #T)).symm
        _ = ∏ j : Fin r, coordWeight q (coeff j) (#T + 1) :=
            Finset.prod_congr rfl fun j _ => expect_coordWeight_sub (coeff j) #T
    rw [hres]
    calc (‖𝔼 x : ι → Fin r → ZMod q, g m x * 𝔼 u : Fin r → ZMod q, H x u‖ ^ 2) ^ (2 ^ #T)
        ≤ (𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
            ‖𝔼 x : ι → Fin r → ZMod q,
              g₀' u v x * (∏ i ∈ T, g' u v i x) *
                addCharField α (∑ j : Fin r, coeff' u v j * x i₀ j * ∏ i ∈ T, x i j)‖) ^
            (2 ^ #T) :=
          pow_le_pow_left₀ (sq_nonneg _) (hcs.trans hexp) _
      _ ≤ 𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
            ‖𝔼 x : ι → Fin r → ZMod q,
              g₀' u v x * (∏ i ∈ T, g' u v i x) *
                addCharField α (∑ j : Fin r, coeff' u v j * x i₀ j * ∏ i ∈ T, x i j)‖ ^
              (2 ^ #T) := by
          refine (Finset.pow_two_pow_expect_le_expect_pow_two_pow _ _ _).trans ?_
          exact Finset.expect_le_expect fun u _ =>
            Finset.pow_two_pow_expect_le_expect_pow_two_pow _ _ _
      _ ≤ 𝔼 u : Fin r → ZMod q, 𝔼 v : Fin r → ZMod q,
            ∏ j : Fin r, coordWeight q (coeff' u v j) #T :=
          Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun v _ => hih u v
      _ = ∏ j : Fin r, coordWeight q (coeff j) (#T + 1) := hprod_step

/-- Elementary Bernoulli inequality: `1 - (1 - x) ^ m ≤ m * x` for `0 ≤ x ≤ 1`. -/
private lemma one_sub_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (1 - x) ^ m ≤ (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have hnn : 0 ≤ (1 - x) ^ m := pow_nonneg (by linarith) m
    have hle1 : (1 - x) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith

/-- **GIP character sum bound on cylinder intersections**:
for prime `q`, `k ≥ 1`, `r ≥ 1`, nontrivial character `α ≠ 0`, and any cylinder intersection
`S = NOF.cylinderIntersection φ ⊆ (𝔽_q^r)^k`,
`‖𝔼 x, (if x ∈ S then χ_α(GIP(x)) else 0)‖ ^ (2 ^ (k - 1)) ≤ ((k - 1 : ℝ) / q) ^ r`. -/
theorem gip_character_expect_pow_le {k : ℕ} (hk : 1 ≤ k) {α : ZMod q} (hα : α ≠ 0)
    (φ : ∀ i : Fin k, NOF.View (fun _ : Fin k => Fin r → ZMod q) i → Bool) :
    ‖𝔼 x : Fin k → Fin r → ZMod q,
        (if x ∈ NOF.cylinderIntersection φ then addCharField α (gipField q r k x) else 0)‖ ^
        (2 ^ (k - 1)) ≤ (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ r := by
  have : NeZero q := neZero_of_prime (q := q)
  let i₀ : Fin k := ⟨0, hk⟩
  let T : Finset (Fin k) := Finset.univ.erase i₀
  have hTcard : #T = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hi₀T : i₀ ∉ T := Finset.notMem_erase i₀ Finset.univ
  let g (i : Fin k) (x : Fin k → Fin r → ZMod q) : ℂ :=
    if φ i (NOF.view i x) = true then 1 else 0
  have hmem : ∀ x : Fin k → Fin r → ZMod q,
      (if x ∈ NOF.cylinderIntersection φ then addCharField α (gipField q r k x) else 0) =
        g i₀ x * (∏ i ∈ T, g i x) *
          addCharField α (∑ j : Fin r, (1 : ZMod q) * x i₀ j * ∏ i ∈ T, x i j) := by
    intro x
    have hprod_g : g i₀ x * ∏ i ∈ T, g i x =
        if x ∈ NOF.cylinderIntersection φ then (1 : ℂ) else 0 := by
      dsimp only [T]
      rw [Finset.mul_prod_erase Finset.univ (fun i => g i x) (Finset.mem_univ i₀)]
      by_cases hx : x ∈ NOF.cylinderIntersection φ
      · simp only [hx, ↓reduceIte]
        exact Finset.prod_eq_one fun i _ => by
          simp only [g, NOF.mem_cylinderIntersection.mp hx i, ↓reduceIte]
      · simp only [hx, ↓reduceIte]
        obtain ⟨i, hi⟩ := not_forall.mp (NOF.mem_cylinderIntersection.not.mp hx)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hi])
    have hprod_x : gipField q r k x = ∑ j : Fin r, (1 : ZMod q) * x i₀ j * ∏ i ∈ T, x i j := by
      rw [gipField_apply]
      dsimp only [T]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_mul, Finset.mul_prod_erase Finset.univ (fun i => x i j) (Finset.mem_univ i₀)]
    rw [hprod_g, ← hprod_x]
    split_ifs <;> simp
  rw [Finset.expect_congr rfl fun x _ => hmem x, ← hTcard]
  have hmain := cylinder_elim_pow_le i₀ T hi₀T hα (fun _ => (1 : ZMod q)) (g i₀)
    (fun x u => by simp [g, NOF.view_update_self])
    (fun x => by simp only [g]; split_ifs <;> simp)
    g (fun i _ x u => by simp [g, NOF.view_update_self])
    (fun i _ x => by simp only [g]; split_ifs <;> simp)
  refine hmain.trans ?_
  have h1ne0 : (1 : ZMod q) ≠ 0 := one_ne_zero
  have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).one_lt.le
  have hbern : 1 - (1 - (1 : ℝ) / q) ^ #T ≤ (#T : ℝ) / (q : ℝ) := by
    have h := one_sub_one_sub_pow_le (x := (1 : ℝ) / q) (by positivity)
      (by rw [div_le_one (by positivity)]; exact hq_ge) #T
    simpa [div_eq_mul_inv] using h
  calc ∏ j : Fin r, coordWeight q (1 : ZMod q) #T
      = (1 - (1 - (1 : ℝ) / q) ^ #T) ^ r := by
        simp [coordWeight, h1ne0]
    _ ≤ ((#T : ℝ) / (q : ℝ)) ^ r :=
        pow_le_pow_left₀ (by simpa [coordWeight, h1ne0] using coordWeight_nonneg (1 : ZMod q) #T)
          hbern r

/-- Bound on `‖∑_{x ∈ S} χ_α(GIP(x))‖` when `r ≥ 2 ^ (k + 1)` and `k - 1 ≤ q`. -/
theorem norm_sum_addCharField_gip_le {k : ℕ} (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r)
    (hkq : k - 1 ≤ q) {α : ZMod q} (hα : α ≠ 0)
    (φ : ∀ i : Fin k, NOF.View (fun _ : Fin k => Fin r → ZMod q) i → Bool) :
    ‖∑ x : Fin k → Fin r → ZMod q with x ∈ NOF.cylinderIntersection φ,
        addCharField α (gipField q r k x)‖ ≤
      (q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by
  have : NeZero q := neZero_of_prime (q := q)
  have hcard : Fintype.card (Fin k → Fin r → ZMod q) = q ^ (r * k) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hpow_le : ‖𝔼 x : Fin k → Fin r → ZMod q,
      (if x ∈ NOF.cylinderIntersection φ then addCharField α (gipField q r k x) else 0)‖ ^
      (2 ^ (k - 1)) ≤ ((((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) ^ (2 ^ (k - 1)) := by
    refine (gip_character_expect_pow_le hk hα φ).trans ?_
    rw [← pow_mul]
    have h4 : 4 * 2 ^ (k - 1) ≤ r := by
      have h2k : 4 * 2 ^ (k - 1) = 2 ^ (k + 1) := by
        have hk1 : k + 1 = (k - 1) + 2 := by omega
        rw [hk1, pow_add]
        ring
      omega
    have hbase0 : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / (q : ℝ) := by positivity
    have hbase1 : ((k - 1 : ℕ) : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast hkq
    exact pow_le_pow_of_le_one hbase0 hbase1 h4
  have hexp_le : ‖𝔼 x : Fin k → Fin r → ZMod q,
      (if x ∈ NOF.cylinderIntersection φ then addCharField α (gipField q r k x) else 0)‖ ≤
      (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by positivity) (pow_ne_zero (k - 1) two_ne_zero)
    linarith
  have hsum_eq : ∑ x with x ∈ NOF.cylinderIntersection φ, addCharField α (gipField q r k x) =
      ((q ^ (r * k) : ℕ) : ℂ) * 𝔼 x : Fin k → Fin r → ZMod q,
        (if x ∈ NOF.cylinderIntersection φ then addCharField α (gipField q r k x) else 0) := by
    rw [Fintype.expect_eq_sum_div_card, hcard, Finset.sum_filter]
    have hne : ((q ^ (r * k) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : Nat.Prime q).ne_zero)
    field_simp
  rw [hsum_eq, norm_mul, Complex.norm_natCast, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

end CylinderElimination

/-! ## Prime-field GIP disperser over cylinder intersections -/

section Disperser

variable {q r k : ℕ} [Fact (Nat.Prime q)]

/-- Fourier identity for the number of elements in `S` with `GIP(x) = v`. -/
private lemma card_filter_gip_eq_complex (S : Finset (Fin k → Fin r → ZMod q)) (v : ZMod q) :
    (#(S.filter fun x => gipField q r k x = v) : ℂ) =
      (#S : ℂ) / (q : ℂ) +
        (1 / (q : ℂ)) * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x) := by
  have : NeZero q := neZero_of_prime (q := q)
  have h1 : (#(S.filter fun x => gipField q r k x = v) : ℂ) =
      ∑ x ∈ S, (if gipField q r k x - v = 0 then (1 : ℂ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ => by simp [sub_eq_zero]
  rw [h1]
  have h2 : ∑ x ∈ S, (if gipField q r k x - v = 0 then (1 : ℂ) else 0) =
      (1 / (q : ℂ)) * ∑ α : ZMod q, ∑ x ∈ S, addCharField α (gipField q r k x - v) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => indicator_eq_sum_addCharField _
  rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ∑ x ∈ S, addCharField (0 : ZMod q) (gipField q r k x - v) = (#S : ℂ) := by
    have hz : ∀ z : ZMod q, addCharField (0 : ZMod q) z = 1 := fun z => by
      simp [addCharField]
    simp [hz]
  rw [h0, mul_add, one_div, inv_mul_eq_div]
  congr 2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_eq_add_neg, addCharField_add, mul_comm]

/-- **Sharp prime-field GIP disperser bound**: for prime `q`, `k ≥ 1`, `r ≥ 2 ^ (k + 1)`, and any
cylinder intersection `S ⊆ (𝔽_q^r)^k` of size `|S| ≥ q ^ (r * k - 1)`, every `v : ZMod q`
satisfies `Pr_{x ∈ S}[GIP(x) = v] ≥ 1 / q - q * ((k - 1) / q) ^ 4`. -/
theorem gip_disperser_sharp (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r)
    {S : Finset (Fin k → Fin r → ZMod q)}
    (hS_cyl : NOF.IsCylinderIntersection (X := fun _ : Fin k => Fin r → ZMod q) (S : Set _))
    (hS_size : q ^ (r * k - 1) ≤ #S) (v : ZMod q) :
    (1 : ℝ) / (q : ℝ) - (q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 ≤
      (#(S.filter fun x => gipField q r k x = v) : ℝ) / (#S : ℝ) := by
  have : NeZero q := neZero_of_prime (q := q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hq_ge2 : 2 ≤ q := (Fact.out : Nat.Prime q).two_le
  have hS_pos_nat : 0 < #S := lt_of_lt_of_le (pow_pos (Fact.out : Nat.Prime q).pos _) hS_size
  have hS_pos : (0 : ℝ) < (#S : ℝ) := by exact_mod_cast hS_pos_nat
  -- If `q < k - 1`, the RHS is `≥ 0 > 1/q - q * ((k - 1) / q) ^ 4`.
  by_cases hkq : k - 1 ≤ q
  · obtain ⟨φ, hφ⟩ := NOF.isCylinderIntersection_iff.mp hS_cyl
    have hS_eq : S = Finset.univ.filter (fun x => x ∈ NOF.cylinderIntersection φ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Set.ext_iff.mp hφ x
    have hid := card_filter_gip_eq_complex S v
    have hre := congrArg Complex.re hid
    have hdiv : ((#S : ℂ) / (q : ℂ)).re = (#S : ℝ) / (q : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
        Complex.ofReal_re]
    simp only [Complex.natCast_re, Complex.add_re, hdiv] at hre
    have hdiff : ((#(S.filter fun x => gipField q r k x = v) : ℝ) - (#S : ℝ) / (q : ℝ)) =
        ((1 / (q : ℂ)) * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)).re := by
      linarith
    have herr_norm : ‖(1 / (q : ℂ)) * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)‖ ≤
        (q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by
      rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      have hsum_le : ‖∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)‖ ≤
          ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ‖addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)‖ :=
        norm_sum_le _ _
      have hterm : ∀ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ‖addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)‖ ≤
            (q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by
        intro α hα
        rw [norm_mul, norm_addCharField, one_mul, hS_eq]
        exact norm_sum_addCharField_gip_le hk hr hkq (Finset.ne_of_mem_erase hα) φ
      have hcard_erase : (#((Finset.univ : Finset (ZMod q)).erase 0) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans_eq (by simp [ZMod.card]))
      calc (q : ℝ)⁻¹ * ‖∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)‖
          ≤ (q : ℝ)⁻¹ * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ‖addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)‖ :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ ≤ (q : ℝ)⁻¹ * ∑ _α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (q : ℝ)⁻¹ * (#((Finset.univ : Finset (ZMod q)).erase 0) : ℝ) *
              ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (q : ℝ)⁻¹ * (q : ℝ) * ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) := by
            have hnn : 0 ≤ (q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_erase (by positivity))
              hnn
        _ = (q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by
            rw [inv_mul_cancel₀ hq_pos.ne', one_mul]
    have hre_ge : -((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) ≤
        ((1 / (q : ℂ)) * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)).re := by
      have hneg := neg_abs_le ((1 / (q : ℂ)) *
        ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x)).re
      have habs := Complex.abs_re_le_norm ((1 / (q : ℂ)) *
        ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          addCharField α (-v) * ∑ x ∈ S, addCharField α (gipField q r k x))
      linarith
    have hcount_ge : (#S : ℝ) / (q : ℝ) -
        (q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 ≤
        (#(S.filter fun x => gipField q r k x = v) : ℝ) := by linarith
    have hrk_pos : 1 ≤ r * k := by
      have hr1 : 1 ≤ r := le_trans (Nat.one_le_two_pow) hr
      exact Nat.mul_pos hr1 hk
    have hratio : (q : ℝ) ^ (r * k) / (#S : ℝ) ≤ (q : ℝ) := by
      rw [div_le_iff₀ hS_pos]
      have hS' : (q : ℝ) ^ (r * k - 1) ≤ (#S : ℝ) := by exact_mod_cast hS_size
      have hpow : (q : ℝ) ^ (r * k) = (q : ℝ) * (q : ℝ) ^ (r * k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hrk_pos]
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hS' hq_pos.le
    calc (1 : ℝ) / (q : ℝ) - (q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4
        ≤ (1 : ℝ) / (q : ℝ) - ((q : ℝ) ^ (r * k) / (#S : ℝ)) *
            (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by
          have hnn : 0 ≤ (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 := by positivity
          nlinarith
      _ = ((#S : ℝ) / (q : ℝ) - (q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) /
            (#S : ℝ) := by field_simp
      _ ≤ (#(S.filter fun x => gipField q r k x = v) : ℝ) / (#S : ℝ) :=
          div_le_div_of_nonneg_right hcount_ge hS_pos.le
  · have hgt : (1 : ℝ) < ((k - 1 : ℕ) : ℝ) / (q : ℝ) := by
      rw [one_lt_div hq_pos]
      exact_mod_cast (Nat.lt_of_not_ge hkq)
    have hpow4 : (1 : ℝ) < (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 :=
      one_lt_pow₀ hgt (by norm_num)
    have hq_gt : (1 : ℝ) / (q : ℝ) < (q : ℝ) := by
      rw [div_lt_iff₀ hq_pos]
      have h2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
      nlinarith
    have hneg : (1 : ℝ) / (q : ℝ) - (q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 ≤ 0 := by
      nlinarith
    exact hneg.trans (div_nonneg (Nat.cast_nonneg _) hS_pos.le)

/-- **Prime-field GIP disperser over cylinder intersections**: For prime `q`, `k ≥ 1`,
`r ≥ 2 ^ (k + 1)`, and any cylinder intersection `S ⊆ (𝔽_q^r)^k` of size `|S| ≥ q ^ (r * k - 1)`,
every `v : ZMod q` satisfies `Pr_{x ∈ S}[GIP(x) = v] ≥ 1 / q - q * (2 * k / q) ^ 4`. -/
theorem gip_disperser (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r)
    {S : Finset (Fin k → Fin r → ZMod q)}
    (hS_cyl : NOF.IsCylinderIntersection (X := fun _ : Fin k => Fin r → ZMod q) (S : Set _))
    (hS_size : q ^ (r * k - 1) ≤ #S) (v : ZMod q) :
    (1 : ℝ) / (q : ℝ) - (q : ℝ) * ((2 * (k : ℝ)) / (q : ℝ)) ^ 4 ≤
      (#(S.filter fun x => gipField q r k x = v) : ℝ) / (#S : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hle : ((k - 1 : ℕ) : ℝ) / (q : ℝ) ≤ (2 * (k : ℝ)) / (q : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hq_pos.le
    have : k - 1 ≤ 2 * k := by omega
    exact_mod_cast this
  have hpow : (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 ≤ ((2 * (k : ℝ)) / (q : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hle 4
  have hsharp := gip_disperser_sharp hk hr hS_cyl hS_size v
  nlinarith

end Disperser

/-! ## `Ω(n / 2 ^ (k + 1))` randomized NOF lower bound -/

section RandomizedNOFLowerBound

variable {q r k : ℕ} [Fact (Nat.Prime q)]

private lemma sum_signVal_odd_range (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m + 1), BitString.signVal (decide (i % 2 = 1)) = 1 := by
  induction m with
  | zero => simp [BitString.signVal]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1 + 1) % 2 = 0 := by omega
    simp [h1, h2, BitString.signVal]

/-- For an odd prime `q`, the alternating parity sum `∑_{v ∈ ZMod q} signVal(v.val % 2 = 1)`
equals `1`. -/
private lemma sum_signVal_odd_zmod (hq_odd : q % 2 = 1) :
    ∑ v : ZMod q, BitString.signVal (decide (v.val % 2 = 1)) = 1 := by
  have : NeZero q := neZero_of_prime (q := q)
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  have hsum : ∑ v : ZMod (2 * m + 1), BitString.signVal (decide (v.val % 2 = 1)) =
      ∑ i ∈ Finset.range (2 * m + 1), BitString.signVal (decide (i % 2 = 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => BitString.signVal (decide (i % 2 = 1)))]
    exact Fintype.sum_equiv (ZMod.finEquiv (2 * m + 1)).toEquiv.symm _ _ fun _ => rfl
  rw [hsum]
  exact sum_signVal_odd_range m

/-- **Discrepancy of `gipMod2 q r k` under the uniform distribution**: for an odd prime `q`,
`k ≥ 1`, `r ≥ 2 ^ (k + 1)`, and `(k - 1) ^ 2 ≤ q`, the NOF discrepancy is at most `2 / q`. -/
theorem discrepancy_gipMod2_le (hq_odd : q % 2 = 1) (hk : 1 ≤ k) (hr : 2 ^ (k + 1) ≤ r)
    (hkq2 : (k - 1) ^ 2 ≤ q) :
    NOF.discrepancy (PMF.uniformOfFintype (Fin k → Fin r → ZMod q)) (gipMod2 q r k) ≤
      2 / (q : ℝ) := by
  have : NeZero q := neZero_of_prime (q := q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hkq : k - 1 ≤ q := le_trans (Nat.le_self_pow (by norm_num) (k - 1)) hkq2
  have hcard : Fintype.card (Fin k → Fin r → ZMod q) = q ^ (r * k) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul]
  obtain ⟨φ, hφ⟩ := NOF.exists_abs_sum_eq_discrepancy
    (PMF.uniformOfFintype (Fin k → Fin r → ZMod q)) (gipMod2 q r k)
  rw [← hφ]
  let S : Finset (Fin k → Fin r → ZMod q) :=
    Finset.univ.filter fun x => x ∈ NOF.cylinderIntersection φ
  have hsum_real : ∑ x with x ∈ NOF.cylinderIntersection φ,
      ((PMF.uniformOfFintype (Fin k → Fin r → ZMod q)) x).toReal *
        BitString.signVal (gipMod2 q r k x) =
      (1 / (q : ℝ) ^ (r * k)) *
        ∑ v : ZMod q, BitString.signVal (decide (v.val % 2 = 1)) *
          (#(S.filter fun x => gipField q r k x = v) : ℝ) := by
    have hpmf : ∀ x : Fin k → Fin r → ZMod q,
        ((PMF.uniformOfFintype (Fin k → Fin r → ZMod q)) x).toReal = 1 / (q : ℝ) ^ (r * k) := by
      intro x
      simp [PMF.uniformOfFintype_apply, hcard, one_div]
    rw [Finset.sum_congr rfl fun x _ => by rw [hpmf x], ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ)
      (g := gipField q r k) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_congr rfl fun x hx => by
        rw [gipMod2_apply, (Finset.mem_filter.mp hx).2],
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Rewrite the signed fiber sum using `card_filter_gip_eq_complex`.
  have hcomplex : (∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
        (#(S.filter fun x => gipField q r k x = v) : ℂ)) =
      (#S : ℂ) / (q : ℂ) +
        (1 / (q : ℂ)) * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          (∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
            addCharField α (-v)) *
            ∑ x ∈ S, addCharField α (gipField q r k x) := by
    have h1 : ∀ v : ZMod q,
        (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
          (#(S.filter fun x => gipField q r k x = v) : ℂ) =
        (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) * ((#S : ℂ) / (q : ℂ)) +
          (1 / (q : ℂ)) * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            ((BitString.signVal (decide (v.val % 2 = 1)) : ℂ) * addCharField α (-v)) *
              ∑ x ∈ S, addCharField α (gipField q r k x) := by
      intro v
      rw [card_filter_gip_eq_complex S v, mul_add]
      congr 1
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_comm]
    have hbias : (∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ)) = 1 := by
      exact_mod_cast sum_signVal_odd_zmod hq_odd
    rw [hbias, one_mul]
    congr 2
    refine Finset.sum_congr rfl fun α _ => by rw [Finset.sum_mul]
  have hnorm_sum : |∑ v : ZMod q, BitString.signVal (decide (v.val % 2 = 1)) *
      (#(S.filter fun x => gipField q r k x = v) : ℝ)| ≤
      (#S : ℝ) / (q : ℝ) +
        (q : ℝ) ^ (r * k) * ((q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) := by
    have hcast : (((∑ v : ZMod q, BitString.signVal (decide (v.val % 2 = 1)) *
        (#(S.filter fun x => gipField q r k x = v) : ℝ)) : ℝ) : ℂ) =
        ∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
          (#(S.filter fun x => gipField q r k x = v) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast, hcomplex]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    · rw [norm_mul, one_div, norm_inv, Complex.norm_natCast]
      have hterm : ∀ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
          ‖(∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
              addCharField α (-v)) *
            ∑ x ∈ S, addCharField α (gipField q r k x)‖ ≤
            (q : ℝ) * ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) := by
        intro α hα
        rw [norm_mul]
        have hhat : ‖∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
            addCharField α (-v)‖ ≤ (q : ℝ) := by
          calc _ ≤ ∑ v : ZMod q, ‖(BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
                addCharField α (-v)‖ := norm_sum_le _ _
            _ = ∑ _v : ZMod q, (1 : ℝ) := Finset.sum_congr rfl fun v _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, BitString.abs_signVal,
                  norm_addCharField, mul_one]
            _ = (q : ℝ) := by simp [ZMod.card]
        exact mul_le_mul hhat (norm_sum_addCharField_gip_le hk hr hkq (Finset.ne_of_mem_erase hα) φ)
          (norm_nonneg _) hq_pos.le
      have hcard_erase : (#((Finset.univ : Finset (ZMod q)).erase 0) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (Finset.card_erase_le.trans_eq (by simp [ZMod.card]))
      calc (q : ℝ)⁻¹ * ‖∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              (∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
                addCharField α (-v)) *
              ∑ x ∈ S, addCharField α (gipField q r k x)‖
          ≤ (q : ℝ)⁻¹ * ∑ α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ‖(∑ v : ZMod q, (BitString.signVal (decide (v.val % 2 = 1)) : ℂ) *
                  addCharField α (-v)) *
                ∑ x ∈ S, addCharField α (gipField q r k x)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (q : ℝ)⁻¹ * ∑ _α ∈ (Finset.univ : Finset (ZMod q)).erase 0,
              ((q : ℝ) * ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = (q : ℝ)⁻¹ * (#((Finset.univ : Finset (ZMod q)).erase 0) : ℝ) *
              ((q : ℝ) * ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (q : ℝ)⁻¹ * (q : ℝ) *
              ((q : ℝ) * ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4)) := by
            have hnn : 0 ≤ (q : ℝ) * ((q : ℝ) ^ (r * k) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) := by
              positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcard_erase (by positivity)) hnn
        _ = (q : ℝ) ^ (r * k) * ((q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4) := by
            rw [inv_mul_cancel₀ hq_pos.ne', one_mul]; ring
  have hS_le : (#S : ℝ) ≤ (q : ℝ) ^ (r * k) := by
    have : #S ≤ Fintype.card (Fin k → Fin r → ZMod q) := Finset.card_le_univ S
    rw [hcard] at this
    exact_mod_cast this
  have hsecond : (q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4 ≤ 1 / (q : ℝ) := by
    have hsq : (((k - 1 : ℕ) : ℝ)) ^ 2 ≤ (q : ℝ) := by exact_mod_cast hkq2
    have h4 : (((k - 1 : ℕ) : ℝ)) ^ 4 ≤ (q : ℝ) ^ 2 := by
      have : (((k - 1 : ℕ) : ℝ)) ^ 4 = ((((k - 1 : ℕ) : ℝ)) ^ 2) ^ 2 := by ring
      rw [this]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
    rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  rw [hsum_real, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (q : ℝ) ^ (r * k)) *
        |∑ v : ZMod q, BitString.signVal (decide (v.val % 2 = 1)) *
          (#(S.filter fun x => gipField q r k x = v) : ℝ)|
      ≤ (1 / (q : ℝ) ^ (r * k)) *
          ((#S : ℝ) / (q : ℝ) +
            (q : ℝ) ^ (r * k) * ((q : ℝ) * (((k - 1 : ℕ) : ℝ) / (q : ℝ)) ^ 4)) :=
        mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
    _ ≤ (1 / (q : ℝ) ^ (r * k)) *
          ((q : ℝ) ^ (r * k) / (q : ℝ) + (q : ℝ) ^ (r * k) * (1 / (q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact div_le_div_of_nonneg_right hS_le hq_pos.le
        · exact mul_le_mul_of_nonneg_left hsecond (by positivity)
    _ = 2 / (q : ℝ) := by field_simp; ring

/-- **Non-asymptotic randomized NOF lower bound for `gipMod2 q r k`**:
for any odd prime `q ≥ (k - 1) ^ 2`, `k ≥ 1`, `r ≥ 2 ^ (k + 1)`, any public-coin NOF protocol
computing `gipMod2 q r k` with error `≤ 1 / 3` and cost `≤ c` satisfies `q ≤ 6 * 2 ^ c`, hence
`Nat.log 2 q ≤ c + 2`. -/
theorem randomized_nof_gipMod2_lower_bound (hq_odd : q % 2 = 1) (hk : 1 ≤ k)
    (hr : 2 ^ (k + 1) ≤ r) (hkq2 : (k - 1) ^ 2 ≤ q) {c : ℕ}
    (hc : NOF.PublicCoin.ecomplexityFun (1 / 3) (gipMod2 q r k) ≤ c) :
    q ≤ 6 * 2 ^ c ∧ Nat.log 2 q ≤ c + 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime q).pos
  have hdisc := NOF.PublicCoin.two_mul_le_two_pow_mul_discrepancy (γ := 1 / 6)
    (by rwa [show (1 : ℝ) / 2 - 1 / 6 = 1 / 3 by norm_num])
    (PMF.uniformOfFintype (Fin k → Fin r → ZMod q))
  have hdb := discrepancy_gipMod2_le (r := r) (k := k) hq_odd hk hr hkq2
  have hle : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ c * (2 / (q : ℝ)) := by
    calc (1 / 3 : ℝ) = 2 * (1 / 6 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ c * NOF.discrepancy _ _ := hdisc
      _ ≤ (2 : ℝ) ^ c * (2 / (q : ℝ)) := mul_le_mul_of_nonneg_left hdb (by positivity)
  have hq_le_real : (q : ℝ) ≤ 6 * (2 : ℝ) ^ c := by
    rw [mul_div_assoc', le_div_iff₀ hq_pos] at hle
    linarith
  have hq_le : q ≤ 6 * 2 ^ c := by exact_mod_cast hq_le_real
  have hlt : q < 2 ^ (c + 3) := by
    have : 6 * 2 ^ c < 8 * 2 ^ c := by have := Nat.two_pow_pos c; omega
    have h8 : 8 * 2 ^ c = 2 ^ (c + 3) := by rw [pow_add]; ring
    omega
  have hlog : Nat.log 2 q ≤ c + 2 := by
    have hlt' : Nat.log 2 q < c + 3 :=
      (Nat.log_lt_iff_lt_pow (by norm_num) (Fact.out : Nat.Prime q).ne_zero).mpr hlt
    omega
  exact ⟨hq_le, hlog⟩

end RandomizedNOFLowerBound

/-- Existence of an odd `m`-bit prime (`2 ^ (m - 1) ≤ q < 2 ^ m`) for every `m ≥ 2`
(by Bertrand's postulate). -/
theorem exists_odd_prime_of_bitLength {m : ℕ} (hm : 2 ≤ m) :
    ∃ q : ℕ, Nat.Prime q ∧ q % 2 = 1 ∧ 2 ^ (m - 1) ≤ q ∧ q < 2 ^ m := by
  have hpos : 2 ^ (m - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ (m - 1)) hpos
  have h2m : 2 * 2 ^ (m - 1) = 2 ^ m := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hq_ne2 : q ≠ 2 := by
    have hge2 : 2 ≤ 2 ^ (m - 1) := Nat.le_self_pow (by omega : m - 1 ≠ 0) 2
    omega
  have hq_odd : q % 2 = 1 := by
    have := hq_prime.eq_two_or_odd.resolve_left hq_ne2
    omega
  have hq_lt : q < 2 ^ m := by
    have hne : q ≠ 2 ^ m := by
      intro heq
      have hdiv : 2 ∣ q := by
        rw [heq]
        exact dvd_pow_self 2 (by omega)
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp hdiv
      exact hq_ne2 this.symm
    omega
  exact ⟨q, hq_prime, hq_odd, hq_gt.le, hq_lt⟩

/-- Helper arithmetic bound: if `n ≥ 3` and `1 ≤ k` satisfy
`(k : ℝ) ≤ Real.logb 2 n - 5 * Real.logb 2 (Real.logb 2 n)`, then `m := n / 2 ^ (k + 1)` satisfies
`m ≥ 12` and `(k - 1) ^ 2 ≤ 2 ^ (m - 1)`. -/
private lemma param_ineq_of_log_bound {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hk_ub : (k : ℝ) ≤ Real.logb 2 (n : ℝ) - 5 * Real.logb 2 (Real.logb 2 (n : ℝ))) :
    12 ≤ n / 2 ^ (k + 1) ∧ (k - 1) ^ 2 ≤ 2 ^ (n / 2 ^ (k + 1) - 1) := by
  set L : ℝ := Real.logb 2 (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Show `3 / 2 < L` since `2 ^ (3 / 2) < 3 ≤ n` (squaring: `8 < 9`).
  have hL_gt32 : (3 / 2 : ℝ) < L := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hn_pos]
    have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hL_pos : 0 < L := by linarith
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- From `1 ≤ L - 5 log₂ L`, we have `L ^ 5 ≤ 2 ^ (L - 1)`.
  have hL5_le : L ^ 5 ≤ (2 : ℝ) ^ (L - 1) := by
    have hlog5 : Real.logb 2 (L ^ 5) ≤ L - 1 := by
      rw [Real.logb_pow]
      push_cast
      linarith
    exact (Real.logb_le_iff_le_rpow (by norm_num) (pow_pos hL_pos 5)).mp hlog5
  -- Show `16 ≤ L` by ruling out `[3/2, 2]`, `[2, 4]`, `[4, 8]`, `[8, 16)`.
  have hL_ge16 : 16 ≤ L := by
    by_contra hlt
    push Not at hlt
    by_cases h2 : L ≤ 2
    · have h1 : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h5 : (3 / 2 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL_gt32.le 5
      norm_num at h1 h5
      linarith
    · by_cases h4 : L ≤ 4
      · have h1 : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ (3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h5 : (2 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
        norm_num at h1 h5
        linarith
      · by_cases h8 : L ≤ 8
        · have h1 : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ (7 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h5 : (4 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
          norm_num at h1 h5
          linarith
        · have h1 : (2 : ℝ) ^ (L - 1) < (2 : ℝ) ^ (15 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
          have h5 : (8 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
          norm_num at h1 h5
          linarith
  -- From `k ≤ L - 5 log₂ L`, we get `2 ^ k * L ^ 5 ≤ n`, hence `L ^ 5 / 2 ≤ n / 2 ^ (k + 1)`.
  have h2k_mul : (2 : ℝ) ^ k * L ^ 5 ≤ (n : ℝ) := by
    have hlog : Real.logb 2 ((2 : ℝ) ^ k * L ^ 5) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      push_cast
      linarith
    exact (Real.logb_le_logb (by norm_num) (by positivity) hn_pos).mp hlog
  have hdiv_ge : L ^ 5 / 2 ≤ (n : ℝ) / (2 : ℝ) ^ (k + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity), pow_succ (2 : ℝ) k]
    linarith
  -- Bound integer division `m = n / 2 ^ (k + 1) ≥ L ^ 5 / 2 - 1`.
  have hm_real : L ^ 5 / 2 - 1 ≤ ((n / 2 ^ (k + 1) : ℕ) : ℝ) := by
    have hmod : n < (n / 2 ^ (k + 1) + 1) * 2 ^ (k + 1) := by
      have := Nat.div_add_mod n (2 ^ (k + 1))
      have hlt := Nat.mod_lt n (Nat.two_pow_pos (k + 1))
      nlinarith
    have hmod' : (n : ℝ) < (((n / 2 ^ (k + 1) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast hmod
    have hlt : (n : ℝ) / (2 : ℝ) ^ (k + 1) < ((n / 2 ^ (k + 1) : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ (by positivity)).mpr hmod'
    linarith
  have hm12 : 12 ≤ n / 2 ^ (k + 1) := by
    have hL5 : (16 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL_ge16 5
    have h12 : (12 : ℝ) ≤ ((n / 2 ^ (k + 1) : ℕ) : ℝ) := by norm_num at hL5; linarith
    exact_mod_cast h12
  -- Show `(k - 1) ^ 2 ≤ n / 2 ^ (k + 1) - 1 ≤ 2 ^ (n / 2 ^ (k + 1) - 1)`.
  have hk_le_L : (k : ℝ) ≤ L := by
    have hlogL : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  have hk2_le_m1 : (k - 1) ^ 2 ≤ n / 2 ^ (k + 1) - 1 := by
    have hL2 : L ^ 2 + 2 ≤ L ^ 5 / 2 := by
      have hL3 : (16 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL_ge16 3
      have hL5eq : L ^ 5 = L ^ 2 * L ^ 3 := by ring
      nlinarith
    have hk2 : (((k - 1) ^ 2 : ℕ) : ℝ) ≤ L ^ 2 := by
      have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ L := by
        rw [Nat.cast_sub hk, Nat.cast_one]
        linarith
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hkm1 2
    have hreal : (((k - 1) ^ 2 : ℕ) : ℝ) ≤ ((n / 2 ^ (k + 1) - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n / 2 ^ (k + 1)), Nat.cast_one]
      linarith
    exact_mod_cast hreal
  exact ⟨hm12, hk2_le_m1.trans (Nat.le_of_lt Nat.lt_two_pow_self)⟩

/-- **Randomized NOF communication lower bound for prime-field GIP parity**:
For every `n ≥ 3` and `1 ≤ k ≤ log₂ n - 5 log₂ log₂ n`, let `m = n / 2 ^ (k + 1)`, let `q` be any
`m`-bit prime (`2 ^ (m - 1) ≤ q < 2 ^ m`, which exists by `exists_odd_prime_of_bitLength`), and
let `r = 2 ^ (k + 1)`. Then the `k`-player function `gipMod2 q r k` (with per-player input length
`r * ⌈log₂ q⌉ ≤ r * m ≤ n` bits) has public-coin randomized NOF communication complexity (at error
`1 / 3`) at least `m - 3` (and at least `n / 2 ^ (k + 2)`). -/
theorem gipMod2_randomized_nof_lower_bound {n k q : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k)
    (hk_ub : (k : ℝ) ≤ Real.logb 2 (n : ℝ) - 5 * Real.logb 2 (Real.logb 2 (n : ℝ)))
    [Fact (Nat.Prime q)] (hq_lo : 2 ^ (n / 2 ^ (k + 1) - 1) ≤ q)
    (hq_hi : q < 2 ^ (n / 2 ^ (k + 1))) :
    2 ^ (k + 1) * Nat.clog 2 q ≤ n ∧
      ((n / 2 ^ (k + 1) - 3 : ℕ) : ℕ∞) ≤
        NOF.PublicCoin.ecomplexityFun (1 / 3) (gipMod2 q (2 ^ (k + 1)) k) ∧
      ((n / 2 ^ (k + 2) : ℕ) : ℕ∞) ≤
        NOF.PublicCoin.ecomplexityFun (1 / 3) (gipMod2 q (2 ^ (k + 1)) k) := by
  have ⟨hm12, hkq2_pow⟩ := param_ineq_of_log_bound hn hk hk_ub
  have hkq2 : (k - 1) ^ 2 ≤ q := hkq2_pow.trans hq_lo
  have hq_odd : q % 2 = 1 := by
    have hq_ge4 : 4 ≤ q := by
      have h1 : 4 ≤ 2 ^ (n / 2 ^ (k + 1) - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (n / 2 ^ (k + 1) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hne2 : q ≠ 2 := by omega
    have := (Fact.out : Nat.Prime q).eq_two_or_odd.resolve_left hne2
    omega
  have hlog_q : n / 2 ^ (k + 1) - 1 ≤ Nat.log 2 q :=
    Nat.le_log_of_pow_le (by norm_num) hq_lo
  have hbound : ((n / 2 ^ (k + 1) - 3 : ℕ) : ℕ∞) ≤
      NOF.PublicCoin.ecomplexityFun (1 / 3) (gipMod2 q (2 ^ (k + 1)) k) := by
    change _ ≤ NOF.PublicCoin.ecomplexity _ _ _
    rw [NOF.PublicCoin.le_ecomplexity_iff]
    intro μ hμ
    by_cases htop : μ.depth = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hc]
      have hle : NOF.PublicCoin.ecomplexityFun (1 / 3) (gipMod2 q (2 ^ (k + 1)) k) ≤ c :=
        (NOF.PublicCoin.ecomplexity_le_depth hμ).trans_eq hc.symm
      have ⟨_, hlogc⟩ := randomized_nof_gipMod2_lower_bound hq_odd hk le_rfl hkq2 hle
      exact_mod_cast (by omega : n / 2 ^ (k + 1) - 3 ≤ c)
  have hhalf : n / 2 ^ (k + 2) ≤ n / 2 ^ (k + 1) - 3 := by
    have hdiv2 : n / 2 ^ (k + 2) = (n / 2 ^ (k + 1)) / 2 := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ, Nat.div_div_eq_div_mul]
    omega
  have hbits : 2 ^ (k + 1) * Nat.clog 2 q ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow hq_hi.le)).trans (Nat.mul_div_le n (2 ^ (k + 1)))
  refine ⟨hbits, hbound, ?_⟩
  exact le_trans (by exact_mod_cast hhalf) hbound


end CslibFrontier.Computability.Communication
