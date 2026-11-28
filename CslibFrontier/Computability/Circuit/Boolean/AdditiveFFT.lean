module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.FourRussians
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cantor Additive FFT Circuits over `TrinomialField`

This module constructs compact De Morgan Boolean circuits for forward multipoint evaluation and
inverse interpolation of degree-`< 2^b` polynomials over a `b`-dimensional `𝔽₂`-subspace of
`TrinomialField m` using Cantor's linearized vanishing polynomials.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.fftBasis`,
  `CslibFrontier.Computability.Circuit.Boolean.subspacePt`: standard `𝔽₂`-basis and subspace
  indexing inside `TrinomialField m`.
* `CslibFrontier.Computability.Circuit.Boolean.vanishPoly`: Cantor's recursive linearized
  vanishing polynomial `s_j(Z) = ∏_{v ∈ V_j} (Z - v)`.
* `CslibFrontier.Computability.Circuit.Boolean.polyOfVec`,
  `CslibFrontier.Computability.Circuit.Boolean.sparseDivStep`,
  `CslibFrontier.Computability.Circuit.Boolean.sparseDivLoop`: polynomial vector encoding and
  sparse division by `s_j`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.vanishPoly_eval_add`,
  `CslibFrontier.Computability.Circuit.Boolean.vanishPoly_eval_eq_zero_iff`,
  `CslibFrontier.Computability.Circuit.Boolean.vanishPoly_sparse`: algebraic properties and
  `2`-power sparsity of Cantor's vanishing polynomials.
* `CslibFrontier.Computability.Circuit.Boolean.synthesis_additiveFFT`: forward Cantor additive
  FFT circuit synthesis.
* `CslibFrontier.Computability.Circuit.Boolean.synthesis_invAdditiveFFT`: inverse Cantor additive
  FFT (interpolation) circuit synthesis.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Polynomial
open scoped BigOperators

/-! ### Cantor Linearized-Polynomial Additive FFT over `TrinomialField m` -/

section CantorFFT

variable {m b : ℕ} (hb : b ≤ 2 * 3 ^ m)

/-- The `j`-th standard `𝔽₂`-basis vector in `TrinomialField m` (`j < b`). -/
noncomputable def fftBasis (hb : b ≤ 2 * 3 ^ m) (j : Fin b) : TrinomialField m :=
  TrinomialField.basis m ⟨j.1, j.2.trans_le hb⟩

/-- Subspace point `∑_{i < j} v_i * e_i ∈ TrinomialField m` for `j ≤ b`. -/
noncomputable def subspacePt (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j ≤ b)
    (v : BitString j) : TrinomialField m :=
  ∑ i : Fin j, if v i then fftBasis hb ⟨i.1, i.2.trans_le hj⟩ else 0

/-- `subspacePt` is injective because `TrinomialField.basis m` is linearly independent. -/
theorem subspacePt_injective (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j ≤ b) :
    Function.Injective (subspacePt hb hj) := by
  intro v₁ v₂ heq
  have hbit (i : Fin j) : v₁ i = v₂ i := by
    have h1 := congrArg (fun z => TrinomialField.equivBits m z ⟨i.1,
      (i.2.trans_le hj).trans_le hb⟩) heq
    have heval (v : BitString j) :
        TrinomialField.equivBits m (subspacePt hb hj v) ⟨i.1, (i.2.trans_le hj).trans_le hb⟩ =
          v i := by
      simp only [subspacePt, map_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · cases hv : v i
        · simp [Bool.zero_eq_false]
        · simp [fftBasis, TrinomialField.equivBits_apply]; rfl
      · intro l _ hne
        cases hv : v l
        · simp [Bool.zero_eq_false]
        · simp only [↓reduceIte, fftBasis, TrinomialField.equivBits_apply, Module.Basis.repr_self]
          have hfin : (⟨l.1, (l.2.trans_le hj).trans_le hb⟩ : Fin (2 * 3 ^ m)) ≠
              ⟨i.1, (i.2.trans_le hj).trans_le hb⟩ := fun h => hne (Fin.ext (Fin.mk.inj h))
          simp [Finsupp.single_eq_of_ne hfin.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rwa [heval v₁, heval v₂] at h1
  exact funext hbit

/-- Cantor's vanishing polynomial `s_j(Z) = ∏_{v ∈ V_j} (Z - v)` over `TrinomialField m`, defined
recursively by `s_0(Z) = Z` and `s_{j+1}(Z) = s_j(Z)^2 + s_j(e_j) * s_j(Z)`. -/
noncomputable def vanishPoly (hb : b ≤ 2 * 3 ^ m) : (j : ℕ) → j ≤ b → (TrinomialField m)[X]
  | 0, _ => X
  | j + 1, hj =>
    let s := vanishPoly hb j (Nat.le_of_succ_le hj)
    let c := s.eval (fftBasis hb ⟨j, hj⟩)
    s * s + C c * s

/-- `vanishPoly` is `𝔽₂`-linear in its evaluation argument. -/
theorem vanishPoly_eval_add (hb : b ≤ 2 * 3 ^ m) :
    ∀ {j : ℕ} (hj : j ≤ b) (x y : TrinomialField m),
      (vanishPoly hb j hj).eval (x + y) =
        (vanishPoly hb j hj).eval x + (vanishPoly hb j hj).eval y
  | 0, _, x, y => by simp [vanishPoly]
  | j + 1, hj, x, y => by
    simp only [vanishPoly, eval_add, eval_mul, eval_C]
    rw [vanishPoly_eval_add hb (Nat.le_of_succ_le hj) x y]
    set a := (vanishPoly hb j (Nat.le_of_succ_le hj)).eval x
    set d := (vanishPoly hb j (Nat.le_of_succ_le hj)).eval y
    set c := (vanishPoly hb j (Nat.le_of_succ_le hj)).eval (fftBasis hb ⟨j, hj⟩)
    have h2 : (2 : TrinomialField m) = 0 := CharTwo.two_eq_zero
    linear_combination (a * d) * h2

/-- Roots of `vanishPoly hb j hj` are precisely the points of `V_j = range (subspacePt hb hj)`. -/
theorem vanishPoly_eval_eq_zero_iff (hb : b ≤ 2 * 3 ^ m) :
    ∀ {j : ℕ} (hj : j ≤ b) (x : TrinomialField m),
      (vanishPoly hb j hj).eval x = 0 ↔ ∃ v : BitString j, subspacePt hb hj v = x
  | 0, _, x => by
    simp only [vanishPoly, eval_X]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, by simp [subspacePt]⟩
    · rintro ⟨_, rfl⟩; simp [subspacePt]
  | j + 1, hj, x => by
    have hj' := Nat.le_of_succ_le hj
    set s := vanishPoly hb j hj'
    set e_j := fftBasis hb ⟨j, hj⟩
    have heval : (vanishPoly hb (j + 1) hj).eval x =
        s.eval x * (s.eval x + s.eval e_j) := by
      simp only [vanishPoly, s, e_j, eval_add, eval_mul, eval_C]
      ring
    rw [heval, mul_eq_zero]
    constructor
    · rintro (h0 | h1)
      · obtain ⟨v, rfl⟩ := (vanishPoly_eval_eq_zero_iff hb hj' x).mp h0
        refine ⟨Fin.snoc v false, ?_⟩
        simp only [subspacePt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_castSucc]
      · have hadd : s.eval (x + e_j) = 0 := by
          rw [vanishPoly_eval_add hb hj' x e_j, h1]
        obtain ⟨v, hv⟩ := (vanishPoly_eval_eq_zero_iff hb hj' (x + e_j)).mp hadd
        refine ⟨Fin.snoc v true, ?_⟩
        have hx : x = subspacePt hb hj' v + e_j := by
          rw [hv, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hx]
        simp only [subspacePt, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          ↓reduceIte, e_j, Fin.val_castSucc, Fin.val_last]
    · rintro ⟨v, rfl⟩
      have hsplit : subspacePt hb hj v =
          subspacePt hb hj' (Fin.init v) + (if v (Fin.last j) then e_j else 0) := by
        simp only [subspacePt, Fin.sum_univ_castSucc, Fin.init, e_j, Fin.val_castSucc, Fin.val_last]
        rfl
      rw [hsplit, vanishPoly_eval_add hb hj']
      have h0 : s.eval (subspacePt hb hj' (Fin.init v)) = 0 :=
        (vanishPoly_eval_eq_zero_iff hb hj' _).mpr ⟨Fin.init v, rfl⟩
      rw [h0, zero_add]
      cases v (Fin.last j)
      · left
        have hzero : s.eval 0 = 0 :=
          (vanishPoly_eval_eq_zero_iff hb hj' 0).mpr ⟨fun _ => false, by simp [subspacePt]⟩
        simpa using hzero
      · right
        exact CharTwo.add_self_eq_zero _

/-- `s_j(e_j) ≠ 0` since `e_j ∉ V_j`. -/
theorem vanishPoly_eval_basis_ne_zero (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j + 1 ≤ b) :
    (vanishPoly hb j (Nat.le_of_succ_le hj)).eval (fftBasis hb ⟨j, hj⟩) ≠ 0 := by
  intro h0
  obtain ⟨v, hv⟩ := (vanishPoly_eval_eq_zero_iff hb (Nat.le_of_succ_le hj) _).mp h0
  have hj_lt : j < 2 * 3 ^ m := by omega
  have hbit := congrArg (fun z => TrinomialField.equivBits m z ⟨j, hj_lt⟩) hv
  have hL : TrinomialField.equivBits m (subspacePt hb (Nat.le_of_succ_le hj) v)
      ⟨j, hj_lt⟩ = false := by
    simp only [subspacePt, map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_zero]
    · rfl
    · intro i _
      cases v i
      · simp [Bool.zero_eq_false]
      · simp only [↓reduceIte, fftBasis, TrinomialField.equivBits_apply, Module.Basis.repr_self]
        rw [Finsupp.single_eq_of_ne (by intro h; have := Fin.mk.inj h; omega)]
        simp [Bool.zero_eq_false]
  have hR : TrinomialField.equivBits m (fftBasis hb ⟨j, hj⟩) ⟨j, hj_lt⟩ = true := by
    simp [fftBasis, TrinomialField.equivBits_apply]; rfl
  rw [hL, hR] at hbit
  exact Bool.false_ne_true hbit

/-- Sparsity and degree of `vanishPoly hb j hj`: it is a linear combination of `X^(2^i)` for
`i ≤ j`, with leading coefficient `1` at `X^(2^j)`. -/
theorem vanishPoly_sparse (hb : b ≤ 2 * 3 ^ m) :
    ∀ {j : ℕ} (hj : j ≤ b),
      (vanishPoly hb j hj) =
        X ^ (2 ^ j) + ∑ i ∈ Finset.range j, C ((vanishPoly hb j hj).coeff (2 ^ i)) * X ^ (2 ^ i)
  | 0, _ => by simp [vanishPoly]
  | j + 1, hj => by
    have hj' := Nat.le_of_succ_le hj
    set s := vanishPoly hb j hj'
    set c := s.eval (fftBasis hb ⟨j, hj⟩)
    have ih : s = X ^ (2 ^ j) + ∑ i ∈ Finset.range j, C (s.coeff (2 ^ i)) * X ^ (2 ^ i) :=
      vanishPoly_sparse hb hj'
    -- In characteristic 2, `(∑ f_i)^2 = ∑ f_i^2`, so `s^2` is supported on `{2^1, ..., 2^{j+1}}`.
    have hs2 : s * s =
        X ^ (2 ^ (j + 1)) +
          ∑ i ∈ Finset.range j, C ((s.coeff (2 ^ i)) ^ 2) * X ^ (2 ^ (i + 1)) := by
      have hsq (p q : (TrinomialField m)[X]) : (p + q) * (p + q) = p * p + q * q := by
        linear_combination (p * q) * CharTwo.two_eq_zero (R := (TrinomialField m)[X])
      have hsq_sum : ∀ (S : Finset ℕ) (f : ℕ → (TrinomialField m)[X]),
          (∑ i ∈ S, f i) * (∑ i ∈ S, f i) = ∑ i ∈ S, f i * f i := by
        intro S f
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ihS =>
          rw [Finset.sum_insert ha, hsq, ihS, Finset.sum_insert ha]
      conv_lhs => rw [ih]
      rw [hsq, hsq_sum]
      congr 1
      · rw [← pow_add, pow_succ, mul_two]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [show C (s.coeff (2 ^ i)) * X ^ (2 ^ i) * (C (s.coeff (2 ^ i)) * X ^ (2 ^ i)) =
          C (s.coeff (2 ^ i) ^ 2) * X ^ (2 ^ i + 2 ^ i) by
            rw [sq, map_mul, pow_add]; ring]
        rw [← two_mul, ← pow_succ']
    have hcs : C c * s =
        C c * X ^ (2 ^ j) + ∑ i ∈ Finset.range j, C (c * s.coeff (2 ^ i)) * X ^ (2 ^ i) := by
      conv_lhs => rw [ih]
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← C_mul]
    -- Thus `s * s + C c * s` is supported only on `{2^0, ..., 2^{j+1}}` with coeff `1` at
    -- `2^{j+1}`.
    have hsupp : ∀ d : ℕ, (vanishPoly hb (j + 1) hj).coeff d ≠ 0 →
        d = 2 ^ (j + 1) ∨ ∃ i ∈ Finset.range (j + 1), d = 2 ^ i := by
      intro d hd
      change (s * s + C c * s).coeff d ≠ 0 at hd
      rw [hs2, hcs] at hd
      simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hd
      by_cases htop : d = 2 ^ (j + 1)
      · exact Or.inl htop
      · right
        by_contra hnone
        push Not at hnone
        apply hd
        have h1 : (if d = 2 ^ (j + 1) then (1 : TrinomialField m) else 0) = 0 := by simp [htop]
        have h2 : ∑ i ∈ Finset.range j,
            s.coeff (2 ^ i) ^ 2 * (if d = 2 ^ (i + 1) then (1 : TrinomialField m) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi_lt := Finset.mem_range.mp hi
            have hne := hnone (i + 1) (Finset.mem_range.mpr (by omega))
            simp [hne]
        have h3 : c * (if d = 2 ^ j then (1 : TrinomialField m) else 0) = 0 := by
          have hne := hnone j (Finset.mem_range.mpr (Nat.lt_succ_self j))
          simp [hne]
        have h4 : ∑ i ∈ Finset.range j,
            c * s.coeff (2 ^ i) * (if d = 2 ^ i then (1 : TrinomialField m) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hne := hnone i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
            simp [hne]
        rw [h1, h2, h3, h4, add_zero, add_zero]
    have hlead : (vanishPoly hb (j + 1) hj).coeff (2 ^ (j + 1)) = 1 := by
      change (s * s + C c * s).coeff (2 ^ (j + 1)) = 1
      rw [hs2, hcs]
      simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, ↓reduceIte]
      have hlt_pow (a b' : ℕ) (h : a < b') : 2 ^ a ≠ 2 ^ b' :=
        (Nat.pow_lt_pow_right one_lt_two h).ne
      have h2 : ∑ i ∈ Finset.range j,
          s.coeff (2 ^ i) ^ 2 * (if 2 ^ (j + 1) = 2 ^ (i + 1) then (1 : TrinomialField m) else 0) =
            0 :=
        Finset.sum_eq_zero fun i hi => by
          have : i + 1 < j + 1 := by have := Finset.mem_range.mp hi; omega
          simp [(hlt_pow _ _ this).symm]
      have h3 : (if 2 ^ (j + 1) = 2 ^ j then (1 : TrinomialField m) else 0) = 0 := by
        simp [(hlt_pow j (j + 1) (Nat.lt_succ_self j)).symm]
      have h4 : ∑ i ∈ Finset.range j,
          c * s.coeff (2 ^ i) * (if 2 ^ (j + 1) = 2 ^ i then (1 : TrinomialField m) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : i < j + 1 := by have := Finset.mem_range.mp hi; omega
          simp [(hlt_pow _ _ this).symm]
      rw [h2, h3, h4, mul_zero, add_zero, add_zero, add_zero]
    ext d
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    by_cases htop : d = 2 ^ (j + 1)
    · subst htop
      rw [hlead, ite_eq_left rfl]
      have h0 : ∑ i ∈ Finset.range (j + 1),
          (vanishPoly hb (j + 1) hj).coeff (2 ^ i) *
            (if 2 ^ (j + 1) = 2 ^ i then (1 : TrinomialField m) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hlt : i < j + 1 := Finset.mem_range.mp hi
          simp [(Nat.pow_lt_pow_right one_lt_two hlt).ne']
      rw [h0, add_zero]
    · rw [ite_eq_right htop, zero_add]
      by_cases hex : ∃ i ∈ Finset.range (j + 1), d = 2 ^ i
      · obtain ⟨i, hi, rfl⟩ := hex
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hne
          have : 2 ^ i ≠ 2 ^ l := fun h => hne (Nat.pow_right_injective le_rfl h).symm
          simp [this]
        · intro h; exact (h hi).elim
      · push Not at hex
        have h0 : (vanishPoly hb (j + 1) hj).coeff d = 0 := by
          by_contra hne
          rcases hsupp d hne with rfl | ⟨i, hi, rfl⟩
          · exact htop rfl
          · exact hex i hi rfl
        rw [h0]
        symm
        exact Finset.sum_eq_zero fun i hi => by simp [hex i hi]

/-- Polynomial constructed from a coefficient vector `f : Fin L → K`. -/
noncomputable def polyOfVec {K : Type*} [Semiring K] {L : ℕ} (f : Fin L → K) : K[X] :=
  ∑ i : Fin L, C (f i) * X ^ (i : ℕ)

/-- Expansion of `polyOfVec` as a finite sum of monomials. -/
theorem polyOfVec_eq_sum {K : Type*} [Semiring K] {L : ℕ} (f : Fin L → K) :
    polyOfVec f = ∑ i : Fin L, C (f i) * X ^ (i : ℕ) := by rfl

/-- Sparse division by `vanishPoly hb j hj + C a` for degree `< 2^(j+1)` polynomials:
performs `2^j` elimination steps from highest degree down to `2^j`, returning quotient `q` and
remainder `r` of length `2^j` such that `polyOfVec f = polyOfVec q * (s_j + C a) + polyOfVec r`. -/
noncomputable def sparseDivStep (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j + 1 ≤ b)
    (a : TrinomialField m) (t : Fin (2 ^ j)) (cur : Fin (2 ^ (j + 1)) → TrinomialField m) :
    Fin (2 ^ (j + 1)) → TrinomialField m :=
  let s := vanishPoly hb j (Nat.le_of_succ_le hj)
  let coef := cur ⟨2 ^ j + t.1, by rw [pow_succ, mul_two]; omega⟩
  fun idx =>
    let base := if idx.1 = 2 ^ j + t.1 then 0 else cur idx
    let addA := if idx.1 = t.1 then coef * a else 0
    let addS := ∑ i ∈ Finset.range j,
      if idx.1 = t.1 + 2 ^ i then coef * s.coeff (2 ^ i) else 0
    base + addA + addS

/-- Running `sparseDivStep` for `t = 2^j - 1` down to `0` (`k` steps from top) eliminates the top
`k` coefficients while preserving the polynomial modulo `s_j + C a`. -/
noncomputable def sparseDivLoop (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j + 1 ≤ b)
    (a : TrinomialField m) :
    (steps : ℕ) → steps ≤ 2 ^ j →
    (Fin (2 ^ (j + 1)) → TrinomialField m) →
    (Fin (2 ^ j) → TrinomialField m) × (Fin (2 ^ (j + 1)) → TrinomialField m)
  | 0, _, f => (fun _ => 0, f)
  | steps + 1, hst, f =>
    let (q, cur) := sparseDivLoop hb hj a steps (Nat.le_of_succ_le hst) f
    let t : Fin (2 ^ j) := ⟨2 ^ j - 1 - steps, by omega⟩
    let coef := cur ⟨2 ^ j + t.1, by rw [pow_succ, mul_two]; omega⟩
    let q' := Function.update q t coef
    let cur' := sparseDivStep hb hj a t cur
    (q', cur')

private theorem polyOfVec_sparseDivStep (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j + 1 ≤ b)
    (a : TrinomialField m) (t : Fin (2 ^ j)) (cur : Fin (2 ^ (j + 1)) → TrinomialField m) :
    let s := vanishPoly hb j (Nat.le_of_succ_le hj)
    let coef := cur ⟨2 ^ j + t.1, by rw [pow_succ, mul_two]; omega⟩
    polyOfVec (sparseDivStep hb hj a t cur) =
      polyOfVec cur + C coef * X ^ t.1 * (s + C a) := by
  intro s coef
  -- Show both sides have identical coefficients in `TrinomialField m[X]`.
  have hs : s = X ^ (2 ^ j) + ∑ i ∈ Finset.range j, C (s.coeff (2 ^ i)) * X ^ (2 ^ i) :=
    vanishPoly_sparse hb (Nat.le_of_succ_le hj)
  have hbound : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, mul_two]
  ext d
  simp only [polyOfVec, sparseDivStep, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hd : d < 2 ^ (j + 1)
  · have hL : ∑ idx : Fin (2 ^ (j + 1)),
        ((if idx.1 = 2 ^ j + t.1 then 0 else cur idx) +
          (if idx.1 = t.1 then coef * a else 0) +
          ∑ i ∈ Finset.range j, if idx.1 = t.1 + 2 ^ i then coef * s.coeff (2 ^ i) else 0) *
        (if d = idx.1 then (1 : TrinomialField m) else 0) =
        (if d = 2 ^ j + t.1 then 0 else cur ⟨d, hd⟩) +
          (if d = t.1 then coef * a else 0) +
          ∑ i ∈ Finset.range j, if d = t.1 + 2 ^ i then coef * s.coeff (2 ^ i) else 0 := by
      rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro idx _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcur : ∑ idx : Fin (2 ^ (j + 1)),
        cur idx * (if d = idx.1 then (1 : TrinomialField m) else 0) = cur ⟨d, hd⟩ := by
      rw [Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro idx _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hrhs : (C coef * X ^ t.1 * (s + C a)).coeff d =
        (if d = 2 ^ j + t.1 then coef else 0) +
        (if d = t.1 then coef * a else 0) +
        ∑ i ∈ Finset.range j, if d = t.1 + 2 ^ i then coef * s.coeff (2 ^ i) else 0 := by
      conv_lhs => rw [hs]
      rw [mul_add, mul_add, mul_assoc (C coef), ← pow_add, add_comm t.1 (2 ^ j),
        Finset.mul_sum]
      simp only [coeff_add, finsetSum_coeff]
      have hterm1 : (C coef * X ^ (2 ^ j + t.1)).coeff d =
          if d = 2 ^ j + t.1 then coef else 0 := by
        rw [coeff_C_mul, coeff_X_pow]; simp
      have hterm2 : (C coef * X ^ t.1 * C a).coeff d = if d = t.1 then coef * a else 0 := by
        rw [mul_right_comm, ← C_mul, coeff_C_mul, coeff_X_pow]; simp
      have hterm3 : ∑ i ∈ Finset.range j,
        (C coef * X ^ t.1 * (C (s.coeff (2 ^ i)) * X ^ (2 ^ i))).coeff d =
          ∑ i ∈ Finset.range j, if d = t.1 + 2 ^ i then coef * s.coeff (2 ^ i) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show C coef * X ^ t.1 * (C (s.coeff (2 ^ i)) * X ^ (2 ^ i)) =
          (C coef * C (s.coeff (2 ^ i))) * (X ^ t.1 * X ^ (2 ^ i)) by ring,
          ← C_mul, ← pow_add, coeff_C_mul, coeff_X_pow]
        simp
      rw [hterm1, hterm2, hterm3]
      ring
    rw [hL, hcur, hrhs]
    by_cases hdt : d = 2 ^ j + t.1
    · subst hdt
      have hself : cur ⟨2 ^ j + t.1, hd⟩ + coef = 0 := CharTwo.add_self_eq_zero _
      simp only [↓reduceIte, zero_add]
      linear_combination -hself
    · simp only [hdt, ↓reduceIte, zero_add]
      ring
  · -- For `d ≥ 2^(j+1)`, all terms vanish.
    have hL (f0 : Fin (2 ^ (j + 1)) → TrinomialField m) :
        ∑ idx : Fin (2 ^ (j + 1)), f0 idx * (if d = idx.1 then (1 : TrinomialField m) else 0) = 0 :=
      Finset.sum_eq_zero fun idx _ => by simp [show d ≠ idx.1 by omega]
    have hrhs : (C coef * X ^ t.1 * (s + C a)).coeff d = 0 := by
      conv_lhs => rw [hs]
      rw [mul_add, mul_add, mul_assoc (C coef), ← pow_add, add_comm t.1 (2 ^ j), Finset.mul_sum]
      simp only [coeff_add, finsetSum_coeff]
      have h1 : (C coef * X ^ (2 ^ j + t.1)).coeff d = 0 := by
        simp [coeff_C_mul, coeff_X_pow, show d ≠ 2 ^ j + t.1 by omega]
      have h2 : (C coef * X ^ t.1 * C a).coeff d = 0 := by
        rw [mul_right_comm, ← C_mul, coeff_C_mul, coeff_X_pow]
        simp [show d ≠ t.1 by omega]
      have h3 : ∑ i ∈ Finset.range j,
        (C coef * X ^ t.1 * (C (s.coeff (2 ^ i)) * X ^ (2 ^ i))).coeff d = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right one_lt_two (Finset.mem_range.mp hi)
          rw [show C coef * X ^ t.1 * (C (s.coeff (2 ^ i)) * X ^ (2 ^ i)) =
            (C coef * C (s.coeff (2 ^ i))) * (X ^ t.1 * X ^ (2 ^ i)) by ring,
            ← C_mul, ← pow_add, coeff_C_mul, coeff_X_pow]
          simp [show d ≠ t.1 + 2 ^ i by omega]
      rw [h1, h2, h3, add_zero, add_zero]
    rw [hL, hL, hrhs, zero_add]

private theorem sparseDivLoop_spec (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j + 1 ≤ b)
    (a : TrinomialField m) (f : Fin (2 ^ (j + 1)) → TrinomialField m) :
    ∀ (steps : ℕ) (hst : steps ≤ 2 ^ j),
      let res := sparseDivLoop hb hj a steps hst f
      polyOfVec f = polyOfVec res.1 * (vanishPoly hb j (Nat.le_of_succ_le hj) + C a) +
        polyOfVec res.2 ∧
      ∀ idx : Fin (2 ^ (j + 1)), 2 ^ (j + 1) - steps ≤ idx.1 → res.2 idx = 0 := by
  intro steps
  induction steps with
  | zero =>
    intro hst
    refine ⟨?_, fun idx hidx => by omega⟩
    simp [sparseDivLoop, polyOfVec]
  | succ steps ih =>
    intro hst
    obtain ⟨hpoly, hzero⟩ := ih (Nat.le_of_succ_le hst)
    set res := sparseDivLoop hb hj a steps (Nat.le_of_succ_le hst) f
    set t : Fin (2 ^ j) := ⟨2 ^ j - 1 - steps, by omega⟩
    set coef := res.2 ⟨2 ^ j + t.1, by rw [pow_succ, mul_two]; omega⟩
    set s := vanishPoly hb j (Nat.le_of_succ_le hj)
    have hq_t : res.1 t = 0 := by
      -- Prove inductively that `res.1` is zero at indices `< 2^j - steps`.
      have hq_zero : ∀ (k : ℕ) (hk : k ≤ 2 ^ j) (u : Fin (2 ^ j)),
          u.1 < 2 ^ j - k → (sparseDivLoop hb hj a k hk f).1 u = 0 := by
        intro k
        induction k with
        | zero => intro _ _ _; rfl
        | succ k ihk =>
          intro hk u hu
          simp only [sparseDivLoop]
          rw [Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
          exact ihk (Nat.le_of_succ_le hk) u (by omega)
      exact hq_zero steps (Nat.le_of_succ_le hst) t (by dsimp only [t]; omega)
    have hstep := polyOfVec_sparseDivStep hb hj a t res.2
    have hupd : polyOfVec (Function.update res.1 t coef) = polyOfVec res.1 + C coef * X ^ t.1 := by
      unfold polyOfVec
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
        ← Finset.add_sum_erase _ (fun i : Fin (2 ^ j) => C (res.1 i) * X ^ (i : ℕ))
          (Finset.mem_univ t)]
      simp only [Function.update_self, hq_t, map_zero, zero_mul, zero_add]
      have hrest :
          ∑ i ∈ Finset.univ.erase t, C (Function.update res.1 t coef i) * X ^ (i : ℕ) =
          ∑ i ∈ Finset.univ.erase t, C (res.1 i) * X ^ (i : ℕ) :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hrest, add_comm]
    refine ⟨?_, ?_⟩
    · change polyOfVec f = polyOfVec (Function.update res.1 t coef) * (s + C a) +
        polyOfVec (sparseDivStep hb hj a t res.2)
      rw [hupd, hstep, add_mul, hpoly]
      have h2 : (2 : (TrinomialField m)[X]) = 0 := CharTwo.two_eq_zero
      linear_combination -(C coef * X ^ t.1 * (s + C a)) * h2
    · intro idx hidx
      change sparseDivStep hb hj a t res.2 idx = 0
      unfold sparseDivStep
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
      have hgt_t : t.1 < idx.1 := by dsimp only [t]; omega
      have h1 : (if idx.1 = 2 ^ j + t.1 then (0 : TrinomialField m) else res.2 idx) = 0 := by
        by_cases heq : idx.1 = 2 ^ j + t.1
        · simp [heq]
        · rw [ite_eq_right heq]
          exact hzero idx (by dsimp only [t] at hidx heq; omega)
      have h2 : (if idx.1 = t.1 then coef * a else 0) = 0 := by simp [hgt_t.ne']
      have h3 : ∑ i ∈ Finset.range j,
          (if idx.1 = t.1 + 2 ^ i then coef * s.coeff (2 ^ i) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hi_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right one_lt_two (Finset.mem_range.mp hi)
          have hne : idx.1 ≠ t.1 + 2 ^ i := by dsimp only [t] at hidx ⊢; omega
          simp [hne]
      change (if idx.1 = 2 ^ j + t.1 then (0 : TrinomialField m) else res.2 idx) +
          (if idx.1 = t.1 then coef * a else 0) +
          (∑ i ∈ Finset.range j, if idx.1 = t.1 + 2 ^ i then coef * s.coeff (2 ^ i) else 0) = 0
      rw [h1, h2, h3, zero_add, zero_add]

/-- Circuit synthesis for one `sparseDivStep`: costs at most
`(j + 1) * (2 * 3^m) * (4 * (2 * 3^m) + 5)`
De Morgan gates. -/
private theorem synthesis_sparseDivStep {N_in : ℕ} (hb : b ≤ 2 * 3 ^ m) {j : ℕ} (hj : j + 1 ≤ b)
    (a : TrinomialField m) (t : Fin (2 ^ j)) {s : Set (BooleanFunction N_in)}
    (cur : Fin (2 ^ (j + 1)) → BitString N_in → TrinomialField m)
    (hcur : ∀ idx, tfBitSet (cur idx) ⊆ s) :
    Synthesis Boolean.interpretation s
      (⋃ idx : Fin (2 ^ (j + 1)), tfBitSet fun x => sparseDivStep hb hj a t (fun u => cur u x) idx)
      ((j + 1) * (2 * 3 ^ m) * (4 * (2 * 3 ^ m) + 5) + 1) := by
  classical
  set b' := 2 * 3 ^ m
  set sPoly := vanishPoly hb j (Nat.le_of_succ_le hj)
  set topIdx : Fin (2 ^ (j + 1)) := ⟨2 ^ j + t.1, by rw [pow_succ, mul_two]; omega⟩
  let coefFn : BitString N_in → TrinomialField m := cur topIdx
  -- Synthesize `0` constant, `coefFn * a`, and `coefFn * sPoly.coeff (2^i)` for `i < j`.
  have hconst0 :
      Synthesis Boolean.interpretation s (tfBitSet fun _ => (0 : TrinomialField m)) 1 := by
    have h := Synthesis.const (n := N_in) (s := s) false
    refine h.mono Set.Subset.rfl ?_ le_rfl
    rintro _ hf
    obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hf
    rw [Set.mem_singleton_iff]
    funext x
    simp [tfBit_apply, Bool.zero_eq_false]
  have hmulA : Synthesis Boolean.interpretation s (tfBitSet fun x => coefFn x * a)
      (b' * (4 * b' + 1)) := by
    simpa only [mul_comm (coefFn _)] using
      synthesis_trinomial_constMul a coefFn (hcur topIdx)
  have hmulS : Synthesis Boolean.interpretation s
      (⋃ i : Fin j, tfBitSet fun x => coefFn x * sPoly.coeff (2 ^ i.1))
      (j * (b' * (4 * b' + 1))) := by
    have h := Synthesis.iUnion (fun i : Fin j => tfBitSet fun x => coefFn x * sPoly.coeff (2 ^ i.1))
      (fun _ => b' * (4 * b' + 1)) fun i => by
      simpa only [mul_comm (coefFn _)] using
        synthesis_trinomial_constMul (sPoly.coeff (2 ^ i.1)) coefFn (hcur topIdx)
    simpa using h
  -- Now update the `≤ j + 1` touched indices `t.1` and `t.1 + 2^i` (`i < j`); all other indices
  -- are either `0` (at `topIdx`) or unchanged `cur idx` (already in `s`!).
  -- Note `t.1` and `t.1 + 2^i` (`i < j`) are pairwise distinct and all `< 2^j + t.1`!
  have hpre := (hconst0.union hmulA).union hmulS
  set s1 := s ∪ (({f | f ∈ tfBitSet fun _ => (0 : TrinomialField m)} ∪
      tfBitSet fun x => coefFn x * a) ∪
      ⋃ i : Fin j, tfBitSet fun x => coefFn x * sPoly.coeff (2 ^ i.1))
  -- For each `idx`, `sparseDivStep` adds at most ONE term from `{a}` or `{s.coeff (2^i)}` to `cur
  -- idx`!
  have haddA : Synthesis Boolean.interpretation s1
      (tfBitSet fun x => cur ⟨t.1, by rw [pow_succ, mul_two]; omega⟩ x + coefFn x * a) (4 * b') :=
    synthesis_trinomial_add _ _ (fun _ h => Or.inl (hcur _ h))
      (fun _ h => Or.inr (Or.inl (Or.inr h)))
  have haddS : Synthesis Boolean.interpretation s1
      (⋃ i : Fin j, tfBitSet fun x =>
        cur ⟨t.1 + 2 ^ i.1, by
          have : 2 ^ i.1 < 2 ^ j := Nat.pow_lt_pow_right one_lt_two i.2
          rw [pow_succ, mul_two]; omega⟩ x + coefFn x * sPoly.coeff (2 ^ i.1))
      (j * (4 * b')) := by
    have h := Synthesis.iUnion
      (fun i : Fin j => tfBitSet fun x =>
        cur ⟨t.1 + 2 ^ i.1, by
          have : 2 ^ i.1 < 2 ^ j := Nat.pow_lt_pow_right one_lt_two i.2
          rw [pow_succ, mul_two]; omega⟩ x + coefFn x * sPoly.coeff (2 ^ i.1))
      (fun _ => 4 * b') fun i =>
      synthesis_trinomial_add (s := s1) _ _ (fun _ h => Or.inl (hcur _ h))
        (fun _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)))
    simpa using h
  have hkeep : Synthesis Boolean.interpretation s s 0 := Synthesis.of_subset Set.Subset.rfl
  have htot := hkeep.union (hpre.comp (haddA.union haddS))
  refine htot.mono Set.Subset.rfl ?_ ?_
  · rintro f hf
    obtain ⟨idx, hf⟩ := Set.mem_iUnion.mp hf
    by_cases htop : idx.1 = 2 ^ j + t.1
    · refine Or.inr (Or.inl (Or.inl (Or.inl ?_)))
      obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hf
      refine mem_tfBitSet.mpr ⟨r, funext fun x => ?_⟩
      simp only [tfBit_apply, sparseDivStep, htop, ↓reduceIte, zero_add]
      have h0 : ∑ i ∈ Finset.range j,
          (if 2 ^ j + t.1 = t.1 + 2 ^ i then coefFn x * sPoly.coeff (2 ^ i) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right one_lt_two (Finset.mem_range.mp hi)
          simp [show 2 ^ j + t.1 ≠ t.1 + 2 ^ i by omega]
      simp [h0, coefFn, topIdx, sPoly]
    · by_cases ht_eq : idx.1 = t.1
      · refine Or.inr (Or.inr (Or.inl ?_))
        have hidx_eq : idx = ⟨t.1, by rw [pow_succ, mul_two]; omega⟩ := Fin.ext ht_eq
        rw [hidx_eq] at hf
        obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hf
        refine mem_tfBitSet.mpr ⟨r, funext fun x => ?_⟩
        have hne_top : t.1 ≠ 2 ^ j + t.1 := by omega
        simp only [tfBit_apply, sparseDivStep, hne_top, ↓reduceIte]
        have h0 : ∑ i ∈ Finset.range j,
            (if t.1 = t.1 + 2 ^ i then coefFn x * sPoly.coeff (2 ^ i) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have : 0 < 2 ^ i := Nat.two_pow_pos i
            simp
        symm
        change TrinomialField.equivBits m
          (cur ⟨t.1, _⟩ x + coefFn x * a +
            ∑ i ∈ Finset.range j,
              if t.1 = t.1 + 2 ^ i then coefFn x * sPoly.coeff (2 ^ i) else 0) r =
          TrinomialField.equivBits m (cur ⟨t.1, _⟩ x + coefFn x * a) r
        rw [h0, add_zero]
      · by_cases hex : ∃ i : Fin j, idx.1 = t.1 + 2 ^ i.1
        · obtain ⟨i₀, hi₀⟩ := hex
          refine Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i₀, ?_⟩)))
          have hi₀_lt : 2 ^ i₀.1 < 2 ^ j := Nat.pow_lt_pow_right one_lt_two i₀.2
          have hidx_eq : idx = ⟨t.1 + 2 ^ i₀.1, by rw [pow_succ, mul_two]; omega⟩ := Fin.ext hi₀
          rw [hidx_eq] at hf
          obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hf
          refine mem_tfBitSet.mpr ⟨r, funext fun x => ?_⟩
          have hne_top : t.1 + 2 ^ i₀.1 ≠ 2 ^ j + t.1 := by omega
          have hne_t : t.1 + 2 ^ i₀.1 ≠ t.1 := by have := Nat.two_pow_pos i₀.1; omega
          simp only [tfBit_apply, sparseDivStep, hne_top, hne_t, ↓reduceIte, add_zero]
          have hsum_single : ∑ i ∈ Finset.range j,
              (if t.1 + 2 ^ i₀.1 = t.1 + 2 ^ i then coefFn x * sPoly.coeff (2 ^ i) else 0) =
              coefFn x * sPoly.coeff (2 ^ i₀.1) := by
            rw [Finset.sum_eq_single i₀.1]
            · simp
            · intro i _ hne
              have : 2 ^ i₀.1 ≠ 2 ^ i := fun h => hne (Nat.pow_right_injective le_rfl h).symm
              simp [this]
            · intro h; exact (h (Finset.mem_range.mpr i₀.2)).elim
          symm
          change TrinomialField.equivBits m
            (cur ⟨t.1 + 2 ^ i₀.1, _⟩ x +
              ∑ i ∈ Finset.range j,
                if t.1 + 2 ^ i₀.1 = t.1 + 2 ^ i then coefFn x * sPoly.coeff (2 ^ i) else 0) r =
            TrinomialField.equivBits m
              (cur ⟨t.1 + 2 ^ i₀.1, _⟩ x + coefFn x * sPoly.coeff (2 ^ i₀.1)) r
          rw [hsum_single]
        · push Not at hex
          refine Or.inl ?_
          obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hf
          have heq : tfBit (fun x => sparseDivStep hb hj a t (fun u => cur u x) idx) r =
              tfBit (cur idx) r := by
            funext x
            simp only [tfBit_apply, sparseDivStep, htop, ht_eq, ↓reduceIte, add_zero]
            have h0 : ∑ i ∈ Finset.range j,
                (if idx.1 = t.1 + 2 ^ i then coefFn x * sPoly.coeff (2 ^ i) else 0) = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hne := hex ⟨i, Finset.mem_range.mp hi⟩
                simp [hne]
            simp [h0, coefFn, topIdx, sPoly]
          rw [heq]
          exact hcur idx (mem_tfBitSet.mpr ⟨r, rfl⟩)
  · ring_nf; omega

/-- **Forward Cantor Additive FFT** (`synthesis_additiveFFT`): for any `j ≤ b`, shift `a`, and
polynomial `f : Fin (2^j) → BitString N_in → TrinomialField m` whose coefficients are available in
`s`, the evaluations `(polyOfVec (f · x)).eval (a + subspacePt hb hj v)` for all `v : BitString j`
can be synthesized in at most
`j * (j + 2) * 2 ^ j * (2 * 3 ^ m) * (4 * (2 * 3 ^ m) + 5) + j * 2 ^ j`
De Morgan gates. -/
theorem synthesis_additiveFFT {N_in : ℕ} (hb : b ≤ 2 * 3 ^ m) :
    ∀ {j : ℕ} (hj : j ≤ b) (a : TrinomialField m) {s : Set (BooleanFunction N_in)}
      (f : Fin (2 ^ j) → BitString N_in → TrinomialField m),
      (∀ i, tfBitSet (f i) ⊆ s) →
      Synthesis Boolean.interpretation s
        (⋃ v : BitString j, tfBitSet fun x =>
          (polyOfVec fun i => f i x).eval (a + subspacePt hb hj v))
        (j * (j + 2) * 2 ^ j * ((2 * 3 ^ m) * (4 * (2 * 3 ^ m) + 5) + 1)) := by
  intro j
  induction j with
  | zero =>
    intro hj a s f hf
    have hsub : (⋃ v : BitString 0, tfBitSet fun x =>
        (polyOfVec fun i => f i x).eval (a + subspacePt hb hj v)) ⊆ s := by
      rintro g hg
      obtain ⟨v, hg⟩ := Set.mem_iUnion.mp hg
      have heval : (fun x => (polyOfVec fun i => f i x).eval (a + subspacePt hb hj v)) = f 0 := by
        funext x
        simp [polyOfVec]
      rw [heval] at hg
      exact hf 0 hg
    simpa using Synthesis.of_subset hsub
  | succ j ih =>
    intro hj a s f hf
    set b' := 2 * 3 ^ m
    set Kcost := b' * (4 * b' + 5) + 1
    set hj' := Nat.le_of_succ_le hj
    set s_j := vanishPoly hb j hj'
    set c_a := s_j.eval a
    set c_e := s_j.eval (fftBasis hb ⟨j, hj⟩)
    -- Step 1: Run `sparseDivLoop` for `2^j` steps to get `q, r0 : Fin (2^j) → K`.
    have hloop : ∀ (steps : ℕ) (hst : steps ≤ 2 ^ j),
        Synthesis Boolean.interpretation s
          ((⋃ u : Fin (2 ^ j),
            tfBitSet fun x => (sparseDivLoop hb hj c_a steps hst (fun i => f i x)).1 u) ∪
           (⋃ idx : Fin (2 ^ (j +
             1)), tfBitSet fun x => (sparseDivLoop hb hj c_a steps hst (fun i => f i x)).2 idx))
          (steps * ((j + 1) * Kcost) + 1) := by
      intro steps
      induction steps with
      | zero =>
        intro hst
        have h0 :
            Synthesis Boolean.interpretation s (tfBitSet fun _ => (0 : TrinomialField m)) 1 := by
          refine (Synthesis.const false).mono Set.Subset.rfl ?_ le_rfl
          rintro _ hf0
          obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hf0
          rw [Set.mem_singleton_iff]
          funext x; simp [tfBit_apply, Bool.zero_eq_false]
        have hf_sub : (⋃ idx : Fin (2 ^ (j + 1)), tfBitSet (f idx)) ⊆ s := by
          rintro g hg; obtain ⟨idx, h⟩ := Set.mem_iUnion.mp hg; exact hf idx h
        refine (h0.union (Synthesis.of_subset hf_sub)).mono Set.Subset.rfl ?_ (by simp)
        rintro g (hg | hg)
        · obtain ⟨u, h⟩ := Set.mem_iUnion.mp hg
          exact Or.inl h
        · exact Or.inr hg
      | succ steps ihs =>
        intro hst
        have hprev := ihs (Nat.le_of_succ_le hst)
        set t : Fin (2 ^ j) := ⟨2 ^ j - 1 - steps, by omega⟩
        set prevQ := fun u x =>
          (sparseDivLoop hb hj c_a steps (Nat.le_of_succ_le hst) (fun i => f i x)).1 u
        set prevCur := fun idx x =>
          (sparseDivLoop hb hj c_a steps (Nat.le_of_succ_le hst) (fun i => f i x)).2 idx
        have hstep := synthesis_sparseDivStep hb hj c_a t
          (s := s ∪ ((⋃ u : Fin (2 ^ j), tfBitSet (prevQ u)) ∪
            ⋃ idx : Fin (2 ^ (j + 1)), tfBitSet (prevCur idx)))
          prevCur (fun idx _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨idx, h⟩)))
        have hcomb := hprev.comp hstep
        refine hcomb.mono Set.Subset.rfl ?_ ?_
        · rintro g (hg | hg)
          · obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hg
            by_cases hut : u = t
            · subst hut
              have hup : (fun x => (sparseDivLoop hb hj c_a (steps + 1) hst
                  (fun i => f i x)).1 t) =
                  prevCur ⟨2 ^ j + t.1, by rw [pow_succ, mul_two]; omega⟩ := by
                funext x
                simp [sparseDivLoop, prevCur, t, Function.update_self]
              rw [hup] at hu
              exact Or.inl (Or.inr (Set.mem_iUnion.mpr
                ⟨⟨2 ^ j + t.1, by rw [pow_succ, mul_two]; omega⟩, hu⟩))
            · have hup : (fun x => (sparseDivLoop hb hj c_a (steps + 1) hst
                  (fun i => f i x)).1 u) = prevQ u := by
                funext x
                simp [sparseDivLoop, prevQ, Function.update_of_ne hut, t]
              rw [hup] at hu
              exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨u, hu⟩))
          · exact Or.inr hg
        · have hle : (j + 1) * b' * (4 * b' + 5) + 1 ≤ (j + 1) * Kcost := by
            dsimp only [Kcost]; nlinarith
          dsimp only [b'] at hle
          nlinarith
    have hdiv := hloop (2 ^ j) le_rfl
    let qFn (u : Fin (2 ^ j)) (x : BitString N_in) : TrinomialField m :=
      (sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).1 u
    let r0Fn (u : Fin (2 ^ j)) (x : BitString N_in) : TrinomialField m :=
      (sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2
        ⟨u.1, by rw [pow_succ, mul_two]; omega⟩
    let r1Fn (u : Fin (2 ^ j)) (x : BitString N_in) : TrinomialField m :=
      r0Fn u x + c_e * qFn u x
    -- Step 2: Compute `r1Fn = r0Fn + c_e * qFn` (`2^j` const-muls + `2^j` adds).
    set s1 := s ∪ ((⋃ u : Fin (2 ^ j), tfBitSet (qFn u)) ∪
      ⋃ idx : Fin (2 ^ (j + 1)), tfBitSet fun x =>
        (sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2 idx)
    have hr1_mul : Synthesis Boolean.interpretation s1
        (⋃ u : Fin (2 ^ j), tfBitSet fun x => c_e * qFn u x)
        (2 ^ j * (b' * (4 * b' + 1))) := by
      have h := Synthesis.iUnion (fun u : Fin (2 ^ j) => tfBitSet fun x => c_e * qFn u x)
        (fun _ => b' * (4 * b' + 1)) fun u =>
        synthesis_trinomial_constMul (s := s1) c_e (qFn u) fun _ h =>
          Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨u, h⟩))
      simpa using h
    have hr1_add : Synthesis Boolean.interpretation
        (s1 ∪ ⋃ u : Fin (2 ^ j), tfBitSet fun x => c_e * qFn u x)
        (⋃ u : Fin (2 ^ j), tfBitSet (r1Fn u)) (2 ^ j * (4 * b')) := by
      have h := Synthesis.iUnion (fun u : Fin (2 ^ j) => tfBitSet (r1Fn u))
        (fun _ => 4 * b') fun u => by
        have hu_lt : u.1 < 2 ^ (j + 1) := by rw [pow_succ, mul_two]; omega
        exact synthesis_trinomial_add
          (s := s1 ∪ ⋃ u : Fin (2 ^ j), tfBitSet fun x => c_e * qFn u x)
          (r0Fn u) (fun x => c_e * qFn u x)
          (fun _ h => Or.inl (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨u.1, hu_lt⟩, h⟩))))
          (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨u, h⟩))
      simpa using h
    have hsplit := hdiv.comp (hr1_mul.trans hr1_add)
    -- Step 3: Two recursive calls on `(j, a, r0Fn)` and `(j, a + e_j, r1Fn)`.
    set s2 := s ∪ (((⋃ u : Fin (2 ^ j), tfBitSet (qFn u)) ∪
      ⋃ idx : Fin (2 ^ (j + 1)), tfBitSet fun x =>
        (sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2 idx) ∪
      ⋃ u : Fin (2 ^ j), tfBitSet (r1Fn u))
    have hrec0 := ih hj' a (s := s2) r0Fn fun u _ h =>
      Or.inr (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨u.1, by rw [pow_succ, mul_two]; omega⟩, h⟩)))
    have hrec1 := ih hj' (a + fftBasis hb ⟨j, hj⟩) (s := s2) r1Fn fun u _ h =>
      Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨u, h⟩))
    have hall := hsplit.trans (hrec0.union hrec1)
    refine hall.mono Set.Subset.rfl ?_ ?_
    · -- Correctness: for every `v : BitString (j + 1)`, evaluate `polyOfVec f` at
      -- `a + subspacePt v`.
      rintro g hg
      obtain ⟨v, hg⟩ := Set.mem_iUnion.mp hg
      have hspec := fun x => sparseDivLoop_spec hb hj c_a (fun i => f i x) (2 ^ j) le_rfl
      have hrem_eq (x : BitString N_in) :
          polyOfVec (sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2 =
          polyOfVec (fun u => r0Fn u x) := by
        unfold polyOfVec
        have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
        have hlhs : (∑ i : Fin (2 ^ (j + 1)),
            C ((sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2 i) * X ^ (i : ℕ)) =
            ∑ i : Fin (2 ^ (j + 1)), if h : (i : ℕ) < 2 ^ (j + 1) then
              C ((sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2 ⟨i.1, h⟩) *
                X ^ (i : ℕ) else 0 :=
          Finset.sum_congr rfl fun i _ => by simp [i.2]
        have hrhs : (∑ u : Fin (2 ^ j), C (r0Fn u x) * X ^ (u : ℕ)) =
            ∑ u : Fin (2 ^ j), if h : (u : ℕ) < 2 ^ j then
              C (r0Fn ⟨u.1, h⟩ x) * X ^ (u : ℕ) else 0 :=
          Finset.sum_congr rfl fun u _ => by simp [u.2]
        rw [hlhs, hrhs,
          Fin.sum_univ_eq_sum_range (fun t => if h : t < 2 ^ (j + 1) then
            C ((sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2 ⟨t, h⟩) * X ^ t else 0),
          Fin.sum_univ_eq_sum_range (fun t => if h : t < 2 ^ j then
            C (r0Fn ⟨t, h⟩ x) * X ^ t else 0)]
        have hrange : Finset.range (2 ^ (j + 1)) = Finset.range (2 ^ j + 2 ^ j) :=
          congrArg Finset.range hpow
        rw [hrange, Finset.sum_range_add]
        have hhi : ∑ t ∈ Finset.range (2 ^ j),
            (if h : 2 ^ j + t < 2 ^ (j + 1) then
              C ((sparseDivLoop hb hj c_a (2 ^ j) le_rfl (fun i => f i x)).2 ⟨2 ^ j + t, h⟩) *
                X ^ (2 ^ j + t) else 0) = 0 :=
          Finset.sum_eq_zero fun t ht => by
            have hlt : 2 ^ j + t < 2 ^ (j + 1) := by have := Finset.mem_range.mp ht; omega
            have hz := (hspec x).2 ⟨2 ^ j + t, hlt⟩ (show 2 ^ (j + 1) - 2 ^ j ≤ 2 ^ j + t by omega)
            simp [hlt, hz]
        rw [hhi, add_zero]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hlt1 : t < 2 ^ j := Finset.mem_range.mp ht
        have hlt2 : t < 2 ^ (j + 1) := by omega
        simp [hlt1, hlt2, r0Fn]
      have hsplit_pt : subspacePt hb hj v =
          subspacePt hb hj' (Fin.init v) +
            (if v (Fin.last j) then fftBasis hb ⟨j, hj⟩ else 0) := by
        simp only [subspacePt, Fin.sum_univ_castSucc, Fin.init, Fin.val_castSucc, Fin.val_last]
        rfl
      have hs_v0 : s_j.eval (subspacePt hb hj' (Fin.init v)) = 0 :=
        (vanishPoly_eval_eq_zero_iff hb hj' _).mpr ⟨Fin.init v, rfl⟩
      cases hlast : v (Fin.last j)
      · refine Or.inl (Set.mem_iUnion.mpr ⟨Fin.init v, ?_⟩)
        have heq_fn : (fun x => (polyOfVec fun i => f i x).eval (a + subspacePt hb hj v)) =
            fun x => (polyOfVec fun u => r0Fn u x).eval (a + subspacePt hb hj' (Fin.init v)) := by
          funext x
          rw [(hspec x).1, hrem_eq x, hsplit_pt, hlast, ite_eq_right Bool.false_ne_true, add_zero]
          simp only [eval_add, eval_mul, eval_C]
          rw [vanishPoly_eval_add hb hj', hs_v0, add_zero, CharTwo.add_self_eq_zero, mul_zero,
            zero_add]
        rwa [← heq_fn]
      · refine Or.inr (Set.mem_iUnion.mpr ⟨Fin.init v, ?_⟩)
        have heq_fn : (fun x => (polyOfVec fun i => f i x).eval (a + subspacePt hb hj v)) =
            fun x => (polyOfVec fun u => r1Fn u x).eval
              (a + fftBasis hb ⟨j, hj⟩ + subspacePt hb hj' (Fin.init v)) := by
          funext x
          rw [(hspec x).1, hrem_eq x, hsplit_pt, hlast, ite_eq_left rfl]
          have hpt_eq : a + (subspacePt hb hj' (Fin.init v) + fftBasis hb ⟨j, hj⟩) =
              a + fftBasis hb ⟨j, hj⟩ + subspacePt hb hj' (Fin.init v) := by ring
          rw [hpt_eq]
          simp only [eval_add, eval_mul, eval_C]
          have hs_val : s_j.eval (a + fftBasis hb ⟨j, hj⟩ + subspacePt hb hj' (Fin.init v)) + c_a =
            c_e := by
            rw [vanishPoly_eval_add hb hj', vanishPoly_eval_add hb hj', hs_v0, add_zero]
            dsimp only [c_a, c_e]
            rw [add_comm (s_j.eval a), add_assoc, CharTwo.add_self_eq_zero, add_zero]
          rw [hs_val]
          have hr1_poly : polyOfVec (fun u => r1Fn u x) =
              polyOfVec (fun u => r0Fn u x) + C c_e * polyOfVec (fun u => qFn u x) := by
            simp only [polyOfVec, r1Fn, map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
              map_mul, mul_assoc]
          rw [hr1_poly, eval_add, eval_mul, eval_C]
          ring
        rwa [← heq_fn]
    · -- Arithmetic gate budget bound.
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 two_pos
      have hcost_step : 2 ^ j * ((j + 1) * Kcost) + 1 + (2 ^ j * (b' * (4 * b' + 1)) +
          2 ^ j * (4 * b')) ≤ 2 ^ j * ((j + 3) * Kcost) := by
        have hstep_inner : (j + 1) * Kcost + b' * (4 * b' + 1) + 4 * b' + 1 ≤ (j + 3) * Kcost :=
          Nat.le.intro (k := Kcost) (by dsimp only [Kcost]; ring)
        calc 2 ^ j * ((j + 1) * Kcost) + 1 + (2 ^ j * (b' * (4 * b' + 1)) + 2 ^ j * (4 * b'))
            ≤ 2 ^ j * ((j + 1) * Kcost) + 2 ^ j * 1 +
              (2 ^ j * (b' * (4 * b' + 1)) + 2 ^ j * (4 * b')) := by omega
          _ = 2 ^ j * ((j + 1) * Kcost + b' * (4 * b' + 1) + 4 * b' + 1) := by ring
          _ ≤ 2 ^ j * ((j + 3) * Kcost) := Nat.mul_le_mul_left _ hstep_inner
      have hinner : (j + 3) * Kcost + 2 * (j * (j + 2) * Kcost) ≤
          2 * ((j + 1) * (j + 1 + 2) * Kcost) :=
        Nat.le.intro (k := (3 * j + 3) * Kcost) (by ring)
      calc 2 ^ j * ((j + 1) * Kcost) + 1 + (2 ^ j * (b' * (4 * b' + 1)) + 2 ^ j * (4 * b')) +
            (j * (j + 2) * 2 ^ j * Kcost + j * (j + 2) * 2 ^ j * Kcost)
          ≤ 2 ^ j * ((j + 3) * Kcost) +
              (j * (j + 2) * 2 ^ j * Kcost + j * (j + 2) * 2 ^ j * Kcost) :=
            Nat.add_le_add_right hcost_step _
        _ = 2 ^ j * ((j + 3) * Kcost + 2 * (j * (j + 2) * Kcost)) := by ring
        _ ≤ 2 ^ j * (2 * ((j + 1) * (j + 1 + 2) * Kcost)) := Nat.mul_le_mul_left _ hinner
        _ = (j + 1) * (j + 1 + 2) * 2 ^ (j + 1) * Kcost := by rw [hpow]; ring

/-- **Inverse Cantor Additive FFT** (`synthesis_invAdditiveFFT`): for any `j ≤ b`, shift `a`, and
evaluation table `vals : BitString j → BitString N_in → TrinomialField m` available in `s`,
synthesizes the unique coefficient vector `f : Fin (2^j) → BitString N_in → TrinomialField m`
interpolating `vals` on `a + V_j` in at most
`j * (j + 2) * 2 ^ j * ((2 * 3 ^ m) * (4 * (2 * 3 ^ m) + 5) + 1)` De Morgan gates. -/
theorem synthesis_invAdditiveFFT {N_in : ℕ} (hb : b ≤ 2 * 3 ^ m) :
    ∀ {j : ℕ} (hj : j ≤ b) (a : TrinomialField m) {s : Set (BooleanFunction N_in)}
      (vals : BitString j → BitString N_in → TrinomialField m),
      (∀ v, tfBitSet (vals v) ⊆ s) →
      ∃ f : Fin (2 ^ j) → BitString N_in → TrinomialField m,
        (∀ x v, (polyOfVec fun i => f i x).eval (a + subspacePt hb hj v) = vals v x) ∧
        Synthesis Boolean.interpretation s (⋃ i : Fin (2 ^ j), tfBitSet (f i))
          (j * (j + 2) * 2 ^ j * ((2 * 3 ^ m) * (4 * (2 * 3 ^ m) + 5) + 1)) := by
  intro j
  induction j with
  | zero =>
    intro hj a s vals hvals
    refine ⟨fun _ => vals Fin.elim0, fun x v => ?_, ?_⟩
    · simp [polyOfVec, Subsingleton.elim v Fin.elim0]
    · have hsub : (⋃ _i : Fin (2 ^ 0), tfBitSet (vals Fin.elim0)) ⊆ s := by
        rintro g hg; obtain ⟨_, h⟩ := Set.mem_iUnion.mp hg; exact hvals Fin.elim0 h
      simpa using Synthesis.of_subset hsub
  | succ j ih =>
    intro hj a s vals hvals
    set b' := 2 * 3 ^ m
    set Kcost := b' * (4 * b' + 5) + 1
    set hj' := Nat.le_of_succ_le hj
    set s_j := vanishPoly hb j hj'
    set c_a := s_j.eval a
    set c_e := s_j.eval (fftBasis hb ⟨j, hj⟩)
    have hc_e_ne : c_e ≠ 0 := vanishPoly_eval_basis_ne_zero hb hj
    -- Step 1: Recursively interpolate on `a + V_j` (`r0`) and `a + e_j + V_j` (`r1`).
    obtain ⟨r0, hr0_eq, hr0_syn⟩ := ih hj' a (fun v => vals (Fin.snoc v false))
      (fun v => hvals (Fin.snoc v false))
    obtain ⟨r1, hr1_eq, hr1_syn⟩ := ih hj' (a + fftBasis hb ⟨j, hj⟩)
      (fun v => vals (Fin.snoc v true)) (fun v => hvals (Fin.snoc v true))
    -- Step 2: Set `q = c_e⁻¹ * (r1 + r0)` and `f = r0 + q * (s_j + C c_a)`.
    let q (u : Fin (2 ^ j)) (x : BitString N_in) : TrinomialField m := c_e⁻¹ * (r1 u x + r0 u x)
    let f (idx : Fin (2 ^ (j + 1))) (x : BitString N_in) : TrinomialField m :=
      (if h : idx.1 < 2 ^ j then r0 ⟨idx.1, h⟩ x + c_a * q ⟨idx.1, h⟩ x else q ⟨idx.1 - 2 ^ j, by
        rw [pow_succ, mul_two] at idx; omega⟩ x) +
      ∑ i ∈ Finset.range j,
        if h : 2 ^ i ≤ idx.1 ∧ idx.1 < 2 ^ i + 2 ^ j then
          s_j.coeff (2 ^ i) * q ⟨idx.1 - 2 ^ i, by omega⟩ x
        else 0
    have hf_poly (x : BitString N_in) :
        polyOfVec (fun idx => f idx x) =
        polyOfVec (fun u => r0 u x) + polyOfVec (fun u => q u x) * (s_j + C c_a) := by
      have hs : s_j = X ^ (2 ^ j) + ∑ i ∈ Finset.range j, C (s_j.coeff (2 ^ i)) * X ^ (2 ^ i) :=
        vanishPoly_sparse hb hj'
      have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ, mul_two]
      ext d
      simp only [polyOfVec, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      conv_rhs => rw [hs]
      rw [mul_add, mul_add, Finset.mul_sum]
      simp only [coeff_add, finsetSum_coeff]
      by_cases hd : d < 2 ^ (j + 1)
      · have hL : ∑ idx : Fin (2 ^ (j + 1)),
            f idx x * (if d = idx.1 then (1 : TrinomialField m) else 0) = f ⟨d, hd⟩ x := by
          rw [Finset.sum_eq_single ⟨d, hd⟩]
          · simp
          · intro idx _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hL]
        have hterm_r0 : ∑ u : Fin (2 ^ j), r0 u x * (if d =
          u.1 then (1 : TrinomialField m) else 0) =
            if h : d < 2 ^ j then r0 ⟨d, h⟩ x else 0 := by
          by_cases h : d < 2 ^ j
          · rw [dite_eq_left h, Finset.sum_eq_single ⟨d, h⟩]
            · simp
            · intro u _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · rw [dite_eq_right h]
            exact Finset.sum_eq_zero fun u _ => by simp [show d ≠ u.1 by omega]
        have hterm_qtop : ((∑ u : Fin (2 ^ j), C (q u x) * X ^ (u : ℕ)) * X ^ (2 ^ j)).coeff d =
            if h : d < 2 ^ j then 0 else q ⟨d - 2 ^ j, by omega⟩ x := by
          rw [Finset.sum_mul, finsetSum_coeff]
          by_cases h : d < 2 ^ j
          · rw [dite_eq_left h]
            exact Finset.sum_eq_zero fun u _ => by
              rw [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow]
              simp [show d ≠ u.1 + 2 ^ j by omega]
          · rw [dite_eq_right h, Finset.sum_eq_single ⟨d - 2 ^ j, by omega⟩]
            · rw [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow]
              simp [show d - 2 ^ j + 2 ^ j = d by omega]
            · intro u _ hne
              rw [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow]
              have hne' := Fin.ext_iff.not.mp hne
              dsimp only at hne'
              have : d ≠ u.1 + 2 ^ j := by omega
              simp [this]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
        have hcoeff_mul_C (y z : TrinomialField m) (k : ℕ) :
            (C y * X ^ k * C z).coeff d = if d = k then z * y else 0 := by
          rw [mul_right_comm, ← C_mul, mul_comm y z, coeff_C_mul, coeff_X_pow]; simp
        have hcoeff_mul_CX (y z : TrinomialField m) (k l : ℕ) :
            (C y * X ^ k * (C z * X ^ l)).coeff d = if d = k + l then z * y else 0 := by
          rw [show C y * X ^ k * (C z * X ^ l) = (C z * C y) * (X ^ k * X ^ l) by ring,
            ← C_mul, ← pow_add, coeff_C_mul, coeff_X_pow]
          simp
        have hterm_qa : ((∑ u : Fin (2 ^ j), C (q u x) * X ^ (u : ℕ)) * C c_a).coeff d =
            if h : d < 2 ^ j then c_a * q ⟨d, h⟩ x else 0 := by
          rw [Finset.sum_mul, finsetSum_coeff]
          by_cases h : d < 2 ^ j
          · rw [dite_eq_left h, Finset.sum_eq_single ⟨d, h⟩]
            · rw [hcoeff_mul_C]; simp
            · intro u _ hne
              rw [hcoeff_mul_C]
              simp [Fin.ext_iff.not.mp hne |> Ne.symm]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · rw [dite_eq_right h]
            exact Finset.sum_eq_zero fun u _ => by
              rw [hcoeff_mul_C]
              simp [show d ≠ u.1 by omega]
        have hterm_s : ∑ i ∈ Finset.range j,
            ((∑ u : Fin (2 ^ j), C (q u x) * X ^ (u : ℕ)) *
              (C (s_j.coeff (2 ^ i)) * X ^ (2 ^ i))).coeff d =
            ∑ i ∈ Finset.range j,
              if h : 2 ^ i ≤ d ∧ d < 2 ^ i + 2 ^ j then
                s_j.coeff (2 ^ i) * q ⟨d - 2 ^ i, by omega⟩ x
              else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, finsetSum_coeff]
          by_cases h : 2 ^ i ≤ d ∧ d < 2 ^ i + 2 ^ j
          · rw [dite_eq_left h, Finset.sum_eq_single ⟨d - 2 ^ i, by omega⟩]
            · rw [hcoeff_mul_CX]
              simp [show d - 2 ^ i + 2 ^ i = d by omega]
            · intro u _ hne
              rw [hcoeff_mul_CX]
              have hne' := Fin.ext_iff.not.mp hne
              dsimp only at hne'
              have : d ≠ u.1 + 2 ^ i := by omega
              simp [this]
            · intro h'; exact (h' (Finset.mem_univ _)).elim
          · rw [dite_eq_right h]
            exact Finset.sum_eq_zero fun u _ => by
              rw [hcoeff_mul_CX]
              have : d ≠ u.1 + 2 ^ i := by omega
              simp [this]
        rw [hterm_r0, hterm_qtop, hterm_qa, hterm_s]
        dsimp only [f]
        by_cases h : d < 2 ^ j <;> simp [h]; ring
      · -- `d ≥ 2^(j+1)`
        have hcoeff_mul_C (y z : TrinomialField m) (k : ℕ) :
            (C y * X ^ k * C z).coeff d = if d = k then z * y else 0 := by
          rw [mul_right_comm, ← C_mul, mul_comm y z, coeff_C_mul, coeff_X_pow]; simp
        have hcoeff_mul_CX (y z : TrinomialField m) (k l : ℕ) :
            (C y * X ^ k * (C z * X ^ l)).coeff d = if d = k + l then z * y else 0 := by
          rw [show C y * X ^ k * (C z * X ^ l) = (C z * C y) * (X ^ k * X ^ l) by ring,
            ← C_mul, ← pow_add, coeff_C_mul, coeff_X_pow]
          simp
        have hL : ∑ idx : Fin (2 ^ (j + 1)), f idx x * (if d =
          idx.1 then (1 : TrinomialField m) else 0) = 0 :=
          Finset.sum_eq_zero fun idx _ => by simp [show d ≠ idx.1 by omega]
        have h1 : ∑ u : Fin (2 ^ j), r0 u x * (if d = u.1 then (1 : TrinomialField m) else 0) = 0 :=
          Finset.sum_eq_zero fun u _ => by simp [show d ≠ u.1 by omega]
        have h2 : ((∑ u : Fin (2 ^ j), C (q u x) * X ^ (u : ℕ)) * X ^ (2 ^ j)).coeff d = 0 := by
          rw [Finset.sum_mul, finsetSum_coeff]
          exact Finset.sum_eq_zero fun u _ => by
            rw [mul_assoc, ← pow_add, coeff_C_mul, coeff_X_pow]
            simp [show d ≠ u.1 + 2 ^ j by omega]
        have h3 : ((∑ u : Fin (2 ^ j), C (q u x) * X ^ (u : ℕ)) * C c_a).coeff d = 0 := by
          rw [Finset.sum_mul, finsetSum_coeff]
          exact Finset.sum_eq_zero fun u _ => by
            rw [hcoeff_mul_C]
            simp [show d ≠ u.1 by omega]
        have h4 : ∑ i ∈ Finset.range j,
            ((∑ u : Fin (2 ^ j), C (q u x) * X ^ (u : ℕ)) *
              (C (s_j.coeff (2 ^ i)) * X ^ (2 ^ i))).coeff d = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hi_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right one_lt_two (Finset.mem_range.mp hi)
            rw [Finset.sum_mul, finsetSum_coeff]
            exact Finset.sum_eq_zero fun u _ => by
              rw [hcoeff_mul_CX]
              simp [show d ≠ u.1 + 2 ^ i by omega]
        rw [hL, h1, h2, h3, h4, zero_add, zero_add, zero_add]
    refine ⟨f, fun x v => ?_, ?_⟩
    · -- Verify `(polyOfVec f).eval (a + subspacePt v) = vals v x`.
      rw [hf_poly x, eval_add, eval_mul, eval_add, eval_C]
      have hsplit_pt : subspacePt hb hj v =
          subspacePt hb hj' (Fin.init v) +
            (if v (Fin.last j) then fftBasis hb ⟨j, hj⟩ else 0) := by
        simp only [subspacePt, Fin.sum_univ_castSucc, Fin.init, Fin.val_castSucc, Fin.val_last]
        rfl
      have hs_v0 : s_j.eval (subspacePt hb hj' (Fin.init v)) = 0 :=
        (vanishPoly_eval_eq_zero_iff hb hj' _).mpr ⟨Fin.init v, rfl⟩
      have hsnoc : Fin.snoc (Fin.init v) (v (Fin.last j)) = v := Fin.snoc_init_self v
      cases hlast : v (Fin.last j)
      · rw [hsplit_pt, hlast, ite_eq_right Bool.false_ne_true, add_zero,
          vanishPoly_eval_add hb hj', hs_v0, add_zero, CharTwo.add_self_eq_zero, mul_zero,
          add_zero, hr0_eq]
        rw [← hlast, hsnoc]
      · rw [hsplit_pt, hlast, ite_eq_left rfl]
        have hpt_eq : a + (subspacePt hb hj' (Fin.init v) + fftBasis hb ⟨j, hj⟩) =
            a + fftBasis hb ⟨j, hj⟩ + subspacePt hb hj' (Fin.init v) := by ring
        rw [hpt_eq]
        have hs_val : s_j.eval (a + fftBasis hb ⟨j, hj⟩ + subspacePt hb hj' (Fin.init v)) + c_a =
          c_e := by
          rw [vanishPoly_eval_add hb hj', vanishPoly_eval_add hb hj', hs_v0, add_zero]
          dsimp only [c_a, c_e]
          rw [add_comm (s_j.eval a), add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hs_val]
        have hq_poly : polyOfVec (fun u => q u x) =
            C c_e⁻¹ * (polyOfVec (fun u => r1 u x) + polyOfVec (fun u => r0 u x)) := by
          simp only [polyOfVec, q, map_mul, map_add, add_mul, mul_assoc]
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
        rw [hq_poly, eval_mul, eval_C, eval_add, mul_assoc, mul_comm _ c_e, ← mul_assoc,
          inv_mul_cancel₀ hc_e_ne, one_mul, hr1_eq]
        have hcancel :
            (polyOfVec fun u => r0 u x).eval
              (a + fftBasis hb ⟨j, hj⟩ + subspacePt hb hj' (Fin.init v)) +
            (vals (Fin.snoc (Fin.init v) true) x +
              (polyOfVec fun u => r0 u x).eval
                (a + fftBasis hb ⟨j, hj⟩ + subspacePt hb hj' (Fin.init v))) =
            vals (Fin.snoc (Fin.init v) true) x := by
          rw [add_comm (vals _ x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        rw [hcancel, ← hlast, hsnoc]
    · -- Circuit synthesis for `q` and `f` from `r0` and `r1`.
      have hrec := hr0_syn.union hr1_syn
      set s1 := s ∪ ((⋃ u : Fin (2 ^ j), tfBitSet (r0 u)) ∪ ⋃ u : Fin (2 ^ j), tfBitSet (r1 u))
      -- Compute `r1 + r0`, then `q = c_e⁻¹ * (r1 + r0)`.
      have hsum_r : Synthesis Boolean.interpretation s1
          (⋃ u : Fin (2 ^ j), tfBitSet fun x => r1 u x + r0 u x) (2 ^ j * (4 * b')) := by
        simpa using Synthesis.iUnion (fun u : Fin (2 ^ j) => tfBitSet fun x => r1 u x + r0 u x)
          (fun _ => 4 * b') fun u => synthesis_trinomial_add (r1 u) (r0 u)
            (fun _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨u, h⟩)))
            (fun _ h => Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨u, h⟩)))
      have hq_syn : Synthesis Boolean.interpretation
          (s1 ∪ ⋃ u : Fin (2 ^ j), tfBitSet fun x => r1 u x + r0 u x)
          (⋃ u : Fin (2 ^ j), tfBitSet (q u)) (2 ^ j * (b' * (4 * b' + 1))) := by
        simpa using Synthesis.iUnion (fun u : Fin (2 ^ j) => tfBitSet (q u))
          (fun _ => b' * (4 * b' + 1)) fun u =>
          synthesis_trinomial_constMul c_e⁻¹ (fun x => r1 u x + r0 u x)
            fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨u, h⟩)
      have hstepQ := hrec.comp (hsum_r.trans hq_syn)
      set s2 := s ∪ (((⋃ u : Fin (2 ^ j), tfBitSet (r0 u)) ∪ ⋃ u : Fin (2 ^ j), tfBitSet (r1 u)) ∪
        ⋃ u : Fin (2 ^ j), tfBitSet (q u))
      -- Compute `c_a * q u` and `s_j.coeff (2^i) * q u` for all `u < 2^j`, `i < j`.
      have hqa : Synthesis Boolean.interpretation s2
          (⋃ u : Fin (2 ^ j), tfBitSet fun x => c_a * q u x) (2 ^ j * (b' * (4 * b' + 1))) := by
        simpa using Synthesis.iUnion (fun u : Fin (2 ^ j) => tfBitSet fun x => c_a * q u x)
          (fun _ => b' * (4 * b' + 1)) fun u =>
          synthesis_trinomial_constMul c_a (q u) fun _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨u,
            h⟩))
      have hqs : Synthesis Boolean.interpretation s2
          (⋃ p : Fin j × Fin (2 ^ j), tfBitSet fun x => s_j.coeff (2 ^ p.1.1) * q p.2 x)
          (j * 2 ^ j * (b' * (4 * b' + 1))) := by
        have h := Synthesis.iUnion
          (fun p : Fin j × Fin (2 ^ j) => tfBitSet fun x => s_j.coeff (2 ^ p.1.1) * q p.2 x)
          (fun _ => b' * (4 * b' + 1)) fun p =>
          synthesis_trinomial_constMul (s := s2) (s_j.coeff (2 ^ p.1.1)) (q p.2)
            (fun _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨p.2, h⟩)))
        simpa [Fintype.card_prod, mul_assoc] using h
      have hstepM := hstepQ.comp (hqa.union hqs)
      set s3 := s ∪ ((((⋃ u : Fin (2 ^ j), tfBitSet (r0 u)) ∪ ⋃ u : Fin (2 ^ j), tfBitSet (r1 u)) ∪
        ⋃ u : Fin (2 ^ j), tfBitSet (q u)) ∪
        ((⋃ u : Fin (2 ^ j), tfBitSet fun x => c_a * q u x) ∪
          ⋃ p : Fin j × Fin (2 ^ j), tfBitSet fun x => s_j.coeff (2 ^ p.1.1) * q p.2 x))
      -- Sum at each `idx : Fin (2^(j+1))`: each bit `r : Fin b'` is an XOR of at most `j + 2`
      -- already-available bits, costing `4 * (j + 2) + 1` per bit — actually count total additions
      -- across all `idx`: at most `2^j` (for `r0 + c_a q`) + `j * 2^j` (for `s_j.coeff (2^i) * q`)!
      -- Use `Synthesis.sum` per `(idx, r)` over ONLY the active summands!
      let activeS (idx : Fin (2 ^ (j + 1))) : Finset (Fin j) :=
        Finset.univ.filter fun i : Fin j => 2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j
      have hsum_active : ∑ idx : Fin (2 ^ (j + 1)), (activeS idx).card = j * 2 ^ j := by
        calc ∑ idx : Fin (2 ^ (j + 1)), (activeS idx).card
            = ∑ idx : Fin (2 ^ (j + 1)), ∑ i : Fin j,
                if 2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j then 1 else 0 :=
              Finset.sum_congr rfl fun idx _ => by dsimp only [activeS]; rw [Finset.card_filter]
          _ = ∑ i : Fin j, ∑ idx : Fin (2 ^ (j + 1)),
                if 2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j then 1 else 0 := Finset.sum_comm
          _ = ∑ _i : Fin j, 2 ^ j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hi_lt : 2 ^ i.1 < 2 ^ j := Nat.pow_lt_pow_right one_lt_two i.2
              rw [← Finset.card_filter]
              have hcard_eq :
                  (Finset.univ.filter fun idx : Fin (2 ^ (j + 1)) =>
                    2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j).card =
                  (Finset.univ : Finset (Fin (2 ^ j))).card := by
                refine Finset.card_bij
                  (fun (idx : Fin (2 ^ (j + 1)))
                    (hmem : idx ∈ Finset.univ.filter fun idx : Fin (2 ^ (j + 1)) =>
                      2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j) =>
                    (⟨idx.1 - 2 ^ i.1, by
                      have hcond := (Finset.mem_filter.mp hmem).2; omega⟩ : Fin (2 ^ j)))
                  (fun _ _ => Finset.mem_univ _) (fun a ha b' hb' heq => ?_) (fun u _ => ?_)
                · have ha' := (Finset.mem_filter.mp ha).2
                  have hb'' := (Finset.mem_filter.mp hb').2
                  exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
                · refine ⟨⟨2 ^ i.1 + u.1, by rw [pow_succ, mul_two]; omega⟩, ?_, by simp⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  omega
              rw [hcard_eq, Finset.card_univ, Fintype.card_fin]
          _ = j * 2 ^ j := by simp
      have hfinal : Synthesis Boolean.interpretation s3
          (⋃ idx : Fin (2 ^ (j + 1)), tfBitSet (f idx))
          (4 * b' * (j * 2 ^ j + 4 * 2 ^ j) + 2 ^ (j + 1) * b') := by
        have h := Synthesis.iUnion (fun idx : Fin (2 ^ (j + 1)) => tfBitSet (f idx))
          (fun idx => b' * (4 * ((activeS idx).card + 2) + 1)) fun idx => by
          have hbits := Synthesis.family (tfBit (f idx)) (fun _ => 4 * ((activeS idx).card + 2) + 1)
            fun r => by
              have hbase_syn : Synthesis Boolean.interpretation s3
                  {fun x => tfBit (fun y =>
                    if h : idx.1 < 2 ^ j then r0 ⟨idx.1, h⟩ y + c_a * q ⟨idx.1, h⟩ y
                    else q ⟨idx.1 - 2 ^ j, by rw [pow_succ, mul_two] at idx; omega⟩ y) r x} 4 := by
                by_cases hlt : idx.1 < 2 ^ j
                · have h1 : tfBit (r0 ⟨idx.1, hlt⟩) r ∈ s3 :=
                    Or.inr (Or.inl (Or.inl (Or.inl
                      (Set.mem_iUnion.mpr ⟨⟨idx.1, hlt⟩, mem_tfBitSet.mpr ⟨r, rfl⟩⟩))))
                  have h2 : tfBit (fun y => c_a * q ⟨idx.1, hlt⟩ y) r ∈ s3 :=
                    Or.inr (Or.inr (Or.inl
                      (Set.mem_iUnion.mpr ⟨⟨idx.1, hlt⟩, mem_tfBitSet.mpr ⟨r, rfl⟩⟩)))
                  have hx := (Synthesis.of_mem h1).xor (Synthesis.of_mem h2)
                  have heq : (fun x => tfBit (r0 ⟨idx.1, hlt⟩) r x ^^
                      tfBit (fun y => c_a * q ⟨idx.1, hlt⟩ y) r x) =
                      fun x => tfBit (fun y =>
                        if h : idx.1 < 2 ^ j then r0 ⟨idx.1, h⟩ y + c_a * q ⟨idx.1, h⟩ y
                        else q ⟨idx.1 - 2 ^ j, by rw [pow_succ, mul_two] at idx; omega⟩ y) r x := by
                    funext x; simp [tfBit_apply, hlt, map_add, Bool.add_eq_xor]
                  rwa [heq, zero_add] at hx
                · have h1 : tfBit (q ⟨idx.1 -
                    2 ^ j, by rw [pow_succ, mul_two] at idx; omega⟩) r ∈ s3 :=
                    Or.inr (Or.inl (Or.inr
                      (Set.mem_iUnion.mpr ⟨_, mem_tfBitSet.mpr ⟨r, rfl⟩⟩)))
                  have hx :=
                    (Synthesis.of_mem (I := Boolean.interpretation) h1).mono
                      Set.Subset.rfl Set.Subset.rfl (Nat.zero_le 4)
                  have heq : tfBit (q ⟨idx.1 - 2 ^ j, by rw [pow_succ, mul_two] at idx; omega⟩) r =
                      fun x => tfBit (fun y =>
                        if h : idx.1 < 2 ^ j then r0 ⟨idx.1, h⟩ y + c_a * q ⟨idx.1, h⟩ y
                        else q ⟨idx.1 - 2 ^ j, by rw [pow_succ, mul_two] at idx; omega⟩ y) r x := by
                    funext x; simp [tfBit_apply, hlt]
                  rwa [heq] at hx
              have htail_syn := Synthesis.sum (s := s3) (activeS idx)
                (fun i x => tfBit (fun y =>
                  if h : 2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j then
                    s_j.coeff (2 ^ i.1) * q ⟨idx.1 - 2 ^ i.1, by omega⟩ y
                  else 0) r x) (fun _ => 0) fun i hi => by
                have hcond := (Finset.mem_filter.mp hi).2
                have hmem : tfBit (fun y => s_j.coeff (2 ^ i.1) * q ⟨idx.1 -
                    2 ^ i.1, by omega⟩ y) r ∈ s3 :=
                  Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr
                    ⟨(i, ⟨idx.1 - 2 ^ i.1, by omega⟩), mem_tfBitSet.mpr ⟨r, rfl⟩⟩)))
                have heq : tfBit (fun y => s_j.coeff (2 ^ i.1) * q ⟨idx.1 -
                  2 ^ i.1, by omega⟩ y) r =
                    fun x => tfBit (fun y =>
                      if h : 2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j then
                        s_j.coeff (2 ^ i.1) * q ⟨idx.1 - 2 ^ i.1, by omega⟩ y
                      else 0) r x := by
                  funext x; simp [hcond]
                rw [← heq]
                exact Synthesis.of_mem hmem
              have hcomb := hbase_syn.xor htail_syn
              have heq_bit :
                  (fun x => tfBit (fun y =>
                    if h : idx.1 < 2 ^ j then r0 ⟨idx.1, h⟩ y + c_a * q ⟨idx.1, h⟩ y
                    else q ⟨idx.1 - 2 ^ j, by rw [pow_succ, mul_two] at idx; omega⟩ y) r x ^^
                    ∑ i ∈ activeS idx, tfBit (fun y =>
                      if h : 2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j then
                        s_j.coeff (2 ^ i.1) * q ⟨idx.1 - 2 ^ i.1, by omega⟩ y
                      else 0) r x) = tfBit (f idx) r := by
                funext x
                simp only [tfBit_apply, f, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
                  Bool.add_eq_xor]
                congr 1
                rw [← Fin.sum_univ_eq_sum_range (fun i =>
                  TrinomialField.equivBits m (if h : 2 ^ i ≤ idx.1 ∧ idx.1 < 2 ^ i + 2 ^ j then
                    s_j.coeff (2 ^ i) * q ⟨idx.1 - 2 ^ i, by omega⟩ x else 0) r)]
                refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
                have hnc : ¬ (2 ^ i.1 ≤ idx.1 ∧ idx.1 < 2 ^ i.1 + 2 ^ j) := by
                  simpa [activeS] using hnot
                simp [hnc, Bool.zero_eq_false]
              rw [heq_bit] at hcomb
              refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
              simp only [zero_add, Finset.sum_const, smul_eq_mul]
              omega
          simpa [tfBitSet_eq_range] using hbits
        refine h.mono Set.Subset.rfl Set.Subset.rfl (le_of_eq ?_)
        have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        calc ∑ idx : Fin (2 ^ (j + 1)), b' * (4 * ((activeS idx).card + 2) + 1)
            = ∑ idx : Fin (2 ^ (j + 1)), (4 * b' * (activeS idx).card + 9 * b') :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = 4 * b' * (∑ idx : Fin (2 ^ (j + 1)), (activeS idx).card) +
                2 ^ (j + 1) * (9 * b') := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, smul_eq_mul]
          _ = 4 * b' * (j * 2 ^ j + 4 * 2 ^ j) + 2 ^ (j + 1) * b' := by
              rw [hsum_active, hpow]; ring
      have hall := hstepM.trans hfinal
      refine hall.mono Set.Subset.rfl Set.Subset.rfl ?_
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
      have hinner :
          2 * (j * (j + 2) * Kcost) + (4 * b' + b' * (4 * b' + 1)) +
            (b' * (4 * b' + 1) + j * (b' * (4 * b' + 1))) +
            (4 * b' * (j + 4) + 2 * b') ≤
          2 * ((j + 1) * (j + 1 + 2) * Kcost) :=
        Nat.le.intro (k := (12 * j + 16) * b' ^ 2 + (15 * j + 6) * b' + (4 * j + 6))
          (by dsimp only [Kcost]; ring)
      calc j * (j + 2) * 2 ^ j * Kcost + j * (j + 2) * 2 ^ j * Kcost +
            (2 ^ j * (4 * b') + 2 ^ j * (b' * (4 * b' + 1))) +
            (2 ^ j * (b' * (4 * b' + 1)) + j * 2 ^ j * (b' * (4 * b' + 1))) +
            (4 * b' * (j * 2 ^ j + 4 * 2 ^ j) + 2 ^ (j + 1) * b')
          = 2 ^ j * (2 * (j * (j + 2) * Kcost) + (4 * b' + b' * (4 * b' + 1)) +
              (b' * (4 * b' + 1) + j * (b' * (4 * b' + 1))) +
              (4 * b' * (j + 4) + 2 * b')) := by rw [hpow]; ring
        _ ≤ 2 ^ j * (2 * ((j + 1) * (j + 1 + 2) * Kcost)) := Nat.mul_le_mul_left _ hinner
        _ = (j + 1) * (j + 1 + 2) * 2 ^ (j + 1) * Kcost := by rw [hpow]; ring

end CantorFFT


end CslibFrontier.Computability.Circuit.Boolean
