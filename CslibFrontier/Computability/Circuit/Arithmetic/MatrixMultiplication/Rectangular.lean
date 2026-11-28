module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Exponent
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rectangular Matrix Multiplication Exponents

This module develops the bilinear-rank exponents of rectangular matrix multiplication over an
arbitrary field `F` on top of `Cslib.Tensor.mm` and `Cslib.Tensor.Rank`, and proves equality
between the square bilinear-rank exponent and the arithmetic-circuit matrix multiplication exponent
`Cslib.Circuits.Arithmetic.MatrixMultiplication.omega F` in characteristic zero.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.IsAdmissibleTripleExp`: admissibility of a real
  exponent `τ` for bilinear decompositions of `Tensor.mm ⌊n^a⌋ ⌊n^b⌋ ⌊n^c⌋`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omegaTriple`: rectangular matrix multiplication
  exponent `ω(a, b, c)` defined as the infimum of admissible exponents.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omegaRect`: the one-parameter rectangular
  exponent `ω(1, h, 1)` for `n × ⌊n^h⌋` by `⌊n^h⌋ × n` matrix multiplication.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.omegaRank`: the square bilinear-rank exponent
  `ω(1, 1, 1)`.

## Main results

* `mul_left_le_rank_mm`, `mul_mid_le_rank_mm`, `mul_right_le_rank_mm`: flattening lower bounds
  `max (p * q) (max (q * r) (p * r)) ≤ d` for any rank-`d` bilinear decomposition of
  `Tensor.mm p q r` over a field.
* `max_add_le_omegaTriple`, `omegaTriple_le_add`, `omegaRect_bounds`, `omegaRank_bounds`:
  elementary bounds `max (a + b) (max (b + c) (a + c)) ≤ ω(a, b, c) ≤ a + b + c`.
* `omegaTriple_swap12`, `omegaTriple_swap13`, `omegaTriple_cyclic`: full permutation symmetry of
  `ω(a, b, c)`.
* `omegaRank_eq_cslib_omega`: equality of the square bilinear-rank exponent `omegaRank F` and the
  arithmetic-circuit exponent `omega F` over any characteristic-zero field.
* `omegaRank_mul_div_three_le_omegaTriple`, `omegaTriple_balanced_bounds`: lower and upper bounds
  relating balanced integer partitions `(⌊v/3⌋, ⌊(v+1)/3⌋, ⌊(v+2)/3⌋)` to `ω * v / 3`.
* `exists_base_mm_rank_of_gt_omegaRect`, `exists_base_mm_rank_of_gt_omegaTriple_nat`: extraction of
  constant-size base bilinear decompositions for recursive block-multiplication constructions.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open scoped BigOperators Matrix
open Cslib Cslib.Tensor

/-! ### Flattening lower bounds and basic tensor-rank closure properties -/

/-- Over any field `F`, if `r ≥ 1`, any rank-`d` bilinear decomposition of `Tensor.mm p q r`
satisfies `p * q ≤ d`. -/
theorem mul_left_le_rank_mm {F : Type*} [Field F] {p q r d : ℕ} (hr : 0 < r)
    (hd : Rank d (mm p q r : Tensor F _ _ _)) : p * q ≤ d := by
  classical
  obtain ⟨α, β, γ, h⟩ := hd
  let r0 : Fin r := ⟨0, hr⟩
  let A : Matrix (Fin p × Fin q) (Fin d) F := Matrix.of fun a k => α k a
  let B : Matrix (Fin d) (Fin p × Fin q) F := Matrix.of fun k c => β k (c.2, r0) * γ (c.1, r0) k
  have hAB : A * B = 1 := by
    ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hval := congrFun (congrFun (congrFun h a) (c.2, r0)) (c.1, r0)
    rw [restrict_unit, mm_apply] at hval
    have hsum : (∑ k : Fin d, A a k * B k c) =
        ∑ k : Fin d, α k a * β k (c.2, r0) * γ (c.1, r0) k :=
      Finset.sum_congr rfl fun k _ => by simp only [A, B, Matrix.of_apply]; ring
    rw [hsum, hval]
    by_cases heq : a = c
    · subst heq; simp
    · simp only [heq, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
      rintro ⟨h1, h2, _⟩
      exact heq (Prod.ext h1 h2)
  have hcard : Fintype.card (Fin p × Fin q) = p * q := by simp
  calc p * q
      = Fintype.card (Fin p × Fin q) := hcard.symm
    _ = (1 : Matrix (Fin p × Fin q) (Fin p × Fin q) F).rank := (Matrix.rank_one (R := F)).symm
    _ = (A * B).rank := by rw [hAB]
    _ ≤ A.rank := Matrix.rank_mul_le_left A B
    _ ≤ Fintype.card (Fin d) := Matrix.rank_le_card_width A
    _ = d := Fintype.card_fin d

/-- Over any field `F`, if `p ≥ 1`, any rank-`d` bilinear decomposition of `Tensor.mm p q r`
satisfies `q * r ≤ d`. -/
theorem mul_mid_le_rank_mm {F : Type*} [Field F] {p q r d : ℕ} (hp : 0 < p)
    (hd : Rank d (mm p q r : Tensor F _ _ _)) : q * r ≤ d := by
  have hswap : Rank d (mm r q p : Tensor F _ _ _) := by
    have h1 := hd.swap12
    rw [swap12_mm] at h1
    have h2 := h1.reindex (Equiv.prodComm (Fin r) (Fin q)).symm
      (Equiv.prodComm (Fin q) (Fin p)).symm (Equiv.prodComm (Fin r) (Fin p)).symm
    simpa only [reindex_symm_reindex] using h2
  simpa [mul_comm] using mul_left_le_rank_mm hp hswap

/-- Over any field `F`, if `q ≥ 1`, any rank-`d` bilinear decomposition of `Tensor.mm p q r`
satisfies `p * r ≤ d`. -/
theorem mul_right_le_rank_mm {F : Type*} [Field F] {p q r d : ℕ} (hq : 0 < q)
    (hd : Rank d (mm p q r : Tensor F _ _ _)) : p * r ≤ d := by
  have hswap : Rank d (mm p r q : Tensor F _ _ _) := by
    have h1 := hd.swap13
    rw [swap13_mm] at h1
    have h2 := h1.reindex (Equiv.refl _).symm (Equiv.prodComm (Fin r) (Fin q)).symm
      (Equiv.refl _).symm
    simpa only [reindex_symm_reindex] using h2
  exact mul_left_le_rank_mm hq hswap

/-- Rectangular zero-padding monotonicity for `Tensor.mm`: if `p ≤ p'`, `q ≤ q'`, `r ≤ r'`, then
`mm p q r` is a restriction of `mm p' q' r'`. -/
theorem isRestriction_mm_of_le_triple {F : Type*} [CommSemiring F] {p q r p' q' r' : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    IsRestriction (mm p q r : Tensor F _ _ _) (mm p' q' r') := by
  refine ⟨incl (Prod.map (Fin.castLE hp) (Fin.castLE hq)),
    incl (Prod.map (Fin.castLE hq) (Fin.castLE hr)),
    (incl (Prod.map (Fin.castLE hp) (Fin.castLE hr)))ᵀ, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  simp [restrict_incl, Fin.castLE_inj]

/-- Tensor rank of `Tensor.mm` is monotone in all three dimensions. -/
theorem rank_mm_of_le_triple {F : Type*} [CommSemiring F] {p q r p' q' r' d : ℕ}
    (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r')
    (hd : Rank d (mm p' q' r' : Tensor F _ _ _)) :
    Rank d (mm p q r : Tensor F _ _ _) :=
  (isRestriction_mm_of_le_triple hp hq hr).trans hd

/-- Tensor product of two `Tensor.mm` rank bounds yields the componentwise-product rank bound. -/
theorem rank_mm_mul {F : Type*} [CommSemiring F] {p q r p' q' r' d d' : ℕ}
    (h1 : Rank d (mm p q r : Tensor F _ _ _)) (h2 : Rank d' (mm p' q' r' : Tensor F _ _ _)) :
    Rank (d * d') (mm (p * p') (q * q') (r * r') : Tensor F _ _ _) := by
  have hprod := h1.tprod h2
  rw [tprod_mm_mm] at hprod
  have hre := hprod.reindex
    ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv))
    ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv))
    ((Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr finProdFinEquiv finProdFinEquiv))
  simpa only [reindex_reindex, Equiv.symm_trans_self, reindex_refl] using hre

/-- Rank invariance of `Tensor.mm p q r` under swapping outer dimensions `(p, q, r) ↦ (r, q, p)`.
-/
theorem rank_mm_swap12 {F : Type*} [CommSemiring F] {p q r d : ℕ}
    (hd : Rank d (mm p q r : Tensor F _ _ _)) :
    Rank d (mm r q p : Tensor F _ _ _) := by
  have h1 := hd.swap12
  rw [swap12_mm] at h1
  have h2 := h1.reindex (Equiv.prodComm (Fin r) (Fin q)).symm
    (Equiv.prodComm (Fin q) (Fin p)).symm (Equiv.prodComm (Fin r) (Fin p)).symm
  simpa only [reindex_symm_reindex] using h2

/-- Rank invariance of `Tensor.mm p q r` under swapping middle and right dimensions
`(p, q, r) ↦ (p, r, q)`. -/
theorem rank_mm_swap13 {F : Type*} [CommSemiring F] {p q r d : ℕ}
    (hd : Rank d (mm p q r : Tensor F _ _ _)) :
    Rank d (mm p r q : Tensor F _ _ _) := by
  have h1 := hd.swap13
  rw [swap13_mm] at h1
  have h2 := h1.reindex (Equiv.refl _).symm (Equiv.prodComm (Fin r) (Fin q)).symm
    (Equiv.refl _).symm
  simpa only [reindex_symm_reindex] using h2

/-- Cyclic permutation invariance of `Tensor.mm p q r` rank: `(p, q, r) ↦ (q, r, p)`. -/
theorem rank_mm_cyclic {F : Type*} [CommSemiring F] {p q r d : ℕ}
    (hd : Rank d (mm p q r : Tensor F _ _ _)) :
    Rank d (mm q r p : Tensor F _ _ _) :=
  rank_mm_swap12 (rank_mm_swap13 hd)

/-! ### Rectangular matrix multiplication exponents `omegaTriple`, `omegaRect`, `omegaRank` -/

/-- `τ` is an admissible rectangular bilinear-rank exponent for `(a, b, c)`: for every `ε > 0`,
`Tensor.mm ⌊n^a⌋ ⌊n^b⌋ ⌊n^c⌋` has rank `O(n^(τ + ε))`. -/
def IsAdmissibleTripleExp (F : Type*) [CommSemiring F] (a b c τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ r : ℕ, (r : ℝ) ≤ U * (n : ℝ) ^ (τ + ε) ∧
      Rank r (mm (Nat.floor ((n : ℝ) ^ a)) (Nat.floor ((n : ℝ) ^ b))
        (Nat.floor ((n : ℝ) ^ c)) : Tensor F _ _ _)

/-- **Rectangular matrix multiplication exponent** `ω(a, b, c)` over `F`: infimum of all
admissible exponents for multiplying `⌊n^a⌋ × ⌊n^b⌋` by `⌊n^b⌋ × ⌊n^c⌋` matrices. -/
noncomputable def omegaTriple (F : Type*) [CommSemiring F] (a b c : ℝ) : ℝ :=
  sInf {τ : ℝ | IsAdmissibleTripleExp F a b c τ}

/-- **One-parameter rectangular matrix multiplication exponent** `ω(1, h, 1)` for `n × ⌊n^h⌋` by
`⌊n^h⌋ × n` matrix multiplication. -/
noncomputable def omegaRect (F : Type*) [CommSemiring F] (h : ℝ) : ℝ :=
  omegaTriple F 1 h 1

/-- **Square matrix multiplication bilinear-rank exponent** `ω(1, 1, 1)` over `F`. -/
noncomputable def omegaRank (F : Type*) [CommSemiring F] : ℝ :=
  omegaTriple F 1 1 1

/-- Monotonicity of `IsAdmissibleTripleExp` in `τ`. -/
theorem IsAdmissibleTripleExp.mono {F : Type*} [CommSemiring F] {a b c τ τ' : ℝ}
    (h : IsAdmissibleTripleExp F a b c τ) (hle : τ ≤ τ') :
    IsAdmissibleTripleExp F a b c τ' := by
  intro ε hε
  obtain ⟨U, hU, hR⟩ := h ε hε
  refine ⟨U, hU, fun n hn => ?_⟩
  obtain ⟨r, hr, hrank⟩ := hR n hn
  refine ⟨r, hr.trans (mul_le_mul_of_nonneg_left ?_ hU.le), hrank⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-- Trivial upper bound: `a + b + c` is an admissible exponent for `(a, b, c)`
when `0 ≤ a, b, c`. -/
theorem isAdmissibleTripleExp_add (F : Type*) [CommSemiring F] {a b c : ℝ}
    (_ha : 0 ≤ a) (_hb : 0 ≤ b) (_hc : 0 ≤ c) :
    IsAdmissibleTripleExp F a b c (a + b + c) := by
  intro ε hε
  refine ⟨1, one_pos, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  refine ⟨Nat.floor ((n : ℝ) ^ a) * Nat.floor ((n : ℝ) ^ b) * Nat.floor ((n : ℝ) ^ c), ?_,
    rank_mm _ _ _⟩
  have hfa : (Nat.floor ((n : ℝ) ^ a) : ℝ) ≤ (n : ℝ) ^ a :=
    Nat.floor_le (Real.rpow_nonneg hn0.le a)
  have hfb : (Nat.floor ((n : ℝ) ^ b) : ℝ) ≤ (n : ℝ) ^ b :=
    Nat.floor_le (Real.rpow_nonneg hn0.le b)
  have hfc : (Nat.floor ((n : ℝ) ^ c) : ℝ) ≤ (n : ℝ) ^ c :=
    Nat.floor_le (Real.rpow_nonneg hn0.le c)
  have hmul : ((Nat.floor ((n : ℝ) ^ a) * Nat.floor ((n : ℝ) ^ b) *
      Nat.floor ((n : ℝ) ^ c) : ℕ) : ℝ) ≤ (n : ℝ) ^ (a + b + c) := by
    push_cast
    rw [Real.rpow_add hn0, Real.rpow_add hn0]
    exact mul_le_mul (mul_le_mul hfa hfb (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le a))
      hfc (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hn0.le a) (Real.rpow_nonneg hn0.le b))
  calc ((Nat.floor ((n : ℝ) ^ a) * Nat.floor ((n : ℝ) ^ b) * Nat.floor ((n : ℝ) ^ c) : ℕ) : ℝ)
      ≤ (n : ℝ) ^ (a + b + c) := hmul
    _ ≤ (n : ℝ) ^ (a + b + c + ε) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    _ = 1 * (n : ℝ) ^ (a + b + c + ε) := (one_mul _).symm

private theorem one_le_floor_rpow {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ Nat.floor ((n : ℝ) ^ a) :=
  Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn) ha)

private theorem half_rpow_le_floor {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    (n : ℝ) ^ a / 2 ≤ (Nat.floor ((n : ℝ) ^ a) : ℝ) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn) ha
  have hlt : (n : ℝ) ^ a - 1 < (Nat.floor ((n : ℝ) ^ a) : ℝ) := by
    have := Nat.lt_floor_add_one ((n : ℝ) ^ a)
    linarith
  have hf1 : (1 : ℝ) ≤ (Nat.floor ((n : ℝ) ^ a) : ℝ) := by
    exact_mod_cast one_le_floor_rpow hn ha
  linarith

/-- Every admissible exponent for `(a, b, c)` (`0 ≤ a, b, c`) over a field `F` is at least
`max (a + b) (max (b + c) (a + c))`. -/
theorem add_le_of_isAdmissibleTripleExp {F : Type*} [Field F] {a b c τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : IsAdmissibleTripleExp F a b c τ) :
    max (a + b) (max (b + c) (a + c)) ≤ τ := by
  have hpair : ∀ (x y : ℝ), 0 ≤ x → 0 ≤ y →
      (∀ n : ℕ, 1 ≤ n → ∀ r : ℕ,
        Rank r (mm (Nat.floor ((n : ℝ) ^ a)) (Nat.floor ((n : ℝ) ^ b))
          (Nat.floor ((n : ℝ) ^ c)) : Tensor F _ _ _) →
        Nat.floor ((n : ℝ) ^ x) * Nat.floor ((n : ℝ) ^ y) ≤ r) →
      x + y ≤ τ := by
    intro x y hx hy hbound
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (x + y - τ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨U, hU, hR⟩ := h ε hε
    have hle : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ ε ≤ 4 * U := by
      intro n hn
      obtain ⟨r, hr, hrank⟩ := hR n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hfl : (n : ℝ) ^ (x + y) / 4 ≤ (r : ℝ) := by
        have hx' := half_rpow_le_floor hn hx
        have hy' := half_rpow_le_floor hn hy
        have hmul : ((n : ℝ) ^ x / 2) * ((n : ℝ) ^ y / 2) ≤
            (Nat.floor ((n : ℝ) ^ x) : ℝ) * (Nat.floor ((n : ℝ) ^ y) : ℝ) :=
          mul_le_mul hx' hy' (by positivity) (Nat.cast_nonneg _)
        have hrb : ((Nat.floor ((n : ℝ) ^ x) * Nat.floor ((n : ℝ) ^ y) : ℕ) : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast hbound n hn r hrank
        rw [Real.rpow_add hn0]
        push_cast at hrb
        linarith
      have hcomb : (n : ℝ) ^ ε * (n : ℝ) ^ (τ + ε) ≤ 4 * U * (n : ℝ) ^ (τ + ε) := by
        rw [← Real.rpow_add hn0]
        have heq : ε + (τ + ε) = x + y := by dsimp [ε]; ring
        rw [heq]
        linarith
      exact le_of_mul_le_mul_right hcomb (Real.rpow_pos_of_pos hn0 _)
    set n : ℕ := ⌈(4 * U) ^ (1 / ε)⌉₊ + 1
    have hn_ge : 1 ≤ n := by omega
    have hlt_n : (4 * U) ^ (1 / ε) < (n : ℝ) := by
      simp only [n, Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans_lt (lt_add_one _)
    have hgt : 4 * U < (n : ℝ) ^ ε := by
      calc 4 * U = ((4 * U) ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
        _ < (n : ℝ) ^ ε := Real.rpow_lt_rpow (by positivity) hlt_n hε
    exact absurd (hle n hn_ge) (not_le.mpr hgt)
  refine max_le ?_ (max_le ?_ ?_)
  · exact hpair a b ha hb fun n hn r hr => mul_left_le_rank_mm (one_le_floor_rpow hn hc) hr
  · exact hpair b c hb hc fun n hn r hr => mul_mid_le_rank_mm (one_le_floor_rpow hn ha) hr
  · exact hpair a c ha hc fun n hn r hr => mul_right_le_rank_mm (one_le_floor_rpow hn hb) hr

/-- Lower bound `max (a + b) (max (b + c) (a + c)) ≤ omegaTriple F a b c`. -/
theorem max_add_le_omegaTriple (F : Type*) [Field F] {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    max (a + b) (max (b + c) (a + c)) ≤ omegaTriple F a b c :=
  le_csInf ⟨a + b + c, isAdmissibleTripleExp_add F ha hb hc⟩
    fun _ hτ => add_le_of_isAdmissibleTripleExp ha hb hc hτ

/-- Upper bound `omegaTriple F a b c ≤ a + b + c`. -/
theorem omegaTriple_le_add (F : Type*) [Field F] {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    omegaTriple F a b c ≤ a + b + c :=
  csInf_le ⟨max (a + b) (max (b + c) (a + c)),
    fun _ hτ => add_le_of_isAdmissibleTripleExp ha hb hc hτ⟩
    (isAdmissibleTripleExp_add F ha hb hc)

/-- `omegaTriple F a b c ≤ τ` for any admissible exponent `τ`. -/
theorem omegaTriple_le_of_isAdmissible {F : Type*} [Field F] {a b c τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : IsAdmissibleTripleExp F a b c τ) :
    omegaTriple F a b c ≤ τ :=
  csInf_le ⟨max (a + b) (max (b + c) (a + c)),
    fun _ hτ => add_le_of_isAdmissibleTripleExp ha hb hc hτ⟩ h

/-- Elementary bounds on `omegaRect F h`: `max 2 (h + 1) ≤ omegaRect F h ≤ h + 2`. -/
theorem omegaRect_bounds (F : Type*) [Field F] {h : ℝ} (hh : 0 ≤ h) :
    max 2 (h + 1) ≤ omegaRect F h ∧ omegaRect F h ≤ h + 2 := by
  constructor
  · have h1 := max_add_le_omegaTriple F zero_le_one hh zero_le_one
    have h2 : max 2 (h + 1) ≤ max (1 + h) (max (h + 1) (1 + 1)) := by
      refine max_le ?_ ?_
      · exact le_trans (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact h2.trans h1
  · have h1 := omegaTriple_le_add F zero_le_one hh zero_le_one
    unfold omegaRect; linarith

/-- `2 ≤ omegaRank F ≤ 3`. -/
theorem omegaRank_bounds (F : Type*) [Field F] :
    2 ≤ omegaRank F ∧ omegaRank F ≤ 3 := by
  have ⟨h1, h2⟩ := omegaRect_bounds F zero_le_one
  exact ⟨(le_max_left _ _).trans h1, by unfold omegaRank; unfold omegaRect at h2; linarith⟩

/-- Symmetry `omegaTriple F a b c = omegaTriple F c b a`. -/
theorem omegaTriple_swap12 (F : Type*) [CommSemiring F] (a b c : ℝ) :
    omegaTriple F a b c = omegaTriple F c b a := by
  have hset : {τ : ℝ | IsAdmissibleTripleExp F a b c τ} =
      {τ : ℝ | IsAdmissibleTripleExp F c b a τ} := by
    ext τ
    constructor <;> intro h ε hε <;> obtain ⟨U, hU, hR⟩ := h ε hε <;>
      refine ⟨U, hU, fun n hn => ?_⟩ <;> obtain ⟨r, hr, hrank⟩ := hR n hn <;>
      exact ⟨r, hr, rank_mm_swap12 hrank⟩
  unfold omegaTriple; rw [hset]

/-- Symmetry `omegaTriple F a b c = omegaTriple F a c b`. -/
theorem omegaTriple_swap13 (F : Type*) [CommSemiring F] (a b c : ℝ) :
    omegaTriple F a b c = omegaTriple F a c b := by
  have hset : {τ : ℝ | IsAdmissibleTripleExp F a b c τ} =
      {τ : ℝ | IsAdmissibleTripleExp F a c b τ} := by
    ext τ
    constructor <;> intro h ε hε <;> obtain ⟨U, hU, hR⟩ := h ε hε <;>
      refine ⟨U, hU, fun n hn => ?_⟩ <;> obtain ⟨r, hr, hrank⟩ := hR n hn <;>
      exact ⟨r, hr, rank_mm_swap13 hrank⟩
  unfold omegaTriple; rw [hset]

/-- Cyclic symmetry `omegaTriple F a b c = omegaTriple F b c a`. -/
theorem omegaTriple_cyclic (F : Type*) [CommSemiring F] (a b c : ℝ) :
    omegaTriple F a b c = omegaTriple F b c a := by
  rw [omegaTriple_swap13, omegaTriple_swap12, omegaTriple_swap13]

/-- From `omegaTriple F a b c < τ`, extract an explicit constant `U > 0` with
`Rank r (mm ⌊n^a⌋ ⌊n^b⌋ ⌊n^c⌋)` and `r ≤ U * n^τ` for all `n ≥ 1`. -/
theorem exists_rank_mm_of_gt_omegaTriple (F : Type*) [Field F] {a b c τ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hτ : omegaTriple F a b c < τ) :
    ∃ U : ℝ, 0 < U ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ r : ℕ, (r : ℝ) ≤ U * (n : ℝ) ^ τ ∧
        Rank r (mm (Nat.floor ((n : ℝ) ^ a)) (Nat.floor ((n : ℝ) ^ b))
          (Nat.floor ((n : ℝ) ^ c)) : Tensor F _ _ _) := by
  set ε : ℝ := (τ - omegaTriple F a b c) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hne : {τ' : ℝ | IsAdmissibleTripleExp F a b c τ'}.Nonempty :=
    ⟨a + b + c, isAdmissibleTripleExp_add F ha hb hc⟩
  obtain ⟨τ₀, hτ₀, hlt⟩ := exists_lt_of_csInf_lt hne (by dsimp [ε]; linarith :
    omegaTriple F a b c < omegaTriple F a b c + ε)
  have hadm := hτ₀.mono hlt.le
  obtain ⟨U, hU, hR⟩ := hadm ε hε
  have hEq : omegaTriple F a b c + ε + ε = τ := by dsimp [ε]; ring
  refine ⟨U, hU, fun n hn => ?_⟩
  obtain ⟨r, hr, hrank⟩ := hR n hn
  rw [hEq] at hr
  exact ⟨r, hr, hrank⟩

/-- Over any characteristic-zero field `F`, the square bilinear-rank exponent `omegaRank F` equals
the arithmetic-circuit matrix multiplication exponent `omega F`. -/
theorem omegaRank_eq_cslib_omega (F : Type*) [Field F] [CharZero F] :
    omegaRank F = omega F := by
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    refine omegaTriple_le_of_isAdmissible zero_le_one zero_le_one zero_le_one ?_
    intro ε hε
    obtain ⟨U, hU, hR⟩ := exists_rank_mm_le_rpow F
      (by linarith : omega F < omega F + δ + ε)
    refine ⟨U, hU, fun n hn => ?_⟩
    obtain ⟨r, hr, hrank⟩ := hR n hn
    have hfl : Nat.floor ((n : ℝ) ^ (1 : ℝ)) = n := by simp
    rw [hfl]
    exact ⟨r, hr, hrank⟩
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h2 : 2 ≤ omegaRank F := (omegaRank_bounds F).1
    have hτ_gt : omegaRank F < omegaRank F + δ / 2 := by linarith
    obtain ⟨U, hU, hR⟩ :=
      exists_rank_mm_of_gt_omegaTriple F zero_le_one zero_le_one zero_le_one hτ_gt
    let v : ℕ := max 2 (⌈U ^ (2 / δ)⌉₊ + 1)
    have hv2 : 2 ≤ v := le_max_left _ _
    have hv1 : 1 ≤ v := by omega
    have hUv : U ≤ (v : ℝ) ^ (δ / 2) := by
      have hv_gt : U ^ (2 / δ) < (v : ℝ) := by
        have h1 : (⌈U ^ (2 / δ)⌉₊ + 1 : ℕ) ≤ v := le_max_right _ _
        have h2' : U ^ (2 / δ) < ((⌈U ^ (2 / δ)⌉₊ + 1 : ℕ) : ℝ) := by
          push_cast; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
        exact h2'.trans_le (by exact_mod_cast h1)
      have hpos : 0 < δ / 2 := by linarith
      calc U = (U ^ (2 / δ)) ^ (δ / 2) := by
            rw [← Real.rpow_mul hU.le, show (2 / δ) * (δ / 2) = 1 by field_simp, Real.rpow_one]
        _ ≤ (v : ℝ) ^ (δ / 2) := (Real.rpow_lt_rpow (by positivity) hv_gt hpos).le
    obtain ⟨r, hr, hrank⟩ := hR v hv1
    have hfl : Nat.floor ((v : ℝ) ^ (1 : ℝ)) = v := by simp
    rw [hfl] at hrank
    have hr_le : (r : ℝ) ≤ (v : ℝ) ^ (omegaRank F + δ) := by
      have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
      calc (r : ℝ) ≤ U * (v : ℝ) ^ (omegaRank F + δ / 2) := hr
        _ ≤ (v : ℝ) ^ (δ / 2) * (v : ℝ) ^ (omegaRank F + δ / 2) :=
            mul_le_mul_of_nonneg_right hUv (Real.rpow_nonneg hv0.le _)
        _ = (v : ℝ) ^ (omegaRank F + δ) := by
            rw [← Real.rpow_add hv0]
            congr 1; ring
    exact omega_le_of_admissibleExponent
      (admissibleExponent_of_rank hv2 hrank hr_le (by linarith))

/-! ### Balanced partition exponent inequalities -/

/-- For any natural numbers `a b c : ℕ` with `a + b + c = v ≥ 1`,
`omegaRank F * v / 3 ≤ omegaTriple F a b c`. -/
theorem omegaRank_mul_div_three_le_omegaTriple (F : Type*) [Field F] {a b c v : ℕ}
    (hv : 1 ≤ v) (hsum : a + b + c = v) :
    omegaRank F * (v : ℝ) / 3 ≤ omegaTriple F a b c := by
  suffices h : ∀ τ : ℝ, omegaTriple F a b c < τ → omegaRank F ≤ 3 * τ / (v : ℝ) by
    have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv
    have hle : omegaRank F ≤ 3 * omegaTriple F a b c / (v : ℝ) := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have h1 := h (omegaTriple F a b c + δ * (v : ℝ) / 3)
        (by linarith [show 0 < δ * (v : ℝ) / 3 by positivity])
      calc omegaRank F ≤ 3 * (omegaTriple F a b c + δ * (v : ℝ) / 3) / (v : ℝ) := h1
        _ = 3 * omegaTriple F a b c / (v : ℝ) + δ := by field_simp
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    have hmul := (le_div_iff₀ hv_pos).mp hle
    linarith
  intro τ hτ
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨U, hU, hR⟩ := exists_rank_mm_of_gt_omegaTriple F ha hb hc hτ
  refine omegaTriple_le_of_isAdmissible zero_le_one zero_le_one zero_le_one ?_
  intro ε hε
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast hv
  refine ⟨U ^ 3 * (2 : ℝ) ^ (3 * τ), by positivity, fun N hN => ?_⟩
  let n : ℕ := Nat.ceil ((N : ℝ) ^ ((1 : ℝ) / (v : ℝ)))
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (v : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hN_le_nv : N ≤ n ^ v := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / (v : ℝ)) ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : (N : ℝ) ≤ (n : ℝ) ^ (v : ℝ) := by
      calc (N : ℝ) = ((N : ℝ) ^ ((1 : ℝ) / (v : ℝ))) ^ (v : ℝ) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hv_pos.ne', Real.rpow_one]
        _ ≤ (n : ℝ) ^ (v : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [Real.rpow_natCast] at h2
    exact_mod_cast h2
  have hn_le : (n : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (v : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (v : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by positivity)
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (v : ℝ)))
    linarith
  obtain ⟨r, hr, hrank⟩ := hR n hn1
  have hfl_a : Nat.floor ((n : ℝ) ^ (a : ℝ)) = n ^ a := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (n ^ a)
  have hfl_b : Nat.floor ((n : ℝ) ^ (b : ℝ)) = n ^ b := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (n ^ b)
  have hfl_c : Nat.floor ((n : ℝ) ^ (c : ℝ)) = n ^ c := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (n ^ c)
  rw [hfl_a, hfl_b, hfl_c] at hrank
  have hrank_cyc1 : Rank r (mm (n ^ b) (n ^ c) (n ^ a) : Tensor F _ _ _) := rank_mm_cyclic hrank
  have hrank_cyc2 : Rank r (mm (n ^ c) (n ^ a) (n ^ b) : Tensor F _ _ _) :=
    rank_mm_cyclic hrank_cyc1
  have hrank_prod : Rank (r * (r * r))
      (mm (n ^ a * (n ^ b * n ^ c)) (n ^ b * (n ^ c * n ^ a))
        (n ^ c * (n ^ a * n ^ b)) : Tensor F _ _ _) :=
    rank_mm_mul hrank (rank_mm_mul hrank_cyc1 hrank_cyc2)
  have heq_p : n ^ a * (n ^ b * n ^ c) = n ^ v := by rw [← pow_add, ← pow_add, ← hsum]; ring_nf
  have heq_q : n ^ b * (n ^ c * n ^ a) = n ^ v := by rw [← pow_add, ← pow_add, ← hsum]; ring_nf
  have heq_r : n ^ c * (n ^ a * n ^ b) = n ^ v := by rw [← pow_add, ← pow_add, ← hsum]; ring_nf
  rw [heq_p, heq_q, heq_r] at hrank_prod
  have hrank_N : Rank (r * (r * r)) (mm N N N : Tensor F _ _ _) :=
    rank_mm_of_le_triple hN_le_nv hN_le_nv hN_le_nv hrank_prod
  have hflN : Nat.floor ((N : ℝ) ^ (1 : ℝ)) = N := by simp
  rw [hflN]
  refine ⟨r * (r * r), ?_, hrank_N⟩
  have hτ_pos : 0 ≤ τ := by
    have := max_add_le_omegaTriple F ha hb hc
    have : (0 : ℝ) ≤ max ((a : ℝ) + (b : ℝ)) (max ((b : ℝ) + (c : ℝ)) ((a : ℝ) + (c : ℝ))) := by
      positivity
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hstep1 : ((r * (r * r) : ℕ) : ℝ) ≤ U ^ 3 * (n : ℝ) ^ (3 * τ) := by
    have hr3 : (r : ℝ) ^ 3 ≤ (U * (n : ℝ) ^ τ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3
    have hpow : ((n : ℝ) ^ τ) ^ (3 : ℕ) = (n : ℝ) ^ (3 * τ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    push_cast
    calc (r : ℝ) * ((r : ℝ) * (r : ℝ)) = (r : ℝ) ^ 3 := by ring
      _ ≤ (U * (n : ℝ) ^ τ) ^ 3 := hr3
      _ = U ^ 3 * ((n : ℝ) ^ τ) ^ (3 : ℕ) := by ring
      _ = U ^ 3 * (n : ℝ) ^ (3 * τ) := by rw [hpow]
  have hstep2 : (n : ℝ) ^ (3 * τ) ≤ (2 : ℝ) ^ (3 * τ) * (N : ℝ) ^ (3 * τ / (v : ℝ)) := by
    have h2 : (n : ℝ) ^ (3 * τ) ≤ (2 * (N : ℝ) ^ ((1 : ℝ) / (v : ℝ))) ^ (3 * τ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN0.le] at h2
    have hexp : (1 : ℝ) / (v : ℝ) * (3 * τ) = 3 * τ / (v : ℝ) := by ring
    rwa [hexp] at h2
  have hstep3 : (N : ℝ) ^ (3 * τ / (v : ℝ)) ≤ (N : ℝ) ^ (3 * τ / (v : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  calc ((r * (r * r) : ℕ) : ℝ)
      ≤ U ^ 3 * (n : ℝ) ^ (3 * τ) := hstep1
    _ ≤ U ^ 3 * ((2 : ℝ) ^ (3 * τ) * (N : ℝ) ^ (3 * τ / (v : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = U ^ 3 * (2 : ℝ) ^ (3 * τ) * (N : ℝ) ^ (3 * τ / (v : ℝ)) := by ring
    _ ≤ U ^ 3 * (2 : ℝ) ^ (3 * τ) * (N : ℝ) ^ (3 * τ / (v : ℝ) + ε) :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)

/-- Balanced 3-part exponent bounds: for any `v ≥ 3`, letting
`β = omegaTriple F (v/3) ((v+1)/3) ((v+2)/3)`,
we have `omegaRank F * v / 3 ≤ β ≤ omegaRank F * v / 3 + (v % 3)`. -/
theorem omegaTriple_balanced_bounds (F : Type*) [Field F] {v : ℕ} (hv : 3 ≤ v) :
    omegaRank F * (v : ℝ) / 3 ≤ omegaTriple F (v / 3 : ℕ) ((v + 1) / 3 : ℕ) ((v + 2) / 3 : ℕ) ∧
    omegaTriple F (v / 3 : ℕ) ((v + 1) / 3 : ℕ) ((v + 2) / 3 : ℕ) ≤
      omegaRank F * (v : ℝ) / 3 + ((v % 3 : ℕ) : ℝ) := by
  have hsum : v / 3 + (v + 1) / 3 + (v + 2) / 3 = v := by omega
  constructor
  · exact omegaRank_mul_div_three_le_omegaTriple F (by omega) hsum
  · set t := v / 3
    set rem := v % 3
    have hv_eq : v = 3 * t + rem := (Nat.div_add_mod v 3).symm
    have ht_pos : 1 ≤ t := by omega
    have hrem_lt : rem < 3 := Nat.mod_lt v (by omega)
    have hbound_t : omegaTriple F (v / 3 : ℕ) ((v + 1) / 3 : ℕ) ((v + 2) / 3 : ℕ) ≤
        omegaRank F * (t : ℝ) + (rem : ℝ) := by
      refine omegaTriple_le_of_isAdmissible (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) ?_
      intro ε hε
      have hτ_gt : omegaRank F < omegaRank F + ε / (t : ℝ) := by
        have : (0 : ℝ) < t := by exact_mod_cast ht_pos
        linarith [show 0 < ε / (t : ℝ) by positivity]
      obtain ⟨U, hU, hR⟩ :=
        exists_rank_mm_of_gt_omegaTriple F zero_le_one zero_le_one zero_le_one hτ_gt
      refine ⟨U, hU, fun n hn => ?_⟩
      have hnt_ge : 1 ≤ n ^ t := Nat.one_le_pow t n hn
      obtain ⟨r, hr, hrank⟩ := hR (n ^ t) hnt_ge
      have hfl_sq : Nat.floor (((n ^ t : ℕ) : ℝ) ^ (1 : ℝ)) = n ^ t := by
        rw [Real.rpow_one, Nat.floor_natCast]
      rw [hfl_sq] at hrank
      have hfl1 : Nat.floor ((n : ℝ) ^ ((v / 3 : ℕ) : ℝ)) = n ^ (v / 3) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (n ^ (v / 3))
      have hfl2 : Nat.floor ((n : ℝ) ^ (((v + 1) / 3 : ℕ) : ℝ)) = n ^ ((v + 1) / 3) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (n ^ ((v + 1) / 3))
      have hfl3 : Nat.floor ((n : ℝ) ^ (((v + 2) / 3 : ℕ) : ℝ)) = n ^ ((v + 2) / 3) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (n ^ ((v + 2) / 3))
      rw [hfl1, hfl2, hfl3]
      have hrank_full : Rank (r * n ^ rem)
          (mm (n ^ (v / 3)) (n ^ ((v + 1) / 3)) (n ^ ((v + 2) / 3)) : Tensor F _ _ _) := by
        interval_cases hrem : rem
        · have h1 : (v + 1) / 3 = t := by omega
          have h2 : (v + 2) / 3 = t := by omega
          rw [h1, h2, pow_zero, mul_one]; exact hrank
        · have h1 : (v + 1) / 3 = t := by omega
          have h2 : (v + 2) / 3 = t + 1 := by omega
          rw [h1, h2, pow_one]
          have haux : Rank (1 * 1 * n) (mm 1 1 n : Tensor F _ _ _) := rank_mm 1 1 n
          have hmul := rank_mm_mul hrank haux
          have heq1 : n ^ t * 1 = n ^ (v / 3) := by simp [t]
          have heq3 : n ^ t * n = n ^ (t + 1) := (pow_succ n t).symm
          have heqr : r * (1 * 1 * n) = r * n := by ring
          rwa [heq1, heq3, heqr] at hmul
        · have h1 : (v + 1) / 3 = t + 1 := by omega
          have h2 : (v + 2) / 3 = t + 1 := by omega
          rw [h1, h2]
          have haux : Rank (1 * n * n) (mm 1 n n : Tensor F _ _ _) := rank_mm 1 n n
          have hmul := rank_mm_mul hrank haux
          have heq1 : n ^ t * 1 = n ^ (v / 3) := by simp [t]
          have heq2 : n ^ t * n = n ^ (t + 1) := (pow_succ n t).symm
          have heqr : r * (1 * n * n) = r * n ^ 2 := by ring
          rwa [heq1, heq2, heqr] at hmul
      refine ⟨r * n ^ rem, ?_, hrank_full⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have ht_pos_r : (0 : ℝ) < t := by exact_mod_cast ht_pos
      have hr' : (r : ℝ) ≤ U * (n : ℝ) ^ (omegaRank F * (t : ℝ) + ε) := by
        have h1 : (((n ^ t : ℕ) : ℝ)) ^ (omegaRank F + ε / (t : ℝ)) =
            (n : ℝ) ^ (omegaRank F * (t : ℝ) + ε) := by
          push_cast
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          congr 1
          field_simp
        rwa [h1] at hr
      push_cast
      calc (r : ℝ) * (n : ℝ) ^ rem
          ≤ (U * (n : ℝ) ^ (omegaRank F * (t : ℝ) + ε)) * (n : ℝ) ^ rem :=
            mul_le_mul_of_nonneg_right hr' (by positivity)
        _ = U * ((n : ℝ) ^ (omegaRank F * (t : ℝ) + ε) * (n : ℝ) ^ (rem : ℝ)) := by
            rw [Real.rpow_natCast]; ring
        _ = U * (n : ℝ) ^ (omegaRank F * (t : ℝ) + (rem : ℝ) + ε) := by
            rw [← Real.rpow_add hn0]; congr 2; ring
    have hw_nonneg : 0 ≤ omegaRank F := by linarith [(omegaRank_bounds F).1]
    have hv_cast : (v : ℝ) = 3 * (t : ℝ) + (rem : ℝ) := by exact_mod_cast hv_eq
    have hcomp : omegaRank F * (t : ℝ) + (rem : ℝ) ≤ omegaRank F * (v : ℝ) / 3 + (rem : ℝ) := by
      rw [hv_cast]
      have hrem_nn : (0 : ℝ) ≤ rem := Nat.cast_nonneg rem
      nlinarith
    exact hbound_t.trans hcomp

/-! ### Constant-size base bilinear decompositions -/

/-- Extract a fixed constant base bilinear decomposition `(c, b, d)` of `Tensor.mm c b c` for
`h > 0`, `0 < δ₁`, `0 < δ₂ < h`: `2 ≤ c`, `1 ≤ b`, `c^(h - δ₂) ≤ b ≤ c^h`,
`max (c * c) (c * b) ≤ d ≤ c^(omegaRect F h + δ₁)`, and `Rank d (mm c b c)`. -/
theorem exists_base_mm_rank_of_gt_omegaRect (F : Type*) [Field F] {h δ₁ δ₂ : ℝ}
    (hh : 0 < h) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₂_lt : δ₂ < h) :
    ∃ (c b d : ℕ), 2 ≤ c ∧ 1 ≤ b ∧
      (c : ℝ) ^ (h - δ₂) ≤ (b : ℝ) ∧ (b : ℝ) ≤ (c : ℝ) ^ h ∧
      max (c * c) (c * b) ≤ d ∧ (d : ℝ) ≤ (c : ℝ) ^ (omegaRect F h + δ₁) ∧
      Rank d (mm c b c : Tensor F _ _ _) := by
  have hτ_gt : omegaRect F h < omegaRect F h + δ₁ / 2 := by linarith
  obtain ⟨U, hU, hR⟩ :=
    exists_rank_mm_of_gt_omegaTriple F zero_le_one hh.le zero_le_one hτ_gt
  let c₁ : ℕ := ⌈U ^ (2 / δ₁)⌉₊ + 1
  let c₂ : ℕ := ⌈(2 : ℝ) ^ (1 / δ₂)⌉₊ + 1
  let c : ℕ := max 2 (max c₁ c₂)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hc_gt1 : (1 : ℝ) < c := by exact_mod_cast hc2
  have hUc : U ≤ (c : ℝ) ^ (δ₁ / 2) := by
    have hlt : U ^ (2 / δ₁) < (c : ℝ) := by
      have hle : (c₁ : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_left c₁ c₂) (le_max_right 2 _)
      have h1 : U ^ (2 / δ₁) < (c₁ : ℝ) := by
        simp only [c₁, Nat.cast_add, Nat.cast_one]
        exact (Nat.le_ceil _).trans_lt (lt_add_one _)
      exact h1.trans_le hle
    calc U = (U ^ (2 / δ₁)) ^ (δ₁ / 2) := by
          rw [← Real.rpow_mul hU.le, show (2 / δ₁) * (δ₁ / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ (c : ℝ) ^ (δ₁ / 2) := (Real.rpow_lt_rpow (by positivity) hlt (by linarith)).le
  have h2_le_cδ₂ : (2 : ℝ) ≤ (c : ℝ) ^ δ₂ := by
    have hlt : (2 : ℝ) ^ (1 / δ₂) < (c : ℝ) := by
      have hle : (c₂ : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right c₁ c₂) (le_max_right 2 _)
      have h1 : (2 : ℝ) ^ (1 / δ₂) < (c₂ : ℝ) := by
        simp only [c₂, Nat.cast_add, Nat.cast_one]
        exact (Nat.le_ceil _).trans_lt (lt_add_one _)
      exact h1.trans_le hle
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ₂)) ^ δ₂ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ₂.ne', Real.rpow_one]
      _ ≤ (c : ℝ) ^ δ₂ := (Real.rpow_lt_rpow (by positivity) hlt hδ₂).le
  obtain ⟨d, hd_le, hrank⟩ := hR c hc1
  have hfl1 : Nat.floor ((c : ℝ) ^ (1 : ℝ)) = c := by simp
  rw [hfl1] at hrank
  set b : ℕ := Nat.floor ((c : ℝ) ^ h)
  have hb1 : 1 ≤ b := one_le_floor_rpow hc1 hh.le
  have hb_upper : (b : ℝ) ≤ (c : ℝ) ^ h := Nat.floor_le (Real.rpow_nonneg hc0.le h)
  have hb_lower : (c : ℝ) ^ (h - δ₂) ≤ (b : ℝ) := by
    have h1 : (1 : ℝ) ≤ (c : ℝ) ^ (h - δ₂) := Real.one_le_rpow hc_gt1.le (by linarith)
    have hprod : (c : ℝ) ^ (h - δ₂) * 2 ≤ (c : ℝ) ^ h := by
      calc (c : ℝ) ^ (h - δ₂) * 2
          ≤ (c : ℝ) ^ (h - δ₂) * (c : ℝ) ^ δ₂ :=
            mul_le_mul_of_nonneg_left h2_le_cδ₂ (Real.rpow_nonneg hc0.le _)
        _ = (c : ℝ) ^ (h - δ₂ + δ₂) := (Real.rpow_add hc0 _ _).symm
        _ = (c : ℝ) ^ h := by ring_nf
    have hlt := Nat.lt_floor_add_one ((c : ℝ) ^ h)
    linarith
  have hd_ge : max (c * c) (c * b) ≤ d :=
    max_le (mul_right_le_rank_mm hb1 hrank) (mul_left_le_rank_mm hc1 hrank)
  have hd_upper : (d : ℝ) ≤ (c : ℝ) ^ (omegaRect F h + δ₁) := by
    calc (d : ℝ) ≤ U * (c : ℝ) ^ (omegaRect F h + δ₁ / 2) := hd_le
      _ ≤ (c : ℝ) ^ (δ₁ / 2) * (c : ℝ) ^ (omegaRect F h + δ₁ / 2) :=
          mul_le_mul_of_nonneg_right hUc (Real.rpow_nonneg hc0.le _)
      _ = (c : ℝ) ^ (omegaRect F h + δ₁) := by
          rw [← Real.rpow_add hc0]; congr 1; ring
  exact ⟨c, b, d, hc2, hb1, hb_lower, hb_upper, hd_ge, hd_upper, hrank⟩

/-- Extract a fixed constant base bilinear decomposition `(c, d)` of `Tensor.mm (c^a) (c^b) (c^e)`
for natural exponents `a b e : ℕ` and `0 < δ`. -/
theorem exists_base_mm_rank_of_gt_omegaTriple_nat (F : Type*) [Field F] {a b e : ℕ} {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (c d : ℕ), 2 ≤ c ∧
      max (c ^ a * c ^ b) (max (c ^ b * c ^ e) (c ^ a * c ^ e)) ≤ d ∧
      (d : ℝ) ≤ (c : ℝ) ^ (omegaTriple F a b e + δ) ∧
      Rank d (mm (c ^ a) (c ^ b) (c ^ e) : Tensor F _ _ _) := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hτ_gt : omegaTriple F a b e < omegaTriple F a b e + δ / 2 := by linarith
  obtain ⟨U, hU, hR⟩ := exists_rank_mm_of_gt_omegaTriple F ha hb he hτ_gt
  let c : ℕ := max 2 (⌈U ^ (2 / δ)⌉₊ + 1)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hUc : U ≤ (c : ℝ) ^ (δ / 2) := by
    have hlt : U ^ (2 / δ) < (c : ℝ) := by
      have h1 : U ^ (2 / δ) < ((⌈U ^ (2 / δ)⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.le_ceil _).trans_lt (lt_add_one _)
      exact h1.trans_le (by exact_mod_cast le_max_right 2 (⌈U ^ (2 / δ)⌉₊ + 1))
    calc U = (U ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul hU.le, show (2 / δ) * (δ / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ (c : ℝ) ^ (δ / 2) := (Real.rpow_lt_rpow (by positivity) hlt (by linarith)).le
  obtain ⟨d, hd_le, hrank⟩ := hR c hc1
  have hfl_a : Nat.floor ((c : ℝ) ^ (a : ℝ)) = c ^ a := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (c ^ a)
  have hfl_b : Nat.floor ((c : ℝ) ^ (b : ℝ)) = c ^ b := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (c ^ b)
  have hfl_e : Nat.floor ((c : ℝ) ^ (e : ℝ)) = c ^ e := by
    rw [Real.rpow_natCast]; exact_mod_cast Nat.floor_natCast (c ^ e)
  rw [hfl_a, hfl_b, hfl_e] at hrank
  have hca : 0 < c ^ a := pow_pos hc1 a
  have hcb : 0 < c ^ b := pow_pos hc1 b
  have hce : 0 < c ^ e := pow_pos hc1 e
  have hd_ge : max (c ^ a * c ^ b) (max (c ^ b * c ^ e) (c ^ a * c ^ e)) ≤ d :=
    max_le (mul_left_le_rank_mm hce hrank)
      (max_le (mul_mid_le_rank_mm hca hrank) (mul_right_le_rank_mm hcb hrank))
  have hd_upper : (d : ℝ) ≤ (c : ℝ) ^ (omegaTriple F a b e + δ) := by
    calc (d : ℝ) ≤ U * (c : ℝ) ^ (omegaTriple F a b e + δ / 2) := hd_le
      _ ≤ (c : ℝ) ^ (δ / 2) * (c : ℝ) ^ (omegaTriple F a b e + δ / 2) :=
          mul_le_mul_of_nonneg_right hUc (Real.rpow_nonneg hc0.le _)
      _ = (c : ℝ) ^ (omegaTriple F a b e + δ) := by
          rw [← Real.rpow_add hc0]; congr 1; ring
  exact ⟨c, d, hc2, hd_ge, hd_upper, hrank⟩

end Cslib.Circuits.Arithmetic.MatrixMultiplication
