module

public import CslibFrontier.Computability.Kolmogorov.TimeBounded
public import CslibFrontier.Crypto.Computational.GoldreichLevin.Decoding
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Kolmogorov.TimeBounded.Counting
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct Product Generator Reconstruction and Kolmogorov Distinguishers

This module defines the inner-product direct-product generator $\mathrm{DP}_{n, k}$ over
$\mathbb{F}_2$ and proves:

1. **Direct Product Reconstruction:**
   Combining a telescoping hybrid argument, Yao's next-bit parity predictor, reverse Markov, and
   Goldreich–Levin list decoding (`Cslib.Crypto.GoldreichLevin.decode_failure_le_half`), any
   two-sided $\varepsilon$-distinguisher $D$ for $\mathrm{DP}_{n, k}(x; U_{nk})$ yields an explicit
   randomized oracle reconstruction algorithm $R_{\mathrm{amp}}^D$ using advice length
   $k + m + 1 + \lceil \log_2 k \rceil + \lceil \log_2 T \rceil$ and failing to reconstruct $x$
   with probability at most $(1 - \varepsilon / (2k))^T$.
2. **Errorless Kolmogorov Distinguisher:**
   Any errorless predicate accepting all outputs of $\mathrm{DP}_{n, k}(x; \cdot)$ while rejecting
   all strings with $\mathrm{K}^t$-complexity exceeding $s$ achieves distinguishing advantage at
   least $1 - 2^{s + 1} / 2^{nk + k}$.
3. **Hitting-Set Derandomization:**
   Any hitting set for the reconstruction success predicate yields a deterministic reconstruction
   of $x$ using a seed from the hitting set and one advice string.

## Main definitions

* `CslibFrontier.Kolmogorov.dpGen`: the direct product generator $\mathrm{DP}_{n,k}(x; z)$.
* `CslibFrontier.Kolmogorov.acceptProb`: uniform acceptance probability on a finite domain.
* `CslibFrontier.Kolmogorov.dpHybridMap`, `CslibFrontier.Kolmogorov.dpHybridProb`:
  hybrid distributions interpolating between uniform randomness and $\mathrm{DP}_{n,k}$.
* `CslibFrontier.Kolmogorov.dpPredictor`: Yao next-bit parity predictor from a distinguisher.
* `CslibFrontier.Kolmogorov.dpReconstruct`, `CslibFrontier.Kolmogorov.dpReconstructAmp`:
  single-trial and $T$-trial amplified reconstruction algorithms.

## Main results

* `CslibFrontier.Kolmogorov.sum_dpHybridProb_sub`: exact telescoping hybrid identity.
* `CslibFrontier.Kolmogorov.avg_agreement_dpPredictor`: exact expected parity agreement
  $\frac{1}{2} + (p_{i+1} - p_i)$.
* `CslibFrontier.Kolmogorov.dpReconstruct_success_prob_ge`: single-trial success probability
  $\ge \varepsilon / (2k)$.
* `CslibFrontier.Kolmogorov.directProduct_reconstruction`: amplified two-sided direct-product
  reconstruction with failure probability $\le (1 - \varepsilon / (2k))^T$ and explicit advice
  complexity $k + m + 1 + \lceil \log_2 k \rceil + \lceil \log_2 T \rceil$.
* `CslibFrontier.Kolmogorov.dp_advantage_of_timeBoundedAt_distinguisher`: counting-based
  distinguishing advantage from $\mathrm{K}^t$-bounded acceptors.
* `CslibFrontier.Kolmogorov.deterministic_reconstruct_of_hittingSet`: hitting-set derandomization
  of randomized reconstruction.
-/

public section

namespace CslibFrontier.Kolmogorov

open Cslib Cslib.Crypto Cslib.Crypto.GoldreichLevin Cslib.Kolmogorov Cslib.Probability Finset

/-! ### Direct product generator and uniform acceptance probability -/

/-- The direct product generator $\mathrm{DP}_{n,k}(x; z_1, \dots, z_k) =
(z_1, \dots, z_k, \langle x, z_1 \rangle, \dots, \langle x, z_k \rangle)$ over $\mathbb{F}_2$. -/
def dpGen {n k : ℕ} (x : BitString n) (z : Fin k → BitString n) :
    (Fin k → BitString n) × BitString k :=
  (z, fun j => x ⬝ᵥ z j)

theorem dpGen_eq {n k : ℕ} (x : BitString n) (z : Fin k → BitString n) :
    dpGen x z = (z, fun j => x ⬝ᵥ z j) := by
  rw [dpGen]

/-- Uniform acceptance probability of a Boolean predicate on a nonempty finite type. -/
noncomputable def acceptProb {α : Type*} [Fintype α] (f : α → Bool) : ℝ :=
  ((Finset.univ.filter fun a => f a = true).card : ℝ) / (Fintype.card α : ℝ)

theorem acceptProb_eq_avg_ite {α : Type*} [Fintype α] (f : α → Bool) :
    acceptProb f = (∑ a : α, if f a = true then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  simp [acceptProb, Finset.sum_boole]

theorem acceptProb_nonneg {α : Type*} [Fintype α] (f : α → Bool) : 0 ≤ acceptProb f :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem acceptProb_le_one {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) :
    acceptProb f ≤ 1 := by
  unfold acceptProb
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast Finset.card_filter_le _ _

theorem acceptProb_not {α : Type*} [Fintype α] [Nonempty α] (f : α → Bool) :
    acceptProb (fun a => !f a) = 1 - acceptProb f := by
  have hpos : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [acceptProb_eq_avg_ite, acceptProb_eq_avg_ite]
  have hsum : (∑ a : α, if (!f a) = true then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ) - ∑ a : α, if f a = true then (1 : ℝ) else 0 := by
    have hpt : ∀ a : α, (if (!f a) = true then (1 : ℝ) else 0) +
        (if f a = true then (1 : ℝ) else 0) = 1 := by
      intro a; cases f a <;> norm_num
    have hadd : (∑ a : α, if (!f a) = true then (1 : ℝ) else 0) +
        (∑ a : α, if f a = true then (1 : ℝ) else 0) = (Fintype.card α : ℝ) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hpt]
      simp
    linarith
  rw [hsum, sub_div, div_self hpos]

/-- `GoldreichLevin.agreement` equals the uniform finite average of the agreement indicator. -/
theorem agreement_eq_avg_ite {n : ℕ} (predictor : BitString n → Bool) (x : BitString n) :
    agreement predictor x =
      (∑ r : BitString n, if predictor r = x ⬝ᵥ r then (1 : ℝ) else 0) /
        (Fintype.card (BitString n) : ℝ) := by
  rw [agreement, PMF.integral_eq_sum]
  rw [div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    score]

/-! ### Hybrid distributions and telescoping identity -/

/-- The `i`-th hybrid map interpolating between uniform `(z, w)` at `i = 0` and `dpGen x z` at
`i = Fin.last k`. -/
def dpHybridMap {n k : ℕ} (x : BitString n) (i : Fin (k + 1))
    (zw : (Fin k → BitString n) × BitString k) : (Fin k → BitString n) × BitString k :=
  (zw.1, fun j => if j.val < i.val then x ⬝ᵥ zw.1 j else zw.2 j)

/-- Acceptance probability of distinguisher `D` on the `i`-th hybrid distribution. -/
noncomputable def dpHybridProb {n k : ℕ}
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) (i : Fin (k + 1)) : ℝ :=
  acceptProb (fun zw => D (dpHybridMap x i zw))

theorem dpHybridProb_zero {n k : ℕ}
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) :
    dpHybridProb D x 0 = acceptProb D := by
  simp [dpHybridProb, dpHybridMap]

theorem dpHybridProb_last {n k : ℕ}
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) :
    dpHybridProb D x (Fin.last k) = acceptProb (fun z => D (dpGen x z)) := by
  rw [dpHybridProb, acceptProb_eq_avg_ite, acceptProb_eq_avg_ite]
  have hmap : ∀ zw : (Fin k → BitString n) × BitString k,
      dpHybridMap x (Fin.last k) zw = dpGen x zw.1 := by
    rintro ⟨z, w⟩
    ext1
    · rfl
    · funext j
      dsimp only [dpHybridMap, dpGen]
      rw [Fin.val_last]
      exact ite_eq_left_iff.mpr fun h => absurd j.isLt h
  simp_rw [hmap]
  rw [Fintype.sum_prod_type]
  have hconst : (∑ z : Fin k → BitString n, ∑ _w : BitString k,
        if D (dpGen x z) = true then (1 : ℝ) else 0) =
      (Fintype.card (BitString k) : ℝ) *
        ∑ z : Fin k → BitString n, if D (dpGen x z) = true then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hconst, Fintype.card_prod, Nat.cast_mul]
  have hpos : (Fintype.card (BitString k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hpos]

private theorem sum_fin_sub_telescope {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => rfl
    simp_rw [hcast]
    rw [ih (fun j => f j.castSucc)]
    simp [Fin.succ_last]

/-- Exact telescoping hybrid sum:
$\sum_{i=0}^{k-1} (p_{i+1} - p_i) = \Pr_z[D(\mathrm{DP}_{n,k}(x; z)) = 1] -
\Pr_{z,w}[D(z, w) = 1]$. -/
theorem sum_dpHybridProb_sub {n k : ℕ}
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) :
    ∑ i : Fin k, (dpHybridProb D x i.succ - dpHybridProb D x i.castSucc) =
      acceptProb (fun z => D (dpGen x z)) - acceptProb D := by
  rw [sum_fin_sub_telescope (dpHybridProb D x), dpHybridProb_last, dpHybridProb_zero]

/-- Pigeonhole over the `k` hybrid steps: there exists `i : Fin k` with hybrid gap `≥ ε / k`. -/
theorem exists_good_hybrid_index {n k : ℕ} (hk : 0 < k)
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) {ε : ℝ}
    (hadv : ε ≤ acceptProb (fun z => D (dpGen x z)) - acceptProb D) :
    ∃ i : Fin k, ε / (k : ℝ) ≤ dpHybridProb D x i.succ - dpHybridProb D x i.castSucc := by
  by_contra h
  push Not at h
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_lt : ∑ i : Fin k, (dpHybridProb D x i.succ - dpHybridProb D x i.castSucc) <
      ∑ _i : Fin k, ε / (k : ℝ) := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h i
  rw [sum_dpHybridProb_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (ne_of_gt hkpos)] at hsum_lt
  linarith

/-! ### Yao next-bit parity predictor and exact expected agreement -/

/-- Yao's next-bit parity predictor for index `i : Fin k`, using randomness `(z, w, b)` and
`k`-bit advice `pref` (of which only coordinates `j < i` are read). -/
def dpPredictor {n k : ℕ} (D : (Fin k → BitString n) × BitString k → Bool)
    (i : Fin k) (z : Fin k → BitString n) (w : BitString k) (b : Bool)
    (pref : BitString k) (r : BitString n) : Bool :=
  let z' : Fin k → BitString n := Function.update z i r
  let y' : BitString k := fun j =>
    if j.val < i.val then pref j
    else if j = i then b
    else w j
  if D (z', y') = true then b else !b

/-- Swap coordinate `i` of `z` with `r`: an involution on `(Fin k → BitString n) × BitString n`. -/
private def swapCoordEquiv {n k : ℕ} (i : Fin k) :
    ((Fin k → BitString n) × BitString n) ≃ ((Fin k → BitString n) × BitString n) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    ext1
    · funext j
      by_cases hj : j = i <;> simp [Function.update, hj]
    · simp [Function.update]
  right_inv p := by
    ext1
    · funext j
      by_cases hj : j = i <;> simp [Function.update, hj]
    · simp [Function.update]

/-- Replace coordinate `i` of `w` with `b`: an involution on `BitString k × Bool`. -/
private def swapBitEquiv {k : ℕ} (i : Fin k) :
    (BitString k × Bool) ≃ (BitString k × Bool) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by
    ext1
    · funext j
      by_cases hj : j = i <;> simp [Function.update, hj]
    · simp [Function.update]
  right_inv p := by
    ext1
    · funext j
      by_cases hj : j = i <;> simp [Function.update, hj]
    · simp [Function.update]

/-- **Exact Expected Agreement of Yao's Next-Bit Predictor:**
Averaged over uniform `(z, w, b)`, the Goldreich–Levin parity agreement of `dpPredictor` with `x`
equals $\frac{1}{2} + (p_{i+1} - p_i)$ exactly. -/
theorem avg_agreement_dpPredictor {n k : ℕ}
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) (i : Fin k) :
    (∑ p : (Fin k → BitString n) × BitString k × Bool,
        agreement (dpPredictor D i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) x) /
      (Fintype.card ((Fin k → BitString n) × BitString k × Bool) : ℝ) =
      1 / 2 + (dpHybridProb D x i.succ - dpHybridProb D x i.castSucc) := by
  let Z := Fin k → BitString n
  let W := BitString k
  let R := BitString n
  have hZpos : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hWpos : (Fintype.card W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hRpos : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let mkTuple : Z → W → R → Bool → Z × W := fun z w r b =>
    (Function.update z i r,
      fun j => if j.val < i.val then x ⬝ᵥ z j else if j = i then b else w j)
  have hbool : ∀ (z : Z) (w : W) (r : R),
      (∑ b : Bool, if dpPredictor D i z w b (fun j => x ⬝ᵥ z j) r = x ⬝ᵥ r then (1 : ℝ) else 0) =
        1 + 2 * (if D (mkTuple z w r (x ⬝ᵥ r)) = true then (1 : ℝ) else 0) -
          ∑ b : Bool, (if D (mkTuple z w r b) = true then (1 : ℝ) else 0) := by
    intro z w r
    simp only [Fintype.sum_bool, dpPredictor]
    have ht : (Function.update z i r,
        fun j => if j.val < i.val then x ⬝ᵥ z j else if j = i then true else w j) =
        mkTuple z w r true := rfl
    have hf : (Function.update z i r,
        fun j => if j.val < i.val then x ⬝ᵥ z j else if j = i then false else w j) =
        mkTuple z w r false := rfl
    rw [ht, hf]
    cases hx : x ⬝ᵥ r <;> cases h1 : D (mkTuple z w r true) <;>
      cases h0 : D (mkTuple z w r false) <;> norm_num
  have hsum_succ :
      (∑ z : Z, ∑ w : W, ∑ r : R,
          if D (mkTuple z w r (x ⬝ᵥ r)) = true then (1 : ℝ) else 0) =
        (Fintype.card R : ℝ) * (Fintype.card Z : ℝ) * (Fintype.card W : ℝ) *
          dpHybridProb D x i.succ := by
    have hswap : (∑ z : Z, ∑ w : W, ∑ r : R,
          if D (mkTuple z w r (x ⬝ᵥ r)) = true then (1 : ℝ) else 0) =
        ∑ w : W, ∑ zr : Z × R,
          if D (dpHybridMap x i.succ (zr.1, w)) = true then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (swapCoordEquiv i) _ _ fun ⟨z, r⟩ => ?_
      have heq : mkTuple z w r (x ⬝ᵥ r) = dpHybridMap x i.succ (Function.update z i r, w) := by
        ext1
        · rfl
        · funext j
          dsimp only [mkTuple, dpHybridMap]
          by_cases hlt : j.val < i.val
          · have hne : j ≠ i := fun h => by omega
            have hlt' : j.val < i.succ.val := by simp; omega
            simp only [hlt, hlt', ↓reduceIte, Function.update_of_ne hne]
          · by_cases hji : j = i
            · subst hji
              have hlt' : j.val < j.succ.val := by simp
              simp only [hlt, hlt', ↓reduceIte, Function.update_self]
            · have hne_val : j.val ≠ i.val := fun h => hji (Fin.ext h)
              have hnot : ¬ j.val < i.succ.val := by simp; omega
              simp only [hlt, hji, hnot, ↓reduceIte]
      rw [heq]; rfl
    rw [hswap]
    have hconst : (∑ w : W, ∑ zr : Z × R,
          if D (dpHybridMap x i.succ (zr.1, w)) = true then (1 : ℝ) else 0) =
        (Fintype.card R : ℝ) * ∑ w : W, ∑ z : Z,
          if D (dpHybridMap x i.succ (z, w)) = true then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    rw [hconst, dpHybridProb, acceptProb_eq_avg_ite, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_comm]
    dsimp only [Z, W]
    field_simp [hZpos, hWpos]
  have hsum_cast :
      (∑ z : Z, ∑ w : W, ∑ r : R, ∑ b : Bool,
          if D (mkTuple z w r b) = true then (1 : ℝ) else 0) =
        2 * (Fintype.card R : ℝ) * (Fintype.card Z : ℝ) * (Fintype.card W : ℝ) *
          dpHybridProb D x i.castSucc := by
    have hswap : (∑ z : Z, ∑ w : W, ∑ r : R, ∑ b : Bool,
          if D (mkTuple z w r b) = true then (1 : ℝ) else 0) =
        ∑ zr : Z × R, ∑ wb : W × Bool,
          if D (dpHybridMap x i.castSucc (zr.1, wb.1)) = true then (1 : ℝ) else 0 := by
      have hreord : (∑ z : Z, ∑ w : W, ∑ r : R, ∑ b : Bool,
            if D (mkTuple z w r b) = true then (1 : ℝ) else 0) =
          ∑ zr : Z × R, ∑ wb : W × Bool,
            if D (mkTuple zr.1 wb.1 zr.2 wb.2) = true then (1 : ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fintype.sum_prod_type]
      rw [hreord]
      refine Fintype.sum_equiv (swapCoordEquiv i) _ _ fun ⟨z, r⟩ => ?_
      refine Fintype.sum_equiv (swapBitEquiv i) _ _ fun ⟨w, b⟩ => ?_
      have heq : mkTuple z w r b =
          dpHybridMap x i.castSucc (Function.update z i r, Function.update w i b) := by
        ext1
        · rfl
        · funext j
          dsimp only [mkTuple, dpHybridMap, Fin.val_castSucc]
          by_cases hlt : j.val < i.val
          · have hne : j ≠ i := fun h => by omega
            simp only [hlt, ↓reduceIte, Function.update_of_ne hne]
          · by_cases hji : j = i
            · subst hji
              simp only [hlt, ↓reduceIte, Function.update_self]
            · simp only [hlt, hji, ↓reduceIte, Function.update_of_ne hji]
      rw [heq]; rfl
    rw [hswap]
    have hinner : ∀ z : Z, (∑ wb : W × Bool,
          if D (dpHybridMap x i.castSucc (z, wb.1)) = true then (1 : ℝ) else 0) =
        2 * ∑ w : W, if D (dpHybridMap x i.castSucc (z, w)) = true then (1 : ℝ) else 0 := by
      intro z
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Fintype.sum_bool]
      ring
    have hconst : (∑ zr : Z × R, ∑ wb : W × Bool,
          if D (dpHybridMap x i.castSucc (zr.1, wb.1)) = true then (1 : ℝ) else 0) =
        2 * (Fintype.card R : ℝ) * ∑ z : Z, ∑ w : W,
          if D (dpHybridMap x i.castSucc (z, w)) = true then (1 : ℝ) else 0 := by
      simp_rw [hinner]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [show (∑ _y : R, 2 * ∑ w : W,
            if D (dpHybridMap x i.castSucc (z, w)) = true then (1 : ℝ) else 0) =
          (Fintype.card R : ℝ) * (2 * ∑ w : W,
            if D (dpHybridMap x i.castSucc (z, w)) = true then (1 : ℝ) else 0) by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]]
      ring
    rw [hconst, dpHybridProb, acceptProb_eq_avg_ite, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul]
    dsimp only [Z, W]
    field_simp [hZpos, hWpos]
  have hmain :
      (∑ p : Z × W × Bool,
          agreement (dpPredictor D i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) x) =
        ((Fintype.card R : ℝ) * (Fintype.card Z : ℝ) * (Fintype.card W : ℝ) +
          2 * ((Fintype.card R : ℝ) * (Fintype.card Z : ℝ) * (Fintype.card W : ℝ) *
            dpHybridProb D x i.succ) -
          2 * (Fintype.card R : ℝ) * (Fintype.card Z : ℝ) * (Fintype.card W : ℝ) *
            dpHybridProb D x i.castSucc) / (Fintype.card R : ℝ) := by
    simp_rw [agreement_eq_avg_ite, ← Finset.sum_div]
    congr 1
    calc (∑ p : Z × W × Bool, ∑ r : R,
            if dpPredictor D i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j) r = x ⬝ᵥ r
            then (1 : ℝ) else 0)
        = ∑ z : Z, ∑ w : W, ∑ r : R, ∑ b : Bool,
            if dpPredictor D i z w b (fun j => x ⬝ᵥ z j) r = x ⬝ᵥ r
            then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
      _ = ∑ z : Z, ∑ w : W, ∑ r : R,
            (1 + 2 * (if D (mkTuple z w r (x ⬝ᵥ r)) = true then (1 : ℝ) else 0) -
              ∑ b : Bool, if D (mkTuple z w r b) = true then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ =>
            Finset.sum_congr rfl fun r _ => hbool z w r
      _ = (∑ _z : Z, ∑ _w : W, ∑ _r : R, (1 : ℝ)) +
            2 * (∑ z : Z, ∑ w : W, ∑ r : R,
              if D (mkTuple z w r (x ⬝ᵥ r)) = true then (1 : ℝ) else 0) -
            (∑ z : Z, ∑ w : W, ∑ r : R, ∑ b : Bool,
              if D (mkTuple z w r b) = true then (1 : ℝ) else 0) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by
          rw [hsum_succ, hsum_cast]
          simp [Finset.sum_const, Finset.card_univ]
          ring
  rw [hmain]
  have hcard : (Fintype.card (Z × W × Bool) : ℝ) =
      (Fintype.card Z : ℝ) * (Fintype.card W : ℝ) * 2 := by
    simp [Fintype.card_prod, Fintype.card_bool]
    ring
  rw [hcard]
  field_simp [hZpos, hWpos, hRpos]
  ring

/-! ### Reverse Markov and single-trial / amplified reconstruction -/

private theorem card_filter_add_card_filter_not_real {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℝ) + ((Finset.univ.filter fun a => ¬p a).card : ℝ) =
      (Fintype.card α : ℝ) := by
  have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
    (p := p) (f := fun _ => (1 : ℝ))
  simpa using h

/-- Reverse Markov for `[0, 1]`-bounded averages: if `avg f ≥ 1/2 + δ` with `f ≤ 1`, then at least
a `δ`-fraction of points satisfy `f a ≥ 1/2 + δ / 2`. -/
theorem reverse_markov_unit {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hle : ∀ a, f a ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (havg : 1 / 2 + δ ≤ (∑ a : α, f a) / (Fintype.card α : ℝ)) :
    δ ≤ ((Finset.univ.filter fun a => 1 / 2 + δ / 2 ≤ f a).card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  set G := Finset.univ.filter fun a => 1 / 2 + δ / 2 ≤ f a
  set B := Finset.univ.filter fun a => ¬(1 / 2 + δ / 2 ≤ f a)
  have hsplit : ∑ a : α, f a = (∑ a ∈ G, f a) + ∑ a ∈ B, f a :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f).symm
  have hG : ∑ a ∈ G, f a ≤ (G.card : ℝ) := by
    calc ∑ a ∈ G, f a ≤ ∑ _a ∈ G, (1 : ℝ) := Finset.sum_le_sum fun a _ => hle a
      _ = (G.card : ℝ) := by simp
  have hB : ∑ a ∈ B, f a ≤ (1 / 2 + δ / 2) * (B.card : ℝ) := by
    calc ∑ a ∈ B, f a ≤ ∑ _a ∈ B, (1 / 2 + δ / 2) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hnot := (Finset.mem_filter.mp ha).2
          linarith
      _ = (1 / 2 + δ / 2) * (B.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_add : (G.card : ℝ) + (B.card : ℝ) = (Fintype.card α : ℝ) :=
    card_filter_add_card_filter_not_real (fun a => 1 / 2 + δ / 2 ≤ f a)
  have hsum_ge : (1 / 2 + δ) * (Fintype.card α : ℝ) ≤ ∑ a : α, f a :=
    (le_div_iff₀ hcard_pos).mp havg
  rw [le_div_iff₀ hcard_pos]
  nlinarith

/-- One random trial of the direct product reconstruction algorithm:
randomness `(z, w, b, masks)`. -/
abbrev DPTrialRand (n k m : ℕ) :=
  ((Fin k → BitString n) × BitString k × Bool) × (Fin m → BitString n)

/-- Single-trial advice: sign bit `flip`, hybrid index `i`, prefix parities `pref : BitString k`,
and Goldreich–Levin candidate index `guess : BitString m`. -/
abbrev DPTrialAdvice (k m : ℕ) := Bool × Fin k × BitString k × BitString m

/-- Single-trial direct product reconstruction algorithm $R^D(\omega; \alpha)$. -/
def dpReconstruct {n k m : ℕ}
    (D : (Fin k → BitString n) × BitString k → Bool)
    (ω : DPTrialRand n k m) (α : DPTrialAdvice k m) : BitString n :=
  let D' := if α.1 then fun q => !D q else D
  candidate (dpPredictor D' α.2.1 ω.1.1 ω.1.2.1 ω.1.2.2 α.2.2.1) ω.2 α.2.2.2

/-- **Single-Trial Reconstruction Guarantee:**
If `D` distinguishes `dpGen x` from uniform by `|Pr[D(DP) = 1] - Pr[D(U) = 1]| ≥ ε > 0`, and
`2^m - 1 ≥ 2 * n * k^2 / ε^2` (`m > 0`), then over uniform single-trial randomness `ω`,
the probability that `∃ α, dpReconstruct D ω α = x` is at least `ε / (2 * k)`. -/
theorem dpReconstruct_success_prob_ge {n k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) {ε : ℝ} (hε : 0 < ε)
    (hadv : ε ≤ |acceptProb (fun z => D (dpGen x z)) - acceptProb D|)
    (hm_size : (n : ℝ) ≤ 2 * (ε / (2 * (k : ℝ))) ^ 2 * (2 ^ m - 1 : ℕ)) :
    ε / (2 * (k : ℝ)) ≤
      ((Finset.univ.filter fun ω : DPTrialRand n k m =>
          ∃ α : DPTrialAdvice k m, dpReconstruct D ω α = x).card : ℝ) /
        (Fintype.card (DPTrialRand n k m) : ℝ) := by
  classical
  obtain ⟨flip, hsigned⟩ : ∃ flip : Bool,
      let D' := if flip then fun q => !D q else D
      ε ≤ acceptProb (fun z => D' (dpGen x z)) - acceptProb D' := by
    by_cases hsign : 0 ≤ acceptProb (fun z => D (dpGen x z)) - acceptProb D
    · refine ⟨false, ?_⟩
      simpa [abs_of_nonneg hsign] using hadv
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte, acceptProb_not]
      have hneg := abs_of_neg (lt_of_not_ge hsign)
      linarith
  let D' := if flip then fun q => !D q else D
  obtain ⟨i, hi⟩ := exists_good_hybrid_index hk D' x hsigned
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hδpos : 0 < ε / (k : ℝ) := div_pos hε hkpos
  have havg : 1 / 2 + ε / (k : ℝ) ≤
      (∑ p : (Fin k → BitString n) × BitString k × Bool,
          agreement (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) x) /
        (Fintype.card ((Fin k → BitString n) × BitString k × Bool) : ℝ) := by
    rw [avg_agreement_dpPredictor]
    linarith
  let P := (Fin k → BitString n) × BitString k × Bool
  let M := Fin m → BitString n
  let GoodP := Finset.univ.filter fun p : P =>
    1 / 2 + (ε / (k : ℝ)) / 2 ≤
      agreement (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) x
  have hGoodP : ε / (k : ℝ) ≤ (GoodP.card : ℝ) / (Fintype.card P : ℝ) :=
    reverse_markov_unit
      (fun p : P => agreement (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) x)
      (fun p => agreement_le_one _ x) hδpos.le havg
  have hGL : ∀ p ∈ GoodP,
      (Fintype.card M : ℝ) / 2 ≤
        ((Finset.univ.filter fun masks : M =>
            ∃ guess : BitString m,
              candidate (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks guess =
                x).card : ℝ) := by
    intro p hp
    have hagr : 1 / 2 + ε / (2 * (k : ℝ)) ≤
        agreement (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) x := by
      have := (Finset.mem_filter.mp hp).2
      have heq : (ε / (k : ℝ)) / 2 = ε / (2 * (k : ℝ)) := by ring
      linarith
    have hfail := decode_failure_le_half
      (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) x
      (ε / (2 * (k : ℝ))) (by positivity) hm hagr hm_size
    rw [decode, PMF.toOuterMeasure_map_apply] at hfail
    change (PMF.uniformOfFintype M).toOuterMeasure
      {masks | x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks} ≤
      1 / 2 at hfail
    have hmeas : (PMF.uniformOfFintype M).toOuterMeasure
        {masks | x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks} =
        ((Finset.univ.filter fun masks : M =>
          x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks).card :
            ENNReal) / (Fintype.card M : ENNReal) := by
      rw [PMF.toOuterMeasure_apply]
      have htsum : (∑' masks : M,
            ({masks | x ∉ candidates
              (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks}.indicator
              (PMF.uniformOfFintype M)) masks) =
          ∑ masks ∈ Finset.univ.filter (fun masks : M =>
            x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks),
            (Fintype.card M : ENNReal)⁻¹ := by
        rw [tsum_fintype, Finset.sum_filter]
        refine Finset.sum_congr rfl fun masks _ => ?_
        by_cases hmem :
            x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks
        · simp [Set.indicator, hmem, PMF.uniformOfFintype_apply]
        · simp [Set.indicator, hmem]
      rw [htsum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hmeas] at hfail
    have hMpos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
    have hfail_real :
        ((Finset.univ.filter fun masks : M =>
            x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks).card :
              ℝ) / (Fintype.card M : ℝ) ≤ 1 / 2 := by
      have hto := ENNReal.toReal_mono (by simp) hfail
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hto
      simpa using hto
    have hcomp :
        ((Finset.univ.filter fun masks : M =>
            x ∈ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks).card :
              ℝ) +
        ((Finset.univ.filter fun masks : M =>
            x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks).card :
              ℝ) = (Fintype.card M : ℝ) :=
      card_filter_add_card_filter_not_real
        (fun masks : M =>
          x ∈ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks)
    have hmem_iff : ∀ masks : M,
        x ∈ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks ↔
          ∃ guess : BitString m,
            candidate (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks guess = x := by
      intro masks
      simp [candidates]
    have hcard_eq :
        (Finset.univ.filter fun masks : M =>
          x ∈ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks).card =
        (Finset.univ.filter fun masks : M =>
          ∃ guess : BitString m,
            candidate (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks guess =
              x).card := by
      congr 1; ext masks; simp [hmem_iff]
    rw [hcard_eq] at hcomp
    have hfail_mul :
        ((Finset.univ.filter fun masks : M =>
          x ∉ candidates (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks).card :
            ℝ) ≤ (Fintype.card M : ℝ) / 2 := by
      have := (div_le_iff₀ hMpos).mp hfail_real
      linarith
    linarith
  let Succ := Finset.univ.filter fun ω : P × M =>
    ∃ α : DPTrialAdvice k m, dpReconstruct D ω α = x
  let slice : P → Finset (P × M) := fun p =>
    (Finset.univ.filter fun masks : M =>
      ∃ guess : BitString m,
        candidate (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks guess = x).map
      ⟨fun masks => (p, masks), fun _ _ h => (Prod.mk.inj h).2⟩
  have hSucc_ge : (GoodP.card : ℝ) * ((Fintype.card M : ℝ) / 2) ≤ (Succ.card : ℝ) := by
    have hsub : GoodP.biUnion slice ⊆ Succ := by
      intro ⟨p, masks⟩ hmem
      simp only [slice, Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and] at hmem
      rcases hmem with ⟨p', _, masks', ⟨guess, hguess⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨(flip, i, (fun j => x ⬝ᵥ p'.1 j), guess), hguess⟩⟩
    have hcard_le : (GoodP.biUnion slice).card ≤ Succ.card :=
      Finset.card_le_card hsub
    have hdisj : Set.PairwiseDisjoint (GoodP : Set P) slice := by
      intro p₁ _ p₂ _ hne
      change Disjoint (slice p₁) (slice p₂)
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      simp only [slice, Finset.mem_map] at hq₁ hq₂
      rcases hq₁ with ⟨_, _, rfl⟩
      rcases hq₂ with ⟨_, _, hpair⟩
      exact hne (Prod.mk.inj hpair).1.symm
    rw [Finset.card_biUnion hdisj] at hcard_le
    calc (GoodP.card : ℝ) * ((Fintype.card M : ℝ) / 2)
        = ∑ _p ∈ GoodP, ((Fintype.card M : ℝ) / 2) := by simp
      _ ≤ ∑ p ∈ GoodP,
            ((Finset.univ.filter fun masks : M =>
              ∃ guess : BitString m,
                candidate (dpPredictor D' i p.1 p.2.1 p.2.2 (fun j => x ⬝ᵥ p.1 j)) masks guess =
                  x).card : ℝ) := Finset.sum_le_sum hGL
      _ = ((∑ p ∈ GoodP, (slice p).card : ℕ) : ℝ) := by
          simp [slice, Nat.cast_sum]
      _ ≤ (Succ.card : ℝ) := Nat.cast_le.mpr hcard_le
  have hPpos : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  have hMpos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hPMpos : (0 : ℝ) < Fintype.card (P × M) := Nat.cast_pos.mpr Fintype.card_pos
  have hGoodP_mul : ε / (k : ℝ) * (Fintype.card P : ℝ) ≤ (GoodP.card : ℝ) :=
    (le_div_iff₀ hPpos).mp hGoodP
  rw [le_div_iff₀ hPMpos]
  have hcard_prod : (Fintype.card (P × M) : ℝ) = (Fintype.card P : ℝ) * (Fintype.card M : ℝ) := by
    exact_mod_cast Fintype.card_prod P M
  rw [hcard_prod]
  have hmul : (ε / (k : ℝ) * (Fintype.card P : ℝ)) * ((Fintype.card M : ℝ) / 2) ≤
      (GoodP.card : ℝ) * ((Fintype.card M : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hGoodP_mul (by positivity)
  have hring : ε / (2 * (k : ℝ)) * ((Fintype.card P : ℝ) * (Fintype.card M : ℝ)) =
      (ε / (k : ℝ) * (Fintype.card P : ℝ)) * ((Fintype.card M : ℝ) / 2) := by ring
  linarith

/-- Amplified `T`-trial direct product reconstruction algorithm $R_{\mathrm{amp}}^D$. -/
def dpReconstructAmp {n k m T : ℕ}
    (D : (Fin k → BitString n) × BitString k → Bool)
    (ω : Fin T → DPTrialRand n k m) (α : Fin T × DPTrialAdvice k m) : BitString n :=
  dpReconstruct D (ω α.1) α.2

/-- Exact bit-length of the amplified advice
`(t : Fin T, flip : Bool, i : Fin k, pref : BitString k, guess : BitString m)`:
equals `k + m + 1 + ⌈log₂ k⌉ + ⌈log₂ T⌉`. -/
def dpAdviceBits (k m T : ℕ) : ℕ :=
  k + m + 1 + Nat.clog 2 k + Nat.clog 2 T

theorem card_dpAdvice_le (k m T : ℕ) :
    Fintype.card (Fin T × DPTrialAdvice k m) ≤ 2 ^ dpAdviceBits k m T := by
  have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have hT : T ≤ 2 ^ Nat.clog 2 T := Nat.le_pow_clog (by norm_num) T
  simp only [DPTrialAdvice, BitString, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, dpAdviceBits]
  calc T * (2 * (k * (2 ^ k * 2 ^ m)))
      ≤ 2 ^ Nat.clog 2 T * (2 * (2 ^ Nat.clog 2 k * (2 ^ k * 2 ^ m))) := by gcongr
    _ = 2 ^ (k + m + 1 + Nat.clog 2 k + Nat.clog 2 T) := by
        simp only [pow_add, pow_one]; ring

/-- **Amplified Two-Sided Direct Product Reconstruction:**
For every $x \in \{0,1\}^n$, every $k, m, T > 0$, and every distinguisher $D$ satisfying
$$|\Pr_z[D(\mathrm{DP}_{n,k}(x; z)) = 1] - \Pr_{z, w}[D(z, w) = 1]| \ge \varepsilon > 0$$
with $2^m - 1 \ge 2 n k^2 / \varepsilon^2$, the $T$-trial oracle reconstruction algorithm
`dpReconstructAmp` fails to reconstruct $x$ (across all advice strings of bit-length
`dpAdviceBits k m T`) with probability at most $(1 - \varepsilon / (2k))^T$. -/
theorem directProduct_reconstruction {n k m T : ℕ} (hk : 0 < k) (hm : 0 < m)
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n) {ε : ℝ} (hε : 0 < ε)
    (hadv : ε ≤ |acceptProb (fun z => D (dpGen x z)) - acceptProb D|)
    (hm_size : (n : ℝ) ≤ 2 * (ε / (2 * (k : ℝ))) ^ 2 * (2 ^ m - 1 : ℕ)) :
    ((Finset.univ.filter fun ω : Fin T → DPTrialRand n k m =>
        ∀ α : Fin T × DPTrialAdvice k m, dpReconstructAmp D ω α ≠ x).card : ℝ) /
      (Fintype.card (Fin T → DPTrialRand n k m) : ℝ) ≤
      (1 - ε / (2 * (k : ℝ))) ^ T := by
  classical
  let Ω := DPTrialRand n k m
  let Bad := Finset.univ.filter fun ω : Ω =>
    ∀ α : DPTrialAdvice k m, dpReconstruct D ω α ≠ x
  let Succ := Finset.univ.filter fun ω : Ω =>
    ∃ α : DPTrialAdvice k m, dpReconstruct D ω α = x
  have hSucc := dpReconstruct_success_prob_ge hk hm D x hε hadv hm_size
  have hΩpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hpart : (Bad.card : ℝ) + (Succ.card : ℝ) = (Fintype.card Ω : ℝ) := by
    have hcomp : Bad = Finset.univ.filter fun ω : Ω =>
        ¬∃ α : DPTrialAdvice k m, dpReconstruct D ω α = x := by
      ext ω; simp [Bad]
    rw [hcomp, add_comm]
    exact card_filter_add_card_filter_not_real
      (fun ω : Ω => ∃ α : DPTrialAdvice k m, dpReconstruct D ω α = x)
  have hBad_prob : (Bad.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 1 - ε / (2 * (k : ℝ)) := by
    have h1 : (Bad.card : ℝ) / (Fintype.card Ω : ℝ) + (Succ.card : ℝ) / (Fintype.card Ω : ℝ) =
        1 := by
      rw [← add_div, hpart, div_self (ne_of_gt hΩpos)]
    linarith
  have hpi : (Finset.univ.filter fun ω : Fin T → Ω =>
      ∀ α : Fin T × DPTrialAdvice k m, dpReconstructAmp D ω α ≠ x) =
      Fintype.piFinset (fun _ : Fin T => Bad) := by
    ext ω
    simp [Bad, dpReconstructAmp, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_pow, ← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hΩpos.le) hBad_prob T

/-! ### Errorless Kolmogorov complexity distinguisher -/

/-- If a distinguisher `D` on `(Fin k → BitString n) × BitString k` accepts every output of
`dpGen x`, and every accepted string `y` has `timeBoundedAt t (enc y) ≤ s` under an injective
encoding `enc`, then `D` distinguishes `dpGen x` from uniform by at least
`1 - 2 ^ (s + 1) / 2 ^ (k * n + k)`. -/
theorem dp_advantage_of_timeBoundedAt_distinguisher {n k t s : ℕ}
    {enc : (Fin k → BitString n) × BitString k → List Bool} (henc : enc.Injective)
    (D : (Fin k → BitString n) × BitString k → Bool) (x : BitString n)
    (haccept : ∀ z, D (dpGen x z) = true)
    (hK : ∀ y, D y = true → timeBoundedAt t (enc y) ≤ s) :
    1 - (2 ^ (s + 1) : ℝ) / (2 ^ (k * n + k) : ℝ) ≤
      acceptProb (fun z => D (dpGen x z)) - acceptProb D := by
  have hcard_dom : Fintype.card ((Fin k → BitString n) × BitString k) = 2 ^ (k * n + k) := by
    simp only [BitString, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, ← pow_add, mul_comm n k]
  have h1 : acceptProb (fun z => D (dpGen x z)) = 1 := by
    unfold acceptProb
    have hfilt : (Finset.univ.filter fun z : Fin k → BitString n => D (dpGen x z) = true) =
        Finset.univ := by
      ext z; simp [haccept z]
    rw [hfilt, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hsub : (Finset.univ.filter fun y => D y = true) ⊆
      Finset.univ.filter fun y => timeBoundedAt t (enc y) ≤ s := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK y (Finset.mem_filter.mp hy).2⟩
  have hlt : (Finset.univ.filter fun y => D y = true).card < 2 ^ (s + 1) :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (card_filter_timeBoundedAt_le_lt henc t s)
  have haccD : acceptProb D ≤ (2 ^ (s + 1) : ℝ) / (2 ^ (k * n + k) : ℝ) := by
    unfold acceptProb
    rw [hcard_dom]
    push_cast
    have hcast : ((Finset.univ.filter fun y => D y = true).card : ℝ) ≤ (2 ^ (s + 1) : ℝ) := by
      exact_mod_cast hlt.le
    exact div_le_div_of_nonneg_right hcast (pow_nonneg (by norm_num) _)
  linarith

/-! ### Hitting-set derandomization of randomized reconstruction -/

/-- If `H : Fin M → Ω` hits every Boolean predicate `P ∈ 𝒞` with `acceptProb P ≥ δ`, and the
reconstruction success predicate `fun ω => decide (∃ α : A, R ω α = x)` lies in `𝒞` with
acceptance probability at least `δ`, then there exists a seed `s : Fin M` and advice `α : A`
deterministically reconstructing `x`. -/
theorem deterministic_reconstruct_of_hittingSet {Ω A X : Type*} [Fintype Ω] [Fintype A]
    [DecidableEq X] {M : ℕ} (H : Fin M → Ω) (𝒞 : Set (Ω → Bool)) {δ : ℝ}
    (hHSG : ∀ P ∈ 𝒞, δ ≤ acceptProb P → ∃ s : Fin M, P (H s) = true)
    (R : Ω → A → X) (x : X)
    (hmem : (fun ω : Ω => decide (∃ α : A, R ω α = x)) ∈ 𝒞)
    (hdens : δ ≤ acceptProb (fun ω : Ω => decide (∃ α : A, R ω α = x))) :
    ∃ (s : Fin M) (α : A), R (H s) α = x := by
  obtain ⟨s, hs⟩ := hHSG _ hmem hdens
  obtain ⟨α, hα⟩ := of_decide_eq_true hs
  exact ⟨s, α, hα⟩

end CslibFrontier.Kolmogorov
