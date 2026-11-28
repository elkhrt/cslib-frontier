module

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.IID
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.Entropy.Pi
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy Distance to Uniform and Keyed Multi-Sample Pseudorandomness

Relates the Shannon entropy gap `log₂ |S| - H(X)` of a finite distribution to its statistical
distance from the uniform distribution on `S`, and deduces a multi-sample-to-single-sample
bound for keyed families of distributions over bitstrings.

## Main results

- `CslibFrontier.Probability.Entropy.two_mul_dist_sq_le_logb_card_sub_entropy`:
  binary-logarithm Pinsker inequality `2 · dist(p, U_S)^2 ≤ log₂ |S| - H(p)`.
- `CslibFrontier.Probability.Entropy.entropy_gap_bounds_of_dist_le`:
  two-sided entropy-gap bounds `2 ε² ≤ log₂ |S| - H(p) ≤ 2 ε log₂ |S| + 2 √ε` for
  `ε = dist(p, U_S) ≤ 1/4`.
- `CslibFrontier.Probability.Entropy.conditionalEntropy_fin_le_sum`:
  chain-rule subadditivity `H(X_1, ..., X_m | K) ≤ ∑_i H(X_i | K)`.
- `CslibFrontier.Probability.Entropy.dist_key_sample_le_sqrt_sub_conditionalEntropy`:
  average Pinsker bound `dist((K, X), (K, U_n)) ≤ √((n - H(X | K)) / 2)`.
- `CslibFrontier.Probability.Entropy.dist_key_sample_uniform_le`:
  if a joint `m`-tuple `(K, X_1, ..., X_m)` has identical `(K, X_i)` marginals and
  `(X_1, ..., X_m)` is `ε`-close to uniform on `({0,1}^n)^m`, then `(K, X)` is
  `√(2 ε n + 2 √ε / m + H(K) / m)`-close to `(K, U_n)`.
- `CslibFrontier.Probability.Entropy.dist_key_sample_uniform_le_of_forall`:
  limiting bound `√(2 ε n)` when `m`-sample `ε`-closeness holds for every `m > 0`.
- `CslibFrontier.Probability.Entropy.dist_uniform_key_sample_le`:
  specialization to a uniform `ℓ`-bit key and `m` i.i.d. samples.
-/

public section

namespace CslibFrontier.Probability.Entropy

open Cslib Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal NNReal unitInterval

/-- On `[0, 1/4]`, the continuity modulus `(1 + ε) * h₂(ε / (1 + ε))` is bounded by `2 √ε`. -/
private theorem entropyModulus_le_two_sqrt {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    (1 + ε) * Real.binEntropy (ε / (1 + ε)) / Real.log 2 ≤ 2 * Real.sqrt ε := by
  rcases hε0.eq_or_lt with rfl | hpos
  · simp
  set u := Real.sqrt ε with hu_def
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hpos
  have hu_sq : u ^ 2 = ε := Real.sq_sqrt hε0
  have hu_le : u ≤ 1 / 2 := by nlinarith
  have h1 : 0 < 1 + ε := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hbin : (1 + ε) * Real.binEntropy (ε / (1 + ε)) =
      (1 + ε) * Real.log (1 + ε) - ε * Real.log ε := by
    have hsub : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp; ring
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsub, Real.negMulLog, Real.negMulLog,
      Real.log_div hpos.ne' h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_one, zero_sub]
    field_simp
    ring
  have hlog_add : Real.log (1 + u ^ 2) ≤ u ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2)
    linarith
  have hlog_inv : -Real.log u ≤ 1 / (2 * u) - 1 + Real.log 2 := by
    have hpos' : 0 < 1 / (2 * u) := by positivity
    have hle := Real.log_le_sub_one_of_pos hpos'
    have heq : Real.log (1 / (2 * u)) = -Real.log 2 - Real.log u := by
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero hu_pos.ne']
      ring
    linarith
  have hlog_eps : -ε * Real.log ε ≤ u - 2 * (1 - Real.log 2) * u ^ 2 := by
    have hlog_sq : Real.log ε = 2 * Real.log u := by
      rw [← hu_sq, Real.log_pow]
      ring
    rw [hlog_sq, ← hu_sq]
    have hmul := mul_le_mul_of_nonneg_left hlog_inv (show 0 ≤ 2 * u ^ 2 by positivity)
    have hsimp : 2 * u ^ 2 * (1 / (2 * u) - 1 + Real.log 2) =
        u - 2 * (1 - Real.log 2) * u ^ 2 := by
      field_simp
      ring
    linarith
  have hnum : (1 + ε) * Real.log (1 + ε) - ε * Real.log ε ≤ 2 * Real.log 2 * u := by
    have h1mul : (1 + u ^ 2) * Real.log (1 + u ^ 2) ≤ u ^ 2 + u ^ 4 := by
      have := mul_le_mul_of_nonneg_left hlog_add (show 0 ≤ 1 + u ^ 2 by positivity)
      linarith
    have hcubic : u ^ 3 ≤ (2 * Real.log 2 - 1) * (1 - u) := by
      have hu3 : u ^ 3 ≤ 1 / 8 := by nlinarith
      have h1u : 1 / 2 ≤ 1 - u := by linarith
      nlinarith
    have hcomb : u + (2 * Real.log 2 - 1) * u ^ 2 + u ^ 4 ≤ 2 * Real.log 2 * u := by
      nlinarith [mul_le_mul_of_nonneg_left hcubic hu_pos.le]
    rw [← hu_sq] at hlog_eps ⊢
    linarith [hlog_eps, h1mul]
  rw [hbin, div_le_iff₀ hlog2]
  linarith

/-- Continuity of Shannon entropy in statistical distance via coupling: for any
distributions `p, q` on a finite type `S` with `d = dist p q`,
`H(q) - H(p) ≤ d * log₂ |S| + (1 + d) * h₂(d / (1 + d))`. -/
theorem entropy_sub_le_of_dist {S : Type*} [Fintype S] (p q : PMF S) :
    entropy q - entropy p ≤
      dist p q * Real.logb 2 (Fintype.card S) +
        (1 + dist p q) * Real.binEntropy (dist p q / (1 + dist p q)) / Real.log 2 := by
  set d := dist p q with hd_def
  rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with hd0 | hd_pos
  · have hpq : p = q := dist_eq_zero.mp hd0.symm
    subst hpq
    simp [d]
  have h1 : (0 : ℝ) < 1 + d := by linarith
  let c : I := ⟨d / (1 + d), div_nonneg hd_pos.le h1.le, (div_le_one h1).mpr (by linarith)⟩
  let mc : PMF Bool := coin c
  have hmc_true : (mc true).toReal = d / (1 + d) := by
    rw [coin_apply_toReal, ite_eq_left rfl]
  have hmc_false : (mc false).toReal = 1 / (1 + d) := by
    rw [coin_apply_toReal, ite_eq_right Bool.false_ne_true]
    change 1 - d / (1 + d) = 1 / (1 + d)
    field_simp
    ring
  have hexcess_sum (a b : PMF S) (hab : 0 < dist a b) :
      ∑ x : S, ENNReal.ofReal (max ((a x).toReal - (b x).toReal) 0 / dist a b) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => div_nonneg (le_max_right _ _) dist_nonneg,
      ← Finset.sum_div]
    have hsum : ∑ x : S, max ((a x).toReal - (b x).toReal) 0 = dist a b := by
      classical
      rw [dist_eq_sum_filter_lt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hlt
      · exact max_eq_left (sub_pos.mpr hlt).le
      · exact max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))
    rw [hsum, div_self hab.ne', ENNReal.ofReal_one]
  let dp : PMF S := PMF.ofFintype
    (fun x => ENNReal.ofReal (max ((p x).toReal - (q x).toReal) 0 / d)) (hexcess_sum p q hd_pos)
  let dm : PMF S := PMF.ofFintype
    (fun x => ENNReal.ofReal (max ((q x).toReal - (p x).toReal) 0 / d))
    (by simpa only [dist_comm] using hexcess_sum q p (by rwa [dist_comm]))
  have hdp_toReal (x : S) : (dp x).toReal = max ((p x).toReal - (q x).toReal) 0 / d := by
    rw [show dp x = ENNReal.ofReal (max ((p x).toReal - (q x).toReal) 0 / d) from rfl,
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) hd_pos.le)]
  have hdm_toReal (x : S) : (dm x).toReal = max ((q x).toReal - (p x).toReal) 0 / d := by
    rw [show dm x = ENNReal.ofReal (max ((q x).toReal - (p x).toReal) 0 / d) from rfl,
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) hd_pos.le)]
  have hmix : mc.bind (fun b => cond b dm p) = mc.bind (fun b => cond b dp q) := by
    ext x
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    simp only [bind_apply_toReal, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      hmc_true, hmc_false, hdp_toReal, hdm_toReal]
    have hd_ne : d ≠ 0 := by rw [hd_def]; exact hd_pos.ne'
    rcases le_total (p x).toReal (q x).toReal with hle | hle
    · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
      field_simp [hd_ne, h1.ne']; ring
    · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
      field_simp [hd_ne, h1.ne']; ring
  have hlow := sum_mul_entropy_le_entropy_bind mc (fun b => cond b dp q)
  have hup : entropy (mc.bind fun b => cond b dm p) ≤
      entropy mc + ∑ b, (mc b).toReal * entropy (cond b dm p) := by
    have hpair := entropy_bind_pair mc (fun b => cond b dm p)
    have hle := entropy_map_le (mc.bind fun b => (cond b dm p).map (b, ·)) Prod.snd
    have hsnd : (mc.bind fun b => (cond b dm p).map (b, ·)).map Prod.snd =
        mc.bind (fun b => cond b dm p) := by
      simp only [PMF.map_bind, PMF.map_comp]
      exact congrArg mc.bind (funext fun b => PMF.map_id _)
    linarith [hsnd ▸ hle]
  rw [hmix] at hup
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, hmc_true, hmc_false] at hlow hup
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hup) h1.le
  have hcancel (u v : ℝ) : (1 + d) * (d / (1 + d) * u + 1 / (1 + d) * v) = v + d * u := by
    field_simp; ring
  rw [hcancel, mul_add (1 + d) (entropy mc), hcancel, entropy_coin] at hmul
  have hdm_le : entropy dm ≤ Real.logb 2 (Fintype.card S) := entropy_le_log_card dm
  have hdp_nonneg : 0 ≤ entropy dp := entropy_nonneg dp
  have hdm_mul : d * entropy dm ≤ d * Real.logb 2 (Fintype.card S) :=
    mul_le_mul_of_nonneg_left hdm_le hd_pos.le
  have hdp_mul : 0 ≤ d * entropy dp := mul_nonneg hd_pos.le hdp_nonneg
  have hmod : (1 + d) * (Real.binEntropy (d / (1 + d)) / Real.log 2) =
      (1 + d) * Real.binEntropy (d / (1 + d)) / Real.log 2 := by ring
  linarith [hmul, hdm_mul, hdp_mul, hmod]

/-- Pinsker's inequality in binary-entropy form: for any distribution `p` on a nonempty finite
set `S`, `2 * dist(p, U_S)^2 ≤ log₂ |S| - H(p)`. -/
theorem two_mul_dist_sq_le_logb_card_sub_entropy {S : Type*} [Fintype S] [Nonempty S]
    (p : PMF S) :
    2 * dist p (PMF.uniformOfFintype S) ^ 2 ≤ Real.logb 2 (Fintype.card S) - entropy p := by
  let : MeasurableSpace S := ⊤
  have hkl : Real.logb 2 (Fintype.card S) - entropy p =
      (InformationTheory.klDiv p.toMeasure (PMF.uniformOfFintype S).toMeasure).toReal /
        Real.log 2 := by
    linarith [entropy_eq_logb_card_sub_klDiv p]
  have hsupp : p.support ⊆ (PMF.uniformOfFintype S).support := fun _ _ => by
    simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
  have hpinsker : 2 * dist p (PMF.uniformOfFintype S) ^ 2 ≤
      (InformationTheory.klDiv p.toMeasure (PMF.uniformOfFintype S).toMeasure).toReal := by
    rw [toReal_klDiv_toMeasure hsupp]
    exact two_mul_dist_sq_le_sum_mul_log_div hsupp
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hkl_nonneg : 0 ≤ (InformationTheory.klDiv p.toMeasure
      (PMF.uniformOfFintype S).toMeasure).toReal := ENNReal.toReal_nonneg
  rw [hkl]
  exact hpinsker.trans (le_div_iff₀ hlog2_pos |>.mpr
    (mul_le_of_le_one_right hkl_nonneg hlog2_le_one))

/-- Two-sided relation between Shannon entropy and statistical distance from the uniform
distribution on a finite set `S`: if `ε = dist(p, U_S) ≤ 1/4`, then
`2 ε² ≤ log₂ |S| - H(p) ≤ 2 ε log₂ |S| + 2 √ε`. -/
theorem entropy_gap_bounds_of_dist_le {S : Type*} [Fintype S] [Nonempty S] (p : PMF S)
    (hε : dist p (PMF.uniformOfFintype S) ≤ 1 / 4) :
    2 * dist p (PMF.uniformOfFintype S) ^ 2 ≤
        Real.logb 2 (Fintype.card S) - entropy p ∧
      Real.logb 2 (Fintype.card S) - entropy p ≤
        2 * dist p (PMF.uniformOfFintype S) * Real.logb 2 (Fintype.card S) +
          2 * Real.sqrt (dist p (PMF.uniformOfFintype S)) := by
  refine ⟨two_mul_dist_sq_le_logb_card_sub_entropy p, ?_⟩
  set ε := dist p (PMF.uniformOfFintype S)
  have hupper := entropy_sub_le_of_dist p (PMF.uniformOfFintype S)
  rw [entropy_uniform] at hupper
  have hcard_nonneg : 0 ≤ Real.logb 2 (Fintype.card S) := by
    refine Real.logb_nonneg one_lt_two ?_
    exact_mod_cast Fintype.card_pos (α := S)
  have hmod : (1 + ε) * Real.binEntropy (ε / (1 + ε)) / Real.log 2 ≤ 2 * Real.sqrt ε :=
    entropyModulus_le_two_sqrt dist_nonneg hε
  nlinarith [dist_nonneg (x := p) (y := PMF.uniformOfFintype S)]

/-- Chain-rule subadditivity of conditional entropy for a finite tuple of observations:
`H(X_1, ..., X_m | K) ≤ ∑_i H(X_i | K)`. -/
theorem conditionalEntropy_fin_le_sum {K X : Type*} [Finite K] [Finite X] :
    ∀ {m : ℕ} (J : PMF (K × (Fin m → X))),
      conditionalEntropy J ≤
        ∑ i : Fin m, conditionalEntropy (J.map fun p => (p.1, p.2 i))
  | 0, J => by
    have hcard : Fintype.card (Fin 0 → X) = 1 := by simp
    have hle : conditionalEntropy J ≤ Real.logb 2 (Fintype.card (Fin 0 → X)) := by
      let := Fintype.ofFinite X
      exact conditionalEntropy_le_log_card J
    simpa [hcard] using hle
  | m + 1, J => by
    let e : (K × (Fin (m + 1) → X)) ≃ ((K × X) × (Fin m → X)) :=
      { toFun := fun p => ((p.1, p.2 0), Fin.tail p.2)
        invFun := fun q => (q.1.1, Fin.cons q.1.2 q.2)
        left_inv := fun ⟨k, v⟩ => Prod.ext rfl (Fin.cons_self_tail v)
        right_inv := fun ⟨⟨k, a⟩, w⟩ => by
          refine Prod.ext (Prod.ext rfl rfl) ?_
          funext i; rfl }
    have hJ : entropy (J.map e) = entropy J := entropy_map_of_injective J e.injective
    have hsplit : conditionalEntropy J =
        conditionalEntropy (J.map fun p => (p.1, p.2 0)) +
          conditionalEntropy (J.map e) := by
      have hfst : (J.map e).map Prod.fst = J.map fun p => (p.1, p.2 0) := by
        rw [PMF.map_comp]; rfl
      have hfst0 : (J.map fun p : K × (Fin (m + 1) → X) => (p.1, p.2 0)).map Prod.fst =
          J.map Prod.fst := by
        rw [PMF.map_comp]; rfl
      simp only [conditionalEntropy, hJ, hfst, hfst0]
      ring
    have hdrop : conditionalEntropy (J.map e) ≤
        conditionalEntropy (J.map fun p => (p.1, Fin.tail p.2)) := by
      have h := conditionalEntropy_map_fst_ge (J.map e) Prod.fst
      have heq : ((fun pair : (K × X) × (Fin m → X) => (pair.1.1, pair.2)) ∘ ⇑e) =
          fun p : K × (Fin (m + 1) → X) => (p.1, Fin.tail p.2) := rfl
      rwa [PMF.map_comp, heq] at h
    have hih := conditionalEntropy_fin_le_sum (J.map fun p => (p.1, Fin.tail p.2))
    rw [hsplit, Fin.sum_univ_succ]
    have htail : ∀ j : Fin m,
        ((J.map fun p : K × (Fin (m + 1) → X) => (p.1, Fin.tail p.2)).map
          fun q => (q.1, q.2 j)) =
        J.map fun p => (p.1, p.2 j.succ) := fun j => by
      rw [PMF.map_comp]; rfl
    simp_rw [htail] at hih
    linarith

/-- Average Pinsker inequality for a keyed distribution: the statistical distance between `(K, X)`
and `(K, U_n)` (with independent uniform `U_n` on `{0,1}^n`) is bounded by
`√((n - H(X | K)) / 2)`. -/
theorem dist_key_sample_le_sqrt_sub_conditionalEntropy {K : Type*} [Fintype K] {n : ℕ}
    (single : PMF (K × BitString n)) :
    dist single ((single.map Prod.fst).bind fun k =>
        (PMF.uniformOfFintype (BitString n)).map (k, ·)) ≤
      Real.sqrt ((n - conditionalEntropy single) / 2) := by
  let pK := single.map Prod.fst
  let cond := conditionalSnd single
  have hsingle : pK.bind (fun k => (cond k).map (k, ·)) = single :=
    bind_conditionalSnd single
  have hsq : dist single (pK.bind fun k => (PMF.uniformOfFintype (BitString n)).map (k, ·)) ^ 2 ≤
      ∑ k, (pK k).toReal * dist (cond k) (PMF.uniformOfFintype (BitString n)) ^ 2 := by
    conv_lhs => rw [← hsingle]
    exact dist_bind_pair_sq_le pK cond (fun _ => PMF.uniformOfFintype (BitString n))
  have hsum_le : ∑ k, (pK k).toReal * dist (cond k) (PMF.uniformOfFintype (BitString n)) ^ 2 ≤
      ((n : ℝ) - conditionalEntropy single) / 2 := by
    have hpt (k : K) :
        dist (cond k) (PMF.uniformOfFintype (BitString n)) ^ 2 ≤
          ((n : ℝ) - entropy (cond k)) / 2 := by
      have h := two_mul_dist_sq_le_logb_card_sub_entropy (cond k)
      rw [BitString.logb_card] at h
      linarith
    calc ∑ k, (pK k).toReal * dist (cond k) (PMF.uniformOfFintype (BitString n)) ^ 2
        ≤ ∑ k, (pK k).toReal * (((n : ℝ) - entropy (cond k)) / 2) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) ENNReal.toReal_nonneg
      _ = ((∑ k, (pK k).toReal * (n : ℝ)) - ∑ k, (pK k).toReal * entropy (cond k)) / 2 := by
          simp_rw [← mul_div_assoc, mul_sub]
          rw [← Finset.sum_div, Finset.sum_sub_distrib]
      _ = ((n : ℝ) - conditionalEntropy single) / 2 := by
          rw [← Finset.sum_mul, sum_toReal, one_mul, conditionalEntropy_eq_sum]
  exact Real.le_sqrt_of_sq_le (hsq.trans hsum_le)

/-- Multi-sample-to-single-sample keyed pseudorandomness bound: for any finite key type `K`,
any `m > 0`, and any joint distribution `joint` of `(K, X_1, ..., X_m)` whose single-sample
marginals `(K, X_i)` all equal `single`, if `(X_1, ..., X_m)` is `ε`-close to uniform on
`({0,1}^n)^m`, then `(K, X)` is `√(2 ε n + 2 √ε / m + H(K) / m)`-close to `(K, U_n)`. -/
theorem dist_key_sample_uniform_le {K : Type*} [Fintype K] {n m : ℕ} (hm : 0 < m)
    (joint : PMF (K × (Fin m → BitString n))) (single : PMF (K × BitString n))
    (hmarg : ∀ i : Fin m, joint.map (fun p => (p.1, p.2 i)) = single)
    {ε : ℝ}
    (hε : dist (joint.map Prod.snd) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    dist single ((single.map Prod.fst).bind fun k =>
        (PMF.uniformOfFintype (BitString n)).map (k, ·)) ≤
      Real.sqrt (2 * ε * n + 2 * Real.sqrt ε / m + entropy (single.map Prod.fst) / m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hε0 : 0 ≤ ε := dist_nonneg.trans hε
  have hK_eq : joint.map Prod.fst = single.map Prod.fst := by
    have h0 := congrArg (PMF.map Prod.fst) (hmarg ⟨0, hm⟩)
    simpa only [PMF.map_comp, Function.comp_def] using h0
  have hbase := dist_key_sample_le_sqrt_sub_conditionalEntropy single
  by_cases hsmall : ε ≤ 1 / 4
  · have hdist_le : dist (joint.map Prod.snd) (PMF.uniformOfFintype (Fin m → BitString n)) ≤
        1 / 4 := hε.trans hsmall
    have hfact := (entropy_gap_bounds_of_dist_le (joint.map Prod.snd) hdist_le).2
    have hcard : Real.logb 2 (Fintype.card (Fin m → BitString n)) = (n : ℝ) * m := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_mul]
    rw [hcard] at hfact
    have hmono : 2 * dist (joint.map Prod.snd) (PMF.uniformOfFintype (Fin m → BitString n)) *
        ((n : ℝ) * m) + 2 * Real.sqrt (dist (joint.map Prod.snd)
          (PMF.uniformOfFintype (Fin m → BitString n))) ≤
        2 * ε * ((n : ℝ) * m) + 2 * Real.sqrt ε := by
      gcongr
    have hH_lower : (n : ℝ) * m - 2 * ε * ((n : ℝ) * m) - 2 * Real.sqrt ε ≤
        entropy (joint.map Prod.snd) := by linarith
    have hH_upper : entropy (joint.map Prod.snd) ≤
        entropy (single.map Prod.fst) + m * conditionalEntropy single := by
      have h1 : entropy (joint.map Prod.snd) ≤ entropy joint := entropy_map_le joint Prod.snd
      have h2 : entropy joint = entropy (joint.map Prod.fst) + conditionalEntropy joint := by
        rw [conditionalEntropy]; ring
      have h3 : conditionalEntropy joint ≤ m * conditionalEntropy single := by
        calc conditionalEntropy joint
            ≤ ∑ i : Fin m, conditionalEntropy (joint.map fun p => (p.1, p.2 i)) :=
              conditionalEntropy_fin_le_sum joint
          _ = ∑ _i : Fin m, conditionalEntropy single := by
              refine Finset.sum_congr rfl fun i _ => by rw [hmarg i]
          _ = m * conditionalEntropy single := by simp
      rw [hK_eq] at h2
      linarith
    have hcond_gap : (n : ℝ) - conditionalEntropy single ≤
        2 * ε * n + 2 * Real.sqrt ε / m + entropy (single.map Prod.fst) / m := by
      have hdiff : m * ((n : ℝ) - conditionalEntropy single) ≤
          2 * ε * ((n : ℝ) * m) + 2 * Real.sqrt ε + entropy (single.map Prod.fst) := by
        linarith
      have hdiv := div_le_div_of_nonneg_right hdiff hm_pos.le
      have hlhs : m * ((n : ℝ) - conditionalEntropy single) / m =
          (n : ℝ) - conditionalEntropy single := by field_simp
      rw [hlhs] at hdiv
      calc (n : ℝ) - conditionalEntropy single
          ≤ (2 * ε * ((n : ℝ) * m) + 2 * Real.sqrt ε + entropy (single.map Prod.fst)) / m := hdiv
        _ = 2 * ε * n + 2 * Real.sqrt ε / m + entropy (single.map Prod.fst) / m := by
            field_simp
    have hgap_nonneg : 0 ≤ (n : ℝ) - conditionalEntropy single := by
      have hle := conditionalEntropy_le_log_card single
      rw [BitString.logb_card] at hle
      linarith
    refine hbase.trans (Real.sqrt_le_sqrt ?_)
    linarith
  · push Not at hsmall
    have hcond_nonneg : 0 ≤ conditionalEntropy single := conditionalEntropy_nonneg single
    have hent_nonneg : 0 ≤ entropy (single.map Prod.fst) := entropy_nonneg _
    have hsqrt_nonneg : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
    refine hbase.trans (Real.sqrt_le_sqrt ?_)
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ((n : ℝ) - conditionalEntropy single) / 2 ≤ (n : ℝ) / 2 := by linarith
    have h2 : (n : ℝ) / 2 ≤ 2 * ε * n := by nlinarith
    have h3 : 0 ≤ 2 * Real.sqrt ε / m + entropy (single.map Prod.fst) / m := by positivity
    linarith

/-- Unbounded-sample limit of `dist_key_sample_uniform_le`: if for every `m > 0` there exists
an `m`-sample joint distribution with marginals equal to `single` whose observation marginal
is `ε`-close to uniform, then `(K, X)` is `√(2 ε n)`-close to `(K, U_n)`. -/
theorem dist_key_sample_uniform_le_of_forall {K : Type*} [Fintype K] {n : ℕ}
    (single : PMF (K × BitString n)) {ε : ℝ}
    (h_all : ∀ m : ℕ, 0 < m →
      ∃ joint : PMF (K × (Fin m → BitString n)),
        (∀ i : Fin m, joint.map (fun p => (p.1, p.2 i)) = single) ∧
        dist (joint.map Prod.snd) (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    dist single ((single.map Prod.fst).bind fun k =>
        (PMF.uniformOfFintype (BitString n)).map (k, ·)) ≤
      Real.sqrt (2 * ε * n) := by
  set d := dist single ((single.map Prod.fst).bind fun k =>
    (PMF.uniformOfFintype (BitString n)).map (k, ·))
  have hε0 : 0 ≤ ε := by
    obtain ⟨joint, _, hε⟩ := h_all 1 Nat.one_pos
    exact dist_nonneg.trans hε
  refine Real.le_sqrt_of_sq_le ?_
  by_contra hlt
  push Not at hlt
  set δ := d ^ 2 - 2 * ε * n with hδ_def
  have hδ : 0 < δ := sub_pos.mpr hlt
  set C := 2 * Real.sqrt ε + entropy (single.map Prod.fst)
  have hC : 0 ≤ C := add_nonneg (by positivity) (entropy_nonneg _)
  obtain ⟨m, hm⟩ := exists_nat_gt (C / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : (0 : ℝ) ≤ C / δ := div_nonneg hC hδ.le
    linarith
  obtain ⟨joint, hmarg, hε⟩ := h_all m hm_pos
  have hbound := dist_key_sample_uniform_le hm_pos joint single hmarg hε
  have hd_sq : d ^ 2 ≤ 2 * ε * n + C / m := by
    have h0 : 0 ≤ 2 * ε * n + 2 * Real.sqrt ε / m + entropy (single.map Prod.fst) / m := by
      have := entropy_nonneg (single.map Prod.fst)
      positivity
    have hsq := pow_le_pow_left₀ dist_nonneg hbound 2
    rw [Real.sq_sqrt h0] at hsq
    calc d ^ 2 ≤ 2 * ε * n + 2 * Real.sqrt ε / m + entropy (single.map Prod.fst) / m := hsq
      _ = 2 * ε * n + C / m := by simp only [C, add_div, add_assoc]
  have hC_lt : C / m < δ := by
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    rw [div_lt_iff₀ hm']
    have := (div_lt_iff₀ hδ).mp hm
    linarith
  linarith

/-- Specialization to a uniform `ℓ`-bit key and `m` i.i.d. samples from `D sk`: if the `m`-tuple
of samples is `ε`-close to uniform on `({0,1}^n)^m`, then `(sk, x)` is
`√(2 ε n + 2 √ε / m + ℓ / m)`-close to uniform on `{0,1}^ℓ × {0,1}^n`. -/
theorem dist_uniform_key_sample_le {ℓ n m : ℕ} (hm : 0 < m)
    (D : BitString ℓ → PMF (BitString n)) {ε : ℝ}
    (hε : dist ((PMF.uniformOfFintype (BitString ℓ)).bind fun sk => PMF.iid (D sk) m)
      (PMF.uniformOfFintype (Fin m → BitString n)) ≤ ε) :
    dist ((PMF.uniformOfFintype (BitString ℓ)).bind fun sk => (D sk).map (sk, ·))
      (PMF.uniformOfFintype (BitString ℓ × BitString n)) ≤
    Real.sqrt (2 * ε * n + 2 * Real.sqrt ε / m + ℓ / m) := by
  let U := PMF.uniformOfFintype (BitString ℓ)
  let joint : PMF (BitString ℓ × (Fin m → BitString n)) :=
    U.bind fun sk => (PMF.iid (D sk) m).map (sk, ·)
  let single : PMF (BitString ℓ × BitString n) :=
    U.bind fun sk => (D sk).map (sk, ·)
  have hmarg : ∀ i : Fin m, joint.map (fun p => (p.1, p.2 i)) = single := by
    intro i
    simp only [joint, single, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1 with sk : 1
    have hmap : (PMF.iid (D sk) m).map (fun v => (sk, v i)) =
        ((PMF.iid (D sk) m).map (fun v => v i)).map (sk, ·) := by
      rw [PMF.map_comp]; rfl
    rw [hmap, ← PMF.piFin_const, PMF.piFin_map_eval]
  have hsnd : joint.map Prod.snd = U.bind fun sk => PMF.iid (D sk) m := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg U.bind (funext fun sk => PMF.map_id _)
  have hfst : single.map Prod.fst = U := by
    simp only [single, PMF.map_bind, PMF.map_comp, Function.comp_def]
    change U.bind (fun sk => (D sk).map (Function.const _ sk)) = U
    simp only [PMF.map_const, PMF.bind_pure]
  have hprod : U.bind (fun sk => (PMF.uniformOfFintype (BitString n)).map (sk, ·)) =
      PMF.uniformOfFintype (BitString ℓ × BitString n) := by
    ext ⟨sk, x⟩
    simp only [U, bind_map_prodMk_apply, PMF.uniformOfFintype_apply, Fintype.card_prod,
      Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  have hmain := dist_key_sample_uniform_le hm joint single hmarg (ε := ε) (by rw [hsnd]; exact hε)
  rw [hfst, hprod, entropy_uniform, BitString.logb_card] at hmain
  exact hmain

end CslibFrontier.Probability.Entropy
