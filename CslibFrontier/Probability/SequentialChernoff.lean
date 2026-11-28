module

public import CslibFrontier.Probability.Concentration
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding and Sequential Chernoff Concentration Inequalities

Standalone concentration inequalities over finite discrete probability spaces:

- `hoeffding_upper`, `hoeffding_lower`, `hoeffding_two_sided`: Hoeffding bounds for sums of
  independent bounded real-valued random variables on finite product spaces.
- `sequential_chernoff_upper`: sequential multiplicative Chernoff bound for adapted binary random
  variables whose conditional expectation given the past is uniformly bounded above.
-/

public section

namespace CslibFrontier.Probability

open scoped BigOperators

section Concentration

/-- Upper Hoeffding bound for sums of independent bounded random variables:
Upper-tail Hoeffding inequality for `n` independent `[0, 1]`-valued random variables. -/
theorem hoeffding_upper {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | (∑ i, ∑ a, (p i a).toReal * X i a) + ε ≤ ∑ i, X i (ω i)}).toReal ≤
      Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by
  have h := Cslib.Probability.PMF.pi_sum_ge_mean_add p X zero_le_one hX hε
  simpa using h

/-- Lower-tail Hoeffding inequality for `n` independent `[0, 1]`-valued random variables. -/
theorem hoeffding_lower {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, X i (ω i) ≤ (∑ i, ∑ a, (p i a).toReal * X i a) - ε}).toReal ≤
      Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by
  have h := Cslib.Probability.PMF.pi_sum_le_mean_sub p X zero_le_one hX hε
  simpa using h

/-- Two-sided Hoeffding inequality for `n` independent `[0, 1]`-valued random variables. -/
theorem hoeffding_two_sided {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (X : ∀ i, α i → ℝ)
    (hX : ∀ i a, a ∈ (p i).support → X i a ∈ Set.Icc 0 1) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ε ≤ |(∑ i, X i (ω i)) - ∑ i, ∑ a, (p i a).toReal * X i a|}).toReal ≤
      2 * Real.exp (-2 * ε ^ 2 / (n : ℝ)) := by
  have h := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge p X zero_le_one hX hε
  simpa using h

private lemma chernoff_log_ineq {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 * (1 + δ)) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - (1 / 2 - 1 / (2 * (1 + t) ^ 2))
  let g : ℝ → ℝ := fun t =>
    (1 + t) * Real.log (1 + t) - t - ((1 + t) / 2 - 1 + 1 / (2 * (1 + t)))
  have hg'_deriv : ∀ t : ℝ, 0 < 1 + t →
      HasDerivAt g' (1 / (1 + t) - 1 / (1 + t) ^ 3) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using h1.log ht.ne'
    have hsq : HasDerivAt (fun s : ℝ => 2 * (1 + s) ^ 2) (4 * (1 + t)) t := by
      have hp : HasDerivAt (fun s : ℝ => (1 + s) ^ 2) (2 * (1 + t) ^ 1 * 1) t := h1.pow 2
      convert hp.const_mul 2 using 1; ring
    have hinv : HasDerivAt (fun s : ℝ => (2 * (1 + s) ^ 2)⁻¹)
        (-(4 * (1 + t)) / (2 * (1 + t) ^ 2) ^ 2) t :=
      hsq.inv (by positivity)
    have hsub : HasDerivAt (fun s : ℝ => 1 / 2 - 1 / (2 * (1 + s) ^ 2)) (1 / (1 + t) ^ 3) t := by
      have hconst : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 t := hasDerivAt_const t _
      have heq : (fun s : ℝ => 1 / 2 - 1 / (2 * (1 + s) ^ 2)) =
          fun s : ℝ => (1 / 2 : ℝ) - (2 * (1 + s) ^ 2)⁻¹ := by ext s; simp [one_div]
      rw [heq]
      convert hconst.sub hinv using 1
      field_simp [ht.ne']
      ring
    exact hlog.sub hsub
  have hg'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t := by
    have hmono : MonotoneOn g' (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro t ht
        exact (hg'_deriv t (by linarith [Set.mem_Ici.1 ht])).continuousAt.continuousWithinAt
      · intro t ht
        have hpos : 0 < t := by simpa [interior_Ici] using ht
        exact (hg'_deriv t (by linarith)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hpos : 0 < t := by simpa [interior_Ici] using ht
        rw [(hg'_deriv t (by linarith)).deriv]
        have h1 : (0 : ℝ) < 1 + t := by linarith
        rw [sub_nonneg, div_le_div_iff₀ (pow_pos h1 3) h1]
        have hcube : (1 + t) ^ 3 - (1 + t) = t * (1 + t) * (2 + t) := by ring
        have hpos3 : 0 < t * (1 + t) * (2 + t) := by positivity
        linarith
    intro t ht
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hmono (Set.mem_Ici.2 le_rfl) ht ht
  have hg_deriv : ∀ t : ℝ, 0 < 1 + t → HasDerivAt g (g' t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using h1.log ht.ne'
    have hmul : HasDerivAt (fun s : ℝ => (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := h1.mul hlog
    have hsub1 : HasDerivAt (fun s : ℝ => (1 + s) * Real.log (1 + s) - s)
        (Real.log (1 + t)) t := by
      have hd := hmul.sub (hasDerivAt_id t)
      have hval : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) - 1 = Real.log (1 + t) := by
        field_simp [ht.ne']
        ring
      rwa [hval] at hd
    have hlin : HasDerivAt (fun s : ℝ => (1 + s) / 2 - 1) (1 / 2) t := by
      have hd := (h1.div_const 2).sub (hasDerivAt_const t (1 : ℝ))
      have hval : (1 : ℝ) / 2 - 0 = 1 / 2 := by ring
      rwa [hval] at hd
    have hinv : HasDerivAt (fun s : ℝ => (2 * (1 + s))⁻¹) (-(2 : ℝ) / (2 * (1 + t)) ^ 2) t := by
      have h2 : HasDerivAt (fun s : ℝ => 2 * (1 + s)) 2 t := by
        have hd := h1.const_mul 2
        have hval : (2 : ℝ) * 1 = 2 := by ring
        rwa [hval] at hd
      exact h2.inv (by positivity)
    have hquad : HasDerivAt (fun s : ℝ => (1 + s) / 2 - 1 + 1 / (2 * (1 + s)))
        (1 / 2 - 1 / (2 * (1 + t) ^ 2)) t := by
      have heq : (fun s : ℝ => (1 + s) / 2 - 1 + 1 / (2 * (1 + s))) =
          fun s : ℝ => (1 + s) / 2 - 1 + (2 * (1 + s))⁻¹ := by ext s; simp [one_div]
      rw [heq]
      have hd := hlin.add hinv
      have hval : 1 / 2 + -(2 : ℝ) / (2 * (1 + t)) ^ 2 = 1 / 2 - 1 / (2 * (1 + t) ^ 2) := by
        field_simp [ht.ne']; ring
      rwa [hval] at hd
    exact hsub1.sub hquad
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      exact (hg_deriv t (by linarith [Set.mem_Ici.1 ht])).continuousAt.continuousWithinAt
    · intro t ht
      have hpos : 0 < t := by simpa [interior_Ici] using ht
      exact (hg_deriv t (by linarith)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hpos : 0 < t := by simpa [interior_Ici] using ht
      rw [(hg_deriv t (by linarith)).deriv]
      exact hg'_nonneg t hpos.le
  have hg0 : g 0 = 0 := by norm_num [g]
  have hge : 0 ≤ g δ := hg0 ▸ hg_mono (Set.mem_Ici.2 le_rfl) hδ hδ
  have hident : (1 + δ) / 2 - 1 + 1 / (2 * (1 + δ)) = δ ^ 2 / (2 * (1 + δ)) := by
    have hpos : (0 : ℝ) < 1 + δ := by linarith
    field_simp [hpos.ne']
    ring
  dsimp only [g] at hge
  linarith

private lemma sum_pmf_toReal {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    ∑ ω : Ω, (μ ω).toReal = 1 := by
  have h1 : ∑ ω : Ω, μ ω = 1 := (hasSum_fintype (fun ω => μ ω)).unique μ.2
  rw [← ENNReal.toReal_sum (fun ω _ => μ.apply_ne_top ω), h1, ENNReal.toReal_one]

private lemma sequential_mgf_le {n : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : PMF Ω) (X : Fin n → Ω → Bool) (p : Fin n → ℝ)
    (hcond : ∀ (i : Fin n) (b : Fin i.val → Bool),
      (∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
        (fun j : Fin i.val => X ⟨j.val, j.isLt.trans i.isLt⟩ ω) = b),
        (μ ω).toReal * (if X i ω then 1 else 0)) ≤
      p i * (∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
        (fun j : Fin i.val => X ⟨j.val, j.isLt.trans i.isLt⟩ ω) = b),
        (μ ω).toReal))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∑ ω : Ω, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, if X i ω then 1 else 0)) ≤
      Real.exp ((Real.exp lam - 1) * ∑ i : Fin n, p i) := by
  classical
  have hstep : ∀ k (hk : k ≤ n),
      (∑ ω : Ω, (μ ω).toReal *
        Real.exp (lam * ∑ j : Fin k, if X ⟨j.val, j.isLt.trans_le hk⟩ ω then 1 else 0)) ≤
      Real.exp ((Real.exp lam - 1) * ∑ j : Fin k, p ⟨j.val, j.isLt.trans_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [sum_pmf_toReal]
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hsplit_sum : ∀ ω : Ω,
          Real.exp (lam * ∑ j : Fin (k + 1), if X ⟨j.val, j.isLt.trans_le hk⟩ ω then 1 else 0) =
          Real.exp (lam * ∑ j : Fin k, if X ⟨j.val, by omega⟩ ω then 1 else 0) *
            (1 + (Real.exp lam - 1) * (if X idx ω then 1 else 0)) := by
        intro ω
        rw [Fin.sum_univ_castSucc, mul_add, Real.exp_add]
        congr 1
        have hlast : X ⟨(Fin.last k).val, (Fin.last k).isLt.trans_le hk⟩ ω = X idx ω := rfl
        rw [hlast]
        cases h : X idx ω <;> simp
      simp_rw [hsplit_sum]
      let pref (ω : Ω) : Fin k → Bool := fun j => X ⟨j.val, by omega⟩ ω
      have hfib :
          (∑ ω : Ω, (μ ω).toReal *
            (Real.exp (lam * ∑ j : Fin k, if X ⟨j.val, by omega⟩ ω then 1 else 0) *
              (1 + (Real.exp lam - 1) * (if X idx ω then 1 else 0)))) =
          ∑ b : Fin k → Bool,
            Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
              ((∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) +
               (Real.exp lam - 1) *
                 (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b),
                   (μ ω).toReal * (if X idx ω then 1 else 0))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hRHS :
            Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
              ((∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) +
               (Real.exp lam - 1) *
                 (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b),
                   (μ ω).toReal * (if X idx ω then 1 else 0))) =
            ∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b),
              (μ ω).toReal * (Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
                (1 + (Real.exp lam - 1) * (if X idx ω then 1 else 0))) := by
          set E := Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0)
          rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω _ => by ring
        rw [hRHS]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hpref : pref ω = b := (Finset.mem_filter.1 hω).2
        have heq : (∑ j : Fin k, if X ⟨j.val, by omega⟩ ω then (1 : ℝ) else 0) =
            ∑ j : Fin k, if b j then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : X ⟨j.val, by omega⟩ ω = b j := congrFun hpref j
          rw [hj]
        rw [heq]
      rw [hfib]
      have hexp_ge : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
      have hle_fib :
          (∑ b : Fin k → Bool,
            Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
              ((∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) +
               (Real.exp lam - 1) *
                 (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b),
                   (μ ω).toReal * (if X idx ω then 1 else 0)))) ≤
          (1 + (Real.exp lam - 1) * p idx) *
            ∑ b : Fin k → Bool,
              Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
                (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        have hcb : (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b),
            (μ ω).toReal * (if X idx ω then 1 else 0)) ≤
            p idx * (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) :=
          hcond idx b
        have hexp_pos : 0 ≤ Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) := by positivity
        have hinner :
            (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) +
              (Real.exp lam - 1) *
                (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b),
                  (μ ω).toReal * (if X idx ω then 1 else 0)) ≤
            (1 + (Real.exp lam - 1) * p idx) *
              (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) := by
          have := mul_le_mul_of_nonneg_left hcb hexp_ge
          linarith
        calc
          Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
              ((∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal) +
               (Real.exp lam - 1) *
                 (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b),
                   (μ ω).toReal * (if X idx ω then 1 else 0)))
            ≤ Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
                ((1 + (Real.exp lam - 1) * p idx) *
                  (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal)) :=
              mul_le_mul_of_nonneg_left hinner hexp_pos
          _ = (1 + (Real.exp lam - 1) * p idx) *
                (Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
                  (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal)) := by ring
      have hrecombine :
          (∑ b : Fin k → Bool,
            Real.exp (lam * ∑ j : Fin k, if b j then 1 else 0) *
              (∑ ω ∈ Finset.univ.filter (fun ω => pref ω = b), (μ ω).toReal)) =
          ∑ ω : Ω, (μ ω).toReal *
            Real.exp (lam * ∑ j : Fin k, if X ⟨j.val, by omega⟩ ω then 1 else 0) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := pref) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hpref : pref ω = b := (Finset.mem_filter.1 hω).2
        have heq : (∑ j : Fin k, if X ⟨j.val, by omega⟩ ω then (1 : ℝ) else 0) =
            ∑ j : Fin k, if b j then 1 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : X ⟨j.val, by omega⟩ ω = b j := congrFun hpref j
          rw [hj]
        rw [heq, mul_comm]
      have hrec_nonneg : 0 ≤ ∑ ω : Ω, (μ ω).toReal *
          Real.exp (lam * ∑ j : Fin k, if X ⟨j.val, by omega⟩ ω then 1 else 0) :=
        Finset.sum_nonneg fun ω _ => by positivity
      have h1le : 1 + (Real.exp lam - 1) * p idx ≤ Real.exp ((Real.exp lam - 1) * p idx) := by
        linarith [Real.add_one_le_exp ((Real.exp lam - 1) * p idx)]
      calc
        _ ≤ (1 + (Real.exp lam - 1) * p idx) *
              ∑ ω : Ω, (μ ω).toReal *
                Real.exp (lam * ∑ j : Fin k, if X ⟨j.val, by omega⟩ ω then 1 else 0) := by
          rwa [hrecombine] at hle_fib
        _ ≤ Real.exp ((Real.exp lam - 1) * p idx) *
              Real.exp ((Real.exp lam - 1) * ∑ j : Fin k, p ⟨j.val, by omega⟩) :=
          mul_le_mul h1le (ih (Nat.le_of_succ_le hk)) hrec_nonneg (by positivity)
        _ = Real.exp ((Real.exp lam - 1) * ∑ j : Fin (k + 1), p ⟨j.val, j.isLt.trans_le hk⟩) := by
          rw [← Real.exp_add, Fin.sum_univ_castSucc, mul_add, add_comm]
          rfl
  simpa using hstep n le_rfl

/-- Sequential multiplicative Chernoff upper tail bound:
Martingale / sequential Chernoff bound for Bernoulli random variables `X₁, …, Xₙ` whose
conditional expectation given the prefix is bounded by `pᵢ ≥ 0`. -/
theorem sequential_chernoff_upper {n : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : PMF Ω) (X : Fin n → Ω → Bool) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (hcond : ∀ (i : Fin n) (b : Fin i.val → Bool),
      (∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
        (fun j : Fin i.val => X ⟨j.val, j.isLt.trans i.isLt⟩ ω) = b),
        (μ ω).toReal * (if X i ω then 1 else 0)) ≤
      p i * (∑ ω ∈ Finset.univ.filter (fun ω : Ω =>
        (fun j : Fin i.val => X ⟨j.val, j.isLt.trans i.isLt⟩ ω) = b),
        (μ ω).toReal))
    {ε : ℝ} (hε : 0 < ε) :
    (μ.toOuterMeasure
      {ω | ε + ∑ i : Fin n, p i ≤ ∑ i : Fin n, if X i ω then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-(ε ^ 2) / (2 * ε + 2 * ∑ i : Fin n, p i)) := by
  classical
  let E : Finset Ω :=
    Finset.univ.filter fun ω => ε + ∑ i : Fin n, p i ≤ ∑ i : Fin n, if X i ω then (1 : ℝ) else 0
  have hmeas :
      (μ.toOuterMeasure
        {ω | ε + ∑ i : Fin n, p i ≤ ∑ i : Fin n, if X i ω then (1 : ℝ) else 0}).toReal =
      ∑ ω ∈ E, (μ ω).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hsum :
        (∑ ω : Ω, Set.indicator
          {ω | ε + ∑ i : Fin n, p i ≤ ∑ i : Fin n, if X i ω then (1 : ℝ) else 0}
          (fun ω => μ ω) ω) = ∑ ω ∈ E, μ ω := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω _ => ?_
      simp [Set.indicator]
    rw [hsum, ENNReal.toReal_sum (fun ω _ => μ.apply_ne_top ω)]
  rw [hmeas]
  set M := ∑ i : Fin n, p i
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => hp i
  rcases eq_or_lt_of_le hM0 with hM_zero | hM_pos
  · have hp0 : ∀ i : Fin n, p i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).1 hM_zero.symm i (Finset.mem_univ i)
    have hE_zero : ∑ ω ∈ E, (μ ω).toReal = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      by_contra hne
      have hpos : 0 < (μ ω).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      have hall_false : ∀ i : Fin n, X i ω = false := by
        intro i
        let b : Fin i.val → Bool := fun j => X ⟨j.val, j.isLt.trans i.isLt⟩ ω
        have hcb := hcond i b
        rw [hp0 i, zero_mul] at hcb
        have hmem : ω ∈ Finset.univ.filter (fun ω' : Ω =>
            (fun j : Fin i.val => X ⟨j.val, j.isLt.trans i.isLt⟩ ω') = b) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
        have hle := Finset.single_le_sum (f := fun ω' => (μ ω').toReal * (if X i ω' then 1 else 0))
          (fun ω' _ => by split_ifs <;> positivity) hmem
        cases hxi : X i ω
        · rfl
        · simp only [hxi, ↓reduceIte, mul_one] at hle
          linarith
      have hsum0 : (∑ i : Fin n, if X i ω then (1 : ℝ) else 0) = 0 := by
        simp [hall_false]
      have hmemE := (Finset.mem_filter.1 hω).2
      linarith
    rw [hE_zero]
    positivity
  · let δ : ℝ := ε / M
    have hδ_pos : 0 < δ := div_pos hε hM_pos
    let lam : ℝ := Real.log (1 + δ)
    have hlam_pos : 0 < lam := Real.log_pos (by linarith)
    have hmgf := sequential_mgf_le μ X p hcond hlam_pos.le
    have hmarkov :
        Real.exp (lam * (ε + M)) * (∑ ω ∈ E, (μ ω).toReal) ≤
          ∑ ω : Ω, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, if X i ω then 1 else 0) := by
      rw [Finset.mul_sum]
      calc
        ∑ ω ∈ E, Real.exp (lam * (ε + M)) * (μ ω).toReal
          ≤ ∑ ω ∈ E, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, if X i ω then 1 else 0) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            rw [mul_comm]
            have hge : ε + M ≤ ∑ i : Fin n, if X i ω then (1 : ℝ) else 0 :=
              (Finset.mem_filter.1 hω).2
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hge hlam_pos.le))
              ENNReal.toReal_nonneg
        _ ≤ ∑ ω : Ω, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, if X i ω then 1 else 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => by positivity
    have hdiv :
        (∑ ω ∈ E, (μ ω).toReal) ≤
          Real.exp ((Real.exp lam - 1) * M - lam * (ε + M)) := by
      rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact hmarkov.trans hmgf
    refine hdiv.trans (Real.exp_le_exp.2 ?_)
    have hexp_lam : Real.exp lam = 1 + δ := Real.exp_log (by linarith)
    rw [hexp_lam, neg_div]
    have hineq := chernoff_log_ineq hδ_pos.le
    have hmul := mul_le_mul_of_nonneg_left hineq hM_pos.le
    have h1 : M * ((1 + δ) * Real.log (1 + δ) - δ) = lam * (ε + M) - ((1 + δ - 1) * M) := by
      simp only [lam, δ]
      field_simp [hM_pos.ne']
      ring
    have h2 : M * (δ ^ 2 / (2 * (1 + δ))) = ε ^ 2 / (2 * ε + 2 * M) := by
      simp only [δ]
      field_simp [hM_pos.ne', (show 0 < ε + M by linarith).ne']
      ring
    linarith

end Concentration

end CslibFrontier.Probability
