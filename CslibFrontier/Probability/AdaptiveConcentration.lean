module

public import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Exponential-Tail Concentration

Moment generating function and Bernstein-type concentration bounds for finite-space random
sequences whose conditional upper tails decay exponentially given all previous realizations.

## Main results

* `CslibFrontier.Probability.mgf_le_of_exp_tail`: if `Pr[Z ≥ x] ≤ exp (-ζ x)` for every `x ≥ 0`
  on a finite probability space, then `𝔼[exp (lam * Z)] ≤ ζ / (ζ - lam)` for all `0 < lam < ζ`.
* `CslibFrontier.Probability.adaptive_exp_tail_concentration`: if a finite-space sequence
  `a : Fin n → Ω → ℝ` satisfies `Pr[a_k ≥ x | a_0 = v_0, …, a_{k-1} = v_{k-1}] ≤ exp (-ζ x)` for
  every reachable prefix and every `x ≥ 0`, then `Pr[∑ i, a_i ≥ (4 / ζ) * n] ≤ exp (-n)`.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.Probability

/-- Elementary scalar bound used in finite Abel summation of exponential upper tails:
for `0 < lam < ζ` and `a ≤ b`,
`exp (-ζ b) * (exp (lam b) - exp (lam a))` is at most
`(lam / (ζ - lam)) * (exp (-(ζ - lam) a) - exp (-(ζ - lam) b))`. -/
private theorem exp_tail_step_le {ζ lam a b : ℝ} (hlam : 0 < lam) (hlamζ : lam < ζ)
    (_hab : a ≤ b) :
    Real.exp (-ζ * b) * (Real.exp (lam * b) - Real.exp (lam * a)) ≤
      lam / (ζ - lam) * (Real.exp (-(ζ - lam) * a) - Real.exp (-(ζ - lam) * b)) := by
  set d := b - a
  have hζlam : 0 < ζ - lam := sub_pos.mpr hlamζ
  have h1 : 1 - Real.exp (-lam * d) ≤ lam * d := by
    have := Real.add_one_le_exp (-lam * d)
    linarith
  have h2 : lam * d ≤ lam / (ζ - lam) * (Real.exp ((ζ - lam) * d) - 1) := by
    have hexp := Real.add_one_le_exp ((ζ - lam) * d)
    have hmul := mul_le_mul_of_nonneg_left (show (ζ - lam) * d ≤ Real.exp ((ζ - lam) * d) - 1 by
      linarith) (div_nonneg hlam.le hζlam.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hζlam.ne'] at hmul
    exact hmul
  have hcomb : 1 - Real.exp (-lam * d) ≤
      lam / (ζ - lam) * (Real.exp ((ζ - lam) * d) - 1) := h1.trans h2
  have hpos : 0 < Real.exp (-(ζ - lam) * b) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_left hcomb hpos.le
  have hlhs : Real.exp (-(ζ - lam) * b) * (1 - Real.exp (-lam * d)) =
      Real.exp (-ζ * b) * (Real.exp (lam * b) - Real.exp (lam * a)) := by
    rw [mul_sub (Real.exp (-(ζ - lam) * b)), mul_one, mul_sub (Real.exp (-ζ * b)),
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    · congr 1; ring
    · congr 1; dsimp only [d]; ring
  have hrhs : Real.exp (-(ζ - lam) * b) *
      (lam / (ζ - lam) * (Real.exp ((ζ - lam) * d) - 1)) =
      lam / (ζ - lam) * (Real.exp (-(ζ - lam) * a) - Real.exp (-(ζ - lam) * b)) := by
    rw [mul_left_comm, mul_sub, mul_one, ← Real.exp_add]
    congr 2
    congr 1
    dsimp only [d]
    ring
  linarith

/-- Finite telescoping identity for `exp (lam * z)` along a sorted list starting at `0`. -/
private theorem exp_le_one_add_sum_step {lam : ℝ} (hlam : 0 < lam) (ts : List ℝ)
    (hhead : ∀ hne : ts ≠ [], ts.head hne = 0)
    (hsorted : ts.Pairwise (· ≤ ·))
    {z : ℝ} (hz : max z 0 ∈ ts) :
    Real.exp (lam * z) ≤
      1 + ∑ j : Fin (ts.length - 1),
        (if ts[j.1 + 1]'(by omega) ≤ z then
          Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
        else 0) := by
  have hle : Real.exp (lam * z) ≤ Real.exp (lam * max z 0) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left z 0) hlam.le)
  refine hle.trans_eq ?_
  obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hz
  have hne : ts ≠ [] := List.ne_nil_of_length_pos (Nat.zero_lt_of_lt hr_lt)
  have h0 : ts[0]'(Nat.zero_lt_of_lt hr_lt) = 0 := by
    simpa [List.head_eq_getElem_zero] using hhead hne
  have hchain : ∀ m (hm : m < ts.length),
      Real.exp (lam * ts[m]) =
        1 + ∑ j : Fin (ts.length - 1),
          (if j.1 < m then
            Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
          else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [h0]
    | succ m ih =>
      intro hm
      let j₀ : Fin (ts.length - 1) := ⟨m, by omega⟩
      have hsplit : (∑ j : Fin (ts.length - 1),
          if j.1 < m + 1 then
            Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
          else 0) =
          (Real.exp (lam * ts[m + 1]'hm) - Real.exp (lam * ts[m]'(by omega))) +
          ∑ j : Fin (ts.length - 1),
            if j.1 < m then
              Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
            else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
          ← Finset.add_sum_erase _ (fun j : Fin (ts.length - 1) ↦
            if j.1 < m then
              Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
            else 0) (Finset.mem_univ j₀)]
        simp only [j₀, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne_m : j.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        have hiff : j.1 < m + 1 ↔ j.1 < m := by omega
        simp only [hiff]
      rw [hsplit, add_left_comm, ← ih (Nat.lt_of_succ_lt hm)]
      ring
  rw [← hr_eq, hchain r hr_lt]
  congr 1
  have hmono : ∀ i j (hi : i < ts.length) (hj : j < ts.length), i ≤ j → ts[i] ≤ ts[j] := by
    intro i j hi hj hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsorted i j hi hj hlt
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjr : j.1 < r
  · have hts : ts[j.1 + 1]'(by omega) ≤ ts[r]'hr_lt := hmono (j.1 + 1) r (by omega) hr_lt hjr
    have hpos_j1 : 0 < ts[j.1 + 1]'(by omega) ∨ ts[j.1 + 1]'(by omega) = 0 := by
      have hge := hmono 0 (j.1 + 1) (by omega) (by omega) (Nat.zero_le _)
      rw [h0] at hge
      exact (lt_or_eq_of_le hge).imp id Eq.symm
    rcases hpos_j1 with hgt0 | heq0
    · have hz_ge : ts[j.1 + 1]'(by omega) ≤ z := by
        rw [hr_eq] at hts
        rcases le_total z 0 with hz0 | hz0
        · rw [max_eq_right hz0] at hts; linarith
        · rwa [max_eq_left hz0] at hts
      simp [hjr, hz_ge]
    · have hts0 : ts[j.1]'(by omega) = 0 := by
        have hle0 := hmono j.1 (j.1 + 1) (by omega) (by omega) (Nat.le_succ j.1)
        have hge0 := hmono 0 j.1 (by omega) (by omega) (Nat.zero_le j.1)
        rw [h0] at hge0
        rw [heq0] at hle0
        linarith
      simp [hjr, heq0, hts0]
  · have hge_r : r ≤ j.1 := not_lt.mp hjr
    have hts : ts[r]'hr_lt ≤ ts[j.1]'(by omega) := hmono r j.1 hr_lt (by omega) hge_r
    have hts' : ts[j.1]'(by omega) ≤ ts[j.1 + 1]'(by omega) :=
      hmono j.1 (j.1 + 1) (by omega) (by omega) (Nat.le_succ j.1)
    by_cases hle' : ts[j.1 + 1]'(by omega) ≤ z
    · have hzmax : z ≤ ts[r]'hr_lt := by rw [hr_eq]; exact le_max_left z 0
      have heq1 : ts[j.1 + 1]'(by omega) = ts[j.1]'(by omega) := by linarith
      simp [hjr, heq1]
    · simp [hjr, hle']

/-- Moment generating function bound from an exponential upper tail on a finite probability space:
if `Pr[Z ≥ x] ≤ exp (-ζ x)` for every `x ≥ 0`, then for all `0 < lam < ζ`,
`𝔼[exp (lam * Z)] ≤ ζ / (ζ - lam)`. -/
theorem mgf_le_of_exp_tail {Ω : Type*} [Fintype Ω] (p : PMF Ω) (Z : Ω → ℝ) {ζ lam : ℝ}
    (hlam : 0 < lam) (hlamζ : lam < ζ)
    (htail : ∀ x : ℝ, 0 ≤ x → (p.toOuterMeasure { ω | x ≤ Z ω }).toReal ≤ Real.exp (-ζ * x)) :
    ∑ ω : Ω, (p ω).toReal * Real.exp (lam * Z ω) ≤ ζ / (ζ - lam) := by
  classical
  have hζlam : 0 < ζ - lam := sub_pos.mpr hlamζ
  let S : Finset ℝ := insert 0 (Finset.univ.image fun ω ↦ max (Z ω) 0)
  let ts : List ℝ := S.sort (· ≤ ·)
  have hsorted : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have hSnonneg : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hx'
      exact le_max_right _ _
  have hhead : ∀ hne : ts ≠ [], ts.head hne = 0 := by
    intro hne
    have h0ts : (0 : ℝ) ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr h0S
    have hhd_mem : ts.head hne ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.head_mem hne)
    have hge0 : 0 ≤ ts.head hne := hSnonneg _ hhd_mem
    have hle0 : ts.head hne ≤ 0 := by
      obtain ⟨i, hi, hi0⟩ := List.mem_iff_getElem.mp h0ts
      rw [List.head_eq_getElem_zero hne, ← hi0]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsorted 0 i (List.length_pos_of_ne_nil hne) hi hipos
    exact le_antisymm hle0 hge0
  have hts_nonneg : ∀ j (hj : j < ts.length), 0 ≤ ts[j]'hj := fun j hj ↦
    hSnonneg _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj))
  have hts_step : ∀ j : Fin (ts.length - 1),
      ts[j.1]'(by omega) ≤ ts[j.1 + 1]'(by omega) := fun j ↦
    List.pairwise_iff_getElem.mp hsorted j.1 (j.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _)
  have hpt : ∀ ω : Ω, Real.exp (lam * Z ω) ≤
      1 + ∑ j : Fin (ts.length - 1),
        (if ts[j.1 + 1]'(by omega) ≤ Z ω then
          Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
        else 0) := fun ω ↦
    exp_le_one_add_sum_step hlam ts hhead hsorted
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩)))
  calc ∑ ω : Ω, (p ω).toReal * Real.exp (lam * Z ω)
      ≤ ∑ ω : Ω, (p ω).toReal * (1 + ∑ j : Fin (ts.length - 1),
          (if ts[j.1 + 1]'(by omega) ≤ Z ω then
            Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))
          else 0)) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hpt ω) ENNReal.toReal_nonneg
    _ = 1 + ∑ j : Fin (ts.length - 1),
          (p.toOuterMeasure { ω | ts[j.1 + 1]'(by omega) ≤ Z ω }).toReal *
            (Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))) := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, PMF.sum_toReal, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases h : ts[j.1 + 1]'(by omega) ≤ Z ω <;> simp [h]
    _ ≤ 1 + ∑ j : Fin (ts.length - 1),
          Real.exp (-ζ * ts[j.1 + 1]'(by omega)) *
            (Real.exp (lam * ts[j.1 + 1]'(by omega)) - Real.exp (lam * ts[j.1]'(by omega))) := by
        gcongr with j
        · exact sub_nonneg.mpr (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hts_step j) hlam.le))
        · exact htail _ (hts_nonneg (j.1 + 1) (by omega))
    _ ≤ 1 + ∑ j : Fin (ts.length - 1),
          lam / (ζ - lam) *
            (Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
              Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))) :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ exp_tail_step_le hlam hlamζ (hts_step j))
    _ ≤ ζ / (ζ - lam) := by
        rw [← Finset.mul_sum]
        have hts_pos : 0 < ts.length :=
          List.length_pos_of_mem ((Finset.mem_sort (· ≤ ·)).mpr h0S)
        have htele : (∑ j : Fin (ts.length - 1),
            (Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
              Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega)))) =
            1 - Real.exp (-(ζ - lam) * ts[ts.length - 1]'(by omega)) := by
          have h0 : ts[0]'hts_pos = 0 := by
            simpa [List.head_eq_getElem_zero] using hhead (List.ne_nil_of_length_pos hts_pos)
          have haux : ∀ m (hm : m < ts.length),
              (∑ j : Fin (ts.length - 1),
                if j.1 < m then
                  Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                    Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                else 0) =
                1 - Real.exp (-(ζ - lam) * ts[m]'hm) := by
            intro m
            induction m with
            | zero => intro _; simp [h0]
            | succ m ih =>
              intro hm
              let j₀ : Fin (ts.length - 1) := ⟨m, by omega⟩
              have hsplit : (∑ j : Fin (ts.length - 1),
                  if j.1 < m + 1 then
                    Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                      Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                  else 0) =
                  (Real.exp (-(ζ - lam) * ts[m]'(by omega)) -
                    Real.exp (-(ζ - lam) * ts[m + 1]'hm)) +
                  ∑ j : Fin (ts.length - 1),
                    if j.1 < m then
                      Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                        Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                    else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.add_sum_erase _ (fun j : Fin (ts.length - 1) ↦
                    if j.1 < m then
                      Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                        Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
                    else 0) (Finset.mem_univ j₀)]
                simp only [j₀, Nat.lt_succ_self, ↓reduceIte, lt_self_iff_false, zero_add]
                congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne_m : j.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
                have hiff : j.1 < m + 1 ↔ j.1 < m := by omega
                simp only [hiff]
              rw [hsplit, ih (Nat.lt_of_succ_lt hm)]
              ring
          have hfin := haux (ts.length - 1) (by omega)
          have hcongr : (∑ j : Fin (ts.length - 1),
              if j.1 < ts.length - 1 then
                Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                  Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))
              else 0) =
              ∑ j : Fin (ts.length - 1),
                (Real.exp (-(ζ - lam) * ts[j.1]'(by omega)) -
                  Real.exp (-(ζ - lam) * ts[j.1 + 1]'(by omega))) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
          rwa [hcongr] at hfin
        rw [htele]
        have hsub : 1 - Real.exp (-(ζ - lam) * ts[ts.length - 1]'(by omega)) ≤ 1 := by
          linarith [Real.exp_pos (-(ζ - lam) * ts[ts.length - 1]'(by omega))]
        have hmul := mul_le_mul_of_nonneg_left hsub (div_nonneg hlam.le hζlam.le)
        have hadd : 1 + lam / (ζ - lam) = ζ / (ζ - lam) := by
          field_simp [hζlam.ne']
          ring
        linarith

/-- Backward-induction MGF bound for a conditionally exponential-tailed adaptive sequence. -/
private theorem adaptive_mgf_suffix_le {Ω : Type*} [Fintype Ω] {n : ℕ} (μ : PMF Ω)
    (a : Fin n → Ω → ℝ) {ζ lam : ℝ} (hlam : 0 < lam) (hlamζ : lam < ζ)
    (hcond : ∀ (k : Fin n) (vals : Fin k.1 → ℝ)
      (hE : ∃ ω ∈ { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j }, ω ∈ μ.support),
      ∀ x : ℝ, 0 ≤ x →
        ((μ.filter { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j } hE).toOuterMeasure
          { ω | x ≤ a k ω }).toReal ≤ Real.exp (-ζ * x)) :
    ∀ (m : ℕ) (k : ℕ) (hk : k + m = n) (vals : Fin k → ℝ),
      let E : Set Ω := { ω | ∀ j : Fin k, a ⟨j.1, by omega⟩ ω = vals j }
      ∑ ω : Ω, (if ω ∈ E then (μ ω).toReal *
          Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0) ≤
        (ζ / (ζ - lam)) ^ m * (μ.toOuterMeasure E).toReal := by
  classical
  intro m
  induction m with
  | zero =>
    intro k hk vals
    have hkn : k = n := by omega
    subst hkn
    simp only [pow_zero, one_mul, PMF.toOuterMeasure_apply_toReal]
    refine le_of_eq (Finset.sum_congr rfl fun ω _ ↦ ?_)
    have hzero : (∑ i : Fin k, if k ≤ i.1 then a i ω else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (not_le.mpr i.2 h).elim
    simp [hzero]
  | succ m ih =>
    intro k hk vals
    dsimp only
    set E : Set Ω := { ω | ∀ j : Fin k, a ⟨j.1, by omega⟩ ω = vals j }
    have hklt : k < n := by omega
    let kFin : Fin n := ⟨k, hklt⟩
    let V : Finset ℝ := Finset.univ.image (a kFin)
    have hstep1 :
        (∑ ω : Ω, if ω ∈ E then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0) =
        ∑ v ∈ V, Real.exp (lam * v) *
          ∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0) else 0 := by
      have h1 : ∀ ω : Ω,
          (if ω ∈ E then (μ ω).toReal *
              Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0) =
          ∑ v ∈ V, if ω ∈ E ∧ a kFin ω = v then
            Real.exp (lam * v) * ((μ ω).toReal *
              Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0)) else 0 := by
        intro ω
        by_cases hω : ω ∈ E
        · have hmem : a kFin ω ∈ V := Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩
          rw [Finset.sum_eq_single (a kFin ω)]
          · simp only [hω, and_self, ↓reduceIte]
            have hsplit : (∑ i : Fin n, if k ≤ i.1 then a i ω else 0) =
                a kFin ω + ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kFin)]
              have hk0 : (if k ≤ kFin.1 then a kFin ω else 0) = a kFin ω := by simp [kFin]
              rw [hk0]
              congr 1
              rw [← Finset.add_sum_erase _ (fun i : Fin n ↦ if k + 1 ≤ i.1 then a i ω else 0)
                (Finset.mem_univ kFin)]
              have hk1 : (if k + 1 ≤ kFin.1 then a kFin ω else 0) = 0 := by simp [kFin]
              rw [hk1, zero_add]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hne : i.1 ≠ k := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
              by_cases hle : k + 1 ≤ i.1
              · have hle' : k ≤ i.1 := by omega
                simp [hle, hle']
              · have hlt' : ¬k ≤ i.1 := by omega
                simp [hle, hlt']
            rw [hsplit, mul_add, Real.exp_add]
            ring
          · intro v _ hv; simp [hv.symm]
          · intro hnm; exact (hnm hmem).elim
        · simp [hω]
      calc (∑ ω : Ω, if ω ∈ E then (μ ω).toReal *
              Real.exp (lam * ∑ i : Fin n, if k ≤ i.1 then a i ω else 0) else 0)
          = ∑ ω : Ω, ∑ v ∈ V, if ω ∈ E ∧ a kFin ω = v then
              Real.exp (lam * v) * ((μ ω).toReal *
                Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0)) else 0 :=
            Finset.sum_congr rfl fun ω _ ↦ h1 ω
        _ = ∑ v ∈ V, ∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then
              Real.exp (lam * v) * ((μ ω).toReal *
                Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0)) else 0 :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            split_ifs <;> ring
    rw [hstep1]
    have hstep2 : ∀ v ∈ V,
        (∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0) else 0) ≤
        (ζ / (ζ - lam)) ^ m * (μ.toOuterMeasure { ω | ω ∈ E ∧ a kFin ω = v }).toReal := by
      intro v _
      let vals' : Fin (k + 1) → ℝ := fun j ↦
        if hj : j.1 < k then vals ⟨j.1, hj⟩ else v
      have hEv : { ω : Ω | ∀ j : Fin (k + 1), a ⟨j.1, by omega⟩ ω = vals' j } =
          { ω | ω ∈ E ∧ a kFin ω = v } := by
        ext ω
        simp only [Set.mem_ofPred_eq, E, vals']
        constructor
        · intro h
          refine ⟨fun j ↦ ?_, ?_⟩
          · have := h ⟨j.1, Nat.lt_succ_of_lt j.2⟩
            simpa [j.2] using this
          · have := h ⟨k, Nat.lt_succ_self k⟩
            simpa [kFin] using this
        · rintro ⟨h1, h2⟩ j
          by_cases hj : j.1 < k
          · simp only [hj, ↓reduceDIte]
            exact h1 ⟨j.1, hj⟩
          · have hjk : j.1 = k := by omega
            simp only [hj, ↓reduceDIte]
            convert h2 using 2
            exact Fin.ext hjk
      have hih := ih (k + 1) (by omega) vals'
      simpa only [hEv, Set.mem_ofPred_eq] using hih
    have hstep3 :
        (∑ v ∈ V, Real.exp (lam * v) *
          ∑ ω : Ω, if ω ∈ E ∧ a kFin ω = v then (μ ω).toReal *
            Real.exp (lam * ∑ i : Fin n, if k + 1 ≤ i.1 then a i ω else 0) else 0) ≤
        (ζ / (ζ - lam)) ^ m *
          ∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0 := by
      calc _ ≤ ∑ v ∈ V, Real.exp (lam * v) *
              ((ζ / (ζ - lam)) ^ m *
                (μ.toOuterMeasure { ω | ω ∈ E ∧ a kFin ω = v }).toReal) :=
            Finset.sum_le_sum fun v hv ↦
              mul_le_mul_of_nonneg_left (hstep2 v hv) (Real.exp_pos _).le
        _ = (ζ / (ζ - lam)) ^ m *
              ∑ v ∈ V, Real.exp (lam * v) *
                (μ.toOuterMeasure { ω | ω ∈ E ∧ a kFin ω = v }).toReal := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ = (ζ / (ζ - lam)) ^ m *
              ∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0 := by
            congr 1
            simp only [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            by_cases hω : ω ∈ E
            · have hmem : a kFin ω ∈ V := Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩
              rw [Finset.sum_eq_single (a kFin ω)]
              · simp [hω, mul_comm]
              · intro v _ hv; simp [hv.symm]
              · intro hnm; exact (hnm hmem).elim
            · simp [hω]
    refine hstep3.trans ?_
    have hζlam : 0 < ζ - lam := sub_pos.mpr hlamζ
    have hbase : 0 ≤ ζ / (ζ - lam) := div_nonneg (by linarith) hζlam.le
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hbase m)
    by_cases hE : ∃ ω ∈ E, ω ∈ μ.support
    · have hEpos : 0 < (μ.toOuterMeasure E).toReal :=
        (PMF.toOuterMeasure_toReal_pos_iff μ E).mpr hE
      have hmgf := mgf_le_of_exp_tail (μ.filter E hE) (a kFin) hlam hlamζ (hcond kFin vals hE)
      have hsum_filt : (∑ ω : Ω, ((μ.filter E hE) ω).toReal * Real.exp (lam * a kFin ω)) =
          (∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0) /
            (μ.toOuterMeasure E).toReal := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [PMF.filter_apply_toReal]
        by_cases hω : ω ∈ E <;> simp [hω, div_mul_eq_mul_div]
      rw [hsum_filt, div_le_iff₀ hEpos] at hmgf
      exact hmgf
    · have hzero : (μ.toOuterMeasure E).toReal = 0 := by
        have hnot := (PMF.toOuterMeasure_toReal_pos_iff μ E).not.mpr hE
        exact le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
      have hsum0 :
          (∑ ω : Ω, if ω ∈ E then (μ ω).toReal * Real.exp (lam * a kFin ω) else 0) = 0 := by
        refine Finset.sum_eq_zero fun ω _ ↦ ?_
        by_cases hω : ω ∈ E
        · have hnot : ω ∉ μ.support := fun hs ↦ hE ⟨ω, hω, hs⟩
          simp [hω, (μ.apply_eq_zero_iff ω).mpr hnot]
        · simp [hω]
      rw [hzero, hsum0, mul_zero]

/-- Adaptive exponential-tail concentration inequality on a finite probability space:
if `a : Fin n → Ω → ℝ` satisfies `Pr[a_k ≥ x | a_0 = v_0, …, a_{k-1} = v_{k-1}] ≤ exp (-ζ x)` for
every reachable prefix and every `x ≥ 0` (with `ζ > 0`), then
`Pr[∑ i, a_i ≥ (4 / ζ) * n] ≤ exp (-n)`. -/
theorem adaptive_exp_tail_concentration {Ω : Type*} [Finite Ω] {n : ℕ} (μ : PMF Ω)
    (a : Fin n → Ω → ℝ) {ζ : ℝ} (hζ : 0 < ζ)
    (hcond : ∀ (k : Fin n) (vals : Fin k.1 → ℝ)
      (hE : ∃ ω ∈ { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j }, ω ∈ μ.support),
      ∀ x : ℝ, 0 ≤ x →
        ((μ.filter { ω : Ω | ∀ j : Fin k.1, a ⟨j.1, j.2.trans k.2⟩ ω = vals j } hE).toOuterMeasure
          { ω | x ≤ a k ω }).toReal ≤ Real.exp (-ζ * x)) :
    (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal ≤ Real.exp (-(n : ℝ)) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  set lam : ℝ := ζ / 2
  have hlam : 0 < lam := by positivity
  have hlamζ : lam < ζ := by dsimp only [lam]; linarith
  have hmgf := adaptive_mgf_suffix_le μ a hlam hlamζ hcond n 0 (zero_add n) Fin.elim0
  have hEuniv : { ω : Ω | ∀ j : Fin 0, a ⟨j.1, by omega⟩ ω = Fin.elim0 j } = Set.univ := by
    ext ω; simp
  have huniv1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
    simpa using PMF.toOuterMeasure_toReal_add_compl μ Set.univ
  have hmgf' : (∑ ω : Ω, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, a i ω)) ≤ (2 : ℝ) ^ n := by
    have hratio : ζ / (ζ - lam) = 2 := by
      dsimp only [lam]
      field_simp [hζ.ne']
      ring
    simpa only [hEuniv, Set.mem_univ, ↓reduceIte, Nat.zero_le, huniv1, mul_one, hratio] using hmgf
  have hmarkov : Real.exp (2 * n) *
      (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal ≤
      ∑ ω : Ω, (μ ω).toReal * Real.exp (lam * ∑ i : Fin n, a i ω) := by
    rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases hω : (4 / ζ) * n ≤ ∑ i : Fin n, a i ω
    · simp only [Set.mem_ofPred_eq, hω, ↓reduceIte]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      apply Real.exp_le_exp.mpr
      have h2n : 2 * (n : ℝ) = lam * ((4 / ζ) * n) := by
        dsimp only [lam]
        field_simp [hζ.ne']
        ring
      rw [h2n]
      exact mul_le_mul_of_nonneg_left hω hlam.le
    · simp only [Set.mem_ofPred_eq, hω, ↓reduceIte, mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have h1 : (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal ≤
      (2 : ℝ) ^ n * Real.exp (-(2 * n)) := by
    have hpos : 0 < Real.exp (2 * (n : ℝ)) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hmarkov.trans hmgf'
  calc (μ.toOuterMeasure { ω | (4 / ζ) * n ≤ ∑ i : Fin n, a i ω }).toReal
      ≤ (2 : ℝ) ^ n * Real.exp (-(2 * n)) := h1
    _ ≤ Real.exp n * Real.exp (-(2 * n)) :=
        mul_le_mul_of_nonneg_right (Real.two_pow_le_exp n) (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring

end CslibFrontier.Probability
