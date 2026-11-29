/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith

/-!
# The Method of Averaged Bounded Differences

For a finite-horizon sequential `PMF` process `Cslib.Probability.PMF.seqProcess step n`, backward
conditional expectation `seqCondExp step n f k h` computes `𝔼[f | prefix = h]` recursively from the
terminal horizon `n`. Whenever changing the `k`-th step choice between any two supported outcomes
shifts `𝔼[f | prefix = h, x_k = ·]` by at most `c k`, the Azuma–Hoeffding inequality for
sequential `PMF` processes gives the two-sided, lower-tail, and upper-tail averaged bounded
differences inequalities (`exp (-2 t² / ∑_{k < n} c k²)`), together with McDiarmid's upper-tail
inequality on uniform Boolean hypercubes `Fin n → Bool`.
-/

public section

namespace CslibFrontier.Probability

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Backward conditional expectation `E[f | h]` along a finite-horizon sequential `PMF`
process. -/
noncomputable def seqCondExp {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) :
    ∀ k : ℕ, (Fin k → α) → ℝ
  | k =>
      if k < n then
        fun h => ∑ a : α, ((step k h) a).toReal * seqCondExp step n f (k + 1) (Fin.snoc h a)
      else
        fun h => if hkeq : k = n then f (hkeq ▸ h) else 0
termination_by k => n - k

/-- At the horizon `k = n`, the backward conditional expectation equals `f`. -/
theorem seqCondExp_self {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (h : Fin n → α) :
    seqCondExp step n f n h = f h := by
  rw [seqCondExp]; simp

/-- One-step tower expansion of backward conditional expectation for `k < n`. -/
theorem seqCondExp_lt {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ)
    {k : ℕ} (hk : k < n) (h : Fin k → α) :
    seqCondExp step n f k h =
      ∑' a : α, ((step k h) a).toReal * seqCondExp step n f (k + 1) (Fin.snoc h a) := by
  conv_lhs => rw [seqCondExp]
  simp only [hk, ite_true, tsum_fintype]

private theorem seqCondExp_zero_eq_mean {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) :
    seqCondExp step n f 0 Fin.elim0 =
      ∑ h : Fin n → α, ((seqProcess step n) h).toReal * f h := by
  have hstep : ∀ k ≤ n,
      ∑ h : Fin k → α, ((seqProcess step k) h).toReal * seqCondExp step n f k h =
        ∑ h : Fin n → α, ((seqProcess step n) h).toReal * f h := by
    intro k hk
    have hdiff : ∀ d, k + d = n →
        ∑ h : Fin k → α, ((seqProcess step k) h).toReal * seqCondExp step n f k h =
          ∑ h : Fin n → α, ((seqProcess step n) h).toReal * f h := by
      intro d
      induction d generalizing k with
      | zero =>
          intro hkn; simp only [add_zero] at hkn; subst hkn
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [seqCondExp_self]
      | succ d ih =>
          intro hkn
          have hklt : k < n := by omega
          rw [← ih (k + 1) (by omega) (by omega)]
          have hC : ∃ C, ∀ h : Fin (k + 1) → α, |seqCondExp step n f (k + 1) h| ≤ C := by
            obtain ⟨h₀, _⟩ := (seqProcess step (k + 1)).support_nonempty
            let fabs := fun h : Fin (k + 1) → α => |seqCondExp step n f (k + 1) h|
            exact ⟨Finset.univ.sup' ⟨h₀, Finset.mem_univ _⟩ fabs,
              fun h => Finset.le_sup' fabs (Finset.mem_univ h)⟩
          obtain ⟨C, hC⟩ := hC
          have hts := tsum_toReal_seqProcess_step step k (seqCondExp step n f (k + 1)) hC
          simp only [tsum_fintype] at hts
          rw [hts]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [seqCondExp_lt step n f hklt h, tsum_fintype]
    exact hdiff (n - k) (by omega)
  have h0 := hstep 0 (Nat.zero_le n)
  have h0' : ∑ h : Fin 0 → α, ((seqProcess step 0) h).toReal * seqCondExp step n f 0 h =
      seqCondExp step n f 0 Fin.elim0 := by
    rw [Fintype.sum_eq_single Fin.elim0 (fun h hh => absurd (Subsingleton.elim h Fin.elim0) hh)]
    simp [seqProcess]
  exact h0'.symm.trans h0

private theorem seqCondExp_range_bound {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k) :
    ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∃ a b : ℝ, b - a ≤ c k ∧
        ∀ x ∈ (step k h).support, seqCondExp step n f (k + 1) (Fin.snoc h x) ∈ Set.Icc a b := by
  classical
  intro k hk h hh
  obtain ⟨x₀, hx₀⟩ := (step k h).support_nonempty
  let S : Finset α := Finset.univ.filter (· ∈ (step k h).support)
  have hSne : S.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨xa, hxaS, hxa⟩ := Finset.exists_mem_eq_inf' hSne
    fun x => seqCondExp step n f (k + 1) (Fin.snoc h x)
  obtain ⟨xb, hxbS, hxb⟩ := Finset.exists_mem_eq_sup' hSne
    fun x => seqCondExp step n f (k + 1) (Fin.snoc h x)
  have hxa' : xa ∈ (step k h).support := (Finset.mem_filter.mp hxaS).2
  have hxb' : xb ∈ (step k h).support := (Finset.mem_filter.mp hxbS).2
  refine ⟨seqCondExp step n f (k + 1) (Fin.snoc h xa),
      seqCondExp step n f (k + 1) (Fin.snoc h xb), ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact (le_abs_self _).trans (hdiff k hk h hh xb hxb' xa hxa')
  · rw [← hxa]
    exact Finset.inf'_le (fun y => seqCondExp step n f (k + 1) (Fin.snoc h y))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · rw [← hxb]
    exact Finset.le_sup' (fun y => seqCondExp step n f (k + 1) (Fin.snoc h y))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)

/-- Method of averaged bounded differences (two-sided tail): if changing coordinate `x_k` between
any two supported outcomes shifts `𝔼[f | h, x_k = ·]` by at most `c k`, then
`Pr[|f - 𝔼[f]| ≥ t] ≤ 2 exp (-2 t² / ∑_{k < n} c k²)`. -/
theorem averaged_bounded_differences {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    ((seqProcess step n).toOuterMeasure
      {h | t ≤ |f h - ∑ y, ((seqProcess step n) y).toReal * f y|}).toReal ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  classical
  let X := seqCondExp step n f
  have hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' a : α, ((step k h) a).toReal * X (k + 1) (Fin.snoc h a) = X k h :=
    fun k hk h _ => (seqCondExp_lt step n f hk h).symm
  have htail := seqProcess_abs_sub_ge_le step X c n hmean
    (seqCondExp_range_bound step n f c hdiff) ht
  have heq : {h : Fin n → α | t ≤ |f h - ∑ y, ((seqProcess step n) y).toReal * f y|} =
      {h : Fin n → α | t ≤ |X n h - X 0 Fin.elim0|} := by
    ext h
    simp only [Set.mem_ofPred_eq, X, seqCondExp_self, seqCondExp_zero_eq_mean]
  rwa [heq]

/-- Method of averaged bounded differences (lower tail):
`Pr[f ≤ 𝔼[f] - t] ≤ exp (-2 t² / ∑_{k < n} c k²)`. -/
theorem averaged_bounded_differences_le_mean_sub {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    ((seqProcess step n).toOuterMeasure
      {h | f h ≤ (∑ y, ((seqProcess step n) y).toReal * f y) - t}).toReal ≤
      Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  let X := seqCondExp step n f
  have hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      X k h ≤ ∑' a : α, ((step k h) a).toReal * X (k + 1) (Fin.snoc h a) :=
    fun k hk h _ => (seqCondExp_lt step n f hk h).le
  have htail := seqProcess_le_le step X c n hmean
    (seqCondExp_range_bound step n f c hdiff) ht
  have heq : {h : Fin n → α | f h ≤ (∑ y, ((seqProcess step n) y).toReal * f y) - t} =
      {h : Fin n → α | X n h ≤ X 0 Fin.elim0 - t} := by
    ext h
    simp only [Set.mem_ofPred_eq, X, seqCondExp_self, seqCondExp_zero_eq_mean]
  rwa [heq]

/-- Method of averaged bounded differences (upper tail):
`Pr[𝔼[f] + t ≤ f] ≤ exp (-2 t² / ∑_{k < n} c k²)`. -/
theorem averaged_bounded_differences_ge_mean_add {α : Type*} [Fintype α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (n : ℕ) (f : (Fin n → α) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k)
    {t : ℝ} (ht : 0 ≤ t) :
    ((seqProcess step n).toOuterMeasure
      {h | (∑ y, ((seqProcess step n) y).toReal * f y) + t ≤ f h}).toReal ≤
      Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  let X := seqCondExp step n f
  have hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' a : α, ((step k h) a).toReal * X (k + 1) (Fin.snoc h a) ≤ X k h :=
    fun k hk h _ => (seqCondExp_lt step n f hk h).ge
  have htail := seqProcess_ge_le step X c n hmean
    (seqCondExp_range_bound step n f c hdiff) ht
  have heq : {h : Fin n → α | (∑ y, ((seqProcess step n) y).toReal * f y) + t ≤ f h} =
      {h : Fin n → α | X 0 Fin.elim0 + t ≤ X n h} := by
    ext h
    simp only [Set.mem_ofPred_eq, X, seqCondExp_self, seqCondExp_zero_eq_mean]
  rwa [heq]

/-- McDiarmid's upper-tail inequality on uniform random bit vectors `Fin n → Bool`. -/
theorem mcdiarmid_uniform_bool (n : ℕ) (f : (Fin n → Bool) → ℝ) (c : ℕ → ℝ)
    (hdiff : ∀ (χ : Fin n → Bool) (k : Fin n) (a a' : Bool),
      |f (Function.update χ k a) - f (Function.update χ k a')| ≤ c k.1)
    {t : ℝ} (ht : 0 ≤ t) :
    let U := PMF.uniformOfFintype (Fin n → Bool)
    (U.toOuterMeasure {χ | (∑ y, (U y).toReal * f y) + t ≤ f χ}).toReal ≤
      Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, c k ^ 2) := by
  dsimp only
  let step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool := fun _ _ => PMF.uniformOfFintype Bool
  have hseq_eq : seqProcess step n = PMF.uniformOfFintype (Fin n → Bool) := by
    ext χ
    rw [seqProcess_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool]
    have hprod : (∏ t : Fin n, step t.1 (fun j : Fin t.1 =>
          χ (Fin.castLT j (lt_trans j.isLt t.isLt))) (χ t)) =
        ∏ _t : Fin n, ((2 : ℝ≥0∞)⁻¹) := by
      refine Finset.prod_congr rfl fun t _ => ?_
      simp [step, PMF.uniformOfFintype_apply, Fintype.card_bool]
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
    norm_cast
  have hdiff_d : ∀ d m, m + d = n → ∀ (i₀ : Fin m) (h₁ h₂ : Fin m → Bool),
      (∀ j : Fin m, j ≠ i₀ → h₁ j = h₂ j) →
      |seqCondExp step n f m h₁ - seqCondExp step n f m h₂| ≤ c i₀.1 := by
    intro d
    induction d with
    | zero =>
        intro m hm i₀ h₁ h₂ hne
        simp only [add_zero] at hm
        subst hm
        rw [seqCondExp_self, seqCondExp_self]
        have hupd : h₂ = Function.update h₁ i₀ (h₂ i₀) := by
          ext j
          by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj, hne j hj]
        have hupd1 : h₁ = Function.update h₁ i₀ (h₁ i₀) := (Function.update_eq_self i₀ h₁).symm
        have hle := hdiff h₁ i₀ (h₁ i₀) (h₂ i₀)
        rwa [← hupd1, ← hupd] at hle
    | succ d ih =>
        intro m hm i₀ h₁ h₂ hne
        have hmlt : m < n := by omega
        rw [seqCondExp_lt step n f hmlt h₁, seqCondExp_lt step n f hmlt h₂, tsum_fintype,
          tsum_fintype, ← Finset.sum_sub_distrib]
        have hstep_prob : ∀ a : Bool, ((PMF.uniformOfFintype Bool) a).toReal = (1 / 2 : ℝ) := by
          intro a; simp [PMF.uniformOfFintype_apply, Fintype.card_bool]
        calc |∑ a : Bool, (((step m h₁) a).toReal * seqCondExp step n f (m + 1) (Fin.snoc h₁ a) -
                ((step m h₂) a).toReal * seqCondExp step n f (m + 1) (Fin.snoc h₂ a))|
            ≤ ∑ a : Bool, |(1 / 2 : ℝ) * (seqCondExp step n f (m + 1) (Fin.snoc h₁ a) -
                seqCondExp step n f (m + 1) (Fin.snoc h₂ a))| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun a _ => ?_
              change |((PMF.uniformOfFintype Bool) a).toReal * _ -
                ((PMF.uniformOfFintype Bool) a).toReal * _| = _
              rw [hstep_prob a, mul_sub]
          _ ≤ ∑ _a : Bool, (1 / 2 : ℝ) * c i₀.1 := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine ih (m + 1) (by omega) i₀.castSucc (Fin.snoc h₁ a) (Fin.snoc h₂ a) ?_
              intro j
              refine Fin.lastCases (fun _ => by simp [Fin.snoc_last]) (fun j' hj => ?_) j
              have hj' : j' ≠ i₀ := fun h => hj (congrArg Fin.castSucc h)
              simp [Fin.snoc_castSucc, hne j' hj']
          _ = c i₀.1 := by simp
  have hdiff_seq : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∀ a ∈ (step k h).support, ∀ a' ∈ (step k h).support,
        |seqCondExp step n f (k + 1) (Fin.snoc h a) -
          seqCondExp step n f (k + 1) (Fin.snoc h a')| ≤ c k := by
    intro k hk h _ a _ a' _
    refine hdiff_d (n - (k + 1)) (k + 1) (by omega) (Fin.last k)
      (Fin.snoc h a) (Fin.snoc h a') ?_
    intro j
    exact Fin.lastCases (fun h' => absurd rfl h') (fun j' _ => by simp [Fin.snoc_castSucc]) j
  have hmain := averaged_bounded_differences_ge_mean_add step n f c hdiff_seq ht
  rwa [hseq_eq] at hmain

end CslibFrontier.Probability
