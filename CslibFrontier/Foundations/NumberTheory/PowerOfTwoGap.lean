module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Iterate

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Power-of-Two Gap Bounds for Rational Thresholds

For any positive rational threshold $\rho \in \mathbb{Q}_{>0}$ and natural number $m$, every sum of
at most $m$ integer powers of two strictly below $\rho$ is separated from $\rho$ by an explicit
strictly positive gap $\mathrm{greedyRem}(\rho, m) > 0$.

Iterating the strict greedy step $q \mapsto q - 2^{\mathrm{strictLog2}(q)}$, where
$\mathrm{strictLog2}(q) \in \mathbb{Z}$ is the unique integer satisfying
$2^{\mathrm{strictLog2}(q)} < q \le 2^{\mathrm{strictLog2}(q) + 1}$, gives the exact optimal
gap together with explicit denominator lower bounds
$\mathrm{greedyRem}(\rho, m) \ge \rho / (\rho.\mathrm{den} + 1)^m$ and
$\mathrm{greedyRem}(\rho, m) \ge \rho / 2^{(\rho.\mathrm{den} - 1) m}$ for $\rho \in (0, 1)$.

## Main definitions

* `CslibFrontier.PowerOfTwoGap.strictLog2`: unique integer $e$ with $2^e < q \le 2^{e + 1}$.
* `CslibFrontier.PowerOfTwoGap.greedyStep`: strict greedy power-of-two subtraction.
* `CslibFrontier.PowerOfTwoGap.greedyRem`: iterated greedy remainder after $m$ steps.

## Main results

* `CslibFrontier.PowerOfTwoGap.sum_two_zpow_le_sub_greedyRem`: every sum of $m$ integer powers of
  two strictly below $\rho$ is at most $\rho - \mathrm{greedyRem}(\rho, m)$.
* `CslibFrontier.PowerOfTwoGap.greedyRem_ge_div_den_add_one_pow`: explicit denominator bound
  $\mathrm{greedyRem}(\rho, m) \ge \rho / (\rho.\mathrm{den} + 1)^m$.
* `CslibFrontier.PowerOfTwoGap.greedyRem_ge_div_two_pow`: binary-exponent bound for
  $\rho \in (0, 1)$.
-/

public section

namespace CslibFrontier.PowerOfTwoGap

open scoped List

/-- For a positive rational `q`, the unique integer `e` with `2^e < q ≤ 2^(e + 1)`. -/
@[expose] def strictLog2 (q : ℚ) : ℤ :=
  let k : ℤ := (Nat.log 2 q.num.natAbs : ℤ) - (Nat.log 2 q.den : ℤ)
  if (2 : ℚ) ^ k < q then k else k - 1

/-- One strict greedy power-of-two subtraction: `q - 2 ^ strictLog2 q`. -/
@[expose] def greedyStep (q : ℚ) : ℚ :=
  q - (2 : ℚ) ^ strictLog2 q

/-- The `m`-th strict greedy remainder of `ρ`: after `m` strict greedy subtractions of powers
of two, every sum of at most `m` powers of two strictly below `ρ` is at most `ρ - greedyRem ρ m`. -/
@[expose] def greedyRem (ρ : ℚ) (m : ℕ) : ℚ :=
  greedyStep^[m] ρ

private theorem rat_eq_natAbs_div_den {q : ℚ} (hq : 0 < q) :
    q = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have hcast : ((q.num.natAbs : ℤ) : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ = (q.num.natAbs : ℚ) / (q.den : ℚ) := by rw [← hcast]; simp

theorem two_zpow_strictLog2_lt {q : ℚ} (hq : 0 < q) :
    (2 : ℚ) ^ strictLog2 q < q := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have ha_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hb_pos : 0 < q.den := q.den_pos
  have ha_ge : (2 : ℕ) ^ Nat.log 2 q.num.natAbs ≤ q.num.natAbs :=
    Nat.pow_log_le_self 2 (ne_of_gt ha_pos)
  have hb_lt : q.den < (2 : ℕ) ^ (Nat.log 2 q.den + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) q.den
  have hq_eq := rat_eq_natAbs_div_den hq
  let k : ℤ := (Nat.log 2 q.num.natAbs : ℤ) - (Nat.log 2 q.den : ℤ)
  unfold strictLog2
  dsimp only
  split_ifs with hlt
  · exact hlt
  · have hpow : (2 : ℚ) ^ (k - 1) =
        ((2 : ℚ) ^ Nat.log 2 q.num.natAbs) / ((2 : ℚ) ^ (Nat.log 2 q.den + 1)) := by
      rw [show (k - 1 : ℤ) = (Nat.log 2 q.num.natAbs : ℤ) - ((Nat.log 2 q.den + 1 : ℕ) : ℤ) by
        push_cast [k]; ring]
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [hpow]
    conv_rhs => rw [hq_eq]
    have ha_q : ((2 : ℚ) ^ Nat.log 2 q.num.natAbs) ≤ (q.num.natAbs : ℚ) := by
      exact_mod_cast ha_ge
    have hb_q : (q.den : ℚ) < ((2 : ℚ) ^ (Nat.log 2 q.den + 1)) := by
      exact_mod_cast hb_lt
    have hb_qpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hb_pos
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ (Nat.log 2 q.den + 1) := by positivity
    rw [div_lt_div_iff₀ hpow_pos hb_qpos]
    have h1 : (2 : ℚ) ^ Nat.log 2 q.num.natAbs * (q.den : ℚ) <
        (2 : ℚ) ^ Nat.log 2 q.num.natAbs * (2 : ℚ) ^ (Nat.log 2 q.den + 1) :=
      mul_lt_mul_of_pos_left hb_q (by positivity)
    have h2 : (2 : ℚ) ^ Nat.log 2 q.num.natAbs * (2 : ℚ) ^ (Nat.log 2 q.den + 1) ≤
        (q.num.natAbs : ℚ) * (2 : ℚ) ^ (Nat.log 2 q.den + 1) :=
      mul_le_mul_of_nonneg_right ha_q (by positivity)
    linarith

theorem le_two_zpow_strictLog2_add_one {q : ℚ} (hq : 0 < q) :
    q ≤ (2 : ℚ) ^ (strictLog2 q + 1) := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
  have ha_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt hnum_pos)
  have hb_pos : 0 < q.den := q.den_pos
  have ha_lt : q.num.natAbs < (2 : ℕ) ^ (Nat.log 2 q.num.natAbs + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) q.num.natAbs
  have hb_ge : (2 : ℕ) ^ Nat.log 2 q.den ≤ q.den :=
    Nat.pow_log_le_self 2 (ne_of_gt hb_pos)
  have hq_eq := rat_eq_natAbs_div_den hq
  let k : ℤ := (Nat.log 2 q.num.natAbs : ℤ) - (Nat.log 2 q.den : ℤ)
  unfold strictLog2
  dsimp only
  split_ifs with hlt
  · have hpow : (2 : ℚ) ^ (k + 1) =
        ((2 : ℚ) ^ (Nat.log 2 q.num.natAbs + 1)) / ((2 : ℚ) ^ Nat.log 2 q.den) := by
      rw [show (k + 1 : ℤ) = ((Nat.log 2 q.num.natAbs + 1 : ℕ) : ℤ) - (Nat.log 2 q.den : ℤ) by
        push_cast [k]; ring]
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    rw [hpow]
    conv_lhs => rw [hq_eq]
    have ha_q : (q.num.natAbs : ℚ) < (2 : ℚ) ^ (Nat.log 2 q.num.natAbs + 1) := by
      exact_mod_cast ha_lt
    have hb_q : (2 : ℚ) ^ Nat.log 2 q.den ≤ (q.den : ℚ) := by
      exact_mod_cast hb_ge
    have hb_qpos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast hb_pos
    have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ Nat.log 2 q.den := by positivity
    rw [div_le_div_iff₀ hb_qpos hpow_pos]
    have h1 : (q.num.natAbs : ℚ) * (2 : ℚ) ^ Nat.log 2 q.den ≤
        (2 : ℚ) ^ (Nat.log 2 q.num.natAbs + 1) * (2 : ℚ) ^ Nat.log 2 q.den :=
      mul_le_mul_of_nonneg_right (le_of_lt ha_q) (by positivity)
    have h2 : (2 : ℚ) ^ (Nat.log 2 q.num.natAbs + 1) * (2 : ℚ) ^ Nat.log 2 q.den ≤
        (2 : ℚ) ^ (Nat.log 2 q.num.natAbs + 1) * (q.den : ℚ) :=
      mul_le_mul_of_nonneg_left hb_q (by positivity)
    linarith
  · push Not at hlt
    simpa only [sub_add_cancel] using hlt

theorem strictLog2_unique {q : ℚ} {e : ℤ} (h1 : (2 : ℚ) ^ e < q) (h2 : q ≤ (2 : ℚ) ^ (e + 1)) :
    strictLog2 q = e := by
  have hq : 0 < q := lt_trans (zpow_pos (by norm_num) _) h1
  have ha := two_zpow_strictLog2_lt hq
  have hb := le_two_zpow_strictLog2_add_one hq
  have hle1 : strictLog2 q < e + 1 := by
    by_contra h
    push Not at h
    have : (2 : ℚ) ^ (e + 1) ≤ (2 : ℚ) ^ strictLog2 q :=
      zpow_le_zpow_right₀ (by norm_num) h
    linarith
  have hle2 : e < strictLog2 q + 1 := by
    by_contra h
    push Not at h
    have : (2 : ℚ) ^ (strictLog2 q + 1) ≤ (2 : ℚ) ^ e :=
      zpow_le_zpow_right₀ (by norm_num) h
    linarith
  omega

theorem greedyStep_pos {q : ℚ} (hq : 0 < q) : 0 < greedyStep q := by
  unfold greedyStep
  linarith [two_zpow_strictLog2_lt hq]

theorem greedyStep_lt {q : ℚ} : greedyStep q < q := by
  unfold greedyStep
  have hpos : (0 : ℚ) < (2 : ℚ) ^ strictLog2 q := zpow_pos (by norm_num) _
  linarith

theorem greedyStep_le_two_zpow_strictLog2 {q : ℚ} (hq : 0 < q) :
    greedyStep q ≤ (2 : ℚ) ^ strictLog2 q := by
  unfold greedyStep
  have h := le_two_zpow_strictLog2_add_one hq
  rw [zpow_add_one₀ (by norm_num)] at h
  linarith

theorem strictLog2_greedyStep_lt {q : ℚ} (hq : 0 < q) :
    strictLog2 (greedyStep q) < strictLog2 q := by
  have hlt := two_zpow_strictLog2_lt (greedyStep_pos hq)
  have hle := greedyStep_le_two_zpow_strictLog2 hq
  have hpow : (2 : ℚ) ^ strictLog2 (greedyStep q) < (2 : ℚ) ^ strictLog2 q :=
    lt_of_lt_of_le hlt hle
  by_contra h
  push Not at h
  have : (2 : ℚ) ^ strictLog2 q ≤ (2 : ℚ) ^ strictLog2 (greedyStep q) :=
    zpow_le_zpow_right₀ (by norm_num) h
  linarith

theorem greedyRem_zero (ρ : ℚ) : greedyRem ρ 0 = ρ := rfl

theorem greedyRem_succ (ρ : ℚ) (m : ℕ) :
    greedyRem ρ (m + 1) = greedyRem (greedyStep ρ) m := by
  simp [greedyRem, Function.iterate_succ_apply]

theorem greedyRem_succ' (ρ : ℚ) (m : ℕ) :
    greedyRem ρ (m + 1) = greedyStep (greedyRem ρ m) := by
  simp [greedyRem, Function.iterate_succ_apply']

theorem greedyRem_pos {ρ : ℚ} (hρ : 0 < ρ) (m : ℕ) : 0 < greedyRem ρ m := by
  induction m with
  | zero => exact hρ
  | succ m ih => rw [greedyRem_succ']; exact greedyStep_pos ih

theorem greedyRem_antitone (ρ : ℚ) {m n : ℕ} (h : m ≤ n) :
    greedyRem ρ n ≤ greedyRem ρ m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [greedyRem_succ']
    exact (le_of_lt greedyStep_lt).trans ih

/-- Every list of integer powers of two can be merged into a duplicate-free list of at most the
same length with the exact same sum. -/
theorem exists_nodup_sum_two_zpow_eq (es : List ℤ) :
    ∃ es' : List ℤ, es'.Nodup ∧ es'.length ≤ es.length ∧
      (es'.map fun e => (2 : ℚ) ^ e).sum = (es.map fun e => (2 : ℚ) ^ e).sum := by
  generalize hlen : es.length = n
  induction n using Nat.strong_induction_on generalizing es with
  | ind n ih =>
    by_cases hnd : es.Nodup
    · exact ⟨es, hnd, by omega, rfl⟩
    · have hex : ∃ e : ℤ, 2 ≤ es.count e := by
        by_contra hall
        push Not at hall
        apply hnd
        rw [List.nodup_iff_count_le_one]
        intro e
        have := hall e
        omega
      obtain ⟨e, hcnt⟩ := hex
      have hmem1 : e ∈ es := List.count_pos_iff.mp (by omega)
      have hperm1 : e :: es.erase e ~ es := (List.perm_cons_erase hmem1).symm
      have hcnt2 : 1 ≤ (es.erase e).count e := by
        have h1 := hperm1.count_eq e
        rw [List.count_cons_self] at h1
        omega
      have hmem2 : e ∈ es.erase e := List.count_pos_iff.mp (by omega)
      let rest := (es.erase e).erase e
      have hperm : e :: e :: rest ~ es :=
        ((List.perm_cons_erase hmem2).symm.cons e).trans hperm1
      have hlen_lt : ((e + 1) :: rest).length < n := by
        have hpl := hperm.length_eq
        simp only [List.length_cons] at hpl ⊢
        omega
      obtain ⟨es', hnd', hle', hsum'⟩ := ih _ hlen_lt ((e + 1) :: rest) rfl
      refine ⟨es', hnd', hle'.trans (by omega), ?_⟩
      rw [hsum', ← (hperm.map (fun x => (2 : ℚ) ^ x)).sum_eq]
      simp only [List.map_cons, List.sum_cons, zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
      ring

/-- Any finite set of distinct integer powers of two strictly below `2 ^ e₀` sums to strictly less
than `2 ^ e₀`. -/
theorem sum_finset_two_zpow_lt {s : Finset ℤ} {e₀ : ℤ} (hs : ∀ e ∈ s, e < e₀) :
    ∑ e ∈ s, (2 : ℚ) ^ e < (2 : ℚ) ^ e₀ := by
  by_cases hem : s = ∅
  · subst hem
    simp only [Finset.sum_empty]
    exact zpow_pos (by norm_num) _
  · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
    let m : ℤ := s.min' hne
    have hm_le : ∀ e ∈ s, m ≤ e := fun e he => Finset.min'_le s e he
    have hm_lt : m < e₀ := hs m (Finset.min'_mem s hne)
    let N : ℕ := (e₀ - m).toNat
    have hN : (N : ℤ) = e₀ - m := Int.toNat_of_nonneg (by omega)
    let t : Finset ℕ := s.image fun e => (e - m).toNat
    have ht_sub : t ⊆ Finset.range N := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      have he_lt := hs e he
      have he_ge := hm_le e he
      rw [Finset.mem_range]
      omega
    have hsum_eq : ∑ e ∈ s, (2 : ℚ) ^ e = (2 : ℚ) ^ m * ∑ k ∈ t, (2 : ℚ) ^ k := by
      rw [Finset.mul_sum]
      symm
      refine (Finset.sum_image (f := fun k => (2 : ℚ) ^ m * (2 : ℚ) ^ k) ?_).trans ?_
      · intro a ha b hb hab
        dsimp only at hab
        have ha_ge := hm_le a ha
        have hb_ge := hm_le b hb
        omega
      · refine Finset.sum_congr rfl fun e he => ?_
        have he_ge := hm_le e he
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
        congr 1
        omega
    have hgeom : ∑ k ∈ Finset.range N, (2 : ℚ) ^ k = (2 : ℚ) ^ N - 1 := by
      clear * -
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    have hle_range : ∑ k ∈ t, (2 : ℚ) ^ k ≤ ∑ k ∈ Finset.range N, (2 : ℚ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg ht_sub fun _ _ _ => by positivity
    rw [hsum_eq]
    have hlt_pow : ∑ k ∈ t, (2 : ℚ) ^ k < (2 : ℚ) ^ N := by linarith
    have hmul : (2 : ℚ) ^ m * ∑ k ∈ t, (2 : ℚ) ^ k < (2 : ℚ) ^ m * (2 : ℚ) ^ N :=
      mul_lt_mul_of_pos_left hlt_pow (zpow_pos (by norm_num) _)
    have hpow_eq : (2 : ℚ) ^ m * (2 : ℚ) ^ N = (2 : ℚ) ^ e₀ := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), hN, add_sub_cancel]
    rwa [hpow_eq] at hmul

/-- (`lm:gen-bit-argument`) & Remark `rem:greedy`: every sum of at most `m` integer
powers of two strictly below `ρ` is at most `ρ - greedyRem ρ m`.
-/
theorem sum_two_zpow_le_sub_greedyRem {ρ : ℚ} (hρ : 0 < ρ) :
    ∀ (m : ℕ) (es : List ℤ), es.length ≤ m →
      (es.map fun e => (2 : ℚ) ^ e).sum < ρ →
      (es.map fun e => (2 : ℚ) ^ e).sum ≤ ρ - greedyRem ρ m := by
  intro m
  induction m generalizing ρ with
  | zero =>
    intro es hlen _
    have hnil : es = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    simp [greedyRem_zero]
  | succ m ih =>
    intro es hlen hlt
    obtain ⟨es', hnd', hle', hsum'⟩ := exists_nodup_sum_two_zpow_eq es
    rw [← hsum'] at hlt ⊢
    by_cases hem : es' = []
    · subst hem
      simp only [List.map_nil, List.sum_nil]
      have hle_ρ : greedyRem ρ (m + 1) ≤ ρ := by
        simpa [greedyRem_zero] using greedyRem_antitone ρ (Nat.zero_le (m + 1))
      linarith
    · have hne : es'.toFinset.Nonempty := by
        rcases List.exists_mem_of_ne_nil es' hem with ⟨x, hx⟩
        exact ⟨x, List.mem_toFinset.mpr hx⟩
      let emax : ℤ := es'.toFinset.max' hne
      have hemax_mem : emax ∈ es' := List.mem_toFinset.mp (Finset.max'_mem _ hne)
      have hemax_ge : ∀ e ∈ es', e ≤ emax :=
        fun e he => Finset.le_max' _ e (List.mem_toFinset.mpr he)
      let e₀ := strictLog2 ρ
      by_cases hgt : e₀ < emax
      · exfalso
        have hge : e₀ + 1 ≤ emax := by omega
        have h1 : ρ ≤ (2 : ℚ) ^ emax :=
          (le_two_zpow_strictLog2_add_one hρ).trans (zpow_le_zpow_right₀ (by norm_num) hge)
        have h2 : (2 : ℚ) ^ emax ≤ (es'.map fun e => (2 : ℚ) ^ e).sum := by
          have hperm : emax :: es'.erase emax ~ es' := (List.perm_cons_erase hemax_mem).symm
          rw [← (hperm.map (fun e => (2 : ℚ) ^ e)).sum_eq, List.map_cons, List.sum_cons]
          have hnonneg : 0 ≤ ((es'.erase emax).map fun e => (2 : ℚ) ^ e).sum :=
            List.sum_nonneg fun x hx => by
              obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
              exact le_of_lt (zpow_pos (by norm_num) _)
          linarith
        linarith
      · by_cases heq : emax = e₀
        · let rest := es'.erase emax
          have hperm : emax :: rest ~ es' := (List.perm_cons_erase hemax_mem).symm
          have hsum_split : (es'.map fun e => (2 : ℚ) ^ e).sum =
              (2 : ℚ) ^ e₀ + (rest.map fun e => (2 : ℚ) ^ e).sum := by
            rw [← (hperm.map (fun e => (2 : ℚ) ^ e)).sum_eq, List.map_cons, List.sum_cons, heq]
          have hrest_len : rest.length ≤ m := by
            have hpl := hperm.length_eq
            simp only [List.length_cons] at hpl
            omega
          have hrest_lt : (rest.map fun e => (2 : ℚ) ^ e).sum < greedyStep ρ := by
            unfold greedyStep
            linarith
          have hih := ih (greedyStep_pos hρ) rest hrest_len hrest_lt
          rw [greedyRem_succ]
          unfold greedyStep at hih ⊢
          linarith
        · have hlt_e0 : ∀ e ∈ es'.toFinset, e < e₀ := by
            intro e he
            have h1 := hemax_ge e (List.mem_toFinset.mp he)
            omega
          have hfin_eq : (es'.map fun e => (2 : ℚ) ^ e).sum =
              ∑ e ∈ es'.toFinset, (2 : ℚ) ^ e := by
            rw [List.sum_toFinset _ hnd']
          have hsum_lt : (es'.map fun e => (2 : ℚ) ^ e).sum < (2 : ℚ) ^ e₀ := by
            rw [hfin_eq]
            exact sum_finset_two_zpow_lt hlt_e0
          have hrem1 : greedyRem ρ (m + 1) ≤ greedyRem ρ 1 :=
            greedyRem_antitone ρ (Nat.succ_le_succ (Nat.zero_le m))
          have hrem1_eq : greedyRem ρ 1 = ρ - (2 : ℚ) ^ e₀ := rfl
          linarith

/-- Convenient corollary for leaf sums of the form `∑ c_i` where each term is `0` or `2^(-d_i)`. -/
theorem sum_optional_two_zpow_le_sub_greedyRem {ρ : ℚ} (hρ : 0 < ρ) {m : ℕ}
    (terms : List (Option ℤ)) (hlen : terms.length ≤ m)
    (hlt : (terms.map fun o => o.elim (0 : ℚ) fun e => (2 : ℚ) ^ e).sum < ρ) :
    (terms.map fun o => o.elim (0 : ℚ) fun e => (2 : ℚ) ^ e).sum ≤ ρ - greedyRem ρ m := by
  let es : List ℤ := terms.filterMap id
  have hsum : (terms.map fun o => o.elim (0 : ℚ) fun e => (2 : ℚ) ^ e).sum =
      (es.map fun e => (2 : ℚ) ^ e).sum := by
    clear hlen hlt
    dsimp only [es]
    induction terms with
    | nil => simp
    | cons o rest ih =>
      cases o with
      | none => simpa using ih
      | some e => simpa using congrArg ((2 : ℚ) ^ e + ·) ih
  have hlen_es : es.length ≤ m := (List.length_filterMap_le id terms).trans hlen
  rw [hsum] at hlt ⊢
  exact sum_two_zpow_le_sub_greedyRem hρ m es hlen_es hlt

/-- For a power of two `2 ^ k`, each greedy step halves the value. -/
theorem greedyRem_two_zpow (k : ℤ) (m : ℕ) :
    greedyRem ((2 : ℚ) ^ k) m = (2 : ℚ) ^ (k - m) := by
  induction m generalizing k with
  | zero => simp [greedyRem_zero]
  | succ m ih =>
    have hlog : strictLog2 ((2 : ℚ) ^ k) = k - 1 := by
      refine strictLog2_unique ?_ ?_
      · exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
      · rw [sub_add_cancel]
    have hstep : greedyStep ((2 : ℚ) ^ k) = (2 : ℚ) ^ (k - 1) := by
      unfold greedyStep
      rw [hlog, show (2 : ℚ) ^ k = (2 : ℚ) ^ ((k - 1) + 1) by congr 1; omega,
        zpow_add_one₀ (by norm_num)]
      ring
    rw [greedyRem_succ, hstep, ih (k - 1)]
    congr 1
    omega

/-- Denominator-integrality invariant along the greedy sequence: for `0 < ρ ≤ 1` with denominator
`b = ρ.den`, at step `m` the scaled remainder `b * 2^(-e_m) * greedyRem ρ m` is an integer. -/
private theorem exists_int_mul_greedyRem {ρ : ℚ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (m : ℕ) :
    strictLog2 (greedyRem ρ m) ≤ -1 ∧
    ∃ z : ℤ, (ρ.den : ℚ) * (2 : ℚ) ^ (-strictLog2 (greedyRem ρ m)) * greedyRem ρ m = (z : ℚ) := by
  induction m with
  | zero =>
    rw [greedyRem_zero]
    have hle : strictLog2 ρ ≤ -1 := by
      have hlt := two_zpow_strictLog2_lt hρ0
      by_contra h
      push Not at h
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ strictLog2 ρ := by
        simpa using zpow_le_zpow_right₀ (a := (2 : ℚ)) (by norm_num) (show (0 : ℤ) ≤ _ by omega)
      linarith
    refine ⟨hle, ρ.num * (2 : ℤ) ^ (-strictLog2 ρ).toNat, ?_⟩
    have hto : ((-strictLog2 ρ).toNat : ℤ) = -strictLog2 ρ := Int.toNat_of_nonneg (by omega)
    have hrat : (ρ.den : ℚ) * ρ = (ρ.num : ℚ) := by
      have hdnz : (ρ.den : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt ρ.den_pos
      calc (ρ.den : ℚ) * ρ = (ρ.den : ℚ) * ((ρ.num : ℚ) / (ρ.den : ℚ)) := by
              rw [Rat.num_div_den]
        _ = (ρ.num : ℚ) := mul_div_cancel₀ _ hdnz
    push_cast
    rw [← zpow_natCast, hto]
    calc (ρ.den : ℚ) * (2 : ℚ) ^ (-strictLog2 ρ) * ρ
        = ((ρ.den : ℚ) * ρ) * (2 : ℚ) ^ (-strictLog2 ρ) := by ring
      _ = (ρ.num : ℚ) * (2 : ℚ) ^ (-strictLog2 ρ) := by rw [hrat]
  | succ m ih =>
    obtain ⟨hle_m, z, hz⟩ := ih
    have hpos_m := greedyRem_pos hρ0 m
    have hlt_e : strictLog2 (greedyRem ρ (m + 1)) < strictLog2 (greedyRem ρ m) := by
      rw [greedyRem_succ']
      exact strictLog2_greedyStep_lt hpos_m
    have hle_succ : strictLog2 (greedyRem ρ (m + 1)) ≤ -1 := by omega
    let d : ℕ := (strictLog2 (greedyRem ρ m) - strictLog2 (greedyRem ρ (m + 1))).toNat
    have hd : (d : ℤ) = strictLog2 (greedyRem ρ m) - strictLog2 (greedyRem ρ (m + 1)) :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨hle_succ, (z - (ρ.den : ℤ)) * (2 : ℤ) ^ d, ?_⟩
    have hpow_split : (2 : ℚ) ^ (-strictLog2 (greedyRem ρ (m + 1))) =
        (2 : ℚ) ^ (-strictLog2 (greedyRem ρ m)) * (2 : ℚ) ^ (d : ℤ) := by
      rw [← zpow_add₀ (by norm_num), hd]
      congr 1
      omega
    rw [hpow_split, zpow_natCast, greedyRem_succ', greedyStep]
    have hcancel : (2 : ℚ) ^ (-strictLog2 (greedyRem ρ m)) *
        (2 : ℚ) ^ strictLog2 (greedyRem ρ m) = 1 := by
      rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
    calc (ρ.den : ℚ) * ((2 : ℚ) ^ (-strictLog2 (greedyRem ρ m)) * (2 : ℚ) ^ d) *
          (greedyRem ρ m - (2 : ℚ) ^ strictLog2 (greedyRem ρ m))
        = ((ρ.den : ℚ) * (2 : ℚ) ^ (-strictLog2 (greedyRem ρ m)) * greedyRem ρ m -
            (ρ.den : ℚ) * ((2 : ℚ) ^ (-strictLog2 (greedyRem ρ m)) *
              (2 : ℚ) ^ strictLog2 (greedyRem ρ m))) * (2 : ℚ) ^ d := by ring
      _ = ((z : ℚ) - (ρ.den : ℚ) * 1) * (2 : ℚ) ^ d := by rw [hz, hcancel]
      _ = (((z - (ρ.den : ℤ)) * (2 : ℤ) ^ d : ℤ) : ℚ) := by push_cast; ring

/-- Effective lower bound for `greedyRem`: for any rational `ρ ∈ (0, 1]` with denominator `b`,
`greedyRem ρ m ≥ ρ / (b + 1)^m`. -/
theorem greedyRem_ge_div_den_add_one_pow {ρ : ℚ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (m : ℕ) :
    ρ / ((ρ.den + 1 : ℚ) ^ m) ≤ greedyRem ρ m := by
  induction m with
  | zero => simp [greedyRem_zero]
  | succ m ih =>
    obtain ⟨-, z, hz⟩ := exists_int_mul_greedyRem hρ0 hρ1 m
    let q := greedyRem ρ m
    let e := strictLog2 q
    have hpos_m : 0 < q := greedyRem_pos hρ0 m
    have hlt : (2 : ℚ) ^ e < q := two_zpow_strictLog2_lt hpos_m
    have hinv_pos : (0 : ℚ) < (2 : ℚ) ^ (-e) := zpow_pos (by norm_num) _
    have hden_pos : (0 : ℚ) < (ρ.den : ℚ) := by exact_mod_cast ρ.den_pos
    have hmul_cancel : (2 : ℚ) ^ (-e) * (2 : ℚ) ^ e = 1 := by
      rw [← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero]
    have hz' : (ρ.den : ℚ) * (2 : ℚ) ^ (-e) * q = (z : ℚ) := hz
    have hz_gt : (ρ.den : ℚ) < (z : ℚ) := by
      rw [← hz']
      have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hden_pos hinv_pos)
      have h2 : (ρ.den : ℚ) * (2 : ℚ) ^ (-e) * (2 : ℚ) ^ e = (ρ.den : ℚ) := by
        rw [mul_assoc, hmul_cancel, mul_one]
      linarith
    have hz_int_ge : (ρ.den : ℤ) + 1 ≤ z := by
      have : (ρ.den : ℤ) < z := by exact_mod_cast hz_gt
      omega
    have hz_ge : (ρ.den : ℚ) + 1 ≤ (z : ℚ) := by exact_mod_cast hz_int_ge
    have hdiv_pos : (0 : ℚ) < (ρ.den : ℚ) * (2 : ℚ) ^ (-e) := mul_pos hden_pos hinv_pos
    have hstep_ratio : q / (ρ.den + 1 : ℚ) ≤ greedyRem ρ (m + 1) := by
      rw [greedyRem_succ']
      change q / (ρ.den + 1 : ℚ) ≤ greedyStep q
      unfold greedyStep
      change q / (ρ.den + 1 : ℚ) ≤ q - (2 : ℚ) ^ e
      have hq_expr : q = (z : ℚ) / ((ρ.den : ℚ) * (2 : ℚ) ^ (-e)) := by
        rw [eq_div_iff (ne_of_gt hdiv_pos)]
        linarith
      have hpow_expr : (2 : ℚ) ^ e = (ρ.den : ℚ) / ((ρ.den : ℚ) * (2 : ℚ) ^ (-e)) := by
        rw [eq_div_iff (ne_of_gt hdiv_pos)]
        calc (2 : ℚ) ^ e * ((ρ.den : ℚ) * (2 : ℚ) ^ (-e))
            = (ρ.den : ℚ) * ((2 : ℚ) ^ (-e) * (2 : ℚ) ^ e) := by ring
          _ = (ρ.den : ℚ) := by rw [hmul_cancel, mul_one]
      rw [hq_expr, hpow_expr, ← sub_div, div_div,
        div_le_div_iff₀ (mul_pos hdiv_pos (by linarith)) hdiv_pos]
      have hz_ineq : (z : ℚ) ≤ ((z : ℚ) - (ρ.den : ℚ)) * ((ρ.den : ℚ) + 1) := by nlinarith
      nlinarith
    calc ρ / (ρ.den + 1 : ℚ) ^ (m + 1)
        = (ρ / (ρ.den + 1 : ℚ) ^ m) / (ρ.den + 1 : ℚ) := by rw [pow_succ, div_div]
      _ ≤ q / (ρ.den + 1 : ℚ) := by gcongr
      _ ≤ greedyRem ρ (m + 1) := hstep_ratio

/-- Effective power-of-two gap bound (Remark `rem:greedy` & Proposition `prop:eff`):
for every rational `ρ ∈ (0, 1)` with denominator `b = ρ.den ≥ 2`,
`greedyRem ρ m ≥ ρ / 2 ^ ((b - 1) * m)`. -/
theorem greedyRem_ge_div_two_pow {ρ : ℚ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ρ / (2 : ℚ) ^ ((ρ.den - 1) * m) ≤ greedyRem ρ m := by
  have hb_ge2 : 2 ≤ ρ.den := by
    by_contra hlt
    have h1 : ρ.den = 1 := by have := ρ.den_pos; omega
    have hnum_pos : 0 < ρ.num := Rat.num_pos.mpr hρ0
    have hq : ρ = (ρ.num : ℚ) := by
      have hd := Rat.num_div_den ρ
      rw [h1] at hd
      simpa using hd.symm
    have hge1 : (1 : ℚ) ≤ ρ := by
      rw [hq]; exact_mod_cast hnum_pos
    linarith
  by_cases hb2 : ρ.den = 2
  · have hhalf : ρ = 1 / 2 := by
      have hq : (ρ.num : ℚ) / 2 = ρ := by
        have hd := Rat.num_div_den ρ
        rw [hb2] at hd
        simpa using hd
      have hpos : 0 < ρ.num := Rat.num_pos.mpr hρ0
      have hlt2 : ρ.num < 2 := by
        have : (ρ.num : ℚ) / 2 < 1 := hq.symm ▸ hρ1
        have : (ρ.num : ℚ) < 2 := by linarith
        exact_mod_cast this
      have hnum1 : ρ.num = 1 := by omega
      rw [← hq, hnum1]
      norm_num
    rw [hb2, hhalf]
    have h2 : (1 / 2 : ℚ) = (2 : ℚ) ^ (-1 : ℤ) := by norm_num
    rw [h2, greedyRem_two_zpow]
    simp only [Nat.reduceSub, one_mul]
    rw [← zpow_natCast, ← zpow_sub₀ (by norm_num)]
  · have hb3 : 3 ≤ ρ.den := by omega
    have hbase : (ρ.den + 1 : ℕ) ≤ 2 ^ (ρ.den - 1) := by
      generalize hbd : ρ.den = b at hb3 ⊢
      clear * - hb3
      induction b, hb3 using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
        rw [hk1, pow_succ]
        omega
    have hbase_q : (ρ.den + 1 : ℚ) ≤ (2 : ℚ) ^ (ρ.den - 1) := by exact_mod_cast hbase
    have hpow_le : (ρ.den + 1 : ℚ) ^ m ≤ (2 : ℚ) ^ ((ρ.den - 1) * m) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hbase_q m
    have h1 := greedyRem_ge_div_den_add_one_pow hρ0 (le_of_lt hρ1) m
    have h2 : ρ / (2 : ℚ) ^ ((ρ.den - 1) * m) ≤ ρ / (ρ.den + 1 : ℚ) ^ m :=
      div_le_div_of_nonneg_left (le_of_lt hρ0) (by positivity) hpow_le
    exact h2.trans h1

end CslibFrontier.PowerOfTwoGap
