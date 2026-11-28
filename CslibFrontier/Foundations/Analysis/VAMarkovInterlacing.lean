module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial

/-!
# Real-Root Counting and Interlacing Preservation for Nodal Polynomials

Supporting real-polynomial root-counting and Wronskian interlacing machinery used in the
unconditional elementary proof of V. A. Markov's inequality (`VAMarkov.lean`):

- `exists_strictMono_roots_derivative` / `exists_strictMono_roots_iterate_derivative`: iterated
  Rolle's theorem for strictly increasing real roots.
- `StrictInterlace` and `StrictInterlace.deriv`: strict root-interlacing preservation under
  differentiation via Wronskian sign constancy.
- `exists_one_sign_change_nodal_erase`: for strictly increasing nodes `u_0 < ⋯ < u_d`, every
  `m`-th derivative (`1 ≤ m ≤ d`) of the nodal factors `ω_k = ∏_{j ≠ k} (X - u_j)` changes sign
  at most once as `k` runs from `0` to `d` at any fixed `x ∈ ℝ`.
-/

public section

namespace CslibFrontier.Foundations.Analysis

open Polynomial Finset Real
open Set (Icc Ioo)

/-! ### Elementary Real-Root Counting and Degree Lemmas -/

/-- If `p : ℝ[X]` vanishes at `n + 1` strictly increasing points in `Ioo a b`, then `derivative p`
vanishes at `n` strictly increasing points strictly between them. -/
theorem exists_strictMono_roots_derivative {n : ℕ} {a b : ℝ} {p : ℝ[X]}
    {r : Fin (n + 1) → ℝ} (hr : StrictMono r)
    (hrab : ∀ i, r i ∈ Ioo a b) (hroot : ∀ i, p.eval (r i) = 0) :
    ∃ r' : Fin n → ℝ, StrictMono r' ∧ (∀ i, r' i ∈ Ioo a b) ∧
      (∀ i, r i.castSucc < r' i ∧ r' i < r i.succ) ∧
      ∀ i, (derivative p).eval (r' i) = 0 := by
  have hex : ∀ i : Fin n, ∃ x ∈ Ioo (r i.castSucc) (r i.succ), (derivative p).eval x = 0 := by
    intro i
    have hlt : r i.castSucc < r i.succ := hr Fin.castSucc_lt_succ
    obtain ⟨x, hx, hd⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn
      (by rw [hroot, hroot])
    exact ⟨x, hx, by rwa [Polynomial.deriv] at hd⟩
  choose r' hr'mem hr'root using hex
  refine ⟨r', ?_, ?_, fun i => hr'mem i, hr'root⟩
  · intro i j hij
    have hle : r i.succ ≤ r j.castSucc := hr.monotone (by
      change (i : ℕ) + 1 ≤ (j : ℕ); exact hij)
    exact lt_trans (hr'mem i).2 (lt_of_le_of_lt hle (hr'mem j).1)
  · intro i
    exact ⟨lt_trans (hrab i.castSucc).1 (hr'mem i).1,
      lt_trans (hr'mem i).2 (hrab i.succ).2⟩

/-- Iterated Rolle's theorem: `n + m` strictly increasing roots in `(a, b)` yield `n` strictly
increasing roots of `derivative^[m] p` in `(a, b)`. -/
theorem exists_strictMono_roots_iterate_derivative (m : ℕ) :
    ∀ {n : ℕ} {a b : ℝ} {p : ℝ[X]} {r : Fin (n + m) → ℝ},
      StrictMono r → (∀ i, r i ∈ Ioo a b) → (∀ i, p.eval (r i) = 0) →
      ∃ r' : Fin n → ℝ, StrictMono r' ∧ (∀ i, r' i ∈ Ioo a b) ∧
        ∀ i, (derivative^[m] p).eval (r' i) = 0 := by
  induction m with
  | zero =>
    intro n a b p r hr hrab hroot
    exact ⟨r, hr, hrab, hroot⟩
  | succ m ih =>
    intro n a b p r hr hrab hroot
    have hcast : n + (m + 1) = (n + m) + 1 := by omega
    let r0 : Fin ((n + m) + 1) → ℝ := fun i => r (i.cast hcast.symm)
    have hr0 : StrictMono r0 := fun i j hij => hr (by change (i : ℕ) < (j : ℕ); exact hij)
    obtain ⟨r1, hr1, hr1ab, _, hr1root⟩ :=
      exists_strictMono_roots_derivative hr0 (fun i => hrab _) (fun i => hroot _)
    obtain ⟨r', hr', hr'ab, hr'root⟩ := ih hr1 hr1ab hr1root
    refine ⟨r', hr', hr'ab, fun i => ?_⟩
    rw [Function.iterate_succ_apply]
    exact hr'root i

/-- A nonzero real polynomial with `k` strictly increasing roots has `natDegree ≥ k`. -/
theorem le_natDegree_of_strictMono_roots {k : ℕ} {p : ℝ[X]} (hp : p ≠ 0)
    {r : Fin k → ℝ} (hr : StrictMono r) (hroot : ∀ i, p.eval (r i) = 0) :
    k ≤ p.natDegree := by
  classical
  have hsub : (Finset.univ.image r).val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ Finset.univ.image r
    · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hp).mpr (hroot i))
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard : k = (Finset.univ.image r).card := by
    rw [Finset.card_image_of_injective _ hr.injective, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  exact (Multiset.card_le_card hsub).trans (Polynomial.card_roots' p)

/-- Degree and leading coefficient of `derivative^[m] p` over `ℝ` for `m ≤ p.natDegree`. -/
theorem natDegree_iterate_derivative_eq {p : ℝ[X]} {m : ℕ} (hm : m ≤ p.natDegree) :
    (derivative^[m] p).natDegree = p.natDegree - m ∧
      (derivative^[m] p).leadingCoeff =
        (Nat.descFactorial p.natDegree m : ℝ) * p.leadingCoeff := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hdeg, hlc⟩ := ih (Nat.le_of_succ_le hm)
    have hpos : 0 < (derivative^[m] p).natDegree := by omega
    rw [Function.iterate_succ_apply']
    have hdeg' : (derivative (derivative^[m] p)).natDegree =
        (derivative^[m] p).natDegree - 1 := Polynomial.natDegree_derivative _
    have hlc' : (derivative (derivative^[m] p)).leadingCoeff =
        ((derivative^[m] p).natDegree : ℝ) * (derivative^[m] p).leadingCoeff := by
      rw [leadingCoeff, hdeg', coeff_derivative, Nat.sub_add_cancel hpos, ← leadingCoeff,
        Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel, mul_comm]
    refine ⟨by omega, ?_⟩
    rw [hlc', hdeg, hlc, Nat.descFactorial_succ]
    push_cast
    ring

theorem iterate_derivative_ne_zero_of_le {p : ℝ[X]} {m : ℕ}
    (hp : p ≠ 0) (hm : m ≤ p.natDegree) : derivative^[m] p ≠ 0 := by
  obtain ⟨_, hlc⟩ := natDegree_iterate_derivative_eq hm
  intro hz
  rw [hz, leadingCoeff_zero] at hlc
  have h1 : (Nat.descFactorial p.natDegree m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hm).ne'
  exact mul_ne_zero h1 (leadingCoeff_ne_zero.mpr hp) hlc.symm

/-- Factorization of a real polynomial of degree `n` with `n` strictly increasing roots. -/
private theorem eq_C_leadingCoeff_mul_prod_of_roots {n : ℕ} {p : ℝ[X]}
    (hdeg : p.natDegree = n) (hp : p ≠ 0) {r : Fin n → ℝ} (hr : StrictMono r)
    (hroot : ∀ i, p.eval (r i) = 0) :
    p = C p.leadingCoeff * ∏ i : Fin n, (X - C (r i)) := by
  classical
  have hsub : (Finset.univ.image r).val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ Finset.univ.image r
    · rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hx]
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots hp).mpr (hroot i))
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard_img : (Finset.univ.image r).val.card = n := by
    rw [Finset.card_val, Finset.card_image_of_injective _ hr.injective, Finset.card_univ,
      Fintype.card_fin]
  have hcard_eq : p.roots.card = p.natDegree :=
    le_antisymm (Polynomial.card_roots' p)
      (by rw [hdeg, ← hcard_img]; exact Multiset.card_le_card hsub)
  have hroots_eq : (Finset.univ.image r).val = p.roots :=
    Multiset.eq_of_le_of_card_le hsub (by rw [hcard_eq, hdeg, hcard_img])
  have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_eq
  rw [← hroots_eq, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (fun i _ j _ h => hr.injective h)] at hfac
  exact hfac.symm

/-- Elementary asymptotic positivity: a real polynomial with positive leading coefficient is
positive for all sufficiently large `x`. -/
private theorem eventually_eval_pos_of_leadingCoeff_pos {p : ℝ[X]} (hlc : 0 < p.leadingCoeff) :
    ∃ B : ℝ, ∀ x > B, 0 < p.eval x := by
  set n := p.natDegree
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · refine ⟨0, fun x _ => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, eval_C]
    rwa [leadingCoeff, ← show n = p.natDegree from rfl, h0] at hlc
  · set M : ℝ := ∑ i ∈ range n, |p.coeff i|
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨max 1 (M / p.leadingCoeff), fun x hx => ?_⟩
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have hxM : M / p.leadingCoeff < x := lt_of_le_of_lt (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    have hev : p.eval x = p.leadingCoeff * x ^ n + ∑ i ∈ range n, p.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff, add_comm]
    have htail : |∑ i ∈ range n, p.coeff i * x ^ i| ≤ M * x ^ (n - 1) := by
      calc |∑ i ∈ range n, p.coeff i * x ^ i|
          ≤ ∑ i ∈ range n, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ range n, |p.coeff i| * x ^ (n - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_pow, abs_of_pos hx0]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1.le (Nat.le_sub_one_of_lt (mem_range.mp hi))) (abs_nonneg _)
        _ = M * x ^ (n - 1) := (Finset.sum_mul _ _ _).symm
    have hdom : M * x ^ (n - 1) < p.leadingCoeff * x ^ n := by
      have h1 : M < p.leadingCoeff * x := by rw [mul_comm]; exact (div_lt_iff₀ hlc).mp hxM
      have hpow : x ^ n = x * x ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right h1 (by positivity)
    have hge : -(M * x ^ (n - 1)) ≤ ∑ i ∈ range n, p.coeff i * x ^ i := (abs_le.mp htail).1
    linarith

/-- Sign of `∏ (x - r i)` when `r i < x` for `i < k` and `x < r i` for `i ≥ k`. -/
private theorem prod_sub_sign_of_between {n : ℕ} {r : Fin n → ℝ} (k : ℕ) {x : ℝ}
    (hlow : ∀ i : Fin n, (i : ℕ) < k → r i < x)
    (hhigh : ∀ i : Fin n, k ≤ (i : ℕ) → x < r i) :
    0 < (-1 : ℝ) ^ (n - k) * ∏ i : Fin n, (x - r i) := by
  have hcard : (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)).card = n - k := by
    have hbij : (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)) =
        (Finset.Ico k n).attach.image fun j => ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun hi => ⟨i.1, ⟨hi, i.2⟩, by ext; rfl⟩, fun ⟨j, ⟨hj1, _⟩, h⟩ => h ▸ hj1⟩
    rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
    intro a b hab; ext; exact congrArg Fin.val hab
  rw [← hcard, ← Finset.prod_const (-1 : ℝ)]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
    (fun i : Fin n => k ≤ (i : ℕ)) (fun i => x - r i)).symm
  rw [hsplit, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)
  · linarith [hhigh i (Finset.mem_filter.mp hi).2]
  · linarith [hlow i (not_le.mp (Finset.mem_filter.mp hi).2)]

/-- Sign of `p'(r i)` at the `i`-th root of a polynomial `p` with `n` strictly increasing roots
and positive leading coefficient. -/
private theorem derivative_eval_root_sign {n : ℕ} {p : ℝ[X]} (hdeg : p.natDegree = n)
    (hlc : 0 < p.leadingCoeff) {r : Fin n → ℝ} (hr : StrictMono r)
    (hroot : ∀ i, p.eval (r i) = 0) (i : Fin n) :
    0 < (-1 : ℝ) ^ (n - 1 - (i : ℕ)) * (derivative p).eval (r i) := by
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp hlc.ne'
  have hfac := eq_C_leadingCoeff_mul_prod_of_roots hdeg hp hr hroot
  have hderiv : (derivative p).eval (r i) =
      p.leadingCoeff * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    have hdp : derivative (∏ j : Fin n, (X - C (r j))) =
        ∑ j : Fin n, ∏ k ∈ Finset.univ.erase j, (X - C (r k)) := by
      have hgen : ∀ s : Finset (Fin n),
          derivative (∏ j ∈ s, (X - C (r j))) =
            ∑ j ∈ s, ∏ k ∈ s.erase j, (X - C (r k)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, derivative_mul, derivative_X_sub_C, one_mul, ih,
            Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert
            (fun h => ha (Finset.mem_of_mem_erase h))]
      exact hgen Finset.univ
    conv_lhs => rw [hfac]
    rw [derivative_C_mul, hdp, eval_mul, eval_C, eval_finsetSum]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [eval_prod]
    · intro b _ hbi
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hbi.symm, Finset.mem_univ _⟩) (by simp)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hderiv, mul_comm p.leadingCoeff, ← mul_assoc]
  refine mul_pos ?_ hlc
  have hcard : ((Finset.univ.erase i).filter fun j : Fin n => (i : ℕ) < (j : ℕ)).card =
      n - 1 - (i : ℕ) := by
    have hbij : ((Finset.univ.erase i).filter fun j : Fin n => (i : ℕ) < (j : ℕ)) =
        (Finset.Ico ((i : ℕ) + 1) n).attach.image fun j => ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
      exact ⟨fun ⟨_, hij⟩ => ⟨j.1, ⟨hij, j.2⟩, by ext; rfl⟩,
        fun ⟨a, ⟨ha1, _⟩, h⟩ =>
          ⟨fun heq => by rw [← h] at heq; have := congrArg Fin.val heq; dsimp at this; omega,
           h ▸ ha1⟩⟩
    rw [hbij, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
    · omega
    · intro a b hab; ext; exact congrArg Fin.val hab
  rw [← hcard, ← Finset.prod_const (-1 : ℝ)]
  have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i)
    (fun j : Fin n => (i : ℕ) < (j : ℕ)) (fun j => r i - r j)).symm
  rw [hsplit, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_pos (Finset.prod_pos fun j hj => ?_) (Finset.prod_pos fun j hj => ?_)
  · linarith [hr (Finset.mem_filter.mp hj).2]
  · have hmem := Finset.mem_filter.mp hj
    have hne : j ≠ i := (Finset.mem_erase.mp hmem.1).1
    have hlt : (j : ℕ) < (i : ℕ) := lt_of_le_of_ne (not_lt.mp hmem.2) (fun h => hne (Fin.ext h))
    linarith [hr hlt]

/-- A nonzero real polynomial of degree `m` with `m` strictly increasing roots has no double
root! -/
private theorem no_double_root_of_all_real_roots {m : ℕ} {q : ℝ[X]} (hdeg : q.natDegree = m)
    (hq : q ≠ 0) {w : Fin m → ℝ} (hw : StrictMono w) (hwr : ∀ i, q.eval (w i) = 0)
    (x : ℝ) (hx1 : q.eval x = 0) : (derivative q).eval x ≠ 0 := by
  have hfac := eq_C_leadingCoeff_mul_prod_of_roots hdeg hq hw hwr
  have hxmem : ∃ i, w i = x := by
    rw [hfac, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at hx1
    rcases hx1 with h0 | ⟨i, _, hi⟩
    · exact absurd h0 (leadingCoeff_ne_zero.mpr hq)
    · simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
      exact ⟨i, hi.symm⟩
  obtain ⟨i, rfl⟩ := hxmem
  intro hx2
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hq) with hneg | hpos
  · have hs := derivative_eval_root_sign (p := -q)
      (by rwa [natDegree_neg]) (by simpa using hneg) hw (fun j => by simp [hwr j]) i
    rw [derivative_neg, eval_neg, hx2, neg_zero, mul_zero] at hs; linarith
  · have hs := derivative_eval_root_sign hdeg hpos hw hwr i
    rw [hx2, mul_zero] at hs; linarith

/-- If a nonzero real polynomial `p` of degree `k ≥ 1` has `k` strictly increasing roots, then
`derivative p` has no double root. -/
private theorem no_double_root_derivative_of_all_real_roots {k : ℕ} (hk : 1 ≤ k) {p : ℝ[X]}
    (hdeg : p.natDegree = k) (hp : p ≠ 0) {z : Fin k → ℝ} (hz : StrictMono z)
    (hzr : ∀ i, p.eval (z i) = 0) (x : ℝ) (hx1 : (derivative p).eval x = 0) :
    (derivative (derivative p)).eval x ≠ 0 := by
  have hcast : (k - 1) + 1 = k := by omega
  let z0 : Fin ((k - 1) + 1) → ℝ := fun i => z (i.cast hcast)
  have hz0 : StrictMono z0 := fun i j hij => hz (by change (i : ℕ) < (j : ℕ); exact hij)
  obtain ⟨w, hw, _, _, hwr⟩ := exists_strictMono_roots_derivative hz0
    (a := z0 0 - 1) (b := z0 ⟨k - 1, by omega⟩ + 1)
    (fun i => ⟨by have := hz0.monotone (Fin.zero_le i); linarith,
      by have := hz0.monotone (show i ≤ ⟨k - 1, by omega⟩ from by change (i : ℕ) ≤ k - 1; omega)
         linarith⟩)
    (fun i => hzr _)
  have hp'_ne : derivative p ≠ 0 := iterate_derivative_ne_zero_of_le hp (by omega : 1 ≤ p.natDegree)
  have hp'_deg : (derivative p).natDegree = k - 1 := by rw [Polynomial.natDegree_derivative, hdeg]
  exact no_double_root_of_all_real_roots hp'_deg hp'_ne hw hwr x hx1

/-- Helper: given `f(a) * f(b) < 0` with `a < b`, IVT yields a strict root in `(a, b)`. -/
private theorem exists_root_Ioo_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hopp : p.eval a * p.eval b < 0) : ∃ x ∈ Ioo a b, p.eval x = 0 := by
  have ha : p.eval a ≠ 0 := fun h => by rw [h, zero_mul] at hopp; linarith
  have hb : p.eval b ≠ 0 := fun h => by rw [h, mul_zero] at hopp; linarith
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hbpos : 0 < p.eval b := by nlinarith
    obtain ⟨x, hx, hpx⟩ :=
      intermediate_value_Icc hab.le p.continuous.continuousOn ⟨hneg.le, hbpos.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h => ha (h ▸ hpx)),
      lt_of_le_of_ne hx.2 (fun h => hb (h.symm ▸ hpx))⟩, hpx⟩
  · have hbneg : p.eval b < 0 := by nlinarith
    obtain ⟨x, hx, hpx⟩ := intermediate_value_Icc' hab.le p.continuous.continuousOn
      ⟨hbneg.le, hpos.le⟩
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 (fun h => ha (h ▸ hpx)),
      lt_of_le_of_ne hx.2 (fun h => hb (h.symm ▸ hpx))⟩, hpx⟩

/-! ### Strict Root Interlacing and Wronskian Preservation -/

/-- Two degree-`n` real polynomials with positive leading coefficients whose `n` real roots
strictly interlace: `b 0 < a 0 < b 1 < a 1 < ⋯ < b (n - 1) < a (n - 1)`. -/
def StrictInterlace (n : ℕ) (g f : ℝ[X]) : Prop :=
  g.natDegree = n ∧ f.natDegree = n ∧ 0 < g.leadingCoeff ∧ 0 < f.leadingCoeff ∧
  ∃ (b a : Fin n → ℝ), StrictMono b ∧ StrictMono a ∧
    (∀ i, g.eval (b i) = 0) ∧ (∀ i, f.eval (a i) = 0) ∧
    (∀ i, b i < a i) ∧
    (∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), a i < b ⟨(i : ℕ) + 1, hi⟩)

/-- **Wronskian criterion for strict interlacing**: if `g` and `f` have degree `n ≥ 1` and positive
leading coefficients, `g` has `n` strictly increasing roots `b`, and the Wronskian
`W = f' g - f g'` never vanishes and is positive for large `x`, then `StrictInterlace n g f`. -/
private theorem strictInterlace_of_wronskian {n : ℕ} (_hn : 1 ≤ n) {g f : ℝ[X]}
    (hdegg : g.natDegree = n) (hdegf : f.natDegree = n)
    (hlcg : 0 < g.leadingCoeff) (hlcf : 0 < f.leadingCoeff)
    {b : Fin n → ℝ} (hb : StrictMono b) (hbroot : ∀ i, g.eval (b i) = 0)
    (hW_ne : ∀ x, (derivative f).eval x * g.eval x - f.eval x * (derivative g).eval x ≠ 0)
    (hW_pos_large : ∃ B : ℝ, ∀ x > B,
      0 < (derivative f).eval x * g.eval x - f.eval x * (derivative g).eval x) :
    StrictInterlace n g f := by
  set W : ℝ[X] := derivative f * g - f * derivative g
  have hW_eval : ∀ x, W.eval x =
      (derivative f).eval x * g.eval x - f.eval x * (derivative g).eval x := fun x => by simp [W]
  have hW_pos : ∀ x, 0 < W.eval x := by
    obtain ⟨B, hB⟩ := hW_pos_large
    intro x
    by_contra hle
    push Not at hle
    have hlt : W.eval x < 0 := lt_of_le_of_ne hle (by rw [hW_eval]; exact hW_ne x)
    set y := max x (B + 1)
    have hypos : 0 < W.eval y := by
      rw [hW_eval]; exact hB y (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    obtain ⟨z, _, hz⟩ := intermediate_value_Icc (le_max_left x (B + 1)) W.continuous.continuousOn
      ⟨hlt.le, hypos.le⟩
    exact hW_ne z (by rwa [← hW_eval])
  have hf_sign : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - (i : ℕ)) * f.eval (b i) := by
    intro i
    have hWi := hW_pos (b i)
    rw [hW_eval, hbroot i, mul_zero, zero_sub] at hWi
    have hgi := derivative_eval_root_sign hdegg hlcg hb hbroot i
    have hsq : 0 < ((derivative g).eval (b i)) ^ 2 := by
      have hne : (derivative g).eval (b i) ≠ 0 := fun hz => by rw [hz, mul_zero] at hgi; linarith
      positivity
    have hpow : (-1 : ℝ) ^ (n - (i : ℕ)) = -((-1 : ℝ) ^ (n - 1 - (i : ℕ))) := by
      rw [show n - (i : ℕ) = (n - 1 - (i : ℕ)) + 1 by omega, pow_succ]; ring
    have heq : ((-1 : ℝ) ^ (n - (i : ℕ)) * f.eval (b i)) * ((derivative g).eval (b i)) ^ 2 =
        ((-1 : ℝ) ^ (n - 1 - (i : ℕ)) * (derivative g).eval (b i)) *
          (-(f.eval (b i) * (derivative g).eval (b i))) := by rw [hpow]; ring
    nlinarith [mul_pos hgi hWi]
  obtain ⟨B, hB⟩ := eventually_eval_pos_of_leadingCoeff_pos hlcf
  have hex_root : ∀ i : Fin n,
      ∃ x : ℝ, b i < x ∧ (∀ hi : (i : ℕ) + 1 < n, x < b ⟨(i : ℕ) + 1, hi⟩) ∧ f.eval x = 0 := by
    intro i
    by_cases hi : (i : ℕ) + 1 < n
    · let i1 : Fin n := ⟨(i : ℕ) + 1, hi⟩
      have hlt : b i < b i1 := hb (by change (i : ℕ) < (i : ℕ) + 1; omega)
      have hpow : (-1 : ℝ) ^ (n - (i : ℕ)) * (-1 : ℝ) ^ (n - ((i : ℕ) + 1)) = -1 := by
        rw [show n - (i : ℕ) = (n - ((i : ℕ) + 1)) + 1 by omega, pow_succ]
        have : ((-1 : ℝ) ^ (n - ((i : ℕ) + 1))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        nlinarith
      have hopp : f.eval (b i) * f.eval (b i1) < 0 := by
        have hm := mul_pos (hf_sign i) (hf_sign i1)
        change 0 < ((-1 : ℝ) ^ (n - (i : ℕ)) * f.eval (b i)) *
            ((-1 : ℝ) ^ (n - ((i : ℕ) + 1)) * f.eval (b i1)) at hm
        nlinarith
      obtain ⟨x, hx, hfx⟩ := exists_root_Ioo_of_mul_neg hlt hopp
      exact ⟨x, hx.1, fun _ => hx.2, hfx⟩
    · have h1 := hf_sign i
      rw [show n - (i : ℕ) = 1 by omega, pow_one] at h1
      set R := max (b i + 1) (B + 1)
      have hlt : b i < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hfR : 0 < f.eval R := hB R (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      obtain ⟨x, hx, hfx⟩ := exists_root_Ioo_of_mul_neg hlt (by nlinarith)
      exact ⟨x, hx.1, fun hcontra => absurd hcontra hi, hfx⟩
  choose a ha_gt ha_lt ha_root using hex_root
  have ha_strict : StrictMono a := by
    intro i j hij
    have hi : (i : ℕ) + 1 < n := lt_of_le_of_lt hij j.isLt
    exact lt_trans (ha_lt i hi) (lt_of_le_of_lt (hb.monotone hij) (ha_gt j))
  exact ⟨hdegg, hdegf, hlcg, hlcf, b, a, hb, ha_strict, hbroot, ha_root, ha_gt, ha_lt⟩

/-- Asymptotic positivity of the Wronskian `W = f'' g' - f' g''` from the sub-leading coefficient
comparison `f_{n-1} g_n - g_{n-1} f_n < 0`. -/
private theorem wronskian_derivative_pos_large {n : ℕ} (hn : 2 ≤ n) {g f : ℝ[X]}
    (hdegg : g.natDegree = n) (hdegf : f.natDegree = n)
    (hlcg : 0 < g.leadingCoeff) (hlcf : 0 < f.leadingCoeff)
    (hsub_neg : f.coeff (n - 1) * g.leadingCoeff - g.coeff (n - 1) * f.leadingCoeff < 0) :
    ∃ B : ℝ, ∀ x > B,
      0 < (derivative (derivative f)).eval x * (derivative g).eval x -
          (derivative f).eval x * (derivative (derivative g)).eval x := by
  set W : ℝ[X] := derivative (derivative f) * derivative g -
      derivative f * derivative (derivative g)
  set cf : ℝ := f.leadingCoeff
  set cg : ℝ := g.leadingCoeff
  set f₀ : ℝ[X] := C cf⁻¹ * f
  set g₀ : ℝ[X] := C cg⁻¹ * g
  set r : ℝ[X] := f₀ - g₀
  have hf_eq : f = C cf * f₀ := by
    simp [f₀, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlcf.ne']
  have hg_eq : g = C cg * g₀ := by
    simp [g₀, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlcg.ne']
  have hr_coeff_n : r.coeff n = 0 := by
    have hfn : f.coeff n = cf := by rw [← hdegf]; rfl
    have hgn : g.coeff n = cg := by rw [← hdegg]; rfl
    simp only [r, f₀, g₀, coeff_sub, coeff_C_mul, hfn, hgn,
      inv_mul_cancel₀ hlcf.ne', inv_mul_cancel₀ hlcg.ne', sub_self]
  have hr_deg_le : r.natDegree ≤ n - 1 := by
    have hle : r.natDegree ≤ n := (natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans hdegf.le) ((natDegree_C_mul_le _ _).trans hdegg.le))
    rcases lt_or_eq_of_le hle with hlt | heq
    · omega
    · exfalso
      by_cases hr0 : r = 0
      · rw [hr0, natDegree_zero] at heq; omega
      · exact leadingCoeff_ne_zero.mpr hr0 (by rw [leadingCoeff, heq]; exact hr_coeff_n)
  have hr_coeff_pred : r.coeff (n - 1) < 0 := by
    have h1 : r.coeff (n - 1) =
        (f.coeff (n - 1) * cg - g.coeff (n - 1) * cf) / (cf * cg) := by
      simp only [r, f₀, g₀, coeff_sub, coeff_C_mul]
      field_simp [hlcf.ne', hlcg.ne']
    rw [h1]
    exact div_neg_of_neg_of_pos hsub_neg (mul_pos hlcf hlcg)
  have hr_deg_eq : r.natDegree = n - 1 :=
    le_antisymm hr_deg_le (le_natDegree_of_ne_zero hr_coeff_pred.ne)
  have hg0_deg : g₀.natDegree = n := by rw [natDegree_C_mul (inv_ne_zero hlcg.ne'), hdegg]
  have hg0_lc : g₀.leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlcg.ne']
  set U : ℝ[X] := derivative (derivative r) * derivative g₀ -
      derivative r * derivative (derivative g₀)
  have hW_eq : W = C (cf * cg) * U := by
    have hf0 : f₀ = g₀ + r := by simp [r]
    change derivative (derivative f) * derivative g -
      derivative f * derivative (derivative g) = C (cf * cg) * U
    rw [hf_eq, hg_eq, hf0]
    simp only [U, derivative_C_mul, derivative_add, C_mul]
    ring
  have hdeg_g0' : (derivative g₀).natDegree = n - 1 := by
    rw [Polynomial.natDegree_derivative, hg0_deg]
  have hlc_g0' : (derivative g₀).leadingCoeff = n := by
    have h := (natDegree_iterate_derivative_eq (p := g₀) (m := 1) (by omega)).2
    simp only [Function.iterate_one, hg0_deg, hg0_lc, mul_one, Nat.descFactorial_one] at h
    exact h
  have hdeg_g0'' : (derivative (derivative g₀)).natDegree = n - 2 := by
    rw [Polynomial.natDegree_derivative, hdeg_g0']; omega
  have hlc_g0'' : (derivative (derivative g₀)).leadingCoeff = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := (natDegree_iterate_derivative_eq (p := g₀) (m := 2) (by omega)).2
    have h2 : derivative^[2] g₀ = derivative (derivative g₀) := rfl
    rw [h2, hg0_deg, hg0_lc, mul_one, Nat.descFactorial_succ, Nat.descFactorial_one] at h
    rw [h, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_comm]
  have hdeg_r' : (derivative r).natDegree = n - 2 := by
    rw [Polynomial.natDegree_derivative, hr_deg_eq]; omega
  have hlc_r' : (derivative r).leadingCoeff = ((n : ℝ) - 1) * r.coeff (n - 1) := by
    have h := (natDegree_iterate_derivative_eq (p := r) (m := 1) (by omega)).2
    rw [Function.iterate_one, hr_deg_eq, Nat.descFactorial_one] at h
    rw [h, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, leadingCoeff, hr_deg_eq]
  have hdeg_r''_le : (derivative (derivative r)).natDegree ≤ n - 3 :=
    (natDegree_derivative_le _).trans (by omega)
  have hU_deg_le : U.natDegree ≤ 2 * n - 4 := by
    have h2 := natDegree_mul_le (p := derivative r) (q := derivative (derivative g₀))
    by_cases hn2 : n = 2
    · subst hn2
      have hr0 : derivative (derivative r) = 0 := derivative_of_natDegree_zero (by omega)
      have hU2 : U = -(derivative r * derivative (derivative g₀)) := by simp [U, hr0]
      rw [hU2, natDegree_neg]; omega
    · have h1 := natDegree_mul_le (p := derivative (derivative r)) (q := derivative g₀)
      exact (natDegree_sub_le (derivative (derivative r) * derivative g₀)
        (derivative r * derivative (derivative g₀))).trans (max_le (by omega) (by omega))
  have hU_coeff : U.coeff (2 * n - 4) = -((n : ℝ) * ((n : ℝ) - 1) * r.coeff (n - 1)) := by
    change (derivative (derivative r) * derivative g₀ -
      derivative r * derivative (derivative g₀)).coeff (2 * n - 4) = _
    rw [coeff_sub]
    have hterm2 : (derivative r * derivative (derivative g₀)).coeff (2 * n - 4) =
        ((n : ℝ) - 1) * r.coeff (n - 1) * ((n : ℝ) * ((n : ℝ) - 1)) := by
      have hsum :
          (derivative r).natDegree + (derivative (derivative g₀)).natDegree = 2 * n - 4 := by
        omega
      rw [← hsum, coeff_mul_degree_add_degree, hlc_r', hlc_g0'']
    have hterm1 : (derivative (derivative r) * derivative g₀).coeff (2 * n - 4) =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) * r.coeff (n - 1) * (n : ℝ) := by
      by_cases hn2 : n = 2
      · subst hn2
        have hr0 : derivative (derivative r) = 0 := derivative_of_natDegree_zero (by omega)
        simp [hr0]
      · have hd2 : (derivative (derivative r)).natDegree = n - 3 := by
          rw [Polynomial.natDegree_derivative, hdeg_r']; omega
        have hlc2 : (derivative (derivative r)).leadingCoeff =
            ((n : ℝ) - 1) * ((n : ℝ) - 2) * r.coeff (n - 1) := by
          have h := (natDegree_iterate_derivative_eq (p := r) (m := 2) (by omega)).2
          have h2 : derivative^[2] r = derivative (derivative r) := rfl
          rw [h2, hr_deg_eq, Nat.descFactorial_succ, Nat.descFactorial_one] at h
          rw [h, leadingCoeff, hr_deg_eq, Nat.cast_mul,
            Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          ring
        have hsum : (derivative (derivative r)).natDegree + (derivative g₀).natDegree =
            2 * n - 4 := by omega
        rw [← hsum, coeff_mul_degree_add_degree, hlc2, hlc_g0']
    rw [hterm1, hterm2]; ring
  have hU_pos_coeff : 0 < U.coeff (2 * n - 4) := by
    rw [hU_coeff]
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hp : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn0 hn1
    nlinarith
  have hU_deg : U.natDegree = 2 * n - 4 :=
    le_antisymm hU_deg_le (le_natDegree_of_ne_zero hU_pos_coeff.ne')
  have hW_lc : 0 < W.leadingCoeff := by
    rw [hW_eq, leadingCoeff_mul, leadingCoeff_C, leadingCoeff, hU_deg]
    exact mul_pos (mul_pos hlcf hlcg) hU_pos_coeff
  obtain ⟨B, hB⟩ := eventually_eval_pos_of_leadingCoeff_pos hW_lc
  exact ⟨B, fun x hx => by simpa [W] using hB x hx⟩

/-- Helper: if `(f - C c * g)'` has no double root for any `c : ℝ`, and `g'` has no double root,
then the Wronskian `f'' g' - f' g''` never vanishes. -/
private theorem wronskian_deriv_ne_zero {g f : ℝ[X]}
    (hg'_simple : ∀ x, (derivative g).eval x = 0 → (derivative (derivative g)).eval x ≠ 0)
    (hcomb : ∀ c x, (derivative (f - C c * g)).eval x = 0 →
      (derivative (derivative (f - C c * g))).eval x ≠ 0) :
    ∀ x, (derivative (derivative f)).eval x * (derivative g).eval x -
      (derivative f).eval x * (derivative (derivative g)).eval x ≠ 0 := by
  intro x hW
  by_cases hgx : (derivative g).eval x = 0
  · have hg2_ne : (derivative (derivative g)).eval x ≠ 0 := hg'_simple x hgx
    rw [hgx, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hW
    rcases hW with hfx | hg2x
    · set c := (derivative (derivative f)).eval x / (derivative (derivative g)).eval x
      refine hcomb c x (by simp [derivative_sub, hfx, hgx]) ?_
      simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, c]
      field_simp [hg2_ne]; ring
    · exact hg2_ne hg2x
  · set c := (derivative f).eval x / (derivative g).eval x
    refine hcomb c x ?_ ?_
    · simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, c]
      field_simp [hgx]; ring
    · simp only [derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C, c]
      field_simp [hgx]; linarith

/-- **Strict Interlacing Preservation under Differentiation**: If `StrictInterlace n g f`
with `n ≥ 2`, then `StrictInterlace (n - 1) (derivative g) (derivative f)`. -/
theorem StrictInterlace.deriv {n : ℕ} (hn : 2 ≤ n) {g f : ℝ[X]}
    (h : StrictInterlace n g f) :
    StrictInterlace (n - 1) (derivative g) (derivative f) := by
  obtain ⟨hdegg, hdegf, hlcg, hlcf, b, a, hb, ha, hbr, har, hba, hinter⟩ := h
  have hf_ne : f ≠ 0 := leadingCoeff_ne_zero.mp hlcf.ne'
  have hdegg' : (derivative g).natDegree = n - 1 := by rw [Polynomial.natDegree_derivative, hdegg]
  have hdegf' : (derivative f).natDegree = n - 1 := by rw [Polynomial.natDegree_derivative, hdegf]
  have hlcg' : 0 < (derivative g).leadingCoeff := by
    have hl := (natDegree_iterate_derivative_eq (p := g) (m := 1) (by omega)).2
    rw [Function.iterate_one, hdegg, Nat.descFactorial_one] at hl
    rw [hl]; exact mul_pos (by exact_mod_cast (by omega : 0 < n)) hlcg
  have hlcf' : 0 < (derivative f).leadingCoeff := by
    have hl := (natDegree_iterate_derivative_eq (p := f) (m := 1) (by omega)).2
    rw [Function.iterate_one, hdegf, Nat.descFactorial_one] at hl
    rw [hl]; exact mul_pos (by exact_mod_cast (by omega : 0 < n)) hlcf
  have hcast : (n - 1) + 1 = n := by omega
  let b0 : Fin ((n - 1) + 1) → ℝ := fun i => b (i.cast hcast)
  have hb0_strict : StrictMono b0 := fun i j hij => hb (by change (i : ℕ) < (j : ℕ); exact hij)
  obtain ⟨b', hb'_strict, _, _, hb'_root⟩ := exists_strictMono_roots_derivative hb0_strict
    (a := b0 0 - 1) (b := b0 ⟨n - 1, by omega⟩ + 1)
    (fun i => ⟨by have := hb0_strict.monotone (Fin.zero_le i); linarith,
      by have := hb0_strict.monotone
           (show i ≤ ⟨n - 1, by omega⟩ from by change (i : ℕ) ≤ n - 1; omega)
         linarith⟩)
    (fun i => hbr _)
  have hg'_simple : ∀ x, (derivative g).eval x = 0 → (derivative (derivative g)).eval x ≠ 0 :=
    no_double_root_of_all_real_roots hdegg' (leadingCoeff_ne_zero.mp hlcg'.ne') hb'_strict hb'_root
  have hcomb : ∀ c x, (derivative (f - C c * g)).eval x = 0 →
      (derivative (derivative (f - C c * g))).eval x ≠ 0 := by
    intro c x hx1
    set p : ℝ[X] := f - C c * g
    have hfac_f := eq_C_leadingCoeff_mul_prod_of_roots hdegf hf_ne ha har
    have hp_sign : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (n - (i : ℕ)) * p.eval (b i) := by
      intro i
      have hpe : p.eval (b i) = f.eval (b i) := by simp [p, hbr i]
      rw [hpe, hfac_f, eval_mul, eval_C, eval_prod, mul_comm f.leadingCoeff, ← mul_assoc]
      refine mul_pos ?_ hlcf
      simp only [eval_sub, eval_X, eval_C]
      refine prod_sub_sign_of_between (i : ℕ) ?_ ?_
      · intro j hj
        exact lt_of_lt_of_le (hinter j (lt_of_le_of_lt hj i.isLt)) (hb.monotone hj)
      · intro j hj
        exact lt_of_le_of_lt (hb.monotone hj) (hba j)
    have hex_p : ∀ i : Fin (n - 1), ∃ y ∈ Ioo (b0 i.castSucc) (b0 i.succ), p.eval y = 0 := by
      intro i
      have hlt : b0 i.castSucc < b0 i.succ := hb0_strict Fin.castSucc_lt_succ
      have hpow : (-1 : ℝ) ^ (n - (i : ℕ)) * (-1 : ℝ) ^ (n - ((i : ℕ) + 1)) = -1 := by
        rw [show n - (i : ℕ) = (n - ((i : ℕ) + 1)) + 1 by omega, pow_succ]
        have : ((-1 : ℝ) ^ (n - ((i : ℕ) + 1))) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        nlinarith
      have hopp : p.eval (b0 i.castSucc) * p.eval (b0 i.succ) < 0 := by
        have hm := mul_pos (hp_sign (i.castSucc.cast hcast)) (hp_sign (i.succ.cast hcast))
        change 0 < ((-1 : ℝ) ^ (n - (i : ℕ)) * p.eval (b0 i.castSucc)) *
            ((-1 : ℝ) ^ (n - ((i : ℕ) + 1)) * p.eval (b0 i.succ)) at hm
        nlinarith
      exact exists_root_Ioo_of_mul_neg hlt hopp
    choose y hy_mem hy_root using hex_p
    have hy_strict : StrictMono y := fun i j hij =>
      lt_trans (hy_mem i).2
        (lt_of_le_of_lt (hb0_strict.monotone (by change (i : ℕ) + 1 ≤ j; exact hij)) (hy_mem j).1)
    have hp_ne : p ≠ 0 := fun h0 => by have := hp_sign ⟨0, by omega⟩; simp [h0] at this
    have hcoeff_n : p.coeff n = f.leadingCoeff - c * g.leadingCoeff := by
      have hfn : f.coeff n = f.leadingCoeff := by rw [← hdegf]; rfl
      have hgn : g.coeff n = g.leadingCoeff := by rw [← hdegg]; rfl
      simp [p, hfn, hgn]
    have hp_deg_le : p.natDegree ≤ n :=
      (natDegree_sub_le f (C c * g)).trans
        (max_le hdegf.le ((natDegree_C_mul_le _ _).trans hdegg.le))
    rcases lt_trichotomy (f.leadingCoeff - c * g.leadingCoeff) 0 with hneg | hzero | hpos
    · have hp_deg : p.natDegree = n :=
        le_antisymm hp_deg_le (le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact hneg.ne))
      have hp_lc : p.leadingCoeff < 0 := by rwa [leadingCoeff, hp_deg, hcoeff_n]
      set q : ℝ[X] := C (-((-1 : ℝ) ^ n)) * p.comp (-X)
      have hq_lc : 0 < q.leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp), hp_deg]
        simp only [leadingCoeff_neg, leadingCoeff_X]
        have : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        nlinarith
      obtain ⟨B, hB⟩ := eventually_eval_pos_of_leadingCoeff_pos hq_lc
      set L := -(max (-b0 0 + 1) (B + 1))
      have hLb0 : L < b0 0 := by linarith [le_max_left (-b0 0 + 1) (B + 1)]
      have hqL : 0 < q.eval (-L) := hB (-L) (by linarith [le_max_right (-b0 0 + 1) (B + 1)])
      have hpL : (-1 : ℝ) ^ n * p.eval L < 0 := by
        simp only [q, eval_mul, eval_C, eval_comp, eval_neg, eval_X, neg_neg] at hqL; linarith
      have hp0 := hp_sign ⟨0, by omega⟩
      simp only [Nat.sub_zero] at hp0
      have hopp0 : p.eval L * p.eval (b0 0) < 0 := by
        have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
        have : ((-1 : ℝ) ^ n * p.eval L) * ((-1 : ℝ) ^ n * p.eval (b0 0)) < 0 :=
          mul_neg_of_neg_of_pos hpL hp0
        nlinarith
      obtain ⟨z0, hz0, hpz0⟩ := exists_root_Ioo_of_mul_neg hLb0 hopp0
      let z : Fin n → ℝ := fun i =>
        if h : (i : ℕ) = 0 then z0 else y ⟨(i : ℕ) - 1, by omega⟩
      have hz_strict : StrictMono z := by
        intro i j hij
        have hij' : (i : ℕ) < (j : ℕ) := hij
        by_cases hi0 : (i : ℕ) = 0
        · have hj0 : (j : ℕ) ≠ 0 := by omega
          simp only [z, hi0, hj0, ↓reduceDIte]
          exact lt_trans hz0.2
            (lt_of_le_of_lt (hb0_strict.monotone (Fin.zero_le _)) (hy_mem _).1)
        · have hj0 : (j : ℕ) ≠ 0 := by omega
          simp only [z, hi0, hj0, ↓reduceDIte]
          exact hy_strict (show (⟨(i : ℕ) - 1, by omega⟩ : Fin (n - 1)) < ⟨(j : ℕ) - 1, by omega⟩
            from by change (i : ℕ) - 1 < (j : ℕ) - 1; omega)
      have hz_root : ∀ i, p.eval (z i) = 0 := fun i => by
        by_cases hi0 : (i : ℕ) = 0
        · simp only [z, hi0, ↓reduceDIte]; exact hpz0
        · simp only [z, hi0, ↓reduceDIte]; exact hy_root _
      exact no_double_root_derivative_of_all_real_roots (by omega) hp_deg hp_ne hz_strict hz_root
        x hx1
    · have hp_deg_le' : p.natDegree ≤ n - 1 := by
        rcases lt_or_eq_of_le hp_deg_le with hlt | heq
        · omega
        · exfalso; exact leadingCoeff_ne_zero.mpr hp_ne (by rw [leadingCoeff, heq, hcoeff_n, hzero])
      have hp_deg : p.natDegree = n - 1 :=
        le_antisymm hp_deg_le' (le_natDegree_of_strictMono_roots hp_ne hy_strict hy_root)
      exact no_double_root_derivative_of_all_real_roots (by omega) hp_deg hp_ne hy_strict hy_root
        x hx1
    · have hp_deg : p.natDegree = n :=
        le_antisymm hp_deg_le (le_natDegree_of_ne_zero (by rw [hcoeff_n]; exact hpos.ne'))
      have hp_lc : 0 < p.leadingCoeff := by rwa [leadingCoeff, hp_deg, hcoeff_n]
      obtain ⟨B, hB⟩ := eventually_eval_pos_of_leadingCoeff_pos hp_lc
      let ilast : Fin n := ⟨n - 1, by omega⟩
      have hlast_sign := hp_sign ilast
      rw [show n - (ilast : ℕ) = 1 by dsimp [ilast]; omega, pow_one] at hlast_sign
      set R := max (b ilast + 1) (B + 1)
      have hltR : b ilast < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hpR : 0 < p.eval R := hB R (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      obtain ⟨z1, hz1, hpz1⟩ := exists_root_Ioo_of_mul_neg hltR (by nlinarith)
      let z : Fin n → ℝ := fun i =>
        if h : (i : ℕ) < n - 1 then y ⟨(i : ℕ), h⟩ else z1
      have hz_strict : StrictMono z := by
        intro i j hij
        have hij' : (i : ℕ) < (j : ℕ) := hij
        have hi : (i : ℕ) < n - 1 := by omega
        by_cases hj : (j : ℕ) < n - 1
        · simp only [z, hi, hj, ↓reduceDIte]
          exact hy_strict (show (⟨(i : ℕ), hi⟩ : Fin (n - 1)) < ⟨(j : ℕ), hj⟩ from hij')
        · simp only [z, hi, hj, ↓reduceDIte]
          have hle : b0 (⟨(i : ℕ), hi⟩ : Fin (n - 1)).succ ≤ b ilast :=
            hb.monotone (by change (i : ℕ) + 1 ≤ n - 1; omega)
          exact lt_trans (lt_of_lt_of_le (hy_mem ⟨(i : ℕ), hi⟩).2 hle) hz1.1
      have hz_root : ∀ i, p.eval (z i) = 0 := fun i => by
        by_cases hi : (i : ℕ) < n - 1
        · simp only [z, hi, ↓reduceDIte]; exact hy_root _
        · simp only [z, hi, ↓reduceDIte]; exact hpz1
      exact no_double_root_derivative_of_all_real_roots (by omega) hp_deg hp_ne hz_strict hz_root
        x hx1
  -- Vieta formula for `coeff (n - 1)`
  have hvieta : ∀ {p : ℝ[X]} (hdeg : p.natDegree = n) (hlc : 0 < p.leadingCoeff)
      {r : Fin n → ℝ} (hr : StrictMono r) (hroot : ∀ i, p.eval (r i) = 0),
      p.coeff (n - 1) = - p.leadingCoeff * ∑ i : Fin n, r i := by
    intro p hdeg hlc r hr hroot
    have hfac := eq_C_leadingCoeff_mul_prod_of_roots hdeg (leadingCoeff_ne_zero.mp hlc.ne') hr hroot
    have hprod_coeff : ∀ (s : Finset (Fin n)),
        (∏ i ∈ s, (X - C (r i))).natDegree = s.card ∧
        (∏ i ∈ s, (X - C (r i))).leadingCoeff = 1 ∧
        (1 ≤ s.card → (∏ i ∈ s, (X - C (r i))).coeff (s.card - 1) = - ∑ i ∈ s, r i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        obtain ⟨hd, hl, hc⟩ := ih
        set Q := ∏ i ∈ s, (X - C (r i))
        have hQmon : Q.Monic := hl
        have hXmon : (X - C (r a) : ℝ[X]).Monic := monic_X_sub_C _
        have hprod : ∏ i ∈ insert a s, (X - C (r i)) = (X - C (r a)) * Q := Finset.prod_insert ha
        refine ⟨by rw [hprod, hXmon.natDegree_mul hQmon, natDegree_X_sub_C, hd,
            Finset.card_insert_of_notMem ha]; omega,
          by rw [hprod]; exact hXmon.mul hQmon, fun _ => ?_⟩
        rw [hprod, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel, Finset.sum_insert ha,
          sub_mul, coeff_sub, coeff_C_mul]
        rcases Nat.eq_zero_or_pos s.card with hs0 | hspos
        · have hs_empty : s = ∅ := Finset.card_eq_zero.mp hs0
          subst hs_empty; simp [Q]
        · have hQn : Q.coeff s.card = 1 := by rw [← hd, ← leadingCoeff, hl]
          have hXQ : (X * Q).coeff s.card = Q.coeff (s.card - 1) := by
            conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
            exact coeff_X_mul Q (s.card - 1)
          rw [hXQ, hc hspos, hQn]; ring
    have hv := (hprod_coeff Finset.univ).2.2 (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    rw [Finset.card_univ, Fintype.card_fin] at hv
    conv_lhs => rw [hfac]
    rw [coeff_C_mul, hv]; ring
  have hsub_neg : f.coeff (n - 1) * g.leadingCoeff - g.coeff (n - 1) * f.leadingCoeff < 0 := by
    rw [hvieta hdegf hlcf ha har, hvieta hdegg hlcg hb hbr]
    have hsum_lt : ∑ i : Fin n, b i < ∑ i : Fin n, a i :=
      Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i _ => hba i)
    nlinarith [mul_pos hlcf hlcg]
  exact strictInterlace_of_wronskian (by omega) hdegg' hdegf' hlcg' hlcf' hb'_strict hb'_root
    (wronskian_deriv_ne_zero hg'_simple hcomb)
    (wronskian_derivative_pos_large hn hdegg hdegf hlcg hlcf hsub_neg)

/-- Base case (`m = 1`): for strictly increasing nodes `u_0 < ⋯ < u_d` (`d ≥ 2`) and any `a < b`,
the derivatives `ω_b'` and `ω_a'` of `ω_k = ∏_{j ≠ k} (X - u_j)` strictly interlace. -/
private theorem strictInterlace_derivative_nodal_erase {d : ℕ} (hd : 2 ≤ d)
    {u : Fin (d + 1) → ℝ} (hu : StrictMono u) {a b : Fin (d + 1)} (hab : a < b) :
    StrictInterlace (d - 1)
      (derivative (∏ j ∈ Finset.univ.erase b, (X - C (u j))))
      (derivative (∏ j ∈ Finset.univ.erase a, (X - C (u j)))) := by
  classical
  set f : ℝ[X] := ∏ j ∈ Finset.univ.erase a, (X - C (u j))
  set g : ℝ[X] := ∏ j ∈ Finset.univ.erase b, (X - C (u j))
  have hmon : ∀ s : Finset (Fin (d + 1)), (∏ j ∈ s, (X - C (u j))).Monic ∧
      (∏ j ∈ s, (X - C (u j))).natDegree = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
      refine ⟨(monic_X_sub_C _).mul ih.1, ?_⟩
      rw [(monic_X_sub_C _).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]; omega
  have hdegf : f.natDegree = d := by
    rw [(hmon _).2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]; omega
  have hdegg : g.natDegree = d := by
    rw [(hmon _).2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]; omega
  have hlcf : f.leadingCoeff = 1 := (hmon _).1
  have hlcg : g.leadingCoeff = 1 := (hmon _).1
  have hdegf' : (derivative f).natDegree = d - 1 := by rw [Polynomial.natDegree_derivative, hdegf]
  have hdegg' : (derivative g).natDegree = d - 1 := by rw [Polynomial.natDegree_derivative, hdegg]
  have hlcf' : 0 < (derivative f).leadingCoeff := by
    have h := (natDegree_iterate_derivative_eq (p := f) (m := 1) (by omega)).2
    rw [Function.iterate_one, hdegf, hlcf, mul_one, Nat.descFactorial_one] at h
    rw [h]; exact_mod_cast (by omega : 0 < d)
  have hlcg' : 0 < (derivative g).leadingCoeff := by
    have h := (natDegree_iterate_derivative_eq (p := g) (m := 1) (by omega)).2
    rw [Function.iterate_one, hdegg, hlcg, mul_one, Nat.descFactorial_one] at h
    rw [h]; exact_mod_cast (by omega : 0 < d)
  have hcast : (d - 1) + 1 = d := by omega
  let r_g : Fin ((d - 1) + 1) → ℝ := fun i => u (b.succAbove (i.cast hcast))
  have hrg_strict : StrictMono r_g := fun i j hij =>
    hu (b.strictMono_succAbove (by change (i : ℕ) < j; exact hij))
  have hrg_root : ∀ i, g.eval (r_g i) = 0 := fun i => by
    rw [show g = ∏ j ∈ Finset.univ.erase b, (X - C (u j)) from rfl, eval_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨b.succAbove_ne (i.cast hcast), Finset.mem_univ _⟩) (by simp [r_g])
  obtain ⟨b', hb'_strict, _, _, hb'_root⟩ := exists_strictMono_roots_derivative hrg_strict
    (a := r_g 0 - 1) (b := r_g ⟨d - 1, by omega⟩ + 1)
    (fun i => ⟨by have := hrg_strict.monotone (Fin.zero_le i); linarith,
      by have := hrg_strict.monotone
           (show i ≤ ⟨d - 1, by omega⟩ from by change (i : ℕ) ≤ d - 1; omega)
         linarith⟩)
    hrg_root
  have hg'_simple : ∀ x, (derivative g).eval x = 0 → (derivative (derivative g)).eval x ≠ 0 :=
    no_double_root_of_all_real_roots hdegg' (leadingCoeff_ne_zero.mp hlcg'.ne') hb'_strict hb'_root
  set S : Finset (Fin (d + 1)) := (Finset.univ.erase a).erase b
  set Q : ℝ[X] := ∏ j ∈ S, (X - C (u j))
  have hS_card : S.card = d - 1 := by
    have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]; omega
  have hfQ : f = (X - C (u b)) * Q := by
    have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.ne', Finset.mem_univ _⟩
    simpa [f, Q, S] using (Finset.mul_prod_erase (Finset.univ.erase a)
      (fun j => X - C (u j)) hba).symm
  have hgQ : g = (X - C (u a)) * Q := by
    have hab' : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hab.ne, Finset.mem_univ _⟩
    have hSeq : (Finset.univ.erase b).erase a = S := by
      ext j; simp only [S, Finset.mem_erase]; tauto
    rw [show g = ∏ j ∈ Finset.univ.erase b, (X - C (u j)) from rfl,
      ← Finset.mul_prod_erase (Finset.univ.erase b) (fun j => X - C (u j)) hab', hSeq]
  have hcomb : ∀ c x, (derivative (f - C c * g)).eval x = 0 →
      (derivative (derivative (f - C c * g))).eval x ≠ 0 := by
    intro c x hx1
    set p : ℝ[X] := f - C c * g
    have hpQ : p = (C (1 - c) * X - C (u b - c * u a)) * Q := by
      rw [show p = f - C c * g from rfl, hfQ, hgQ]; simp only [C_sub, C_mul, C_1]; ring
    let eS := S.orderIsoOfFin hS_card
    let q : Fin (d - 1) → ℝ := fun i => u (eS i)
    have hq_strict : StrictMono q := fun i j hij => hu (eS.strictMono hij)
    have hQ_root : ∀ i, Q.eval (q i) = 0 := fun i => by
      rw [show Q = ∏ k ∈ S, (X - C (u k)) from rfl, eval_prod]
      exact Finset.prod_eq_zero (eS i).2 (by simp [q])
    by_cases hc : c = 1
    · subst hc
      have hp_eq : p = C (u a - u b) * Q := by rw [hpQ]; simp [C_sub]
      have hua_ub : u a - u b ≠ 0 := sub_ne_zero.mpr (hu hab).ne
      have hp_deg : p.natDegree = d - 1 := by
        rw [hp_eq, natDegree_C_mul hua_ub, (hmon S).2, hS_card]
      have hp_ne : p ≠ 0 := by
        rw [hp_eq]; exact mul_ne_zero (C_ne_zero.mpr hua_ub) (hmon S).1.ne_zero
      by_cases hd2 : d = 2
      · subst hd2
        have hdeg1 : (derivative p).natDegree = 0 := by rw [Polynomial.natDegree_derivative, hp_deg]
        have hp'_ne : derivative p ≠ 0 :=
          iterate_derivative_ne_zero_of_le (m := 1) hp_ne (by omega)
        exfalso
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg1] at hx1 hp'_ne
        rw [eval_C] at hx1
        exact hp'_ne (by rw [hx1, C_0])
      · exact no_double_root_derivative_of_all_real_roots (by omega) hp_deg hp_ne hq_strict
          (fun i => by rw [hp_eq, eval_mul, eval_C, hQ_root i, mul_zero]) x hx1
    · have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
      set xc : ℝ := (u b - c * u a) / (1 - c)
      have hp_eq : p = C (1 - c) * ((X - C xc) * Q) := by
        rw [hpQ]
        have hlin : C (1 - c) * X - C (u b - c * u a) = C (1 - c) * (X - C xc) := by
          rw [mul_sub, ← C_mul, mul_div_cancel₀ _ h1c]
        rw [hlin, mul_assoc]
      have hp_deg : p.natDegree = d := by
        rw [hp_eq, natDegree_C_mul h1c, (monic_X_sub_C xc).natDegree_mul (hmon S).1,
          natDegree_X_sub_C, (hmon S).2, hS_card]; omega
      have hp_ne : p ≠ 0 := by
        rw [hp_eq]
        exact mul_ne_zero (C_ne_zero.mpr h1c) ((monic_X_sub_C xc).mul (hmon S).1).ne_zero
      have hp'_ne : derivative p ≠ 0 :=
        iterate_derivative_ne_zero_of_le (m := 1) hp_ne (by omega)
      have hp'_deg : (derivative p).natDegree = d - 1 := by
        rw [Polynomial.natDegree_derivative, hp_deg]
      by_cases hxc : ∃ i : Fin (d - 1), q i = xc
      · obtain ⟨i₀, hi₀⟩ := hxc
        have hp_root_q : ∀ i, p.eval (q i) = 0 := fun i => by
          rw [hp_eq, eval_mul, eval_C, eval_mul, hQ_root i, mul_zero, mul_zero]
        have hp'_xc : (derivative p).eval xc = 0 := by
          rw [hp_eq, derivative_C_mul, derivative_mul, derivative_X_sub_C, one_mul,
            eval_mul, eval_C, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
            add_zero, ← hi₀, hQ_root i₀, mul_zero]
        have hex_w : ∀ i : Fin (d - 2),
            ∃ w ∈ Ioo (q ⟨(i : ℕ), by omega⟩) (q ⟨(i : ℕ) + 1, by omega⟩),
              (derivative p).eval w = 0 := by
          intro i
          have hlt : q ⟨(i : ℕ), by omega⟩ < q ⟨(i : ℕ) + 1, by omega⟩ :=
            hq_strict (by change (i : ℕ) < (i : ℕ) + 1; omega)
          obtain ⟨w, hw, hd⟩ := exists_deriv_eq_zero hlt p.continuous.continuousOn
            (by rw [hp_root_q, hp_root_q])
          exact ⟨w, hw, by rwa [Polynomial.deriv] at hd⟩
        choose w hw_mem hw_root using hex_w
        have hw_strict : StrictMono w := fun i j hij =>
          lt_trans (hw_mem i).2 (lt_of_le_of_lt (hq_strict.monotone hij) (hw_mem j).1)
        have hxc_not_w : ∀ i : Fin (d - 2), w i ≠ xc := by
          intro i hEq
          rw [← hi₀] at hEq
          have h1 := (hw_mem i).1; have h2 := (hw_mem i).2; rw [hEq] at h1 h2
          have hi1 : (i : ℕ) < (i₀ : ℕ) := hq_strict.lt_iff_lt.mp h1
          have hi2 : (i₀ : ℕ) < (i : ℕ) + 1 := hq_strict.lt_iff_lt.mp h2
          omega
        set Rset : Finset ℝ := insert xc (Finset.univ.image w)
        have hRcard : Rset.card = d - 1 := by
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hxc_not_w),
            Finset.card_image_of_injective _ hw_strict.injective, Finset.card_univ,
            Fintype.card_fin]
          omega
        let eR := Rset.orderIsoOfFin hRcard
        refine no_double_root_of_all_real_roots hp'_deg hp'_ne
          (fun i j hij => eR.strictMono hij) (fun i => ?_) x hx1
        rcases Finset.mem_insert.mp (eR i).2 with h1 | h2
        · rw [h1]; exact hp'_xc
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2; rw [← hj]; exact hw_root j
      · push Not at hxc
        set Rset : Finset ℝ := insert xc (Finset.univ.image q)
        have hRcard : Rset.card = d := by
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]; exact hxc),
            Finset.card_image_of_injective _ hq_strict.injective, Finset.card_univ,
            Fintype.card_fin]
          omega
        let eR := Rset.orderIsoOfFin hRcard
        refine no_double_root_derivative_of_all_real_roots (by omega) hp_deg hp_ne
          (fun i j hij => eR.strictMono hij) (fun i => ?_) x hx1
        rcases Finset.mem_insert.mp (eR i).2 with h1 | h2
        · rw [h1, hp_eq]; simp
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
          rw [← hj, hp_eq, eval_mul, eval_C, eval_mul, hQ_root j, mul_zero, mul_zero]
  have hsub_neg : f.coeff (d - 1) * g.leadingCoeff - g.coeff (d - 1) * f.leadingCoeff < 0 := by
    rw [hlcg, hlcf, mul_one, mul_one, ← coeff_sub]
    have hfg : f - g = C (u a - u b) * Q := by rw [hfQ, hgQ, C_sub]; ring
    rw [hfg, coeff_C_mul, ← hS_card, ← (hmon S).2, ← leadingCoeff, (hmon S).1, mul_one]
    linarith [hu hab]
  exact strictInterlace_of_wronskian (by omega) hdegg' hdegf' hlcg' hlcf' hb'_strict hb'_root
    (wronskian_deriv_ne_zero hg'_simple hcomb)
    (wronskian_derivative_pos_large hd hdegg hdegf
      (by rw [hlcg]; norm_num) (by rw [hlcf]; norm_num) hsub_neg)

/-- Iterated strict interlacing for `m`-th derivatives of nodal factors (`1 ≤ m < d`). -/
private theorem strictInterlace_iterate_derivative_nodal_erase {d m : ℕ}
    (hm1 : 1 ≤ m) (hmd : m < d)
    {u : Fin (d + 1) → ℝ} (hu : StrictMono u) {a b : Fin (d + 1)} (hab : a < b) :
    StrictInterlace (d - m)
      (derivative^[m] (∏ j ∈ Finset.univ.erase b, (X - C (u j))))
      (derivative^[m] (∏ j ∈ Finset.univ.erase a, (X - C (u j)))) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simpa using strictInterlace_derivative_nodal_erase (by omega) hu hab
    · have hnext := (ih hmpos (by omega)).deriv (by omega : 2 ≤ d - m)
      rw [show d - m - 1 = d - (m + 1) by omega] at hnext
      simpa only [Function.iterate_succ_apply'] using hnext

/-- **At most one sign change in `k ↦ ω_k^(m)(x)`** for any fixed `x : ℝ` and `1 ≤ m ≤ d`:
there exist `s ∈ {0, …, d + 1}` and `σ ∈ {-1, 1}` such that `σ * ω_k^(m)(x) ≥ 0` for `k < s`
and `σ * ω_k^(m)(x) ≤ 0` for `k ≥ s`. -/
theorem exists_one_sign_change_nodal_erase {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d)
    {u : Fin (d + 1) → ℝ} (hu : StrictMono u) (x : ℝ) :
    ∃ (s : ℕ) (σ : ℝ), s ≤ d + 1 ∧ (σ = 1 ∨ σ = -1) ∧
      (∀ k : Fin (d + 1),
        if (k : ℕ) < s then
          0 ≤ σ * (derivative^[m] (∏ j ∈ Finset.univ.erase k, (X - C (u j)))).eval x
        else
          σ * (derivative^[m] (∏ j ∈ Finset.univ.erase k, (X - C (u j)))).eval x ≤ 0) := by
  classical
  by_cases heq : m = d
  · rcases heq with rfl
    refine ⟨m + 1, 1, le_rfl, Or.inl rfl, fun k => ?_⟩
    simp only [k.isLt, ↓reduceIte, one_mul]
    set ωk : ℝ[X] := ∏ j ∈ Finset.univ.erase k, (X - C (u j))
    have hmon : ωk.Monic ∧ ωk.natDegree = m := by
      have h : ∀ s : Finset (Fin (m + 1)), (∏ j ∈ s, (X - C (u j))).Monic ∧
          (∏ j ∈ s, (X - C (u j))).natDegree = s.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          refine ⟨(monic_X_sub_C _).mul ih.1, ?_⟩
          rw [(monic_X_sub_C _).natDegree_mul ih.1, natDegree_X_sub_C, ih.2]; omega
      refine ⟨(h _).1, ?_⟩
      rw [(h _).2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨hdeg0, hlc⟩ := natDegree_iterate_derivative_eq (p := ωk) (m := m) hmon.2.ge
    rw [hmon.2, Nat.sub_self] at hdeg0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, eval_C, ← hdeg0, ← leadingCoeff, hlc,
      hmon.2, hmon.1, mul_one]
    positivity
  have hlt : m < d := lt_of_le_of_ne hmd heq
  set ω : Fin (d + 1) → ℝ[X] := fun k => ∏ j ∈ Finset.univ.erase k, (X - C (u j))
  have hinter : ∀ a b : Fin (d + 1), a < b →
      StrictInterlace (d - m) (derivative^[m] (ω b)) (derivative^[m] (ω a)) :=
    fun a b hab => strictInterlace_iterate_derivative_nodal_erase hm1 hlt hu hab
  have hdeg_lc : ∀ k : Fin (d + 1),
      (derivative^[m] (ω k)).natDegree = d - m ∧ 0 < (derivative^[m] (ω k)).leadingCoeff := by
    intro k
    by_cases hk0 : (0 : Fin (d + 1)) < k
    · have h := hinter 0 k hk0; exact ⟨h.1, h.2.2.1⟩
    · have hk : k = 0 := le_antisymm (not_lt.mp hk0) (Fin.zero_le k)
      subst hk
      have h := hinter 0 ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
      exact ⟨h.2.1, h.2.2.2.1⟩
  have hroots_exist : ∀ k : Fin (d + 1),
      ∃ r : Fin (d - m) → ℝ, StrictMono r ∧ ∀ i, (derivative^[m] (ω k)).eval (r i) = 0 := by
    intro k
    by_cases hk0 : (0 : Fin (d + 1)) < k
    · obtain ⟨_, _, _, _, b, _, hb, _, hbr, _⟩ := hinter 0 k hk0; exact ⟨b, hb, hbr⟩
    · have hk : k = 0 := le_antisymm (not_lt.mp hk0) (Fin.zero_le k)
      subst hk
      obtain ⟨_, _, _, _, _, a, _, ha, _, har, _⟩ :=
        hinter 0 ⟨1, by omega⟩ (by change (0 : ℕ) < 1; omega)
      exact ⟨a, ha, har⟩
  choose z hz_strict hz_root using hroots_exist
  have hroot_unique : ∀ (k : Fin (d + 1)) (r : Fin (d - m) → ℝ),
      StrictMono r → (∀ i, (derivative^[m] (ω k)).eval (r i) = 0) → r = z k := by
    intro k r hr hrr
    have hfac1 := eq_C_leadingCoeff_mul_prod_of_roots (hdeg_lc k).1
      (leadingCoeff_ne_zero.mp (hdeg_lc k).2.ne') hr hrr
    have hfac2 := eq_C_leadingCoeff_mul_prod_of_roots (hdeg_lc k).1
      (leadingCoeff_ne_zero.mp (hdeg_lc k).2.ne') (hz_strict k) (hz_root k)
    have hset : Finset.univ.image r = Finset.univ.image (z k) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have h1 : (derivative^[m] (ω k)).eval y = 0 ↔ ∃ i, r i = y := by
        rw [hfac1, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff]
        simp [(hdeg_lc k).2.ne', sub_eq_zero, eq_comm]
      have h2 : (derivative^[m] (ω k)).eval y = 0 ↔ ∃ i, z k i = y := by
        rw [hfac2, eval_mul, eval_C, eval_prod, mul_eq_zero, Finset.prod_eq_zero_iff]
        simp [(hdeg_lc k).2.ne', sub_eq_zero, eq_comm]
      exact h1.symm.trans h2
    have hcard_lt : ∀ (f : Fin (d - m) → ℝ) (_ : StrictMono f) (i : Fin (d - m)),
        ((Finset.univ.image f).filter (· < f i)).card = (i : ℕ) := by
      intro f hf i
      have heq_f : (Finset.univ.image f).filter (· < f i) =
          (Finset.univ.filter fun j : Fin (d - m) => (j : ℕ) < (i : ℕ)).image f := by
        ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨j, hje⟩, hlt⟩ => ⟨j, hf.lt_iff_lt.mp (hje ▸ hlt), hje⟩,
          fun ⟨j, hlt, hje⟩ => ⟨⟨j, hje⟩, hje ▸ hf hlt⟩⟩
      rw [heq_f, Finset.card_image_of_injective _ hf.injective]
      have hbi : (Finset.univ.filter fun j : Fin (d - m) => (j : ℕ) < (i : ℕ)) =
          (Finset.range (i : ℕ)).attach.image
            fun j => ⟨j.1, lt_trans (Finset.mem_range.mp j.2) i.2⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj => ⟨j.1, hj, by ext; rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
      rw [hbi, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro a b hab; ext; exact congrArg Fin.val hab
    funext i
    have hmem : r i ∈ Finset.univ.image (z k) :=
      hset ▸ Finset.mem_image_of_mem r (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hci := hcard_lt r hr i
    have hcj := hcard_lt (z k) (hz_strict k) j
    rw [hset, ← hj] at hci
    have hij : i = j := Fin.ext (by omega)
    rw [← hj, hij]
  have hz_anti : ∀ (a b : Fin (d + 1)), a < b → ∀ i, z b i < z a i := by
    intro a b hab i
    obtain ⟨_, _, _, _, rb, ra, hrb, hra, hrbr, hrar, hlt', _⟩ := hinter a b hab
    rw [← hroot_unique b rb hrb hrbr, ← hroot_unique a ra hra hrar]; exact hlt' i
  have hz_sep : ∀ (i : Fin (d - m)) (hi : (i : ℕ) + 1 < d - m),
      z 0 i < z ⟨d, Nat.lt_succ_self d⟩ ⟨(i : ℕ) + 1, hi⟩ := by
    intro i hi
    obtain ⟨_, _, _, _, rb, ra, hrb, hra, hrbr, hrar, _, hsep⟩ :=
      hinter 0 ⟨d, Nat.lt_succ_self d⟩ (by change (0 : ℕ) < d; omega)
    rw [← hroot_unique ⟨d, Nat.lt_succ_self d⟩ rb hrb hrbr, ← hroot_unique 0 ra hra hrar]
    exact hsep i hi
  have hfac_eval : ∀ k : Fin (d + 1),
      (derivative^[m] (ω k)).eval x =
        (derivative^[m] (ω k)).leadingCoeff * ∏ i : Fin (d - m), (x - z k i) := fun k => by
    have hfac := eq_C_leadingCoeff_mul_prod_of_roots (hdeg_lc k).1
      (leadingCoeff_ne_zero.mp (hdeg_lc k).2.ne') (hz_strict k) (hz_root k)
    conv_lhs => rw [hfac]
    rw [eval_mul, eval_C, eval_prod]
    congr 1; exact Finset.prod_congr rfl fun i _ => by simp
  by_cases hblock : ∃ i₀ : Fin (d - m), z ⟨d, Nat.lt_succ_self d⟩ i₀ ≤ x ∧ x ≤ z 0 i₀
  · obtain ⟨i₀, hx1, hx2⟩ := hblock
    have hlow : ∀ (k : Fin (d + 1)) (i : Fin (d - m)), (i : ℕ) < (i₀ : ℕ) → z k i < x := by
      intro k i hi
      have hzk0 : z k i ≤ z 0 i := by
        rcases eq_or_lt_of_le (Fin.zero_le k) with rfl | hp
        · exact le_rfl
        · exact (hz_anti 0 k hp i).le
      have hsep : z 0 i < z ⟨d, Nat.lt_succ_self d⟩ i₀ :=
        lt_of_lt_of_le (hz_sep i (lt_of_le_of_lt hi i₀.isLt)) ((hz_strict _).monotone hi)
      exact lt_of_le_of_lt hzk0 (lt_of_lt_of_le hsep hx1)
    have hhigh : ∀ (k : Fin (d + 1)) (i : Fin (d - m)), (i₀ : ℕ) < (i : ℕ) → x < z k i := by
      intro k i hi
      have hzd : z ⟨d, Nat.lt_succ_self d⟩ i ≤ z k i := by
        rcases eq_or_lt_of_le (show k ≤ ⟨d, Nat.lt_succ_self d⟩ from Nat.lt_succ_iff.mp k.isLt)
          with rfl | hlt'
        · exact le_rfl
        · exact (hz_anti k ⟨d, Nat.lt_succ_self d⟩ hlt' i).le
      have hsep : z 0 i₀ < z ⟨d, Nat.lt_succ_self d⟩ i :=
        lt_of_lt_of_le (hz_sep i₀ (lt_of_le_of_lt hi i.isLt)) ((hz_strict _).monotone hi)
      exact lt_of_le_of_lt hx2 (lt_of_lt_of_le hsep hzd)
    set Slt := Finset.univ.filter fun k : Fin (d + 1) => x < z k i₀
    set s := Slt.card
    have hs_le : s ≤ d + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hSlt_iff : ∀ k : Fin (d + 1), k ∈ Slt ↔ (k : ℕ) < s := by
      have hdown : ∀ a b : Fin (d + 1), a ≤ b → b ∈ Slt → a ∈ Slt := by
        intro a b hab hb
        rw [Finset.mem_filter] at hb ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases eq_or_lt_of_le hab with rfl | hlt'
        · exact hb.2
        · exact lt_trans hb.2 (hz_anti a b hlt' i₀)
      have hSlt_eq : Slt = Finset.univ.filter fun k : Fin (d + 1) => (k : ℕ) < s := by
        apply Finset.eq_of_subset_of_card_le
        · intro k hk
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          have hsub : Finset.univ.filter (fun j : Fin (d + 1) => (j : ℕ) ≤ (k : ℕ)) ⊆ Slt :=
            fun j hj => hdown j k (Finset.mem_filter.mp hj).2 hk
          have hc : (Finset.univ.filter fun j : Fin (d + 1) => (j : ℕ) ≤ (k : ℕ)).card =
              (k : ℕ) + 1 := by
            have hbi : (Finset.univ.filter fun j : Fin (d + 1) => (j : ℕ) ≤ (k : ℕ)) =
                (Finset.range ((k : ℕ) + 1)).attach.image
                  fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) k.isLt⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
              exact ⟨fun hj => ⟨j.1, by omega, by ext; rfl⟩,
                fun ⟨a, ha, h⟩ => by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
            rw [hbi, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab; ext; exact congrArg Fin.val hab
          have := Finset.card_le_card hsub; omega
        · have hc : (Finset.univ.filter fun k : Fin (d + 1) => (k : ℕ) < s).card = s := by
            have hbi : (Finset.univ.filter fun k : Fin (d + 1) => (k : ℕ) < s) =
                (Finset.range s).attach.image
                  fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hs_le⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
              exact ⟨fun hj => ⟨j.1, hj, by ext; rfl⟩, fun ⟨a, ha, h⟩ => h ▸ ha⟩
            rw [hbi, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
            intro a b hab; ext; exact congrArg Fin.val hab
          rw [hc]
      intro k; rw [hSlt_eq, Finset.mem_filter]; simp
    set σ : ℝ := (-1 : ℝ) ^ (d - m - (i₀ : ℕ))
    have hσ_pm : σ = 1 ∨ σ = -1 := by
      rcases Nat.even_or_odd (d - m - (i₀ : ℕ)) with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; simp [σ, ht, ← two_mul]
      · right; simp [σ, ht, pow_succ, pow_mul]
    refine ⟨s, σ, hs_le, hσ_pm, fun k => ?_⟩
    have hprod_rest : 0 < (-1 : ℝ) ^ (d - m - 1 - (i₀ : ℕ)) *
        ∏ i ∈ Finset.univ.erase i₀, (x - z k i) := by
      have hcard : ((Finset.univ.erase i₀).filter fun i : Fin (d - m) => (i₀ : ℕ) < (i : ℕ)).card =
          d - m - 1 - (i₀ : ℕ) := by
        have hbi : ((Finset.univ.erase i₀).filter fun i : Fin (d - m) => (i₀ : ℕ) < (i : ℕ)) =
            (Finset.Ico ((i₀ : ℕ) + 1) (d - m)).attach.image
              fun j => ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
          exact ⟨fun ⟨_, hj⟩ => ⟨j.1, ⟨hj, j.2⟩, by ext; rfl⟩,
            fun ⟨a, ⟨ha1, _⟩, h⟩ =>
              ⟨fun heq => by rw [← h] at heq; have := congrArg Fin.val heq; dsimp at this; omega,
               h ▸ ha1⟩⟩
        rw [hbi, Finset.card_image_of_injective, Finset.card_attach, Nat.card_Ico]
        · omega
        · intro a b hab; ext; exact congrArg Fin.val hab
      rw [← hcard, ← Finset.prod_const (-1 : ℝ)]
      have hsp := (Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i₀)
        (fun i : Fin (d - m) => (i₀ : ℕ) < (i : ℕ)) (fun i => x - z k i)).symm
      rw [hsp, ← mul_assoc, ← Finset.prod_mul_distrib]
      refine mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)
      · linarith [hhigh k i (Finset.mem_filter.mp hi).2]
      · have hm := Finset.mem_filter.mp hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hm.1).1
        have hlti : (i : ℕ) < (i₀ : ℕ) := lt_of_le_of_ne (not_lt.mp hm.2) (fun h => hne (Fin.ext h))
        linarith [hlow k i hlti]
    have hmul_fac : σ * (derivative^[m] (ω k)).eval x =
        (derivative^[m] (ω k)).leadingCoeff *
          ((-1 : ℝ) ^ (d - m - 1 - (i₀ : ℕ)) * ∏ i ∈ Finset.univ.erase i₀, (x - z k i)) *
          (-(x - z k i₀)) := by
      rw [hfac_eval k, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
      have hpow : σ = -((-1 : ℝ) ^ (d - m - 1 - (i₀ : ℕ))) := by
        simp only [σ, show d - m - (i₀ : ℕ) = (d - m - 1 - (i₀ : ℕ)) + 1 by omega, pow_succ]; ring
      rw [hpow]; ring
    split_ifs with hks
    · have hxlt : x < z k i₀ := (Finset.mem_filter.mp ((hSlt_iff k).mpr hks)).2
      rw [hmul_fac]
      exact mul_nonneg (mul_nonneg (hdeg_lc k).2.le hprod_rest.le) (by linarith)
    · have hge : z k i₀ ≤ x := by
        have hnot : k ∉ Slt := fun hm => hks ((hSlt_iff k).mp hm)
        simpa [Slt] using hnot
      rw [hmul_fac]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hdeg_lc k).2.le hprod_rest.le) (by linarith)
  · push Not at hblock
    have hsplit_i : ∀ i : Fin (d - m),
        (∀ k : Fin (d + 1), z k i < x) ∨ (∀ k : Fin (d + 1), x < z k i) := by
      intro i
      rcases lt_or_ge (z 0 i) x with hgt | hle
      · left; intro k
        have hzk0 : z k i ≤ z 0 i := by
          rcases eq_or_lt_of_le (Fin.zero_le k) with rfl | hp
          · exact le_rfl
          · exact (hz_anti 0 k hp i).le
        exact lt_of_le_of_lt hzk0 hgt
      · right; intro k
        have hzd : z ⟨d, Nat.lt_succ_self d⟩ i ≤ z k i := by
          rcases eq_or_lt_of_le (show k ≤ ⟨d, Nat.lt_succ_self d⟩ from Nat.lt_succ_iff.mp k.isLt)
            with rfl | hp
          · exact le_rfl
          · exact (hz_anti k ⟨d, Nat.lt_succ_self d⟩ hp i).le
        exact lt_of_lt_of_le (by
          by_contra hnot; push Not at hnot; exact absurd (hblock i hnot) (not_lt.mpr hle)) hzd
    set negCnt := (Finset.univ.filter fun i : Fin (d - m) => x < z 0 i).card
    set σ : ℝ := (-1 : ℝ) ^ negCnt
    have hσ_pm : σ = 1 ∨ σ = -1 := by
      rcases Nat.even_or_odd negCnt with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; simp [σ, ht, ← two_mul]
      · right; simp [σ, ht, pow_succ, pow_mul]
    refine ⟨d + 1, σ, le_rfl, hσ_pm, fun k => ?_⟩
    simp only [k.isLt, ↓reduceIte]
    rw [hfac_eval k, mul_comm (derivative^[m] (ω k)).leadingCoeff, ← mul_assoc]
    refine mul_nonneg (le_of_lt ?_) (hdeg_lc k).2.le
    rw [show σ = (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin (d - m) => x < z 0 i).card from rfl,
      ← Finset.prod_const (-1 : ℝ)]
    have hsp := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (d - m)))
      (fun i => x < z 0 i) (fun i => x - z k i)).symm
    rw [hsp, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)
    · have hlt0 : x < z 0 i := (Finset.mem_filter.mp hi).2
      rcases hsplit_i i with h1 | h2
      · linarith [h1 0]
      · linarith [h2 k]
    · have hle0 : z 0 i ≤ x := not_lt.mp (Finset.mem_filter.mp hi).2
      rcases hsplit_i i with h1 | h2
      · linarith [h1 k]
      · linarith [h2 0]

end CslibFrontier.Foundations.Analysis
