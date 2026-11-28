module

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.CoeffNorm1
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kronecker Substitution Identity Testing and Real Polynomial Non-Vanishing Loci

Provides deterministic Kronecker substitution zero-testing for integer multivariate polynomials
bounded in total degree and coefficient ℓ₁ norm, together with topological density of finite
intersections of non-vanishing loci of nonzero real multivariate polynomials.

## Main definitions

* `CslibFrontier.Foundations.Data.MvPolynomial.kroneckerWeight`: base-`L` digit encoding of a
  multi-index `α : Fin n →₀ ℕ`.

## Main results

* `CslibFrontier.Foundations.Data.MvPolynomial.kronecker_zero_iff`: an integer polynomial
  `p ∈ ℤ[X_0, …, X_{n-1}]` of total degree `≤ D` and `coeffNorm1 ≤ B` vanishes identically iff it
  vanishes at the single Kronecker point `a_i = M ^ (L ^ i)` for any `L > D` and `M > B`.
* `CslibFrontier.Foundations.Data.MvPolynomial.isOpen_mvPolynomial_ne_zero`: the non-vanishing
  locus of a real multivariate polynomial is open.
* `CslibFrontier.Foundations.Data.MvPolynomial.dense_mvPolynomial_ne_zero`: the non-vanishing
  locus of a nonzero real multivariate polynomial is dense in `ℝ^d`.
* `CslibFrontier.Foundations.Data.MvPolynomial.dense_iInter_finset_mvPolynomial_ne_zero`: any
  finite intersection of non-vanishing loci of nonzero real multivariate polynomials is dense.
-/

public section

namespace CslibFrontier.Foundations.Data.MvPolynomial

open _root_.MvPolynomial Set
open scoped BigOperators Topology

/-- Base-`L` digit encoding of a multi-index `α : Fin n →₀ ℕ`. -/
@[expose] def kroneckerWeight {n : ℕ} (L : ℕ) (α : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, α i * L ^ i.val

/-- Injectivity of base-`L` digit encoding on multi-indices with all entries `< L`. -/
private theorem kroneckerWeight_injective {n L : ℕ} {α β : Fin n →₀ ℕ}
    (hα : ∀ i, α i < L) (hβ : ∀ i, β i < L)
    (heq : kroneckerWeight L α = kroneckerWeight L β) : α = β := by
  have haux : ∀ k (hk : k ≤ n), ∀ (a b : Fin n → ℕ),
      (∀ i : Fin n, i.val < k → a i < L) → (∀ i : Fin n, i.val < k → b i < L) →
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), a i * L ^ i.val) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), b i * L ^ i.val) →
      ∀ i : Fin n, i.val < k → a i = b i := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ _ i hi; omega
    | succ k ih =>
      intro hk a b ha hb hsum
      let j : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have hsplit : ∀ f : Fin n → ℕ,
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k + 1), f i * L ^ i.val) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i * L ^ i.val) +
            f j * L ^ k := by
        intro f
        have hsub : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
            insert j (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j]
          omega
        have hnotmem : j ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by
          simp [j]
        rw [hsub, Finset.sum_insert hnotmem, add_comm]
      have hlt_pow : ∀ f : Fin n → ℕ, (∀ i : Fin n, i.val < k → f i < L) →
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), f i * L ^ i.val) < L ^ k := by
        clear ih hsum ha hb a b hsplit j
        induction k with
        | zero => intro f _; simp
        | succ k' ihk =>
          intro f hf
          let j' : Fin n := ⟨k', by omega⟩
          have hsub : Finset.univ.filter (fun i : Fin n => i.val < k' + 1) =
              insert j' (Finset.univ.filter (fun i : Fin n => i.val < k')) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, j']
            omega
          have hnm : j' ∉ Finset.univ.filter (fun i : Fin n => i.val < k') := by simp [j']
          rw [hsub, Finset.sum_insert hnm]
          have h1 := ihk (by omega) f fun i hi => hf i (by omega)
          have h2 : f j' + 1 ≤ L := hf j' (by simp [j'])
          have h3 : (f j' + 1) * L ^ k' ≤ L ^ (k' + 1) := by
            rw [pow_succ, mul_comm (L ^ k') L]
            exact Nat.mul_le_mul_right _ h2
          calc f j' * L ^ k' +
                ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k'), f i * L ^ i.val
              < f j' * L ^ k' + L ^ k' := Nat.add_lt_add_left h1 _
            _ = (f j' + 1) * L ^ k' := by ring
            _ ≤ L ^ (k' + 1) := h3
      rw [hsplit a, hsplit b] at hsum
      have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (ha j (by simp [j]))
      have hpow_pos : 0 < L ^ k := Nat.pow_pos hLpos
      have hta := hlt_pow a (fun i hi => ha i (by omega))
      have htb := hlt_pow b (fun i hi => hb i (by omega))
      have haj : a j = b j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (a j + 1) * L ^ k ≤ b j * L ^ k := Nat.mul_le_mul_right _ hlt
          rw [add_mul, one_mul] at h1
          omega
        · have h1 : (b j + 1) * L ^ k ≤ a j * L ^ k := Nat.mul_le_mul_right _ hgt
          rw [add_mul, one_mul] at h1
          omega
      have hsum' : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), a i * L ^ i.val) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), b i * L ^ i.val) := by
        rw [haj] at hsum; omega
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heqi
      · exact ih (Nat.le_of_succ_le hk) a b (fun u hu => ha u (by omega))
          (fun u hu => hb u (by omega)) hsum' i hlt
      · have hij : i = j := Fin.ext heqi
        rwa [hij]
  ext i
  have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n) = Finset.univ := by
    ext j; simp
  apply haux n le_rfl (fun i => α i) (fun i => β i) (fun i _ => hα i) (fun i _ => hβ i)
  · simpa [hfilt, kroneckerWeight] using heq
  · exact i.isLt

/-- **Kronecker test-point lemma**: an integer polynomial `p ∈ ℤ[X_0, …, X_{n-1}]` of total degree
`≤ D` and `coeffNorm1 ≤ B` is identically zero iff it vanishes at the single point
`a_i = M ^ (L ^ i)` with `L > D` and `M > B`. -/
theorem kronecker_zero_iff {n D B L M : ℕ} (hL : D < L) (hM : B < M)
    (p : MvPolynomial (Fin n) ℤ) (hdeg : p.totalDegree ≤ D) (hnorm : p.coeffNorm1 ≤ B) :
    p = 0 ↔ MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i : Fin n => (M : ℝ) ^ (L ^ i.val)) p =
      0 := by
  constructor
  · rintro rfl; simp
  · intro heval
    by_contra hp
    have hsupp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    obtain ⟨α₀, hα₀, hmax⟩ := p.support.exists_max_image (kroneckerWeight L) hsupp_ne
    have hlt_L : ∀ α ∈ p.support, ∀ i : Fin n, α i < L := by
      intro α hα i
      have h1 : α i ≤ α.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : α.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hα
      omega
    have hstrict : ∀ α ∈ p.support.erase α₀, kroneckerWeight L α < kroneckerWeight L α₀ := by
      intro α hα
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hα
      refine lt_of_le_of_ne (hmax α hmem) fun heq => hne ?_
      exact kroneckerWeight_injective (hlt_L α hmem) (hlt_L α₀ hα₀) heq
    have hmon_eval : ∀ α : Fin n →₀ ℕ,
        (∏ i : Fin n, ((M : ℝ) ^ (L ^ i.val)) ^ α i) =
          (M : ℝ) ^ (kroneckerWeight L α) := by
      intro α
      rw [kroneckerWeight, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, mul_comm]
    have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have hsplit : MvPolynomial.eval₂ (Int.castRingHom ℝ)
        (fun i : Fin n => (M : ℝ) ^ (L ^ i.val)) p =
        (p.coeff α₀ : ℝ) * (M : ℝ) ^ (kroneckerWeight L α₀) +
        ∑ α ∈ p.support.erase α₀, (p.coeff α : ℝ) * (M : ℝ) ^ (kroneckerWeight L α) := by
      rw [MvPolynomial.eval₂_eq']
      conv_lhs => rw [← Finset.add_sum_erase _ _ hα₀]
      simp only [Int.coe_castRingHom, hmon_eval]
    rw [hsplit] at heval
    have hlead_ge : (M : ℝ) ^ (kroneckerWeight L α₀) ≤
        |(p.coeff α₀ : ℝ) * (M : ℝ) ^ (kroneckerWeight L α₀)| := by
      rw [abs_mul, abs_pow, abs_of_nonneg (a := (M : ℝ)) (Nat.cast_nonneg M)]
      have hc0 : (1 : ℝ) ≤ |(p.coeff α₀ : ℝ)| := by
        have hne : p.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀
        have : 1 ≤ (p.coeff α₀).natAbs := Int.natAbs_pos.mpr hne
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast this
      exact le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg M) _) hc0
    have htail_lt :
        |∑ α ∈ p.support.erase α₀, (p.coeff α : ℝ) * (M : ℝ) ^ (kroneckerWeight L α)| <
        (M : ℝ) ^ (kroneckerWeight L α₀) := by
      by_cases hw0 : kroneckerWeight L α₀ = 0
      · have hempty : p.support.erase α₀ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro α hα
          have := hstrict α hα
          omega
        rw [hempty, Finset.sum_empty, abs_zero, hw0, pow_zero]
        exact zero_lt_one
      · have hw_pos : 1 ≤ kroneckerWeight L α₀ := by omega
        have hsum_coeff : (∑ α ∈ p.support.erase α₀, |(p.coeff α : ℝ)|) ≤ (B : ℝ) := by
          have hsub : ∑ α ∈ p.support.erase α₀, (p.coeff α).natAbs ≤ p.coeffNorm1 := by
            unfold MvPolynomial.coeffNorm1
            exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
          have hcast : ∑ α ∈ p.support.erase α₀, |(p.coeff α : ℝ)| =
              ((∑ α ∈ p.support.erase α₀, (p.coeff α).natAbs : ℕ) : ℝ) := by
            push_cast
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hcast]
          exact_mod_cast hsub.trans hnorm
        calc |∑ α ∈ p.support.erase α₀, (p.coeff α : ℝ) * (M : ℝ) ^ (kroneckerWeight L α)|
            ≤ ∑ α ∈ p.support.erase α₀, |(p.coeff α : ℝ) * (M : ℝ) ^ (kroneckerWeight L α)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ α ∈ p.support.erase α₀, |(p.coeff α : ℝ)| * (M : ℝ) ^ (kroneckerWeight L α) := by
              refine Finset.sum_congr rfl fun α _ => by
                rw [abs_mul, abs_pow, abs_of_nonneg (a := (M : ℝ)) (Nat.cast_nonneg M)]
          _ ≤ ∑ α ∈ p.support.erase α₀, |(p.coeff α : ℝ)| *
                (M : ℝ) ^ (kroneckerWeight L α₀ - 1) := by
              refine Finset.sum_le_sum fun α hα => mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ hMpos (Nat.le_sub_one_of_lt (hstrict α hα))) (abs_nonneg _)
          _ = (∑ α ∈ p.support.erase α₀, |(p.coeff α : ℝ)|) *
                (M : ℝ) ^ (kroneckerWeight L α₀ - 1) := (Finset.sum_mul ..).symm
          _ ≤ (B : ℝ) * (M : ℝ) ^ (kroneckerWeight L α₀ - 1) :=
              mul_le_mul_of_nonneg_right hsum_coeff (pow_nonneg (Nat.cast_nonneg M) _)
          _ < (M : ℝ) * (M : ℝ) ^ (kroneckerWeight L α₀ - 1) :=
              mul_lt_mul_of_pos_right (by exact_mod_cast hM)
                (pow_pos (by linarith : (0 : ℝ) < M) _)
          _ = (M : ℝ) ^ (kroneckerWeight L α₀) := by
              conv_rhs =>
                rw [show kroneckerWeight L α₀ = (kroneckerWeight L α₀ - 1) + 1 by omega,
                  pow_succ, mul_comm]
    have heq_abs : |(p.coeff α₀ : ℝ) * (M : ℝ) ^ (kroneckerWeight L α₀)| =
        |∑ α ∈ p.support.erase α₀, (p.coeff α : ℝ) * (M : ℝ) ^ (kroneckerWeight L α)| := by
      have : (p.coeff α₀ : ℝ) * (M : ℝ) ^ (kroneckerWeight L α₀) =
          -(∑ α ∈ p.support.erase α₀, (p.coeff α : ℝ) * (M : ℝ) ^ (kroneckerWeight L α)) := by
        linarith
      rw [this, abs_neg]
    linarith

/-- The non-vanishing locus of a real multivariate polynomial is open. -/
theorem isOpen_mvPolynomial_ne_zero {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    IsOpen {x : Fin d → ℝ | MvPolynomial.eval x p ≠ 0} :=
  isOpen_ne.preimage (MvPolynomial.continuous_eval (p := p))

/-- The non-vanishing locus of a nonzero real multivariate polynomial is dense in `ℝ^d`. -/
theorem dense_mvPolynomial_ne_zero {d : ℕ} {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) :
    Dense {x : Fin d → ℝ | MvPolynomial.eval x p ≠ 0} := by
  classical
  induction d with
  | zero =>
    have hcoeff : p.coeff 0 ≠ 0 := by
      intro h0
      apply hp
      ext m
      have hm : m = 0 := by ext i; exact Fin.elim0 i
      simp [hm, h0]
    have huniv : {x : Fin 0 → ℝ | MvPolynomial.eval x p ≠ 0} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [MvPolynomial.eval_eq']
      have hsub : p.support ⊆ {0} := fun m _ => by
        rw [Finset.mem_singleton]; ext i; exact Fin.elim0 i
      have h0mem : (0 : Fin 0 →₀ ℕ) ∈ p.support := MvPolynomial.mem_support_iff.mpr hcoeff
      have hsup : p.support = {0} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h0mem)
      rw [hsup, Finset.sum_singleton]
      simpa using hcoeff
    rw [huniv]
    exact dense_univ
  | succ d ih =>
    let q : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d p
    have hq_ne : q ≠ 0 := fun h0 => hp ((MvPolynomial.finSuccEquiv ℝ d).map_eq_zero_iff.mp h0)
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hdense_lc : Dense {y : Fin d → ℝ | MvPolynomial.eval y q.leadingCoeff ≠ 0} := ih hlc_ne
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
    intro ε hε
    have htail : Fin.tail x ∈ closure {y : Fin d → ℝ | MvPolynomial.eval y q.leadingCoeff ≠ 0} := by
      rw [hdense_lc.closure_eq]; exact Set.mem_univ _
    obtain ⟨y, hy_ne, hy_dist⟩ := Metric.mem_closure_iff.mp htail ε hε
    let r : Polynomial ℝ := q.map (MvPolynomial.eval y)
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hy_ne
      have hc := congrArg (fun f : Polynomial ℝ => f.coeff q.natDegree) hr0
      simp only [r, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
      exact hc
    have hinf : (Set.Ioo (x 0 - ε) (x 0 + ε) \ (r.roots.toFinset : Set ℝ)).Nonempty :=
      ((Set.Ioo_infinite (by linarith)).sdiff (Finset.finite_toSet _)).nonempty
    obtain ⟨t, ⟨ht_lo, ht_hi⟩, ht_not⟩ := hinf
    have hrt_ne : r.eval t ≠ 0 := by
      intro h0
      apply ht_not
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hr_ne,
        Polynomial.IsRoot.def]
      exact h0
    refine ⟨Fin.cons t y, ?_, ?_⟩
    · change MvPolynomial.eval (Fin.cons t y) p ≠ 0
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hrt_ne
    · rw [dist_pi_lt_iff hε]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero, Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      · simp only [Fin.cons_succ]
        exact (dist_le_pi_dist (Fin.tail x) y j).trans_lt hy_dist

/-- Intersection of an open dense set with a dense set is dense. -/
theorem dense_inter_of_isOpen_left {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUo : IsOpen U) (hUd : Dense U) (hVd : Dense V) : Dense (U ∩ V) := by
  rw [dense_iff_inter_open]
  intro W hWo hWne
  obtain ⟨x, hxW, hxU⟩ := dense_iff_inter_open.mp hUd W hWo hWne
  obtain ⟨y, ⟨hyW, hyU⟩, hyV⟩ :=
    dense_iff_inter_open.mp hVd (W ∩ U) (hWo.inter hUo) ⟨x, hxW, hxU⟩
  exact ⟨y, hyW, hyU, hyV⟩

/-- Any finite intersection of non-vanishing loci of nonzero real multivariate polynomials is dense
in `ℝ^d`. -/
theorem dense_iInter_finset_mvPolynomial_ne_zero {d : ℕ} (S : Finset (MvPolynomial (Fin d) ℝ))
    (hS : ∀ p ∈ S, p ≠ 0) :
    Dense (⋂ p ∈ S, {x : Fin d → ℝ | MvPolynomial.eval x p ≠ 0}) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
    exact dense_univ
  | @insert p S hp_not ih =>
    have hsplit : (⋂ q ∈ insert p S, {x : Fin d → ℝ | MvPolynomial.eval x q ≠ 0}) =
        {x : Fin d → ℝ | MvPolynomial.eval x p ≠ 0} ∩
          ⋂ q ∈ S, {x : Fin d → ℝ | MvPolynomial.eval x q ≠ 0} := by
      ext x; simp
    rw [hsplit]
    exact dense_inter_of_isOpen_left (isOpen_mvPolynomial_ne_zero p)
      (dense_mvPolynomial_ne_zero (hS p (Finset.mem_insert_self p S)))
      (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))

end CslibFrontier.Foundations.Data.MvPolynomial
