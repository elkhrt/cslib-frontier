module

public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Deterministic Streaming Algorithm for Missing-`k`-Numbers

Given a universe `{0, ..., N - 1}` and a one-pass stream of `N - k` distinct elements from `Fin N`,
the missing-`k`-numbers problem asks to recover the set of `k` elements absent from the stream.

This module formalizes a deterministic one-pass streaming algorithm (`Cslib.Streaming.Algorithm`)
solving the missing-`k`-numbers problem using at most `k * ⌈log₂ (2 * N)⌉` bits of memory
(`O(k log N)` space):

1. By Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), choose a prime `q ∈ (N, 2 * N]`.
2. Maintain the first `k` power sums `∑ x ∈ seen, x ^ j (mod q)` for `1 ≤ j ≤ k`.
3. At the end of the stream, subtract from the universe power sums to obtain the power sums of the
   `k` missing elements, recover the monic polynomial whose roots are those elements via Newton's
   identities over `ZMod q`, and evaluate it at every `x : Fin N`.

## Main definitions

* `CslibFrontier.newtonCoeff`: elementary symmetric coefficients recovered from power sums over a
  field via Newton's identities.
* `CslibFrontier.newtonPoly`: monic degree-`d` polynomial reconstructed from `newtonCoeff`.
* `CslibFrontier.recoverFromPowerSums`: subset of `Fin N` recovered as roots of `newtonPoly`.
* `CslibFrontier.missingKStreamAlg`: deterministic one-pass streaming algorithm in
  `Cslib.Streaming.Algorithm`.
* `CslibFrontier.SolvesMissingK`: correctness specification for missing-`k`-numbers streaming
  algorithms.

## Main results

* `CslibFrontier.recoverFromPowerSums_eq`: exact subset recovery from `t` power sums modulo any
  prime `q > N`.
* `CslibFrontier.missingKStreamAlg_solves_and_spaceLE`: `missingKStreamAlg` solves the
  missing-`k`-numbers problem and uses at most `k * Nat.clog 2 (2 * N)` bits of memory.
-/

public section

namespace CslibFrontier

open Finset Polynomial

/-! ### Newton's Identities over Prime Fields -/

/-- Elementary symmetric coefficients reconstructed recursively from a power-sum sequence `M` over
a field `K` via Newton's identities: `e_0 = 1` and
`j · e_j = (-1)^{j + 1} ∑_{a + b = j, a < j} (-1)^a e_a M_b`. -/
noncomputable def newtonCoeff {K : Type*} [Field K] (M : ℕ → K) : ℕ → K
  | 0 => 1
  | j + 1 =>
    ((j + 1 : ℕ) : K)⁻¹ * ((-1 : K) ^ (j + 2) *
      ∑ a ∈ ((Finset.antidiagonal (j + 1)).filter (fun p => p.1 < j + 1)).attach,
        (-1 : K) ^ a.1.1 * newtonCoeff M a.1.1 * M a.1.2)
termination_by n => n
decreasing_by
  exact (mem_filter.mp a.2).2

@[simp]
theorem newtonCoeff_zero {K : Type*} [Field K] (M : ℕ → K) : newtonCoeff M 0 = 1 := by
  rw [newtonCoeff]

theorem newtonCoeff_succ {K : Type*} [Field K] (M : ℕ → K) (j : ℕ) :
    newtonCoeff M (j + 1) =
      ((j + 1 : ℕ) : K)⁻¹ * ((-1 : K) ^ (j + 2) *
        ∑ a ∈ (Finset.antidiagonal (j + 1)).filter (fun p => p.1 < j + 1),
          (-1 : K) ^ a.1 * newtonCoeff M a.1 * M a.2) := by
  rw [newtonCoeff]
  congr 2
  exact Finset.sum_attach _ (fun a : ℕ × ℕ => (-1 : K) ^ a.1 * newtonCoeff M a.1 * M a.2)

/-- Monic degree-`d` polynomial whose coefficients are determined by `newtonCoeff M`. -/
noncomputable def newtonPoly {K : Type*} [Field K] (M : ℕ → K) (d : ℕ) : Polynomial K :=
  X ^ d + ∑ i ∈ range d, C ((-1 : K) ^ (d - i) * newtonCoeff M (d - i)) * X ^ i

/-- `newtonCoeff M j` depends only on `M 1, ..., M k` for `j ≤ k`. -/
theorem newtonCoeff_congr {K : Type*} [Field K] {M₁ M₂ : ℕ → K} {k : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ k → M₁ j = M₂ j) :
    ∀ j ≤ k, newtonCoeff M₁ j = newtonCoeff M₂ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjk
    cases j with
    | zero => simp
    | succ j' =>
      rw [newtonCoeff_succ, newtonCoeff_succ]
      congr 2
      refine sum_congr rfl fun a ha => ?_
      rw [mem_filter, mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), h a.2 (by omega) (by omega)]

/-- Over `ZMod q` with `q` prime, `newtonCoeff` of the power sums of a finite family
`v : σ → ZMod q`
equals the evaluation of `MvPolynomial.esymm σ (ZMod q) j` at `v` for every `j < q`. -/
private theorem newtonCoeff_eval_esymm {q : ℕ} [Fact q.Prime] {σ : Type*} [Fintype σ]
    (v : σ → ZMod q) :
    ∀ j < q, newtonCoeff (fun r => ∑ i : σ, v i ^ r) j =
      MvPolynomial.eval v (MvPolynomial.esymm σ (ZMod q) j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hjq
    cases j with
    | zero => simp [MvPolynomial.esymm_zero]
    | succ j' =>
      have hjne : ((j' + 1 : ℕ) : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ j' + 1 := (ZMod.natCast_eq_zero_iff (j' + 1) q).mp h0
        have hle : q ≤ j' + 1 := Nat.le_of_dvd (Nat.succ_pos j') hdvd
        omega
      apply mul_left_cancel₀ hjne
      rw [newtonCoeff_succ, ← mul_assoc, mul_inv_cancel₀ hjne, one_mul]
      have hnewt := congrArg (MvPolynomial.eval v)
        (MvPolynomial.mul_esymm_eq_sum σ (ZMod q) (j' + 1))
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.psum, MvPolynomial.eval_X] at hnewt
      rw [hnewt]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      rw [mem_filter] at ha
      rw [ih a.1 ha.2 (lt_trans ha.2 hjq)]

/-- Over `ZMod q` with `q` prime, if `Fintype.card σ < q` and `M` agrees with the first
`Fintype.card σ` power sums of `v : σ → ZMod q`, then
`newtonPoly M (Fintype.card σ) = ∏ i : σ, (X - C (v i))`. -/
theorem newtonPoly_eq_prod_zmod {q : ℕ} [Fact q.Prime] {σ : Type*} [Fintype σ]
    (v : σ → ZMod q) (hσ : Fintype.card σ < q) (M : ℕ → ZMod q)
    (hM : ∀ j, 1 ≤ j → j ≤ Fintype.card σ → M j = ∑ i : σ, v i ^ j) :
    newtonPoly M (Fintype.card σ) = ∏ i : σ, (X - C (v i)) := by
  let s : Multiset (ZMod q) := univ.val.map v
  have hscard : Multiset.card s = Fintype.card σ := by
    simp [s]
  have hprod : (∏ i : σ, (X - C (v i))) = (s.map fun t => X - C t).prod := by
    change (univ.val.map fun i => X - C (v i)).prod = _
    rw [Multiset.map_map]
    rfl
  have hesymm : ∀ k : ℕ, MvPolynomial.eval v (MvPolynomial.esymm σ (ZMod q) k) = s.esymm k := by
    intro k
    rw [MvPolynomial.esymm_eq_multiset_esymm, Multiset.esymm, Multiset.esymm,
      map_multiset_sum, Multiset.map_map, Multiset.powersetCard_map,
      Multiset.powersetCard_map, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun t _ => ?_
    simp [map_multiset_prod, Multiset.map_map]
  rw [hprod]
  ext n
  dsimp only [newtonPoly]
  rw [coeff_add, coeff_X_pow]
  have hsum_coeff : (∑ i ∈ range (Fintype.card σ),
      C ((-1 : ZMod q) ^ (Fintype.card σ - i) * newtonCoeff M (Fintype.card σ - i)) *
        X ^ i).coeff n =
      ∑ i ∈ range (Fintype.card σ),
        (C ((-1 : ZMod q) ^ (Fintype.card σ - i) * newtonCoeff M (Fintype.card σ - i)) *
          X ^ i).coeff n :=
    map_sum (Polynomial.lcoeff (ZMod q) n) _ _
  rw [hsum_coeff]
  by_cases hlt : n < Fintype.card σ
  · simp only [hlt.ne, ↓reduceIte, zero_add]
    have hsum : (∑ i ∈ range (Fintype.card σ),
        (C ((-1 : ZMod q) ^ (Fintype.card σ - i) *
          newtonCoeff M (Fintype.card σ - i)) * X ^ i).coeff n) =
        (-1 : ZMod q) ^ (Fintype.card σ - n) * newtonCoeff M (Fintype.card σ - n) := by
      rw [sum_eq_single n]
      · rw [coeff_C_mul_X_pow]; simp only [↓reduceIte]
      · intro i _ hne
        rw [coeff_C_mul_X_pow]; simp only [hne.symm, ↓reduceIte]
      · intro hn
        exact absurd (mem_range.mpr hlt) hn
    rw [hsum, Multiset.prod_X_sub_C_coeff s (hscard.symm ▸ hlt.le), hscard,
      newtonCoeff_congr hM (Fintype.card σ - n) (Nat.sub_le _ _),
      newtonCoeff_eval_esymm v (Fintype.card σ - n) (by omega), hesymm]
  · have hsum0 : (∑ i ∈ range (Fintype.card σ),
        (C ((-1 : ZMod q) ^ (Fintype.card σ - i) *
          newtonCoeff M (Fintype.card σ - i)) * X ^ i).coeff n) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      rw [coeff_C_mul_X_pow]; simp only [show n ≠ i by omega, ↓reduceIte]
    rw [hsum0, add_zero]
    rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rw [Multiset.prod_X_sub_C_coeff s hscard.ge, hscard, Nat.sub_self,
        pow_zero, Multiset.esymm_zero, mul_one]
      simp only [↓reduceIte]
    · simp only [hgt.ne', ↓reduceIte]
      have hdeg : ((s.map fun t => X - C t).prod).natDegree = Fintype.card σ := by
        rw [natDegree_multiset_prod_X_sub_C_eq_card s, hscard]
      exact (coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt)).symm

/-! ### Recovering a Subset of `Fin N` from Power Sums -/

/-- Recover a subset of `Fin N` of cardinality `t` from its first `t` power sums `ps` over
`ZMod q` by evaluating `newtonPoly ps t` at every `x : Fin N`. -/
noncomputable def recoverFromPowerSums (N q t : ℕ) [Fact q.Prime] (ps : ℕ → ZMod q) :
    Finset (Fin N) := by
  classical
  exact univ.filter fun x : Fin N => (newtonPoly ps t).eval (x.val : ZMod q) = 0

/-- Exact recovery theorem: if `q` is prime with `N < q`, `T ⊆ Fin N` has cardinality `t`, and
`ps j = ∑ x ∈ T, (x.val : ZMod q) ^ j` for `1 ≤ j ≤ t`, then `recoverFromPowerSums N q t ps = T`.
-/
theorem recoverFromPowerSums_eq {N q t : ℕ} [Fact q.Prime] (hq : N < q)
    {T : Finset (Fin N)} (hT : T.card = t) {ps : ℕ → ZMod q}
    (hps : ∀ j, 1 ≤ j → j ≤ t → ps j = ∑ x ∈ T, (x.val : ZMod q) ^ j) :
    recoverFromPowerSums N q t ps = T := by
  classical
  let v : T → ZMod q := fun x => (x.1.val : ZMod q)
  have hcard : Fintype.card T = t := by
    rw [Fintype.card_coe, hT]
  have hT_lt : Fintype.card T < q := by
    rw [hcard, ← hT]
    exact lt_of_le_of_lt (card_le_univ T |>.trans (by simp)) hq
  have hM : ∀ j, 1 ≤ j → j ≤ Fintype.card T → ps j = ∑ i : T, v i ^ j := by
    intro j hj1 hjle
    rw [hcard] at hjle
    rw [hps j hj1 hjle]
    exact (Finset.sum_attach T (fun x : Fin N => (x.val : ZMod q) ^ j)).symm
  have hpoly : newtonPoly ps t = ∏ i : T, (X - C (v i)) := by
    rw [← hcard]
    exact newtonPoly_eq_prod_zmod v hT_lt ps hM
  ext x
  simp only [recoverFromPowerSums, mem_filter, mem_univ, true_and, hpoly, eval_prod,
    Finset.prod_eq_zero_iff, eval_sub, eval_X, eval_C, sub_eq_zero]
  constructor
  · rintro ⟨y, hxy⟩
    have hval : x.val = y.1.val := by
      have hmod := (ZMod.natCast_eq_natCast_iff' x.val y.1.val q).mp hxy
      rwa [Nat.mod_eq_of_lt (lt_trans x.2 hq), Nat.mod_eq_of_lt (lt_trans y.1.2 hq)] at hmod
    have : x = y.1 := Fin.ext hval
    exact this ▸ y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-! ### Deterministic `O(k log N)`-Space Streaming Algorithm -/

/-- A prime `q` with `N < q ≤ 2 * N` chosen via Bertrand's postulate. -/
noncomputable def bertrandPrime (N : ℕ) (hN : 0 < N) : ℕ :=
  Classical.choose (Nat.exists_prime_lt_and_le_two_mul N (by omega))

theorem bertrandPrime_prime (N : ℕ) (hN : 0 < N) : (bertrandPrime N hN).Prime :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul N (by omega))).1

theorem lt_bertrandPrime (N : ℕ) (hN : 0 < N) : N < bertrandPrime N hN :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul N (by omega))).2.1

theorem bertrandPrime_le_two_mul (N : ℕ) (hN : 0 < N) : bertrandPrime N hN ≤ 2 * N :=
  (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul N (by omega))).2.2

/-- Correctness specification for a deterministic one-pass streaming algorithm solving the
missing-`k`-numbers problem on `Fin N`: given any duplicate-free stream `s : List (Fin N)` of
length `N - k`, the algorithm outputs the exact set `univ \ s.toFinset` of `k` missing elements. -/
def SolvesMissingK {σ : Type*} (N k : ℕ)
    (A : Cslib.Streaming.Algorithm σ (Fin N) (Finset (Fin N))) : Prop :=
  ∀ s : List (Fin N), s.Nodup → s.length = N - k → A.run s = univ \ s.toFinset

/-- Deterministic streaming algorithm for the missing-`k`-numbers problem storing `k` power sums
over `ZMod (bertrandPrime N hN)`. -/
noncomputable def missingKStreamAlg (N k : ℕ) (hN : 0 < N) :
    Cslib.Streaming.Algorithm (Fin k → ZMod (bertrandPrime N hN)) (Fin N) (Finset (Fin N)) :=
  letI : Fact (bertrandPrime N hN).Prime := ⟨bertrandPrime_prime N hN⟩
  { init := fun _ => 0
    update := fun st x j => st j + (x.val : ZMod (bertrandPrime N hN)) ^ (j.val + 1)
    output := fun st =>
      recoverFromPowerSums N (bertrandPrime N hN) k fun j =>
        if h : 1 ≤ j ∧ j ≤ k then
          (∑ x : Fin N, (x.val : ZMod (bertrandPrime N hN)) ^ j) - st ⟨j - 1, by omega⟩
        else 0 }

private theorem missingKStreamAlg_stateFrom (N k : ℕ) (hN : 0 < N)
    (st : Fin k → ZMod (bertrandPrime N hN)) (s : List (Fin N)) (i : Fin k) :
    (missingKStreamAlg N k hN).stateFrom st s i =
      st i + (s.map fun x : Fin N => (x.val : ZMod (bertrandPrime N hN)) ^ (i.val + 1)).sum := by
  induction s generalizing st with
  | nil => simp [Cslib.Streaming.Algorithm.stateFrom_nil]
  | cons a t ih =>
    rw [Cslib.Streaming.Algorithm.stateFrom_cons, ih]
    simp [missingKStreamAlg, add_assoc]

/-- `missingKStreamAlg N k hN` solves the missing-`k`-numbers problem on `Fin N` using at most
`k * Nat.clog 2 (2 * N)` bits of memory on streams of any length `m`. -/
theorem missingKStreamAlg_solves_and_spaceLE {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    SolvesMissingK N k (missingKStreamAlg N k hN) ∧
      ∀ m : ℕ, (missingKStreamAlg N k hN).SpaceLE m (k * Nat.clog 2 (2 * N)) := by
  have : Fact (bertrandPrime N hN).Prime := ⟨bertrandPrime_prime N hN⟩
  have : NeZero (bertrandPrime N hN) := ⟨(bertrandPrime_prime N hN).ne_zero⟩
  refine ⟨?_, ?_⟩
  · intro s hnodup hlen
    dsimp only [Cslib.Streaming.Algorithm.run, missingKStreamAlg]
    have hTcard : (univ \ s.toFinset).card = k := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup hnodup, hlen]
      omega
    have hstate : ∀ i : Fin k,
        (missingKStreamAlg N k hN).state s i =
          ∑ x ∈ s.toFinset, (x.val : ZMod (bertrandPrime N hN)) ^ (i.val + 1) := by
      intro i
      rw [Cslib.Streaming.Algorithm.state, missingKStreamAlg_stateFrom]
      have hinit : (missingKStreamAlg N k hN).init i = 0 := rfl
      rw [hinit, zero_add, ← List.sum_toFinset _ hnodup]
    refine recoverFromPowerSums_eq (lt_bertrandPrime N hN) hTcard fun j hj1 hjk => ?_
    rw [dite_eq_left ⟨hj1, hjk⟩]
    have hst := hstate ⟨j - 1, by omega⟩
    have hj_eq : j - 1 + 1 = j := by omega
    change (∑ x : Fin N, (x.val : ZMod (bertrandPrime N hN)) ^ j) -
      (missingKStreamAlg N k hN).state s ⟨j - 1, by omega⟩ = _
    rw [hst, hj_eq]
    have hsplit : (∑ x ∈ univ \ s.toFinset, (x.val : ZMod (bertrandPrime N hN)) ^ j) +
        (∑ x ∈ s.toFinset, (x.val : ZMod (bertrandPrime N hN)) ^ j) =
        ∑ x : Fin N, (x.val : ZMod (bertrandPrime N hN)) ^ j := by
      rw [← sum_union disjoint_sdiff_self_left, sdiff_union_of_subset (subset_univ _)]
    exact (eq_sub_of_add_eq hsplit).symm
  · intro m
    apply Cslib.Streaming.Algorithm.spaceLE_of_card_le
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm k (Nat.clog 2 (2 * N)), pow_mul]
    exact Nat.pow_le_pow_left
      ((bertrandPrime_le_two_mul N hN).trans (Nat.le_pow_clog (b := 2) (by norm_num) (2 * N))) k

end CslibFrontier
