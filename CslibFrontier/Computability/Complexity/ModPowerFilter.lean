/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Prime-Power Modular Filter Polynomials for k-CNF Formulas

This module constructs prime-power modular filter polynomials over finite prime fields `ZMod p` for
Boolean CNF formulas, along with sharp total-degree bounds and a two-prime Chinese Remainder
criterion for CNF satisfiability.

## Main definitions

* `CslibFrontier.Computability.Complexity.LitSatisfied`, `ClauseSatisfied`: literal and clause
  satisfaction for CNF formulas represented as `List (List (Fin n × Bool))`.
* `CslibFrontier.Computability.Complexity.unsatCount`: number of clauses unsatisfied by a Boolean
  assignment.
* `CslibFrontier.Computability.Complexity.modFilterPoly`: the multivariate polynomial over `ZMod p`
  testing whether `p ^ ν` divides `unsatCount Φ b`.

## Main results

* `CslibFrontier.Computability.Complexity.pow_dvd_iff_forall_choose_zmod`: `p ^ ν ∣ U` iff the
  binomial coefficients `U.choose (p ^ r)` vanish modulo `p` for all `r < ν`.
* `CslibFrontier.Computability.Complexity.modFilterPoly_totalDegree_le`: for a `k`-CNF (or `3`-CNF)
  formula `Φ`, `(modFilterPoly p ν Φ).totalDegree ≤ 3 * (p ^ ν - 1)`.
* `CslibFrontier.Computability.Complexity.modFilterPoly_eval`: on Boolean inputs `{0, 1} ⊆ ZMod p`,
  `modFilterPoly p ν Φ` evaluates to `0` if `p ^ ν ∣ unsatCount Φ b` and `1` otherwise.
* `CslibFrontier.Computability.Complexity.modFilterPoly_crt_satisfiable_iff`: for distinct primes
  `p₁ ≠ p₂` with `p₁ ^ ν₁ * p₂ ^ ν₂ > Φ.length`, `b` satisfies `Φ` iff both modular filter
  polynomials vanish at `b`.
-/

public section

namespace CslibFrontier.Computability.Complexity

section BinomialModPrimePower

open Polynomial

private theorem coeff_zero_one_add_X_pow {R : Type*} [CommSemiring R] {k : ℕ} (hk : 0 < k)
    (q : ℕ) : ((1 + (X : R[X]) ^ k) ^ q).coeff 0 = 1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add, ih, coeff_mul_X_pow']
    simp [hk.not_ge]

private theorem coeff_self_one_add_X_pow {R : Type*} [CommSemiring R] {k : ℕ} (hk : 0 < k)
    (q : ℕ) : ((1 + (X : R[X]) ^ k) ^ q).coeff k = q := by
  induction q with
  | zero => simp [coeff_one, hk.ne']
  | succ q ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add, ih, coeff_mul_X_pow']
    simp [coeff_zero_one_add_X_pow hk q, Nat.cast_succ]

private theorem coeff_pow_one_add_X {p : ℕ} [Fact p.Prime] (U k : ℕ) :
    ((1 + (X : (ZMod p)[X])) ^ U).coeff k = (U.choose k : ZMod p) := by
  rw [add_comm 1 X, add_pow, finsetSum_coeff]
  by_cases hk : k ∈ Finset.range (U + 1)
  · rw [Finset.sum_eq_single k]
    · simp [coeff_X_pow]
    · intro b _ hbk
      simp [coeff_X_pow, hbk.symm]
    · intro h
      exact absurd hk h
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    have hne : b ≠ k := (lt_of_lt_of_le hb hk).ne
    simp [coeff_X_pow, hne.symm]

private theorem coeff_pow_prime_pow_mul {p : ℕ} [Fact p.Prime] {r q : ℕ} :
    ((1 + (X : (ZMod p)[X])) ^ (p ^ r * q)).coeff (p ^ r) = (q : ZMod p) := by
  have hpr : 0 < p ^ r := pow_pos (Fact.out : Nat.Prime p).pos r
  rw [pow_mul, add_pow_char_pow, one_pow, coeff_self_one_add_X_pow hpr q]

/-- Divisibility of `U` by `p ^ ν` is characterized by vanishing of `(U.choose (p ^ r) : ZMod p)`
for all `r < ν`. -/
theorem pow_dvd_iff_forall_choose_zmod {p : ℕ} (hp : Nat.Prime p) (ν U : ℕ) :
    p ^ ν ∣ U ↔ ∀ r < ν, (U.choose (p ^ r) : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hdvd r hr
    have hsub : p ^ (r + 1) ∣ p ^ ν := Nat.pow_dvd_pow p hr
    obtain ⟨q, hq⟩ := hsub.trans hdvd
    have hU : U = p ^ r * (p * q) := by
      rw [hq, pow_succ]
      ring
    rw [← coeff_pow_one_add_X, hU, coeff_pow_prime_pow_mul, Nat.cast_mul, ZMod.natCast_self,
      zero_mul]
  · intro hzero
    induction ν with
    | zero => simp
    | succ ν ih =>
      have hprev : p ^ ν ∣ U := ih fun r hr => hzero r (Nat.lt_succ_of_lt hr)
      obtain ⟨q, hq⟩ := hprev
      have hcoeff : (q : ZMod p) = 0 := by
        calc
          (q : ZMod p) = ((1 + (X : (ZMod p)[X])) ^ (p ^ ν * q)).coeff (p ^ ν) :=
            coeff_pow_prime_pow_mul.symm
          _ = ((1 + (X : (ZMod p)[X])) ^ U).coeff (p ^ ν) := by rw [← hq]
          _ = (U.choose (p ^ ν) : ZMod p) := coeff_pow_one_add_X U (p ^ ν)
          _ = 0 := hzero ν (Nat.lt_succ_self ν)
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff q p).mp hcoeff
      refine ⟨m, ?_⟩
      rw [hq, hm, pow_succ]
      ring

end BinomialModPrimePower

section ModFilterPoly

open MvPolynomial

/-- A literal `(i, pol) : Fin n × Bool` is satisfied by `b` iff `b i = pol`. -/
@[expose]
def LitSatisfied {n : ℕ} (l : Fin n × Bool) (b : Fin n → Bool) : Prop :=
  b l.1 = l.2

instance {n : ℕ} (l : Fin n × Bool) (b : Fin n → Bool) : Decidable (LitSatisfied l b) :=
  inferInstanceAs (Decidable (b l.1 = l.2))

/-- A clause `c : List (Fin n × Bool)` is satisfied by `b` iff at least one literal holds. -/
@[expose]
def ClauseSatisfied {n : ℕ} (c : List (Fin n × Bool)) (b : Fin n → Bool) : Prop :=
  ∃ l ∈ c, LitSatisfied l b

instance {n : ℕ} (c : List (Fin n × Bool)) (b : Fin n → Bool) :
    Decidable (ClauseSatisfied c b) :=
  decidable_of_iff (c.any (fun l => decide (b l.1 = l.2)) = true) (by
    simp [ClauseSatisfied, LitSatisfied])

/-- Number of clauses in `Φ` not satisfied by assignment `b : Fin n → Bool`. -/
def unsatCount {n : ℕ} (Φ : List (List (Fin n × Bool))) (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin Φ.length => ¬ ClauseSatisfied Φ[j] b).card

theorem unsatCount_le_length {n : ℕ} (Φ : List (List (Fin n × Bool))) (b : Fin n → Bool) :
    unsatCount Φ b ≤ Φ.length := by
  simpa [unsatCount] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin Φ.length))
      fun j : Fin Φ.length => ¬ ClauseSatisfied Φ[j] b)

theorem unsatCount_eq_zero_iff {n : ℕ} (Φ : List (List (Fin n × Bool))) (b : Fin n → Bool) :
    unsatCount Φ b = 0 ↔ ∀ c ∈ Φ, ClauseSatisfied c b := by
  rw [unsatCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h c hc
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hc
    have hnot := h (Finset.mem_univ (⟨j, hj⟩ : Fin Φ.length))
    rw [not_not] at hnot
    simpa [← hjeq] using hnot
  · intro h j _
    rw [not_not]
    exact h Φ[j] (List.getElem_mem j.isLt)

/-- Boolean-to-`ZMod p` embedding `{0, 1} ⊆ ZMod p`. -/
@[expose]
def boolToZMod (p : ℕ) {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ZMod p :=
  if b i then 1 else 0

/-- Failure indicator polynomial for a single clause `c` over `ZMod p`. -/
noncomputable def clauseFailPoly (p : ℕ) {n : ℕ} (c : List (Fin n × Bool)) :
    MvPolynomial (Fin n) (ZMod p) :=
  (c.map fun l => if l.2 then 1 - X l.1 else X l.1).prod

private theorem eval_clauseFailPoly {p : ℕ} {n : ℕ} (c : List (Fin n × Bool)) (b : Fin n → Bool) :
    eval (boolToZMod p b) (clauseFailPoly p c) =
      if ClauseSatisfied c b then 0 else 1 := by
  simp only [clauseFailPoly, map_list_prod, List.map_map]
  by_cases hsat : ClauseSatisfied c b
  · simp only [hsat, ↓reduceIte]
    obtain ⟨l, hl, hlb⟩ := hsat
    refine List.prod_eq_zero (List.mem_map.mpr ⟨l, hl, ?_⟩)
    rw [LitSatisfied] at hlb
    cases hpol : l.2
    · rw [hpol] at hlb
      simp [boolToZMod, hpol, hlb]
    · rw [hpol] at hlb
      simp [boolToZMod, hpol, hlb]
  · simp only [hsat, ↓reduceIte]
    refine List.prod_eq_one ?_
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    have hnl : b l.1 ≠ l.2 := fun h => hsat ⟨l, hl, h⟩
    cases hpol : l.2
    · simp [boolToZMod, hpol] at hnl ⊢
      simp [hnl]
    · simp [boolToZMod, hpol] at hnl ⊢
      simp [hnl]

private theorem totalDegree_clauseFailPoly_le {p : ℕ} [Fact p.Prime] {n : ℕ}
    (c : List (Fin n × Bool)) :
    (clauseFailPoly p c).totalDegree ≤ c.length := by
  refine (totalDegree_list_prod _).trans ?_
  calc
    ((c.map fun l => if l.2 then 1 - (X l.1 : MvPolynomial (Fin n) (ZMod p)) else X l.1).map
        totalDegree).sum
        ≤ (c.map fun _ => 1).sum := by
          rw [List.map_map]
          refine List.sum_le_sum fun l _ => ?_
          have h1 : (if l.2 then (1 - X l.1 : MvPolynomial (Fin n) (ZMod p)) else X l.1).totalDegree
              ≤ 1 := by
            by_cases h : l.2
            · simp only [h, ↓reduceIte, sub_eq_add_neg]
              refine (totalDegree_add _ _).trans ?_
              have hneg : (-X l.1 : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
                rw [← neg_one_smul (ZMod p) (X l.1)]
                exact (totalDegree_smul_le _ _).trans (totalDegree_X l.1).le
              simp only [totalDegree_one, Nat.zero_max]
              exact hneg
            · simp [h, totalDegree_X]
          exact h1
    _ = c.length := by simp

/-- Elementary symmetric polynomial of degree `k` in the clause-failure indicators of `Φ`. -/
noncomputable def elemSymPoly (p k : ℕ) {n : ℕ} (Φ : List (List (Fin n × Bool))) :
    MvPolynomial (Fin n) (ZMod p) :=
  ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin Φ.length)),
    ∏ j ∈ s, clauseFailPoly p Φ[j]

private theorem eval_elemSymPoly {p k : ℕ} {n : ℕ} (Φ : List (List (Fin n × Bool)))
    (b : Fin n → Bool) :
    eval (boolToZMod p b) (elemSymPoly p k Φ) = ((unsatCount Φ b).choose k : ZMod p) := by
  simp only [elemSymPoly, map_sum, map_prod]
  let U : Finset (Fin Φ.length) := Finset.univ.filter fun j => ¬ ClauseSatisfied Φ[j] b
  have hterm : ∀ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin Φ.length)),
      (∏ j ∈ s, eval (boolToZMod p b) (clauseFailPoly p Φ[j])) =
        if s ⊆ U then 1 else 0 := by
    intro s _
    by_cases hs : s ⊆ U
    · simp only [hs, ↓reduceIte]
      refine Finset.prod_eq_one fun j hj => ?_
      have hjU : j ∈ U := hs hj
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hjU
      simp [eval_clauseFailPoly, hjU]
    · simp only [hs, ↓reduceIte]
      rw [Finset.not_subset] at hs
      obtain ⟨j, hj, hjU⟩ := hs
      refine Finset.prod_eq_zero hj ?_
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not, Fin.getElem_fin] at hjU
      simp [eval_clauseFailPoly, hjU]
  rw [Finset.sum_congr rfl hterm]
  have hfilter : (Finset.powersetCard k (Finset.univ : Finset (Fin Φ.length))).filter
      (fun s => s ⊆ U) = Finset.powersetCard k U := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, and_comm]
  rw [← Finset.sum_filter, hfilter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_powersetCard]
  simp [unsatCount, U]

private theorem totalDegree_elemSymPoly_le {p k : ℕ} [Fact p.Prime] {n : ℕ}
    (Φ : List (List (Fin n × Bool))) (h3 : ∀ c ∈ Φ, c.length ≤ 3) :
    (elemSymPoly p k Φ).totalDegree ≤ 3 * k := by
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ j ∈ s, (clauseFailPoly p Φ[j]).totalDegree
      ≤ ∑ _j ∈ s, 3 := Finset.sum_le_sum fun j _ =>
        (totalDegree_clauseFailPoly_le Φ[j]).trans (h3 _ (List.getElem_mem j.isLt))
    _ = 3 * k := by simp [hs.2, mul_comm]

/-- Prime-power divisibility filter polynomial over `ZMod p` for a CNF formula `Φ`. -/
noncomputable def modFilterPoly (p ν : ℕ) {n : ℕ} (Φ : List (List (Fin n × Bool))) :
    MvPolynomial (Fin n) (ZMod p) :=
  1 - ∏ r ∈ Finset.range ν, (1 - (elemSymPoly p (p ^ r) Φ) ^ (p - 1))

private theorem totalDegree_sub_le {σ R : Type*} [CommRing R] (a b : MvPolynomial σ R) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  rw [sub_eq_add_neg]
  refine (totalDegree_add a (-b)).trans ?_
  have hneg : (-b).totalDegree ≤ b.totalDegree := by
    rw [← neg_one_smul R b]
    exact totalDegree_smul_le (-1) b
  exact max_le_max le_rfl hneg

/-- Degree bound: for prime `p` and 3-CNF `Φ`, `(modFilterPoly p ν Φ).totalDegree` is at most
`3 * (p ^ ν - 1)`. -/
theorem modFilterPoly_totalDegree_le {p : ℕ} (hp : Nat.Prime p) (ν : ℕ) {n : ℕ}
    (Φ : List (List (Fin n × Bool))) (h3 : ∀ c ∈ Φ, c.length ≤ 3) :
    (modFilterPoly p ν Φ).totalDegree ≤ 3 * (p ^ ν - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  refine (totalDegree_sub_le _ _).trans ?_
  simp only [totalDegree_one, Nat.zero_max]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ r ∈ Finset.range ν, (1 - (elemSymPoly p (p ^ r) Φ) ^ (p - 1)).totalDegree
      ≤ ∑ r ∈ Finset.range ν, 3 * (p - 1) * p ^ r := by
        refine Finset.sum_le_sum fun r _ => ?_
        refine (totalDegree_sub_le _ _).trans ?_
        simp only [totalDegree_one, Nat.zero_max]
        refine (totalDegree_pow _ _).trans ?_
        have hdeg := Nat.mul_le_mul_left (p - 1) (totalDegree_elemSymPoly_le (p := p) (k := p ^ r)
          Φ h3)
        linarith
    _ = 3 * (p ^ ν - 1) := by
        induction ν with
        | zero => simp
        | succ ν ih =>
          rw [Finset.sum_range_succ, ih, pow_succ']
          have hp1 : 1 ≤ p := hp.one_lt.le
          have hpv : 1 ≤ p ^ ν := Nat.one_le_pow _ _ hp.pos
          have hmul : 1 ≤ p * p ^ ν := Nat.succ_le_of_lt (Nat.mul_pos hp.pos (pow_pos hp.pos ν))
          zify [hp1, hpv, hmul]
          ring

/-- For prime `p` and any `ν`, `modFilterPoly p ν Φ` evaluates at `b` to `0` iff
`p ^ ν ∣ unsatCount Φ b`, and to `1` otherwise. -/
theorem modFilterPoly_eval {p : ℕ} (hp : Nat.Prime p) (ν : ℕ) {n : ℕ}
    (Φ : List (List (Fin n × Bool))) (b : Fin n → Bool) :
    eval (boolToZMod p b) (modFilterPoly p ν Φ) =
      if p ^ ν ∣ unsatCount Φ b then 0 else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [modFilterPoly, map_sub, map_one, map_prod, map_pow]
  have helem : ∀ r : ℕ, eval (boolToZMod p b) (elemSymPoly p (p ^ r) Φ) =
      ((unsatCount Φ b).choose (p ^ r) : ZMod p) := fun r => eval_elemSymPoly Φ b
  simp_rw [helem]
  have hterm : ∀ r : ℕ,
      (1 - ((unsatCount Φ b).choose (p ^ r) : ZMod p) ^ (p - 1)) =
        if ((unsatCount Φ b).choose (p ^ r) : ZMod p) = 0 then 1 else 0 := by
    intro r
    by_cases h0 : ((unsatCount Φ b).choose (p ^ r) : ZMod p) = 0
    · simp only [h0, ↓reduceIte, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), sub_zero]
    · simp only [h0, ↓reduceIte, ZMod.pow_card_sub_one_eq_one h0, sub_self]
  simp_rw [hterm]
  by_cases hdvd : p ^ ν ∣ unsatCount Φ b
  · simp only [hdvd, ↓reduceIte]
    have hzero := (pow_dvd_iff_forall_choose_zmod hp ν (unsatCount Φ b)).mp hdvd
    have hprod : ∏ r ∈ Finset.range ν,
        (if ((unsatCount Φ b).choose (p ^ r) : ZMod p) = 0 then (1 : ZMod p) else 0) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      rw [Finset.mem_range] at hr
      simp [hzero r hr]
    rw [hprod, sub_self]
  · simp only [hdvd, ↓reduceIte]
    have hnot : ¬ ∀ r < ν, ((unsatCount Φ b).choose (p ^ r) : ZMod p) = 0 := by
      intro h
      exact hdvd ((pow_dvd_iff_forall_choose_zmod hp ν (unsatCount Φ b)).mpr h)
    push Not at hnot
    obtain ⟨r, hr, hne⟩ := hnot
    have hprod : ∏ s ∈ Finset.range ν,
        (if ((unsatCount Φ b).choose (p ^ s) : ZMod p) = 0 then (1 : ZMod p) else 0) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hr) ?_
      simp [hne]
    rw [hprod, sub_zero]

/-- Two-prime CRT satisfiability criterion: for distinct primes `p₁ ≠ p₂` and exponents `ν₁, ν₂`
with `p₁ ^ ν₁ * p₂ ^ ν₂ > Φ.length`, `b` satisfies every clause of `Φ` iff both
`modFilterPoly p₁ ν₁ Φ` and `modFilterPoly p₂ ν₂ Φ` vanish at `b`. -/
theorem modFilterPoly_crt_satisfiable_iff {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁)
    (hp₂ : Nat.Prime p₂) (hne : p₁ ≠ p₂) {ν₁ ν₂ : ℕ} {n : ℕ}
    (Φ : List (List (Fin n × Bool))) (hbound : Φ.length < p₁ ^ ν₁ * p₂ ^ ν₂)
    (b : Fin n → Bool) :
    (∀ c ∈ Φ, ClauseSatisfied c b) ↔
      eval (boolToZMod p₁ b) (modFilterPoly p₁ ν₁ Φ) = 0 ∧
        eval (boolToZMod p₂ b) (modFilterPoly p₂ ν₂ Φ) = 0 := by
  have : Fact p₁.Prime := ⟨hp₁⟩
  have : Fact p₂.Prime := ⟨hp₂⟩
  rw [modFilterPoly_eval hp₁ ν₁ Φ b, modFilterPoly_eval hp₂ ν₂ Φ b, ← unsatCount_eq_zero_iff]
  constructor
  · intro h0
    simp [h0]
  · rintro ⟨h₁, h₂⟩
    have hd₁ : p₁ ^ ν₁ ∣ unsatCount Φ b := by
      by_contra h
      simp only [h, ↓reduceIte] at h₁
      exact one_ne_zero h₁
    have hd₂ : p₂ ^ ν₂ ∣ unsatCount Φ b := by
      by_contra h
      simp only [h, ↓reduceIte] at h₂
      exact one_ne_zero h₂
    have hcop : Nat.Coprime (p₁ ^ ν₁) (p₂ ^ ν₂) :=
      (hp₁.coprime_iff_not_dvd.mpr fun h =>
        hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h)).pow _ _
    have hmul : p₁ ^ ν₁ * p₂ ^ ν₂ ∣ unsatCount Φ b := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    have hlt : unsatCount Φ b < p₁ ^ ν₁ * p₂ ^ ν₂ :=
      lt_of_le_of_lt (unsatCount_le_length Φ b) hbound
    exact Nat.eq_zero_of_dvd_of_lt hmul hlt

end ModFilterPoly

end CslibFrontier.Computability.Complexity
