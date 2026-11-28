module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.ReedMuller

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Line-to-Global Low-Degree Polynomial Characterization over Finite Fields

Proves the reduced-polynomial representation and line-restriction characterization of Reed-Muller
codewords over every finite field `F`:

1. `exists_reduced_mvPolynomial`: every function `g : (Fin m → F) → F` is represented by a reduced
   multivariate polynomial `P` with individual degrees strictly below `Fintype.card F`.
2. `mem_reedMuller_of_restrict_lines`: over any finite field `F` of cardinality `q` and
   characteristic `p` with `d < q - q / p` (in particular whenever `2 * d < q`), if
   `g : (Fin m → F) → F` restricts to a univariate polynomial of degree at most `d` on every affine
   line `t ↦ x + t • h`, then `g ∈ Cslib.Code.reedMuller F m d`.

## Main results

- `CslibFrontier.Computability.PCP.LowDegreeTest.exists_reduced_mvPolynomial`
- `CslibFrontier.Computability.PCP.LowDegreeTest.mem_reedMuller_of_restrict_lines`
-/

public section

namespace CslibFrontier.Computability.PCP.LowDegreeTest

open Finset MvPolynomial Polynomial

section ReducedAndLucas

variable {F : Type*} [Field F]

/-- Every function `g : (Fin m → F) → F` over a finite field `F` is represented by a reduced
multivariate polynomial `P` with `∀ s ∈ P.support, ∀ j, s j < Fintype.card F`. -/
theorem exists_reduced_mvPolynomial [Fintype F] {m : ℕ} (g : (Fin m → F) → F) :
    ∃ P : MvPolynomial (Fin m) F,
      (∀ s ∈ P.support, ∀ j : Fin m, s j < Fintype.card F) ∧
      ∀ x : Fin m → F, MvPolynomial.eval x P = g x := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let ind : (Fin m → F) → MvPolynomial (Fin m) F := fun a ↦
    ∏ j : Fin m, (1 - (MvPolynomial.X j - MvPolynomial.C (a j)) ^ (q - 1))
  have hind_deg : ∀ a (j : Fin m), (ind a).degreeOf j < q := fun a j ↦ by
    have hfactor : ∀ k : Fin m,
        (1 - (MvPolynomial.X k - MvPolynomial.C (a k)) ^ (q - 1) :
          MvPolynomial (Fin m) F).degreeOf j ≤ if k = j then q - 1 else 0 := fun k ↦ by
      refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.degreeOf_pow_le j _ _).trans ?_
      have hX : (MvPolynomial.X k - MvPolynomial.C (a k) :
          MvPolynomial (Fin m) F).degreeOf j ≤ if k = j then 1 else 0 := by
        refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le ?_ (by simp))
        by_cases hkj : k = j
        · subst hkj; simp
        · simp only [hkj, ↓reduceIte]
          rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hkj)]
      split_ifs at hX ⊢
      · exact (Nat.mul_le_mul_left _ hX).trans (by omega)
      · exact (Nat.mul_le_mul_left _ hX).trans (by simp)
    have hprod : (ind a).degreeOf j ≤ ∑ k : Fin m,
        (1 - (MvPolynomial.X k - MvPolynomial.C (a k)) ^ (q - 1) :
          MvPolynomial (Fin m) F).degreeOf j := MvPolynomial.degreeOf_prod_le j _ _
    have hsum : (∑ k : Fin m,
        (1 - (MvPolynomial.X k - MvPolynomial.C (a k)) ^ (q - 1) :
          MvPolynomial (Fin m) F).degreeOf j) ≤ q - 1 := by
      calc
        _ ≤ ∑ k : Fin m, (if k = j then q - 1 else 0) := Finset.sum_le_sum fun k _ ↦ hfactor k
        _ = q - 1 := by simp
    omega
  have hind_eval : ∀ a x : Fin m → F, MvPolynomial.eval x (ind a) = if x = a then 1 else 0 := by
    intro a x
    simp only [ind, map_prod, map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      rw [sub_self, zero_pow (by omega : q - 1 ≠ 0), sub_zero]
    · simp only [hxa, ↓reduceIte]
      have hex : ∃ j, x j ≠ a j := by
        by_contra! hall; exact hxa (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [FiniteField.pow_card_sub_one_eq_one (x j - a j) (sub_ne_zero.mpr hj), sub_self]
  let P : MvPolynomial (Fin m) F := ∑ a : Fin m → F, MvPolynomial.C (g a) * ind a
  refine ⟨P, fun s hs j ↦ ?_, fun x ↦ ?_⟩
  · have hdegP : P.degreeOf j < q := by
      have hle : P.degreeOf j ≤ Finset.univ.sup fun a : Fin m → F ↦
          (MvPolynomial.C (g a) * ind a).degreeOf j := MvPolynomial.degreeOf_sum_le j _ _
      refine lt_of_le_of_lt hle ?_
      rw [Finset.sup_lt_iff (by omega : 0 < q)]
      intro a _
      exact lt_of_le_of_lt ((MvPolynomial.degreeOf_mul_le j _ _).trans (by simp)) (hind_deg a j)
    exact lt_of_le_of_lt (MvPolynomial.le_degreeOf_of_mem_support j hs) hdegP
  · simp only [P, map_sum, map_mul, MvPolynomial.eval_C, hind_eval]
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hne; simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ x)).elim

/-- Coefficient of `X^i` in `(X^p + 1)^m` equals `Nat.choose m (i / p)` if `p ∣ i` and `0`
otherwise. -/
private lemma coeff_X_pow_add_one_pow {p : ℕ} (hp : 0 < p) (m i : ℕ) :
    ((Polynomial.X ^ p + 1 : Polynomial F) ^ m).coeff i =
      if p ∣ i then (Nat.choose m (i / p) : F) else 0 := by
  have hexp : (Polynomial.X ^ p + 1 : Polynomial F) ^ m =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (Nat.choose m k : F) * Polynomial.X ^ (p * k) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm, Polynomial.C_eq_natCast]
  rw [hexp, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hdvd : p ∣ i
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.mul_div_right q hp]
    by_cases hqm : q ≤ m
    · rw [Finset.sum_eq_single q]
      · simp
      · intro k _ hkq
        have hne : p * q ≠ p * k := fun h ↦ hkq (Nat.eq_of_mul_eq_mul_left hp h.symm)
        simp only [hne, ↓reduceIte, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hqm))).elim
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hne : p * q ≠ p * k := fun h ↦ hqm (by
        have := Nat.eq_of_mul_eq_mul_left hp h; omega)
      simp only [hne, ↓reduceIte, mul_zero]
  · simp only [hdvd, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : i ≠ p * k := fun h ↦ hdvd ⟨k, h⟩
    simp only [hne, ↓reduceIte, mul_zero]

/-- Base-$p$ Lucas non-vanishing lemma: if `0 ≤ e < p^r` and `a < p^r` has every base-$p$ digit
`a_k ≤ e_k`, then `(Nat.choose e a : F) ≠ 0` in characteristic `p`. -/
private lemma choose_cast_ne_zero_of_digits_le {p : ℕ} [CharP F p] (hp : p.Prime) :
    ∀ (r e a : ℕ), e < p ^ r →
      (∀ k < r, (a / p ^ k) % p ≤ (e / p ^ k) % p) → a < p ^ r →
      (Nat.choose e a : F) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  intro r
  induction r with
  | zero =>
    intro e a he _ ha
    simp only [pow_zero] at he ha
    have he0 : e = 0 := by omega
    have ha0 : a = 0 := by omega
    subst he0 ha0
    simp
  | succ r ih =>
    intro e a he hdig ha
    have hcoeff : ∀ n k : ℕ, ((Polynomial.X + 1 : Polynomial F) ^ n).coeff k =
        (Nat.choose n k : F) := by
      intro n k
      rw [add_comm, Polynomial.coeff_one_add_X_pow]
    have hpoly : (Polynomial.X + 1 : Polynomial F) ^ e =
        ((Polynomial.X ^ p + 1) ^ (e / p)) * ((Polynomial.X + 1) ^ (e % p)) := by
      have hdiv : e = p * (e / p) + e % p := (Nat.div_add_mod e p).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, add_pow_char]
      simp [one_pow]
    have hcoeff_eq : ((Polynomial.X + 1 : Polynomial F) ^ e).coeff a =
        (Nat.choose (e / p) (a / p) : F) * (Nat.choose (e % p) (a % p) : F) := by
      rw [hpoly, Polynomial.coeff_mul]
      have hmem : (p * (a / p), a % p) ∈ Finset.antidiagonal a :=
        Finset.mem_antidiagonal.mpr (Nat.div_add_mod a p)
      rw [Finset.sum_eq_single (p * (a / p), a % p)]
      · rw [coeff_X_pow_add_one_pow hp.pos]
        simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ hp.pos, hcoeff]
      · intro ⟨i, j⟩ hij hne
        rw [Finset.mem_antidiagonal] at hij
        by_cases hj : e % p < j
        · have hdeg : ((Polynomial.X + 1 : Polynomial F) ^ (e % p)).natDegree ≤ e % p := by
            refine Polynomial.natDegree_pow_le.trans ?_
            have : (Polynomial.X + 1 : Polynomial F).natDegree ≤ 1 :=
              (Polynomial.natDegree_add_le _ _).trans (by simp)
            exact (Nat.mul_le_mul_left _ this).trans (by simp)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hj), mul_zero]
        · have hje : j ≤ e % p := Nat.le_of_not_lt hj
          have hjp : j < p := lt_of_le_of_lt hje (Nat.mod_lt e hp.pos)
          have hdiv_i : ¬ p ∣ i := by
            intro ⟨t, ht⟩
            apply hne
            have hmod : a % p = j := by rw [← hij, ht]; simp [Nat.mod_eq_of_lt hjp]
            have hq : a / p = t := by
              rw [← hij, ht, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hjp, add_zero]
            exact Prod.ext (by rw [hq, ht]) hmod.symm
          rw [coeff_X_pow_add_one_pow hp.pos]
          simp only [hdiv_i, ↓reduceIte, zero_mul]
      · intro hnot; exact (hnot hmem).elim
    rw [← hcoeff e a, hcoeff_eq]
    have h1 : (Nat.choose (e / p) (a / p) : F) ≠ 0 := by
      refine ih (e / p) (a / p) ?_ (fun k hk ↦ ?_) ?_
      · rw [pow_succ'] at he; exact Nat.div_lt_of_lt_mul he
      · have hpk : p ^ (k + 1) = p * p ^ k := pow_succ' p k
        have hdiv1 : e / p / p ^ k = e / p ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, ← hpk]
        have hdiv2 : a / p / p ^ k = a / p ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, ← hpk]
        rw [hdiv1, hdiv2]
        exact hdig (k + 1) (Nat.succ_lt_succ hk)
      · rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
    have h2 : (Nat.choose (e % p) (a % p) : F) ≠ 0 := by
      intro hzero
      have hdvd : p ∣ Nat.choose (e % p) (a % p) := (CharP.cast_eq_zero_iff F p _).mp hzero
      have hle : a % p ≤ e % p := by simpa using hdig 0 (Nat.succ_pos r)
      have hlt : e % p < p := Nat.mod_lt e hp.pos
      have hfac_eq := Nat.choose_mul_factorial_mul_factorial hle
      have hdvd_fac : p ∣ (e % p).factorial := by
        rw [← hfac_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hnot : ∀ n < p, ¬ p ∣ n.factorial := by
        intro n
        induction n with
        | zero =>
          intro _ hd
          have h0 : Nat.factorial 0 = 1 := rfl
          have := hp.two_le
          rw [h0] at hd
          exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        | succ n ihn =>
          intro hn hd
          rcases hp.dvd_mul.mp hd with h1 | h2
          · exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
          · exact ihn (by omega) h2
      exact hnot (e % p) hlt hdvd_fac
    exact mul_ne_zero h1 h2

/-- Greedy subset-sum lemma for base-$p$ digits: given `c, w : ι → ℕ` with `w i ≤ W` and
`d < ∑ i, c i * w i`, there exist `b i ≤ c i` with `d < ∑ i, b i * w i ≤ d + W`. -/
private lemma exists_greedy_subsum {ι : Type*} [Fintype ι]
    (c w : ι → ℕ) {d W : ℕ} (hW : ∀ i, w i ≤ W) (hsum : d < ∑ i : ι, c i * w i) :
    ∃ b : ι → ℕ, (∀ i, b i ≤ c i) ∧ d < ∑ i : ι, b i * w i ∧ ∑ i : ι, b i * w i ≤ d + W := by
  classical
  suffices h : ∀ (S : Finset ι), d < ∑ i ∈ S, c i * w i →
      ∃ b : ι → ℕ, (∀ i ∈ S, b i ≤ c i) ∧ (∀ i ∉ S, b i = 0) ∧
        d < ∑ i ∈ S, b i * w i ∧ ∑ i ∈ S, b i * w i ≤ d + W by
    obtain ⟨b, hbc, -, hgt, hle⟩ := h Finset.univ hsum
    exact ⟨b, fun i ↦ hbc i (Finset.mem_univ i), hgt, hle⟩
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    intro hlt
    rw [Finset.sum_insert hj] at hlt
    by_cases hS : d < ∑ i ∈ S, c i * w i
    · obtain ⟨b, hbc, hb0, hgt, hle⟩ := ih hS
      refine ⟨b, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · rw [hb0 i hj]; exact Nat.zero_le _
        · exact hbc i hiS
      · exact hb0 i (fun hiS ↦ hi (Finset.mem_insert_of_mem hiS))
      · rw [Finset.sum_insert hj, hb0 j hj, zero_mul, zero_add]; exact hgt
      · rw [Finset.sum_insert hj, hb0 j hj, zero_mul, zero_add]; exact hle
    · have hSle : ∑ i ∈ S, c i * w i ≤ d := Nat.le_of_not_lt hS
      have hwpos : 0 < w j := by
        by_contra! hw0
        have : w j = 0 := by omega
        rw [this, mul_zero, zero_add] at hlt
        omega
      let rem := d - ∑ i ∈ S, c i * w i
      let k := rem / w j + 1
      have hk_gt : rem < k * w j := by
        dsimp only [k]
        rw [add_mul, one_mul]
        have := Nat.div_add_mod rem (w j)
        have hmod := Nat.mod_lt rem hwpos
        have hcomm : rem / w j * w j = w j * (rem / w j) := mul_comm _ _
        omega
      have hk_le_rem : k * w j ≤ rem + w j := by
        dsimp only [k]
        rw [add_mul, one_mul]
        have := Nat.div_mul_le_self rem (w j)
        omega
      have hk_le_c : k ≤ c j := by
        by_contra! hgt_c
        have : c j * w j ≤ (k - 1) * w j := Nat.mul_le_mul_right _ (by omega)
        have hkm1 : (k - 1) * w j = (rem / w j) * w j := by simp [k]
        have hle_rem : (rem / w j) * w j ≤ rem := Nat.div_mul_le_self rem (w j)
        omega
      let b : ι → ℕ := fun i ↦ if i = j then k else if i ∈ S then c i else 0
      have hsumS : ∑ i ∈ S, b i * w i = ∑ i ∈ S, c i * w i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [b, hij, hi]
      refine ⟨b, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hiS
        · simp [b, hk_le_c]
        · have hij : i ≠ j := fun h ↦ hj (h ▸ hiS)
          simp [b, hij, hiS]
      · have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j S)
        have hiS : i ∉ S := fun h ↦ hi (Finset.mem_insert_of_mem h)
        simp [b, hij, hiS]
      · rw [Finset.sum_insert hj, hsumS]; simp only [b, ↓reduceIte]; omega
      · rw [Finset.sum_insert hj, hsumS]; simp only [b, ↓reduceIte]
        have hwj : w j ≤ W := hW j
        omega

private lemma equivFunOnFinite_symm_eval {α : Type} [Finite α] (f : α → ℕ) (x : α) :
    (Finsupp.equivFunOnFinite.symm f) x = f x :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) x

/-- **Frobenius-greedy line-to-global degree theorem**: over *any* finite field `F` of size `q` and
characteristic `p` with `d < q - q / p` (in particular whenever `2 * d < q`), if
`g : (Fin m → F) → F` restricts to a univariate polynomial of degree `≤ d` on every affine line
`t ↦ x + t • h`, then `g ∈ Cslib.Code.reedMuller F m d`. -/
theorem mem_reedMuller_of_restrict_lines [Fintype F] {m d : ℕ} {g : (Fin m → F) → F}
    (hd : d < Fintype.card F - Fintype.card F / ringChar F)
    (hlines : ∀ x h : Fin m → F, ∃ u : Polynomial F, u.natDegree ≤ d ∧
      ∀ t : F, g (x + t • h) = u.eval t) :
    g ∈ Cslib.Code.reedMuller F m d := by
  classical
  set q := Fintype.card F
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  obtain ⟨r, -, hqr⟩ := FiniteField.card F p
  have hqr' : q = p ^ r.val := by simpa [q, Nat.card_eq_fintype_card] using hqr
  have hr1 : 1 ≤ r.val := r.pos
  have hqdivp : q / p = p ^ (r.val - 1) := by
    have hr_eq : r.val = (r.val - 1) + 1 := by omega
    conv_lhs => rw [hqr', hr_eq, pow_succ, Nat.mul_div_cancel _ hp.pos]
  obtain ⟨P, hPred, hPeval⟩ := exists_reduced_mvPolynomial g
  rw [Cslib.Code.mem_reedMuller]
  refine ⟨P, ?_, funext hPeval⟩
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro e he
  by_contra! hgt
  let c : Fin m × Fin r.val → ℕ := fun jk ↦ (e jk.1 / p ^ jk.2.1) % p
  let w : Fin m × Fin r.val → ℕ := fun jk ↦ p ^ jk.2.1
  have hW : ∀ jk : Fin m × Fin r.val, w jk ≤ q / p := fun jk ↦ by
    rw [hqdivp]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  have hdecomp : ∀ j : Fin m, e j = ∑ k : Fin r.val, c (j, k) * w (j, k) := fun j ↦ by
    have hej : e j < p ^ r.val := hqr' ▸ hPred e he j
    have hrec : ∀ s n : ℕ, n < p ^ s →
        n = ∑ k : Fin s, ((n / p ^ k.1) % p) * p ^ k.1 := by
      intro s
      induction s with
      | zero => intro n hn; simp at hn ⊢; omega
      | succ s ih =>
        intro n hn
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
        have hlt : n / p < p ^ s := by rw [pow_succ'] at hn; exact Nat.div_lt_of_lt_mul hn
        have hstep := ih (n / p) hlt
        have hsum_eq : ∑ k : Fin s, (n / p ^ (k.1 + 1) % p) * p ^ (k.1 + 1) =
            p * ∑ k : Fin s, (n / p / p ^ k.1 % p) * p ^ k.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          ring
        rw [hsum_eq, ← hstep, add_comm]
        exact (Nat.div_add_mod n p).symm
    exact hrec r.val (e j) hej
  have hsum_e : ∑ jk : Fin m × Fin r.val, c jk * w jk = e.sum fun _ k ↦ k := by
    rw [Fintype.sum_prod_type]
    have h1 : ∑ j : Fin m, ∑ k : Fin r.val, c (j, k) * w (j, k) = ∑ j : Fin m, e j :=
      Finset.sum_congr rfl fun j _ ↦ (hdecomp j).symm
    rw [h1, Finsupp.sum_fintype]
    simp
  have hgt' : d < ∑ jk : Fin m × Fin r.val, c jk * w jk := by omega
  obtain ⟨b, hbc, hgt_b, hle_b⟩ := exists_greedy_subsum c w hW hgt'
  let a : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ ∑ k : Fin r.val, b (j, k) * w (j, k)
  have ha_le : ∀ j, a j ≤ e j := fun j ↦ by
    dsimp only [a]
    rw [equivFunOnFinite_symm_eval, hdecomp j]
    exact Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul_right _ (hbc (j, k))
  have ha_sum : ∑ j : Fin m, a j = ∑ jk : Fin m × Fin r.val, b jk * w jk := by
    dsimp only [a]
    simp_rw [equivFunOnFinite_symm_eval]
    rw [Fintype.sum_prod_type]
  set A := ∑ j : Fin m, a j
  have hA_gt : d < A := by omega
  have hA_lt : A < q := by omega
  have hA_pos : 0 < A := by omega
  have ha_digits : ∀ j : Fin m, ∀ k < r.val, (a j / p ^ k) % p ≤ (e j / p ^ k) % p := by
    intro j k hk
    have hblt : ∀ l : Fin r.val, b (j, l) < p := fun l ↦
      lt_of_le_of_lt (hbc (j, l)) (Nat.mod_lt _ hp.pos)
    have hdig_rec : ∀ (s : ℕ) (f : Fin s → ℕ), (∀ l, f l < p) → ∀ t (ht : t < s),
        ((∑ l : Fin s, f l * p ^ l.1) / p ^ t) % p = f ⟨t, ht⟩ := by
      intro s
      induction s with
      | zero => intro _ _ t ht; omega
      | succ s ih =>
        intro f hf t ht
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        have htail : ∑ l : Fin s, f l.succ * p ^ (l.1 + 1) =
            p * ∑ l : Fin s, f l.succ * p ^ l.1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ by rw [pow_succ']; ring
        rw [htail]
        cases t with
        | zero =>
          simp only [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
          rfl
        | succ t =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (hf 0), zero_add]
          exact ih (fun l ↦ f l.succ) (fun l ↦ hf l.succ) t (Nat.lt_of_succ_lt_succ ht)
    have heq_b : (a j / p ^ k) % p = b (j, ⟨k, hk⟩) := by
      dsimp only [a, w]
      rw [equivFunOnFinite_symm_eval]
      exact hdig_rec r.val (fun l ↦ b (j, l)) hblt k hk
    rw [heq_b]
    exact hbc (j, ⟨k, hk⟩)
  let redExp : ℕ → ℕ := fun N ↦ if N = 0 then 0 else 1 + (N - 1) % (q - 1)
  have hredExp_lt : ∀ N, redExp N < q := fun N ↦ by
    dsimp only [redExp]
    split_ifs with h0
    · exact Fintype.card_pos
    · have hq1 : 0 < q - 1 := by have := Fintype.one_lt_card (α := F); omega
      have := Nat.mod_lt (N - 1) hq1
      omega
  have hredExp_eval : ∀ (t : F) (N : ℕ), t ^ N = t ^ (redExp N) := fun t N ↦ by
    dsimp only [redExp]
    split_ifs with h0
    · subst h0; rfl
    · by_cases ht : t = 0
      · subst ht; rw [zero_pow h0, zero_pow (by omega)]
      · have hdiv : N - 1 = (q - 1) * ((N - 1) / (q - 1)) + (N - 1) % (q - 1) :=
          (Nat.div_add_mod (N - 1) (q - 1)).symm
        calc
          t ^ N = t ^ (1 + (N - 1)) := by congr 1; omega
          _ = t * t ^ (N - 1) := by rw [pow_add, pow_one]
          _ = t * (t ^ (q - 1)) ^ ((N - 1) / (q - 1)) * t ^ ((N - 1) % (q - 1)) := by
                conv_lhs => rw [hdiv, pow_add, pow_mul]
                rw [mul_assoc]
          _ = t * 1 ^ ((N - 1) / (q - 1)) * t ^ ((N - 1) % (q - 1)) := by
                rw [FiniteField.pow_card_sub_one_eq_one t ht]
          _ = t ^ (1 + (N - 1) % (q - 1)) := by rw [one_pow, mul_one, pow_add, pow_one]
  let monoProd : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) → MvPolynomial (Fin m ⊕ Fin m) F :=
    fun s a' ↦
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (Sum.elim (fun j ↦ s j - a' j) (fun j ↦ a' j)))
        (P.coeff s * ∏ j : Fin m, (Nat.choose (s j) (a' j) : F))
  let subExps : (Fin m →₀ ℕ) → Finset (Fin m →₀ ℕ) := fun s ↦
    (Fintype.piFinset fun j : Fin m ↦ Finset.range (s j + 1)).image
      Finsupp.equivFunOnFinite.symm
  let Q : ℕ → MvPolynomial (Fin m ⊕ Fin m) F := fun k ↦
    ∑ s ∈ P.support, ∑ a' ∈ (subExps s).filter (fun a' ↦ redExp (∑ j : Fin m, a' j) = k),
      monoProd s a'
  have hQ_eval : ∀ (x h : Fin m → F) (t : F),
      (∑ k ∈ Finset.range q, MvPolynomial.eval (Sum.elim x h) (Q k) * t ^ k) =
        g (x + t • h) := by
    intro x h t
    rw [← hPeval, MvPolynomial.eval_eq']
    have hlhs : (∑ k ∈ Finset.range q, MvPolynomial.eval (Sum.elim x h) (Q k) * t ^ k) =
        ∑ s ∈ P.support, ∑ a' ∈ subExps s,
          MvPolynomial.eval (Sum.elim x h) (monoProd s a') * t ^ (∑ j : Fin m, a' j) := by
      simp_rw [Q, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hpart : ∀ k ∈ Finset.range q,
          (∑ a' ∈ (subExps s).filter (fun a' ↦ redExp (∑ j : Fin m, a' j) = k),
              MvPolynomial.eval (Sum.elim x h) (monoProd s a') * t ^ k) =
          ∑ a' ∈ (subExps s).filter (fun a' ↦ redExp (∑ j : Fin m, a' j) = k),
              MvPolynomial.eval (Sum.elim x h) (monoProd s a') * t ^ (∑ j : Fin m, a' j) := by
        intro k _
        refine Finset.sum_congr rfl fun a' ha' ↦ ?_
        have hk := (Finset.mem_filter.mp ha').2
        rw [← hk, ← hredExp_eval t]
      rw [Finset.sum_congr rfl hpart]
      exact Finset.sum_fiberwise_of_maps_to
        (s := subExps s) (t := Finset.range q)
        (g := fun a' ↦ redExp (∑ j : Fin m, a' j))
        (fun a' _ ↦ Finset.mem_range.mpr (hredExp_lt _))
        (fun a' ↦ MvPolynomial.eval (Sum.elim x h) (monoProd s a') * t ^ (∑ j : Fin m, a' j))
    rw [hlhs]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hprod_expand :
        P.coeff s * (∏ j : Fin m, (x j + t * h j) ^ (s j)) =
          ∑ a' ∈ subExps s,
            MvPolynomial.eval (Sum.elim x h) (monoProd s a') * t ^ (∑ j : Fin m, a' j) := by
      have hbinom : ∀ j : Fin m, (x j + t * h j) ^ (s j) =
          ∑ k ∈ Finset.range (s j + 1),
            (Nat.choose (s j) k : F) * x j ^ (s j - k) * h j ^ k * t ^ k := fun j ↦ by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow]; ring
      simp_rw [hbinom, Finset.prod_sum, Finset.mul_sum]
      rw [Finset.sum_image (by
        intro u _ v _ huv; exact Finsupp.equivFunOnFinite.symm.injective huv)]
      refine Finset.sum_bij (fun g _ j ↦ g j (Finset.mem_univ j))
        (fun g hg ↦ Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_pi.mp hg j (Finset.mem_univ j))
        (fun g₁ _ g₂ _ hEq ↦ by ext j _; exact congrFun hEq j)
        (fun u hu ↦ ⟨fun j _ ↦ u j,
          Finset.mem_pi.mpr fun j _ ↦ Fintype.mem_piFinset.mp hu j, rfl⟩)
        (fun g _ ↦ ?_)
      simp only [monoProd, MvPolynomial.eval_monomial]
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]
      simp only [equivFunOnFinite_symm_eval, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.prod_attach (Finset.univ : Finset (Fin m)) (fun j ↦
          (Nat.choose (s j) (g j (Finset.mem_univ j)) : F) *
            x j ^ (s j - g j (Finset.mem_univ j)) *
            h j ^ (g j (Finset.mem_univ j)) * t ^ (g j (Finset.mem_univ j))),
        Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      ring
    rw [← hprod_expand]
    rfl
  have hQA_eval_zero : ∀ (x h : Fin m → F), MvPolynomial.eval (Sum.elim x h) (Q A) = 0 := by
    intro x h
    obtain ⟨u, hu_deg, hu_eval⟩ := hlines x h
    let v : Polynomial F := ∑ k ∈ Finset.range q,
      Polynomial.C (MvPolynomial.eval (Sum.elim x h) (Q k)) * Polynomial.X ^ k
    have hv_deg : v.natDegree < q := by
      have hqpos : 0 < q := Fintype.card_pos
      have hle : v.natDegree ≤ q - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le k).trans (by omega))
      omega
    have hvu : v = u := by
      by_contra hne
      have hsub : v - u ≠ 0 := sub_ne_zero.mpr hne
      have hsub_deg : (v - u).natDegree < q :=
        lt_of_le_of_lt (Polynomial.natDegree_sub_le v u)
          (max_lt hv_deg (lt_of_le_of_lt hu_deg (lt_trans hA_gt hA_lt)))
      have hall_roots : (Finset.univ : Finset F) ⊆ (v - u).roots.toFinset := by
        intro t _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot,
          Polynomial.eval_sub, sub_eq_zero]
        have hv_ev : v.eval t = g (x + t • h) := by
          dsimp only [v]
          rw [← Polynomial.coe_evalRingHom, map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          exact hQ_eval x h t
        rw [hv_ev, hu_eval t]
      have hcard : q ≤ (v - u).roots.card := by
        calc
          q = (Finset.univ : Finset F).card := (Finset.card_univ).symm
          _ ≤ (v - u).roots.toFinset.card := Finset.card_le_card hall_roots
          _ ≤ (v - u).roots.card := Multiset.toFinset_card_le _
      have hle := Polynomial.card_roots' (v - u)
      omega
    have hcoeff_v : v.coeff A = MvPolynomial.eval (Sum.elim x h) (Q A) := by
      dsimp only [v]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single A]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hA_lt)).elim
    have hcoeff_u : u.coeff A = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hu_deg hA_gt)
    rw [← hcoeff_v, hvu, hcoeff_u]
  have hQA_red : ∀ i : Fin m ⊕ Fin m, (Q A).degreeOf i < q := by
    intro i
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le i _ _) ?_
    rw [Finset.sup_lt_iff (Fintype.card_pos (α := F))]
    intro s hs
    refine lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le i _ _) ?_
    rw [Finset.sup_lt_iff (Fintype.card_pos (α := F))]
    intro a' ha'
    have ha'_mem := (Finset.mem_filter.mp ha').1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha'_mem
    have hule : ∀ j, u j ≤ s j := fun j ↦ by
      have := (Fintype.mem_piFinset.mp hu) j
      rw [Finset.mem_range] at this; omega
    have hdeg_mono : (monoProd s (Finsupp.equivFunOnFinite.symm u)).degreeOf i ≤
        (Sum.elim (fun j ↦ s j - u j) (fun j ↦ u j)) i := by
      dsimp only [monoProd]
      rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
      intro d hd
      have hmem := MvPolynomial.support_monomial_subset hd
      rw [Finset.mem_singleton] at hmem
      subst hmem
      rw [equivFunOnFinite_symm_eval]
      cases i with
      | inl j => simp only [Sum.elim_inl, equivFunOnFinite_symm_eval]; exact le_rfl
      | inr j => simp only [Sum.elim_inr, equivFunOnFinite_symm_eval]; exact le_rfl
    refine lt_of_le_of_lt hdeg_mono ?_
    cases i with
    | inl j => exact lt_of_le_of_lt (Nat.sub_le (s j) (u j)) (hPred s hs j)
    | inr j => exact lt_of_le_of_lt (hule j) (hPred s hs j)
  have hQA_zero : Q A = 0 := by
    refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (Q A) (fun _ ↦ Finset.univ)
      (fun i ↦ by simpa [Finset.card_univ] using hQA_red i) ?_
    intro z _
    have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
      ext i; cases i <;> rfl
    rw [hz]
    exact hQA_eval_zero (z ∘ Sum.inl) (z ∘ Sum.inr)
  let target : (Fin m ⊕ Fin m) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Sum.elim (fun j ↦ e j - a j) (fun j ↦ a j))
  have htarget_coeff : (Q A).coeff target =
      P.coeff e * ∏ j : Fin m, (Nat.choose (e j) (a j) : F) := by
    simp only [Q, MvPolynomial.coeff_sum]
    have ha_mem : a ∈ (subExps e).filter (fun a' ↦ redExp (∑ j : Fin m, a' j) = A) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨fun j ↦ a j, Fintype.mem_piFinset.mpr fun j ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (ha_le j)),
          by ext j; rw [equivFunOnFinite_symm_eval]⟩, ?_⟩
      change redExp A = A
      dsimp only [redExp]
      simp only [Nat.ne_of_gt hA_pos, ↓reduceIte, Nat.mod_eq_of_lt (by omega : A - 1 < q - 1)]
      omega
    rw [Finset.sum_eq_single e]
    · rw [Finset.sum_eq_single a]
      · dsimp only [monoProd, target]
        rw [MvPolynomial.coeff_monomial]
        simp
      · intro a' ha' hne
        simp only [monoProd, MvPolynomial.coeff_monomial]
        have hne' : Finsupp.equivFunOnFinite.symm
            (Sum.elim (fun j ↦ e j - a' j) (fun j ↦ a' j)) ≠ target := by
          intro heq
          apply hne
          ext j
          have := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ ↦ f (Sum.inr j)) heq
          dsimp only [target] at this
          rw [equivFunOnFinite_symm_eval, equivFunOnFinite_symm_eval] at this
          exact this
        simp only [hne', ↓reduceIte]
      · intro hnot; exact (hnot ha_mem).elim
    · intro s _ hse
      refine Finset.sum_eq_zero fun a' ha' ↦ ?_
      have ha'_mem := (Finset.mem_filter.mp ha').1
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha'_mem
      have hule : ∀ j, u j ≤ s j := fun j ↦ by
        have := (Fintype.mem_piFinset.mp hu) j
        rw [Finset.mem_range] at this; omega
      simp only [monoProd, MvPolynomial.coeff_monomial]
      have hne' : Finsupp.equivFunOnFinite.symm
          (Sum.elim (fun j ↦ s j - (Finsupp.equivFunOnFinite.symm u) j)
            (fun j ↦ (Finsupp.equivFunOnFinite.symm u) j)) ≠ target := by
        intro heq
        apply hse
        ext j
        have h1 := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ ↦ f (Sum.inl j)) heq
        have h2 := congrArg (fun f : (Fin m ⊕ Fin m) →₀ ℕ ↦ f (Sum.inr j)) heq
        dsimp only [target] at h1 h2
        rw [equivFunOnFinite_symm_eval, equivFunOnFinite_symm_eval] at h1 h2
        simp only [Sum.elim_inl, Sum.elim_inr, equivFunOnFinite_symm_eval] at h1 h2
        have := hule j
        have := ha_le j
        omega
      simp only [hne', ↓reduceIte]
    · intro hnot; exact (hnot he).elim
  rw [hQA_zero] at htarget_coeff
  change (0 : F) = _ at htarget_coeff
  have hPe_ne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  have hchoose_ne : (∏ j : Fin m, (Nat.choose (e j) (a j) : F)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hej : e j < p ^ r.val := hqr' ▸ hPred e he j
    exact choose_cast_ne_zero_of_digits_le hp r.val (e j) (a j) hej (ha_digits j)
      (lt_of_le_of_lt (ha_le j) hej)
  exact mul_ne_zero hPe_ne hchoose_ne htarget_coeff.symm

end ReducedAndLucas

end CslibFrontier.Computability.PCP.LowDegreeTest
