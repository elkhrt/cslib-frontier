module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Pocklington's Deterministic Square-Root Algorithm for Primes `p ≡ 5 (mod 8)`

This module implements Pocklington's closed-form deterministic modular square-root algorithm for
primes `p = 8m + 5`, proves its arithmetic correctness for every quadratic residue `a` modulo `p`,
and certifies polynomial-time computability on binary-encoded natural numbers.

## Main definitions

* `CslibFrontier.Computability.Complexity.PocklingtonSqrt.pocklingtonSqrtMod`: deterministic
  closed-form square-root formula for primes `p ≡ 5 (mod 8)`.

## Main results

* `CslibFrontier.Computability.Complexity.PocklingtonSqrt.pocklingtonSqrtMod_sq`: correctness for
  every prime `p ≡ 5 (mod 8)` and quadratic residue `a` in `ZMod p`.
* `CslibFrontier.Computability.Complexity.PocklingtonSqrt.computableInPolyTime_pocklingtonSqrtMod`:
  polynomial-time computability on `(encNat, encNat)`.
-/

public section

open Cslib Turing.MultiTapeTM

namespace CslibFrontier.Computability.Complexity.PocklingtonSqrt

/-- Pocklington's deterministic square-root algorithm for primes `p = 8m + 5`: given `p` and `a`,
computes a square root of `a` modulo `p`. -/
def pocklingtonSqrtMod (p a : ℕ) : ℕ :=
  let m := (p - 5) / 8
  if powMod p a (2 * m + 1) = 1 % p then
    powMod p a (m + 1)
  else
    let y := powMod p (4 * a) (m + 1)
    if y % 2 = 0 then y / 2 else (p + y) / 2

/-- Correctness of Pocklington's algorithm: for every prime `p ≡ 5 (mod 8)` and every `a : ℕ`
that is a quadratic residue modulo `p`, `(pocklingtonSqrtMod p a : ZMod p) ^ 2 = a`. -/
theorem pocklingtonSqrtMod_sq {p a : ℕ} (hp : p.Prime) (hp8 : p % 8 = 5)
    (hsq : IsSquare (a : ZMod p)) :
    ((pocklingtonSqrtMod p a : ℕ) : ZMod p) ^ 2 = (a : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hp_eq : p = 8 * ((p - 5) / 8) + 5 := by omega
  set m := (p - 5) / 8
  have hp_odd : p ≠ 2 := by omega
  by_cases ha0 : (a : ZMod p) = 0
  · have hpow0 : ∀ e : ℕ, 0 < e → ((powMod p a e : ℕ) : ZMod p) = 0 := by
      intro e he
      rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ha0, zero_pow he.ne']
    have hpow40 : ((powMod p (4 * a) (m + 1) : ℕ) : ZMod p) = 0 := by
      rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_mul, ha0, mul_zero,
        zero_pow (Nat.succ_ne_zero m)]
    have hy0 : powMod p (4 * a) (m + 1) = 0 := by
      have hlt : powMod p (4 * a) (m + 1) < p := by
        rw [powMod_of_ne_zero hp_ne]; exact Nat.mod_lt _ hp_pos
      have hdvd : p ∣ powMod p (4 * a) (m + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hpow40
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
    unfold pocklingtonSqrtMod
    dsimp only
    split_ifs with h1 h2
    · rw [hpow0 (m + 1) (Nat.succ_pos m), zero_pow (by omega), ha0]
    · rw [hy0]; simp [ha0]
    · rw [hy0] at h2; simp at h2
  · rcases hsq with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact ha0 hr
    have hfermat : (a : ZMod p) ^ (4 * m + 2) = 1 := by
      have hsq_r : (a : ZMod p) = r ^ 2 := by rw [hr, sq]
      rw [hsq_r, ← pow_mul, show 2 * (4 * m + 2) = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hr_ne
    have hsq_one : ((a : ZMod p) ^ (2 * m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, show (2 * m + 1) * 2 = 4 * m + 2 by omega, hfermat]
    unfold pocklingtonSqrtMod
    dsimp only
    split_ifs with h1 h2
    · have ha1 : (a : ZMod p) ^ (2 * m + 1) = 1 := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h1
        rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow,
          Nat.cast_one] at hcast
        exact hcast
      rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul,
        show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ, ha1, one_mul]
    · have ha_neg : (a : ZMod p) ^ (2 * m + 1) = -1 := by
        rcases sq_eq_one_iff.mp hsq_one with hpos1 | hneg1
        · exfalso; apply h1
          have hlt1 : powMod p a (2 * m + 1) < p := by
            rw [powMod_of_ne_zero hp_ne]; exact Nat.mod_lt _ hp_pos
          have hlt2 : 1 % p < p := Nat.mod_lt 1 hp_pos
          have heqZ : ((powMod p a (2 * m + 1) : ℕ) : ZMod p) = ((1 % p : ℕ) : ZMod p) := by
            rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, hpos1,
              Nat.cast_one]
          exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp heqZ) hlt1 hlt2
        · exact hneg1
      have h2_nr : (2 : ZMod p) ^ (4 * m + 2) = -1 := by
        have hnsq : ¬ IsSquare (2 : ZMod p) := by
          rw [ZMod.exists_sq_eq_two_iff hp_odd]; omega
        have heuler := legendreSym.eq_pow p (2 : ℤ)
        have hleg : legendreSym p 2 = -1 := by
          have hne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have h20 : (2 : ZMod p) = 0 := by simpa using h0
            exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              ((ZMod.natCast_eq_zero_iff 2 p).mp h20))
          rcases legendreSym.eq_one_or_neg_one p hne0 with hleg1 | hlegm1
          · exact absurd (by simpa using (legendreSym.eq_one_iff p hne0).mp hleg1) hnsq
          · exact hlegm1
        rw [hleg] at heuler
        simpa [show p / 2 = 4 * m + 2 by omega] using heuler.symm
      have h4_neg : (4 : ZMod p) ^ (2 * m + 1) = -1 := by
        rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (2 * m + 1) = 4 * m + 2 by omega, h2_nr]
      set y := powMod p (4 * a) (m + 1)
      have hy_sq : (y : ZMod p) ^ 2 = 4 * (a : ZMod p) := by
        dsimp only [y]
        rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul,
          show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
          mul_pow, h4_neg, ha_neg, neg_one_mul, neg_neg, one_mul]
      have h2mul : (2 : ZMod p) * ((y / 2 : ℕ) : ZMod p) = (y : ZMod p) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0; exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
      have h4eq : (4 : ZMod p) * (((y / 2 : ℕ) : ZMod p) ^ 2) = 4 * (a : ZMod p) := by
        calc (4 : ZMod p) * (((y / 2 : ℕ) : ZMod p) ^ 2)
            = ((2 : ZMod p) * ((y / 2 : ℕ) : ZMod p)) ^ 2 := by ring
          _ = (y : ZMod p) ^ 2 := by rw [h2mul]
          _ = 4 * (a : ZMod p) := hy_sq
      have h4ne : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      exact mul_left_cancel₀ h4ne h4eq
    · have ha_neg : (a : ZMod p) ^ (2 * m + 1) = -1 := by
        rcases sq_eq_one_iff.mp hsq_one with hpos1 | hneg1
        · exfalso; apply h1
          have hlt1 : powMod p a (2 * m + 1) < p := by
            rw [powMod_of_ne_zero hp_ne]; exact Nat.mod_lt _ hp_pos
          have hlt2 : 1 % p < p := Nat.mod_lt 1 hp_pos
          have heqZ : ((powMod p a (2 * m + 1) : ℕ) : ZMod p) = ((1 % p : ℕ) : ZMod p) := by
            rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, hpos1,
              Nat.cast_one]
          exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp heqZ) hlt1 hlt2
        · exact hneg1
      have h2_nr : (2 : ZMod p) ^ (4 * m + 2) = -1 := by
        have hnsq : ¬ IsSquare (2 : ZMod p) := by
          rw [ZMod.exists_sq_eq_two_iff hp_odd]; omega
        have heuler := legendreSym.eq_pow p (2 : ℤ)
        have hleg : legendreSym p 2 = -1 := by
          have hne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
            intro h0
            have h20 : (2 : ZMod p) = 0 := by simpa using h0
            exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
              ((ZMod.natCast_eq_zero_iff 2 p).mp h20))
          rcases legendreSym.eq_one_or_neg_one p hne0 with hleg1 | hlegm1
          · exact absurd (by simpa using (legendreSym.eq_one_iff p hne0).mp hleg1) hnsq
          · exact hlegm1
        rw [hleg] at heuler
        simpa [show p / 2 = 4 * m + 2 by omega] using heuler.symm
      have h4_neg : (4 : ZMod p) ^ (2 * m + 1) = -1 := by
        rw [show (4 : ZMod p) = 2 ^ 2 by norm_num, ← pow_mul,
          show 2 * (2 * m + 1) = 4 * m + 2 by omega, h2_nr]
      set y := powMod p (4 * a) (m + 1)
      have hy_sq : (y : ZMod p) ^ 2 = 4 * (a : ZMod p) := by
        dsimp only [y]
        rw [powMod_of_ne_zero hp_ne, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul,
          show (m + 1) * 2 = (2 * m + 1) + 1 by omega, pow_succ, Nat.cast_mul, Nat.cast_ofNat,
          mul_pow, h4_neg, ha_neg, neg_one_mul, neg_neg, one_mul]
      have hpy_even : 2 ∣ p + y := by omega
      have h2mul : (2 : ZMod p) * (((p + y) / 2 : ℕ) : ZMod p) = (y : ZMod p) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul, Nat.mul_div_cancel' hpy_even, Nat.cast_add,
          ZMod.natCast_self, zero_add]
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0; exact hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
      have h4eq : (4 : ZMod p) * ((((p + y) / 2 : ℕ) : ZMod p) ^ 2) = 4 * (a : ZMod p) := by
        calc (4 : ZMod p) * ((((p + y) / 2 : ℕ) : ZMod p) ^ 2)
            = ((2 : ZMod p) * (((p + y) / 2 : ℕ) : ZMod p)) ^ 2 := by ring
          _ = (y : ZMod p) ^ 2 := by rw [h2mul]
          _ = 4 * (a : ZMod p) := hy_sq
      have h4ne : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2ne h2ne
      exact mul_left_cancel₀ h4ne h4eq

/-- `pocklingtonSqrtMod` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_pocklingtonSqrtMod :
    ComputableInPolyTime (fun x : ℕ × ℕ => pocklingtonSqrtMod x.1 x.2)
      (encPair encNat encNat) encNat := by
  let enc := encPair encNat encNat
  have hp : ComputableInPolyTime (fun x : ℕ × ℕ => x.1) enc encNat := by fun_prop
  have ha : ComputableInPolyTime (fun x : ℕ × ℕ => x.2) enc encNat := by fun_prop
  have hm : ComputableInPolyTime (fun x : ℕ × ℕ => (x.1 - 5) / 8) enc encNat :=
    ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_sub' hp (.const 5)) (.const 8)
  have hm1 : ComputableInPolyTime (fun x : ℕ × ℕ => (x.1 - 5) / 8 + 1) enc encNat :=
    ComputableInPolyTime.binary_add' hm (.const 1)
  have h2m1 : ComputableInPolyTime (fun x : ℕ × ℕ => 2 * ((x.1 - 5) / 8) + 1) enc encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_mul' (.const 2) hm) (.const 1)
  have hpow1 := computableInPolyTime_powMod hp ha h2m1
  have hpow2 := computableInPolyTime_powMod hp ha hm1
  have hy := computableInPolyTime_powMod hp (ComputableInPolyTime.binary_mul' (.const 4) ha) hm1
  unfold pocklingtonSqrtMod
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_eq' hpow1 (ComputableInPolyTime.binary_mod' (.const 1) hp))
    hpow2
    (ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' hy (.const 2)) (.const 0))
      (ComputableInPolyTime.binary_div' hy (.const 2))
      (ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_add' hp hy) (.const 2)))

end CslibFrontier.Computability.Complexity.PocklingtonSqrt

end
