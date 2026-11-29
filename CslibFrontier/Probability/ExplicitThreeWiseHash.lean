module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Finset.Density
public import CslibFrontier.Probability.KWiseIndependent
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Polynomial-Time `3`-Wise Independent Hashing Over `GF(2^{2 · 3^r})`

Constructs an explicit family of `3`-wise independent hash functions with power-of-two seed and
range sizes `{0, 1}^{3 d} → {0, 1}^ℓ → {0, 1}^k` (`ℓ, k ≤ d = 2 · 3^r`), based on quadratic
polynomials `a x^2 + b x + c` over the finite field `𝔽₂[X] / (X^{2 · 3^r} + X^{3^r} + 1)`, together
with polynomial-time computability certificates.

## Main definitions

* `CslibFrontier.Probability.gfPoly`: the trinomial `X^(2 * 3^r) + X^(3^r) + 1 ∈ (ZMod 2)[X]`.
* `CslibFrontier.Probability.gfHalfDeg`: smallest `3^r` with `ℓ ≤ 2 * 3^r`.
* `CslibFrontier.Probability.gfHash3Bits`: concrete bit-list implementation of `a x^2 + b x + c`
  truncated to `k` bits.
* `CslibFrontier.Probability.gfHash3`: typed hash family `(Fin (6 * 3^r) → Bool) → (Fin ℓ → Bool)
  → (Fin k → Bool)`.

## Main results

* `CslibFrontier.Probability.irreducible_gfPoly`: `X^(2 * 3^r) + X^(3^r) + 1` is irreducible over
  `ZMod 2` for all `r : ℕ`.
* `CslibFrontier.Probability.isKWiseIndependentHash_gfHash3`: `gfHash3 r ℓ k` is `3`-wise
  independent whenever `ℓ ≤ 2 * 3^r` and `k ≤ 2 * 3^r`.
* `CslibFrontier.Probability.computableInPolyTime_gfHash3Bits`: polynomial-time computability of
  `gfHash3Bits`.
-/

public section

namespace CslibFrontier.Probability

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Polynomial Finset
open scoped BigOperators

/-! ### Part 1: Irreducibility of `X^(2 * 3^r) + X^(3^r) + 1` over `𝔽₂` -/

/-- The trinomial `Φ_{3^(r+1)}(X) = X^(2 * 3^r) + X^(3^r) + 1` over `ZMod 2`. -/
@[expose] noncomputable def gfPoly (r : ℕ) : Polynomial (ZMod 2) :=
  X ^ (2 * 3 ^ r) + X ^ (3 ^ r) + 1

private theorem gfPoly_monic (r : ℕ) : (gfPoly r).Monic := by
  have h1 : 0 < 3 ^ r := Nat.pow_pos (by norm_num)
  have hlt1 : (X ^ (3 ^ r) : Polynomial (ZMod 2)).degree <
      (X ^ (2 * 3 ^ r) : Polynomial (ZMod 2)).degree := by
    rw [degree_X_pow, degree_X_pow]; exact_mod_cast (by omega : 3 ^ r < 2 * 3 ^ r)
  have hm1 : (X ^ (2 * 3 ^ r) + X ^ (3 ^ r) : Polynomial (ZMod 2)).Monic :=
    (monic_X_pow (2 * 3 ^ r)).add_of_left hlt1
  have hd1 : (X ^ (2 * 3 ^ r) + X ^ (3 ^ r) : Polynomial (ZMod 2)).degree =
      ((2 * 3 ^ r : ℕ) : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt hlt1, degree_X_pow]
  have hlt2 : (1 : Polynomial (ZMod 2)).degree <
      (X ^ (2 * 3 ^ r) + X ^ (3 ^ r) : Polynomial (ZMod 2)).degree := by
    rw [degree_one, hd1]; exact_mod_cast (by omega : 0 < 2 * 3 ^ r)
  exact hm1.add_of_left hlt2

private theorem gfPoly_natDegree (r : ℕ) : (gfPoly r).natDegree = 2 * 3 ^ r := by
  have h1 : 0 < 3 ^ r := Nat.pow_pos (by norm_num)
  have hlt1 : (X ^ (3 ^ r) : Polynomial (ZMod 2)).natDegree <
      (X ^ (2 * 3 ^ r) : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_X_pow, natDegree_X_pow]; omega
  have hd1 : (X ^ (2 * 3 ^ r) + X ^ (3 ^ r) : Polynomial (ZMod 2)).natDegree = 2 * 3 ^ r := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt1, natDegree_X_pow]
  have hlt2 : (1 : Polynomial (ZMod 2)).natDegree <
      (X ^ (2 * 3 ^ r) + X ^ (3 ^ r) : Polynomial (ZMod 2)).natDegree := by
    rw [natDegree_one, hd1]; omega
  rw [gfPoly, natDegree_add_eq_left_of_natDegree_lt hlt2, hd1]

/-- Lifting-the-exponent identity: `2^(2 * 3^r) = 1 + m * 3^(r + 1)` with `3 ∤ m`. -/
private theorem two_pow_two_mul_three_pow (r : ℕ) :
    ∃ m : ℕ, ¬ (3 ∣ m) ∧ 2 ^ (2 * 3 ^ r) = 1 + m * 3 ^ (r + 1) := by
  induction r with
  | zero => exact ⟨1, by decide, by norm_num⟩
  | succ r ih =>
    obtain ⟨m, hm, heq⟩ := ih
    refine ⟨m + m ^ 2 * 3 ^ (r + 1) + m ^ 3 * 3 ^ (2 * r + 1), ?_, ?_⟩
    · intro hdvd
      apply hm
      have h1 : 3 ∣ m ^ 2 * 3 ^ (r + 1) := by
        rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left 3 _) _
      have h2 : 3 ∣ m ^ 3 * 3 ^ (2 * r + 1) := by
        rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left 3 _) _
      have h12 : 3 ∣ m ^ 2 * 3 ^ (r + 1) + m ^ 3 * 3 ^ (2 * r + 1) := dvd_add h1 h2
      have hrew : m + m ^ 2 * 3 ^ (r + 1) + m ^ 3 * 3 ^ (2 * r + 1) =
          m + (m ^ 2 * 3 ^ (r + 1) + m ^ 3 * 3 ^ (2 * r + 1)) := by ring
      rw [hrew] at hdvd
      exact (Nat.dvd_add_left h12).mp hdvd
    · calc 2 ^ (2 * 3 ^ (r + 1))
          = (2 ^ (2 * 3 ^ r)) ^ 3 := by rw [← pow_mul]; congr 1; ring
        _ = (1 + m * 3 ^ (r + 1)) ^ 3 := by rw [heq]
        _ = 1 + (m + m ^ 2 * 3 ^ (r + 1) + m ^ 3 * 3 ^ (2 * r + 1)) * 3 ^ (r + 2) := by
            have hpow1 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by ring
            have hpow2 : 3 ^ (2 * r + 1) * 3 ^ (r + 2) = (3 ^ (r + 1)) ^ 3 := by
              rw [← pow_add, ← pow_mul]; congr 1; ring
            have hpow3 : 3 ^ (r + 1) * 3 ^ (r + 2) = 3 * (3 ^ (r + 1)) ^ 2 := by
              rw [hpow1]; ring
            calc (1 + m * 3 ^ (r + 1)) ^ 3
                = 1 + m * (3 * 3 ^ (r + 1)) + m ^ 2 * (3 * (3 ^ (r + 1)) ^ 2) +
                    m ^ 3 * (3 ^ (r + 1)) ^ 3 := by ring
              _ = 1 + m * 3 ^ (r + 2) + m ^ 2 * (3 ^ (r + 1) * 3 ^ (r + 2)) +
                    m ^ 3 * (3 ^ (2 * r + 1) * 3 ^ (r + 2)) := by rw [← hpow1, ← hpow3, ← hpow2]
              _ = _ := by ring

private theorem two_pow_three_pow_mod_three (r : ℕ) : 2 ^ (3 ^ r) % 3 = 2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hpow : 2 ^ (3 ^ (r + 1)) = (2 ^ (3 ^ r)) ^ 3 := by rw [← pow_mul, ← pow_succ]
    rw [hpow, Nat.pow_mod, ih]

private theorem two_mul_three_pow_dvd_of_pow_mod_eq_one (r d : ℕ) (_hd : 0 < d)
    (hmod : 3 ^ (r + 1) ∣ 2 ^ d - 1) : 2 * 3 ^ r ∣ d := by
  let u : ZMod (3 ^ (r + 1)) := 2
  have hu_pow_d : u ^ d = 1 := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hcast : ((2 ^ d - 1 : ℕ) : ZMod (3 ^ (r + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hmod
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hu_pow_tot : u ^ (2 * 3 ^ r) = 1 := by
    obtain ⟨m, _, heq⟩ := two_pow_two_mul_three_pow r
    have hdvd : 3 ^ (r + 1) ∣ 2 ^ (2 * 3 ^ r) - 1 := by
      rw [heq, Nat.add_sub_cancel_left]; exact dvd_mul_left _ _
    have h1 : 1 ≤ 2 ^ (2 * 3 ^ r) := Nat.one_le_pow _ _ (by norm_num)
    have hcast : ((2 ^ (2 * 3 ^ r) - 1 : ℕ) : ZMod (3 ^ (r + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hord_dvd_tot : orderOf u ∣ 2 * 3 ^ r := orderOf_dvd_of_pow_eq_one hu_pow_tot
  have hord_dvd_d : orderOf u ∣ d := orderOf_dvd_of_pow_eq_one hu_pow_d
  have hord_eq : orderOf u = 2 * 3 ^ r := by
    by_contra hne
    have hsub : orderOf u ∣ 3 ^ r ∨ (0 < r ∧ orderOf u ∣ 2 * 3 ^ (r - 1)) := by
      by_cases h2 : 2 ∣ orderOf u
      · obtain ⟨k, hk⟩ := h2
        have hk3 : k ∣ 3 ^ r := by
          rw [hk] at hord_dvd_tot
          exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hord_dvd_tot
        obtain ⟨j, hjle, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hk3
        have hjlt : j < r := by
          rcases Nat.eq_or_lt_of_le hjle with rfl | hlt
          · exact absurd hk hne
          · exact hlt
        refine Or.inr ⟨by omega, ?_⟩
        rw [hk]
        exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
      · refine Or.inl ?_
        have hcop : Nat.Coprime (orderOf u) 2 :=
          (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2 |>.symm
        exact hcop.dvd_of_dvd_mul_left hord_dvd_tot
    rcases hsub with h3 | ⟨hr0, h3'⟩
    · have hu3 : u ^ (3 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp h3
      have h1 : 1 ≤ 2 ^ (3 ^ r) := Nat.one_le_pow _ _ (by norm_num)
      have hcast : ((2 ^ (3 ^ r) - 1 : ℕ) : ZMod (3 ^ (r + 1))) = 0 := by
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact sub_eq_zero.mpr hu3
      have hdvd : 3 ^ (r + 1) ∣ 2 ^ (3 ^ r) - 1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hdvd3 : 3 ∣ 2 ^ (3 ^ r) - 1 :=
        dvd_trans (by rw [pow_succ]; exact dvd_mul_left 3 _) hdvd
      have hmod3 := two_pow_three_pow_mod_three r
      omega
    · have hu3' : u ^ (2 * 3 ^ (r - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp h3'
      have h1 : 1 ≤ 2 ^ (2 * 3 ^ (r - 1)) := Nat.one_le_pow _ _ (by norm_num)
      have hcast : ((2 ^ (2 * 3 ^ (r - 1)) - 1 : ℕ) : ZMod (3 ^ (r + 1))) = 0 := by
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        exact sub_eq_zero.mpr hu3'
      have hdvd : 3 ^ (r + 1) ∣ 2 ^ (2 * 3 ^ (r - 1)) - 1 :=
        (ZMod.natCast_eq_zero_iff _ _).mp hcast
      obtain ⟨m, hm, heq⟩ := two_pow_two_mul_three_pow (r - 1)
      have hrsub : r - 1 + 1 = r := by omega
      rw [hrsub] at heq
      rw [heq, Nat.add_sub_cancel_left] at hdvd
      have hpow : 3 ^ (r + 1) = 3 ^ r * 3 := by ring
      rw [hpow, mul_comm m (3 ^ r)] at hdvd
      exact hm ((Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by norm_num : 0 < 3))).mp hdvd)
  rwa [hord_eq] at hord_dvd_d

/-- The trinomial `X^(2 * 3^r) + X^(3^r) + 1` is irreducible over `ZMod 2` for every `r`. -/
theorem irreducible_gfPoly (r : ℕ) : Irreducible (gfPoly r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg : (gfPoly r).natDegree = 2 * 3 ^ r := gfPoly_natDegree r
  have hpos : 0 < (gfPoly r).degree := by
    rw [degree_eq_natDegree (gfPoly_monic r).ne_zero, hdeg]
    exact_mod_cast (by have := Nat.pow_pos (a := 3) (n := r) (by norm_num); omega : 0 < 2 * 3 ^ r)
  obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_degree_pos hpos
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  have hg_ne0 : g ≠ 0 := hg_irr.ne_zero
  have hg_deg_pos : 0 < g.natDegree := by
    by_contra h0
    have hz : g.natDegree = 0 := by omega
    have hgu : IsUnit g := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hz]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc => hg_ne0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hz, hc, map_zero]))
    exact hg_irr.not_isUnit hgu
  let K := AdjoinRoot g
  let pb : PowerBasis (ZMod 2) K := AdjoinRoot.powerBasis hg_ne0
  let _ : Fintype K := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hcardK : Fintype.card K = 2 ^ g.natDegree := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, AdjoinRoot.powerBasis_dim]
  let α : K := AdjoinRoot.root g
  have hmk_f : AdjoinRoot.mk g (gfPoly r) = 0 := by
    obtain ⟨q, hq⟩ := hg_dvd
    rw [hq, map_mul, AdjoinRoot.mk_self, zero_mul]
  have hf_root : α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1 = 0 := by
    simpa [gfPoly, α, map_add, map_pow, map_one, AdjoinRoot.mk_X] using hmk_f
  have hpow3 : α ^ (3 ^ (r + 1)) = 1 := by
    have hmul : (α ^ (3 ^ r) - 1) * (α ^ (2 * 3 ^ r) + α ^ (3 ^ r) + 1) =
        α ^ (3 ^ (r + 1)) - 1 := by
      have h1 : α ^ (3 ^ r) * α ^ (2 * 3 ^ r) = α ^ (3 ^ (r + 1)) := by
        rw [← pow_add]; congr 1; ring
      have h2 : α ^ (3 ^ r) * α ^ (3 ^ r) = α ^ (2 * 3 ^ r) := by
        rw [← pow_add]; congr 1; ring
      linear_combination h1 + h2
    rw [hf_root, mul_zero] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hchar2 : (1 : K) + 1 = 0 := by
    have h := map_add (AdjoinRoot.of g) (1 : ZMod 2) 1
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h11, map_zero, map_one] at h
    exact h.symm
  have hnot3 : α ^ (3 ^ r) ≠ 1 := by
    intro h1
    have h2 : α ^ (2 * 3 ^ r) = 1 := by
      rw [show 2 * 3 ^ r = 3 ^ r * 2 by ring, pow_mul, h1, one_pow]
    rw [h2, h1, hchar2, zero_add] at hf_root
    exact one_ne_zero hf_root
  have hα_ne0 : α ≠ 0 := by
    intro h0
    have h1 : (0 : K) = 1 := by
      rw [← hpow3, h0, zero_pow (Nat.pow_pos (by norm_num : 0 < 3)).ne']
    exact zero_ne_one h1
  let αu : Kˣ := Units.mk0 α hα_ne0
  have hαu_pow : αu ^ (3 ^ (r + 1)) = 1 := by
    ext; simpa [αu] using hpow3
  have hαu_not : αu ^ (3 ^ r) ≠ 1 := fun h => hnot3 (by simpa [αu] using congrArg Units.val h)
  have hord_α : orderOf αu = 3 ^ (r + 1) := by
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
      (orderOf_dvd_of_pow_eq_one hαu_pow)
    rcases Nat.eq_or_lt_of_le hjle with rfl | hlt
    · exact hjeq
    · exfalso; apply hαu_not
      exact orderOf_dvd_iff_pow_eq_one.mp (hjeq ▸ Nat.pow_dvd_pow 3 (by omega))
  have hdvd_card : 3 ^ (r + 1) ∣ 2 ^ g.natDegree - 1 := by
    have h1 : αu ^ Fintype.card Kˣ = 1 := pow_card_eq_one
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hord_α, Fintype.card_units, hcardK] at h2
    exact h2
  have hdeg_dvd : 2 * 3 ^ r ∣ g.natDegree :=
    two_mul_three_pow_dvd_of_pow_mod_eq_one r g.natDegree hg_deg_pos hdvd_card
  have hdeg_ge : 2 * 3 ^ r ≤ g.natDegree := Nat.le_of_dvd hg_deg_pos hdeg_dvd
  have hdeg_le : g.natDegree ≤ 2 * 3 ^ r := by
    rw [← hdeg]
    exact Polynomial.natDegree_le_of_dvd hg_dvd (gfPoly_monic r).ne_zero
  have hdeg_eq : g.natDegree = (gfPoly r).natDegree := by omega
  obtain ⟨q, hq⟩ := hg_dvd
  have hq_ne0 : q ≠ 0 := fun h0 => (gfPoly_monic r).ne_zero (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have h := Polynomial.natDegree_mul hg_ne0 hq_ne0
    rw [← hq, hdeg_eq] at h; omega
  have hq_eq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    have hc_ne0 : q.coeff 0 ≠ 0 := fun h0 => hq_ne0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, h0, map_zero])
    have hc_eq1 : q.coeff 0 = 1 := by
      have hlt := (q.coeff 0).val_lt
      rcases (by omega : (q.coeff 0).val = 0 ∨ (q.coeff 0).val = 1) with h0 | h1
      · exfalso; apply hc_ne0; rw [← ZMod.natCast_zmod_val (q.coeff 0), h0]; rfl
      · rw [← ZMod.natCast_zmod_val (q.coeff 0), h1]; rfl
    rw [hc_eq1, map_one]
  rw [hq, hq_eq1, mul_one]
  exact hg_irr

/-! ### Part 2: Concrete `List Bool` Arithmetic in `GF(2^{2 · h})` -/

/-- Smallest power `3^r` such that `ℓ ≤ 2 * 3^r` (bounded fuel search `fuel = ℓ + 1`). -/
@[expose] def gfHalfDegAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, cur => cur
  | fuel + 1, ℓ, cur => if ℓ ≤ 2 * cur then cur else gfHalfDegAux fuel ℓ (3 * cur)

/-- Smallest `3^r` such that `ℓ ≤ 2 * 3^r`. -/
@[expose] def gfHalfDeg (ℓ : ℕ) : ℕ := gfHalfDegAux (ℓ + 1) ℓ 1

/-- Exponent `r` corresponding to `gfHalfDeg ℓ = 3^r`. -/
@[expose] def gfRankAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, r => r
  | fuel + 1, ℓ, cur, r => if ℓ ≤ 2 * cur then r else gfRankAux fuel ℓ (3 * cur) (r + 1)

/-- Exponent `r` such that `gfHalfDeg ℓ = 3^r`. -/
@[expose] def gfRank (ℓ : ℕ) : ℕ := gfRankAux (ℓ + 1) ℓ 1 0

private theorem gfHalfDegAux_of_le (fuel ℓ cur : ℕ) (h : ℓ ≤ 2 * cur) :
    gfHalfDegAux fuel ℓ cur = cur := by
  cases fuel <;> simp [gfHalfDegAux, h]

private theorem gfHalfDegAux_spec : ∀ fuel ℓ r,
    ℓ ≤ 2 * 3 ^ (r + fuel) →
    gfHalfDegAux fuel ℓ (3 ^ r) = 3 ^ (gfRankAux fuel ℓ (3 ^ r) r) ∧
      ℓ ≤ 2 * gfHalfDegAux fuel ℓ (3 ^ r) ∧
      gfHalfDegAux fuel ℓ (3 ^ r) ≤ max (3 ^ r) (3 * ℓ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ℓ r hle
    simp only [Nat.add_zero] at hle
    exact ⟨rfl, hle, le_max_left _ _⟩
  | succ fuel ih =>
    intro ℓ r hle
    simp only [gfHalfDegAux, gfRankAux]
    split_ifs with h
    · exact ⟨rfl, h, le_max_left _ _⟩
    · have h3 : 3 * 3 ^ r = 3 ^ (r + 1) := by ring
      rw [h3]
      have hle' : ℓ ≤ 2 * 3 ^ (r + 1 + fuel) := by
        simpa only [show r + 1 + fuel = r + (fuel + 1) by omega] using hle
      obtain ⟨h1, h2, h3b⟩ := ih ℓ (r + 1) hle'
      refine ⟨h1, h2, h3b.trans (max_le ?_ (le_max_right _ _))⟩
      have : 3 ^ (r + 1) ≤ 3 * ℓ := by rw [← h3]; omega
      exact this.trans (le_max_right _ _)

theorem gfHalfDeg_spec (ℓ : ℕ) :
    gfHalfDeg ℓ = 3 ^ (gfRank ℓ) ∧ ℓ ≤ 2 * gfHalfDeg ℓ ∧ gfHalfDeg ℓ ≤ max 1 (3 * ℓ) := by
  have hle : ℓ ≤ 2 * 3 ^ (0 + (ℓ + 1)) := by
    have hpow : ∀ n, n ≤ 3 ^ n := by
      intro n; induction n with
      | zero => norm_num
      | succ n ih => have := Nat.one_le_pow n 3 (by norm_num); rw [pow_succ']; omega
    have h1 := hpow (ℓ + 1)
    have h2 : 3 ^ (0 + (ℓ + 1)) = 3 ^ (ℓ + 1) := by simp
    omega
  simpa only [gfHalfDeg, gfRank, pow_zero] using gfHalfDegAux_spec (ℓ + 1) ℓ 0 hle

/-- Bitwise addition in `GF(2^d)` (`d`-bit XOR). -/
@[expose] def gfAdd (d : ℕ) (a b : List Bool) : List Bool :=
  (List.range d).map fun i => xor (a.getD i false) (b.getD i false)

/-- Multiplication by `X` modulo `X^(2 * h) + X^h + 1` in `GF(2^(2 * h))`. -/
@[expose] def gfMulX (h : ℕ) (a : List Bool) : List Bool :=
  let d := 2 * h
  let top := a.getD (d - 1) false
  (List.range d).map fun i =>
    if i = 0 then top
    else if i = h then xor (a.getD (i - 1) false) top
    else a.getD (i - 1) false

/-- Multiplication in `GF(2^(2 * h))` modulo `X^(2 * h) + X^h + 1` via Horner's rule. -/
@[expose] def gfMul (h : ℕ) (a b : List Bool) : List Bool :=
  let d := 2 * h
  (List.range d).foldl
    (fun acc j =>
      let acc' := gfMulX h acc
      if a.getD (d - 1 - j) false then gfAdd d acc' b else acc')
    (List.replicate d false)

/-- Concrete `k`-bit hash `trunc_k(a * x^2 + b * x + c)` in `GF(2^(2 * h))` with `6 * h`-bit seed
`seed = a ++ b ++ c`. -/
@[expose] def gfHash3Bits (h k : ℕ) (seed x : List Bool) : List Bool :=
  let d := 2 * h
  let a := seed.take d
  let b := (seed.drop d).take d
  let c := (seed.drop (2 * d)).take d
  let x2 := gfMul h x x
  let ax2 := gfMul h a x2
  let bx := gfMul h b x
  (gfAdd d ax2 (gfAdd d bx c)).take k

theorem gfAdd_length (d : ℕ) (a b : List Bool) : (gfAdd d a b).length = d := by
  simp [gfAdd]

theorem gfMulX_length (h : ℕ) (a : List Bool) : (gfMulX h a).length = 2 * h := by
  simp [gfMulX]

private theorem gfMul_fold_length (h : ℕ) (a b : List Bool) (js : List ℕ) (acc : List Bool)
    (hacc : acc.length = 2 * h) :
    (js.foldl (fun acc j =>
      let acc' := gfMulX h acc
      if a.getD (2 * h - 1 - j) false then gfAdd (2 * h) acc' b else acc') acc).length =
      2 * h := by
  induction js generalizing acc with
  | nil => exact hacc
  | cons j js ih =>
    simp only [List.foldl_cons]
    apply ih
    split_ifs
    · exact gfAdd_length (2 * h) _ _
    · exact gfMulX_length h _

theorem gfMul_length (h : ℕ) (a b : List Bool) : (gfMul h a b).length = 2 * h :=
  gfMul_fold_length h a b (List.range (2 * h)) (List.replicate (2 * h) false) (by simp)

theorem gfHash3Bits_length (h k : ℕ) (hk : k ≤ 2 * h) (seed x : List Bool) :
    (gfHash3Bits h k seed x).length = k := by
  simp [gfHash3Bits, gfAdd_length, Nat.min_eq_left hk]

/-! ### Part 3: Algebraic Isomorphism to `AdjoinRoot (gfPoly r)` and `3`-Wise Independence -/

/-- Interpret a bit list as an element of `AdjoinRoot (gfPoly r)` via coefficients of `1, α, …`. -/
@[expose] noncomputable def bitsToGF (r : ℕ) (v : List Bool) : AdjoinRoot (gfPoly r) :=
  ∑ i : Fin (2 * 3 ^ r),
    (if v.getD i.val false then (1 : AdjoinRoot (gfPoly r)) else 0) *
      (AdjoinRoot.root (gfPoly r)) ^ i.val

private theorem gf_char2 (r : ℕ) (x : AdjoinRoot (gfPoly r)) : x + x = 0 := by
  have h11 : (1 : AdjoinRoot (gfPoly r)) + 1 = 0 := by
    have h := map_add (AdjoinRoot.of (gfPoly r)) (1 : ZMod 2) 1
    have hz : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hz, map_zero, map_one] at h; exact h.symm
  calc x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [h11, zero_mul]

private theorem gf_root_pow_deg (r : ℕ) :
    (AdjoinRoot.root (gfPoly r)) ^ (2 * 3 ^ r) = (AdjoinRoot.root (gfPoly r)) ^ (3 ^ r) + 1 := by
  have hsum : (AdjoinRoot.root (gfPoly r)) ^ (2 * 3 ^ r) +
      (AdjoinRoot.root (gfPoly r)) ^ (3 ^ r) + 1 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_pow, ← map_one (AdjoinRoot.mk (gfPoly r)),
      ← map_add, ← map_add]
    exact AdjoinRoot.mk_self
  have h2 := gf_char2 r ((AdjoinRoot.root (gfPoly r)) ^ (3 ^ r) + 1)
  linear_combination hsum - h2

private theorem bitsToGF_gfAdd (r : ℕ) (a b : List Bool) :
    bitsToGF r (gfAdd (2 * 3 ^ r) a b) = bitsToGF r a + bitsToGF r b := by
  unfold bitsToGF
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : (gfAdd (2 * 3 ^ r) a b).getD i.val false =
      xor (a.getD i.val false) (b.getD i.val false) := by
    rw [List.getD_eq_getElem _ _ (by simp [gfAdd, i.isLt])]
    simp [gfAdd]
  rw [hget, ← add_mul]
  cases a.getD i.val false <;> cases b.getD i.val false <;>
    simp [gf_char2 r 1]

private theorem bitsToGF_gfMulX (r : ℕ) (a : List Bool) :
    bitsToGF r (gfMulX (3 ^ r) a) = AdjoinRoot.root (gfPoly r) * bitsToGF r a := by
  set h := 3 ^ r
  set d := 2 * h
  have hh_pos : 0 < h := Nat.pow_pos (by norm_num)
  have hd_pos : 0 < d := by omega
  set α := AdjoinRoot.root (gfPoly r)
  set top := a.getD (d - 1) false
  unfold bitsToGF
  rw [Finset.mul_sum]
  have hsplit_rhs :
      (∑ i : Fin d, α * ((if a.getD i.val false then (1 : AdjoinRoot (gfPoly r)) else 0) *
        α ^ i.val)) =
      (∑ i : Fin (d - 1),
        (if a.getD i.val false then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ (i.val + 1)) +
      (if top then (1 : AdjoinRoot (gfPoly r)) else 0) * (α ^ h + 1) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    let eqv : Fin d ≃ Fin ((d - 1) + 1) := finCongr hd_eq
    rw [← Fintype.sum_equiv eqv.symm _ _ fun _ => rfl, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hv : (eqv.symm i.castSucc).val = i.val := rfl
      rw [hv, pow_succ']; ring
    · have hv : (eqv.symm (Fin.last (d - 1))).val = d - 1 := rfl
      rw [hv]
      have hpow : α * ((if top then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ (d - 1)) =
          (if top then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ d := by
        have : α * α ^ (d - 1) = α ^ d := by rw [← pow_succ', show d - 1 + 1 = d by omega]
        linear_combination (if top then (1 : AdjoinRoot (gfPoly r)) else 0) * this
      change α * ((if top then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ (d - 1)) = _
      rw [hpow, gf_root_pow_deg r]
  have hsplit_lhs :
      (∑ i : Fin d, (if (gfMulX h a).getD i.val false then (1 : AdjoinRoot (gfPoly r)) else 0) *
        α ^ i.val) =
      (∑ i : Fin (d - 1),
        (if a.getD i.val false then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ (i.val + 1)) +
      (if top then (1 : AdjoinRoot (gfPoly r)) else 0) * (α ^ h + 1) := by
    have hget (i : Fin d) : (gfMulX h a).getD i.val false =
        if i.val = 0 then top
        else if i.val = h then xor (a.getD (i.val - 1) false) top
        else a.getD (i.val - 1) false := by
      rw [List.getD_eq_getElem _ _ (by simp [gfMulX, d, i.isLt])]
      simp [gfMulX, d, top]
    simp_rw [hget]
    have hd_eq : d = (d - 1) + 1 := by omega
    let eqv : Fin d ≃ Fin ((d - 1) + 1) := finCongr hd_eq
    rw [← Fintype.sum_equiv eqv.symm _ _ fun _ => rfl, Fin.sum_univ_succ]
    have h0 : (if (eqv.symm 0).val = 0 then top
          else if (eqv.symm 0).val = h then xor (a.getD ((eqv.symm 0).val - 1) false) top
          else a.getD ((eqv.symm 0).val - 1) false) = top := by
      simp [eqv]
    have hp0 : (eqv.symm 0).val = 0 := rfl
    rw [h0, hp0, pow_zero]
    have hidx : (⟨h - 1, by omega⟩ : Fin (d - 1)) ∈ (Finset.univ : Finset (Fin (d - 1))) :=
      Finset.mem_univ _
    have hterm_eq (i : Fin (d - 1)) :
        (if (if (eqv.symm i.succ).val = 0 then top
            else if (eqv.symm i.succ).val = h then
              xor (a.getD ((eqv.symm i.succ).val - 1) false) top
            else a.getD ((eqv.symm i.succ).val - 1) false)
          then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ (eqv.symm i.succ).val =
        (if a.getD i.val false then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ (i.val + 1) +
          if i = ⟨h - 1, by omega⟩ then
            (if top then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ h
          else 0 := by
      have hv : (eqv.symm i.succ).val = i.val + 1 := rfl
      rw [hv]
      have hne0 : i.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simp only [hne0, ↓reduceIte, Nat.add_sub_cancel]
      by_cases hih : i.val + 1 = h
      · have hieq : i = ⟨h - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hieq, ↓reduceIte]
        have hsub : h - 1 + 1 = h := by omega
        rw [hsub, ← add_mul]
        cases a.getD (h - 1) false <;> cases top <;> simp [gf_char2 r 1]
      · have hine : i ≠ ⟨h - 1, by omega⟩ := fun he => hih (by
          have := congrArg Fin.val he; dsimp at this; omega)
        simp only [hih, hine, ↓reduceIte, add_zero]
    simp_rw [hterm_eq]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left_of_eq_true _ _ (eq_true hidx)]
    ring
  rw [hsplit_lhs, hsplit_rhs]

private theorem bitsToGF_gfMul (r : ℕ) (a b : List Bool) :
    bitsToGF r (gfMul (3 ^ r) a b) = bitsToGF r a * bitsToGF r b := by
  set h := 3 ^ r
  set d := 2 * h
  set α := AdjoinRoot.root (gfPoly r)
  have hfold : ∀ k ≤ d,
      bitsToGF r ((List.range k).foldl
        (fun acc j =>
          let acc' := gfMulX h acc
          if a.getD (d - 1 - j) false then gfAdd d acc' b else acc')
        (List.replicate d false)) =
      (∑ i : Fin k,
        (if a.getD (d - k + i.val) false then (1 : AdjoinRoot (gfPoly r)) else 0) * α ^ i.val) *
        bitsToGF r b := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Finset.univ_eq_empty, Finset.sum_empty, zero_mul]
      unfold bitsToGF
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [List.getD_eq_getElem _ _ (by simp [d, h, i.isLt]), List.getElem_replicate]
      simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range k).foldl (fun acc j =>
        let acc' := gfMulX h acc
        if a.getD (d - 1 - j) false then gfAdd d acc' b else acc') (List.replicate d false)
      have hih := ih (by omega)
      have hstep : bitsToGF r (if a.getD (d - 1 - k) false then gfAdd d (gfMulX h prev) b
          else gfMulX h prev) =
          α * bitsToGF r prev +
            (if a.getD (d - 1 - k) false then (1 : AdjoinRoot (gfPoly r)) else 0) *
              bitsToGF r b := by
        cases hbit : a.getD (d - 1 - k) false
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
          exact bitsToGF_gfMulX r prev
        · simp only [↓reduceIte, one_mul]
          rw [bitsToGF_gfAdd r, bitsToGF_gfMulX r prev]
      rw [hstep, hih, Fin.sum_univ_succ]
      have hsum_succ :
          α * ((∑ i : Fin k,
            (if a.getD (d - k + i.val) false then (1 : AdjoinRoot (gfPoly r)) else 0) *
              α ^ i.val) * bitsToGF r b) =
          (∑ i : Fin k,
            (if a.getD (d - (k + 1) + i.succ.val) false then (1 : AdjoinRoot (gfPoly r)) else 0) *
              α ^ i.succ.val) * bitsToGF r b := by
        rw [← mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx : d - (k + 1) + i.succ.val = d - k + i.val := by simp; omega
        rw [hidx, Fin.val_succ, pow_succ']; ring
      have hfirst : a.getD (d - (k + 1) + (0 : Fin (k + 1)).val) false =
          a.getD (d - 1 - k) false :=
        congrArg (fun n => a.getD n false) (by simp; omega)
      rw [hsum_succ, hfirst, Fin.val_zero, pow_zero]
      ring
  have hfull := hfold d le_rfl
  simp only [Nat.sub_self, Nat.zero_add] at hfull
  exact hfull

private theorem bitsToGF_ofFn_bijective (r : ℕ) :
    Function.Bijective (fun v : Fin (2 * 3 ^ r) → Bool => bitsToGF r (List.ofFn v)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible (gfPoly r)) := ⟨irreducible_gfPoly r⟩
  let pb : PowerBasis (ZMod 2) (AdjoinRoot (gfPoly r)) :=
    AdjoinRoot.powerBasis (gfPoly_monic r).ne_zero
  let _ : Fintype (AdjoinRoot (gfPoly r)) :=
    Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hdim : pb.dim = 2 * 3 ^ r := by rw [AdjoinRoot.powerBasis_dim, gfPoly_natDegree]
  have hcard : Fintype.card (Fin (2 * 3 ^ r) → Bool) = Fintype.card (AdjoinRoot (gfPoly r)) := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, ZMod.card, hdim]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro v₁ v₂ heq
  have hrepr (v : Fin (2 * 3 ^ r) → Bool) :
      bitsToGF r (List.ofFn v) =
        ∑ i : Fin pb.dim, (if v (finCongr hdim i) then (1 : ZMod 2) else 0) • pb.basis i := by
    unfold bitsToGF
    rw [← Fintype.sum_equiv (finCongr hdim) _ _ fun _ => rfl]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hget : (List.ofFn v).getD (finCongr hdim i).val false = v (finCongr hdim i) := by
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn]; exact (finCongr hdim i).isLt),
        List.getElem_ofFn]
    rw [hget, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
    cases v (finCongr hdim i) <;> simp
  dsimp only at heq
  rw [hrepr v₁, hrepr v₂] at heq
  have hlin := pb.basis.linearIndependent
  have hcoeff := Fintype.linearIndependent_iff.mp hlin
    (fun i => (if v₁ (finCongr hdim i) then (1 : ZMod 2) else 0) -
      (if v₂ (finCongr hdim i) then (1 : ZMod 2) else 0))
    (by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq)
  funext j
  have h := hcoeff ((finCongr hdim).symm j)
  simp only [Equiv.apply_symm_apply] at h
  cases h1 : v₁ j <;> cases h2 : v₂ j <;> simp [h1, h2] at h ⊢

/-- Quadratic polynomial hash over any finite field `F` is `3`-wise independent. -/
private theorem isKWiseIndependentHash_quadratic {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] :
    IsKWiseIndependentHash 3 (fun (s : F × F × F) (x : F) => s.1 * x ^ 2 + s.2.1 * x + s.2.2) := by
  let g : (F × F × F) →+ (F → F) :=
    { toFun := fun s x => s.1 * x ^ 2 + s.2.1 * x + s.2.2
      map_zero' := by funext x; simp
      map_add' := fun a b => by
        funext x; dsimp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring }
  refine isKWiseIndependentHash_of_surjective g fun T hT y => ?_
  let p : Polynomial F :=
    ∑ t ∈ T.attach, C (y t) * ∏ s ∈ T.attach.erase t, C ((t.1 - s.1)⁻¹) * (X - C s.1)
  have hdeg : p.natDegree ≤ 2 := by
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun t _ => ?_)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    have hfac : ∀ s ∈ T.attach.erase t,
        (C ((t.1 - s.1)⁻¹) * (X - C s.1) : Polynomial F).natDegree ≤ 1 := fun s _ =>
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
    calc ∑ s ∈ T.attach.erase t, (C ((t.1 - s.1)⁻¹) * (X - C s.1) : Polynomial F).natDegree
        ≤ ∑ _s ∈ T.attach.erase t, 1 := Finset.sum_le_sum hfac
      _ = (T.attach.erase t).card := by simp
      _ = T.card - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_attach T t), Finset.card_attach]
      _ ≤ 2 := by omega
  have heval_coeff (x : F) : p.eval x = p.coeff 2 * x ^ 2 + p.coeff 1 * x + p.coeff 0 := by
    rw [eval_eq_sum_range' (lt_of_le_of_lt hdeg (by norm_num : 2 < 3))]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      mul_one, pow_one]
    ring
  refine ⟨(p.coeff 2, p.coeff 1, p.coeff 0), funext fun u => ?_⟩
  change p.coeff 2 * u.1 ^ 2 + p.coeff 1 * u.1 + p.coeff 0 = y u
  rw [← heval_coeff u.1]
  change (evalRingHom u.1) p = y u
  simp only [p, map_sum, map_mul, map_prod, map_sub, coe_evalRingHom, eval_C, eval_X]
  rw [Finset.sum_eq_single u]
  · have hprod1 : ∏ s ∈ T.attach.erase u, (u.1 - s.1)⁻¹ * (u.1 - s.1) = 1 :=
      Finset.prod_eq_one fun s hs => by
        have hne : u.1 - s.1 ≠ 0 := sub_ne_zero.mpr fun h =>
          (Finset.mem_erase.mp hs).1 (Subtype.ext h.symm)
        exact inv_mul_cancel₀ hne
    rw [hprod1, mul_one]
  · intro t _ htu
    have hu_mem : u ∈ T.attach.erase t := Finset.mem_erase.mpr ⟨htu.symm, Finset.mem_attach T u⟩
    have hprod0 : ∏ s ∈ T.attach.erase t, (t.1 - s.1)⁻¹ * (u.1 - s.1) = 0 :=
      Finset.prod_eq_zero hu_mem (by simp)
    rw [hprod0, mul_zero]
  · intro hu; exact absurd (Finset.mem_attach T u) hu

/-- Typed `3`-wise independent hash family `{0, 1}^{6 * 3^r} → {0, 1}^ℓ → {0, 1}^k`. -/
@[expose] def gfHash3 (r ℓ k : ℕ) (s : Fin (6 * 3 ^ r) → Bool) (x : Fin ℓ → Bool) :
    Fin k → Bool :=
  fun i => (gfHash3Bits (3 ^ r) k (List.ofFn s) (List.ofFn x)).getD i.val false

theorem isKWiseIndependentHash_gfHash3 (r ℓ k : ℕ) (hℓ : ℓ ≤ 2 * 3 ^ r) (hk : k ≤ 2 * 3 ^ r) :
    IsKWiseIndependentHash 3 (gfHash3 r ℓ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible (gfPoly r)) := ⟨irreducible_gfPoly r⟩
  let d := 2 * 3 ^ r
  let F := AdjoinRoot (gfPoly r)
  let pb : PowerBasis (ZMod 2) F := AdjoinRoot.powerBasis (gfPoly_monic r).ne_zero
  let _ : Fintype F := Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.toEquiv.symm
  have hdim : pb.dim = d := by rw [AdjoinRoot.powerBasis_dim, gfPoly_natDegree]
  let eqvF : (Fin d → Bool) ≃ F := Equiv.ofBijective _ (bitsToGF_ofFn_bijective r)
  let eqvSeed : (Fin (6 * 3 ^ r) → Bool) ≃ F × F × F :=
    { toFun := fun s =>
        (eqvF fun i => s ⟨i.val, by omega⟩,
         eqvF fun i => s ⟨d + i.val, by omega⟩,
         eqvF fun i => s ⟨2 * d + i.val, by omega⟩)
      invFun := fun ⟨a, b, c⟩ j =>
        if h1 : j.val < d then eqvF.symm a ⟨j.val, h1⟩
        else if h2 : j.val < 2 * d then eqvF.symm b ⟨j.val - d, by omega⟩
        else eqvF.symm c ⟨j.val - 2 * d, by omega⟩
      left_inv := fun s => by
        funext j; dsimp only
        by_cases h1 : j.val < d
        · simp only [h1, ↓reduceDIte, Equiv.symm_apply_apply]
        · by_cases h2 : j.val < 2 * d
          · simp only [h1, h2, ↓reduceDIte, Equiv.symm_apply_apply]
            exact congrArg s (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, ↓reduceDIte, Equiv.symm_apply_apply]
            exact congrArg s (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨a, b, c⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · apply eqvF.symm.injective; rw [Equiv.symm_apply_apply]; funext i; simp [i.isLt]
        · apply eqvF.symm.injective; rw [Equiv.symm_apply_apply]; funext i
          have h1 : ¬ d + i.val < d := by omega
          have h2 : d + i.val < 2 * d := by omega
          simp [h1, h2]
        · apply eqvF.symm.injective; rw [Equiv.symm_apply_apply]; funext i
          have h1 : ¬ 2 * d + i.val < d := by omega
          have h2 : ¬ 2 * d + i.val < 2 * d := by omega
          simp [h1, h2] }
  let embX : (Fin ℓ → Bool) → F :=
    fun x => eqvF fun i => if h : i.val < ℓ then x ⟨i.val, h⟩ else false
  have hembX : Function.Injective embX := fun x₁ x₂ h => by
    have h' := eqvF.injective h
    funext i
    have hi := congrFun h' ⟨i.val, lt_of_lt_of_le i.isLt hℓ⟩
    simpa [i.isLt] using hi
  let π : F →+ (Fin k → ZMod 2) :=
    { toFun := fun y i => pb.basis.equivFun y ((finCongr hdim).symm ⟨i.val,
      lt_of_lt_of_le i.isLt hk⟩)
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; simp }
  have hπ : Function.Surjective π := fun z => by
    refine ⟨pb.basis.equivFun.symm fun j =>
      if hj : j.val < k then z ⟨j.val, hj⟩ else 0, funext fun i => ?_⟩
    simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply]
    simp [i.isLt]
  let z2Bool : (Fin k → ZMod 2) ≃ (Fin k → Bool) :=
    { toFun := fun f i => decide (f i = 1)
      invFun := fun f i => if f i then 1 else 0
      left_inv := fun f => by
        funext i
        have hlt := (f i).val_lt
        rcases (by omega : (f i).val = 0 ∨ (f i).val = 1) with h0 | h1
        · have hf : f i = 0 := by rw [← ZMod.natCast_zmod_val (f i), h0]; rfl
          simp [hf]
        · have hf : f i = 1 := by rw [← ZMod.natCast_zmod_val (f i), h1]; rfl
          simp [hf]
      right_inv := fun f => by
        funext i
        cases hf : f i <;> simp [hf] }
  have hcomp : IsKWiseIndependentHash 3
      (fun (s : Fin (6 * 3 ^ r) → Bool) (x : Fin ℓ → Bool) =>
        z2Bool (π ((eqvSeed s).1 * embX x ^ 2 + (eqvSeed s).2.1 * embX x + (eqvSeed s).2.2))) :=
    (((isKWiseIndependentHash_quadratic (F := F)).comp_seedEquiv eqvSeed).comp hembX
      |>.comp_surjective_addMonoidHom π hπ).map_equiv z2Bool
  have hπ_eqvF (v : Fin d → Bool) (i : Fin k) :
      z2Bool (π (eqvF v)) i = v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ := by
    let f : Fin pb.dim → ZMod 2 := fun j => if v (finCongr hdim j) then 1 else 0
    have hrepr : eqvF v = ∑ j : Fin pb.dim, f j • pb.basis j := by
      change bitsToGF r (List.ofFn v) = ∑ j : Fin pb.dim, f j • pb.basis j
      unfold bitsToGF
      rw [← Fintype.sum_equiv (finCongr hdim) _ _ fun _ => rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hget : (List.ofFn v).getD (finCongr hdim j).val false = v (finCongr hdim j) := by
        rw [List.getD_eq_getElem _ _
          (by simp only [List.length_ofFn]; exact (finCongr hdim j).isLt), List.getElem_ofFn]
      rw [hget, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen]
      dsimp only [f]
      cases v (finCongr hdim j) <;> simp
    have hcoeff : pb.basis.equivFun (eqvF v) ((finCongr hdim).symm ⟨i.val,
        lt_of_lt_of_le i.isLt hk⟩) =
        if v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ then (1 : ZMod 2) else 0 := by
      have hrepr' : eqvF v = pb.basis.equivFun.symm f := by
        rw [hrepr, pb.basis.equivFun_symm_apply]
      rw [hrepr', LinearEquiv.apply_symm_apply]
      simp [f]
    dsimp only [z2Bool, Equiv.coe_fn_mk, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hcoeff]
    cases v ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ <;> simp
  have heq_fn : (fun s x => z2Bool (π ((eqvSeed s).1 * embX x ^ 2 +
      (eqvSeed s).2.1 * embX x + (eqvSeed s).2.2))) = gfHash3 r ℓ k := by
    funext s x i
    have htake : (List.ofFn s).take d = List.ofFn (fun j : Fin d => s ⟨j.val, by omega⟩) := by
      apply List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
      intro j hj _; simp
    have hdrop1 : ((List.ofFn s).drop d).take d =
        List.ofFn (fun j : Fin d => s ⟨d + j.val, by omega⟩) := by
      apply List.ext_getElem
        (by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega)
      intro j hj _; simp
    have hdrop2 : ((List.ofFn s).drop (2 * d)).take d =
        List.ofFn (fun j : Fin d => s ⟨2 * d + j.val, by omega⟩) := by
      apply List.ext_getElem
        (by simp only [List.length_take, List.length_drop, List.length_ofFn]; omega)
      intro j hj _; simp
    have hx_eq : bitsToGF r (List.ofFn x) = embX x := by
      dsimp only [embX, eqvF, Equiv.ofBijective_apply]
      unfold bitsToGF
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (List.ofFn fun j : Fin d => if h : j.val < ℓ then x ⟨j.val, h⟩ else false).getD
          j.val false = (if h : j.val < ℓ then x ⟨j.val, h⟩ else false) := by
        rw [List.getD_eq_getElem _ _ (by simp [d, j.isLt]), List.getElem_ofFn]
      have h2 : (List.ofFn x).getD j.val false =
          if h : j.val < ℓ then x ⟨j.val, h⟩ else false := by
        by_cases hj : j.val < ℓ
        · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_ofFn]; simp [hj]
        · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [hj]
      rw [h1, h2]
    set resList := gfAdd d (gfMul (3 ^ r) ((List.ofFn s).take d)
        (gfMul (3 ^ r) (List.ofFn x) (List.ofFn x)))
      (gfAdd d (gfMul (3 ^ r) (((List.ofFn s).drop d).take d) (List.ofFn x))
        (((List.ofFn s).drop (2 * d)).take d))
    have hres_len : resList.length = d := gfAdd_length d _ _
    have hres_ofFn : resList = List.ofFn (fun j : Fin d => resList.getD j.val false) := by
      apply List.ext_getElem (by simp [hres_len])
      intro j hj _
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ (by omega)]
    have hres_val : (eqvSeed s).1 * embX x ^ 2 + (eqvSeed s).2.1 * embX x + (eqvSeed s).2.2 =
        eqvF (fun j : Fin d => resList.getD j.val false) := by
      dsimp only [eqvF, Equiv.ofBijective_apply]
      rw [← hres_ofFn]
      dsimp only [resList, d]
      rw [bitsToGF_gfAdd, bitsToGF_gfAdd, bitsToGF_gfMul, bitsToGF_gfMul, bitsToGF_gfMul,
        htake, hdrop1, hdrop2, hx_eq, sq]
      dsimp only [eqvSeed, eqvF, Equiv.coe_fn_mk, Equiv.ofBijective_apply]
      ring
    rw [hres_val, hπ_eqvF]
    change resList.getD i.val false = (resList.take k).getD i.val false
    rw [List.getD_eq_getElem _ _ (by rw [hres_len]; exact lt_of_lt_of_le i.isLt hk),
      List.getD_eq_getElem _ _ (by rw [List.length_take, hres_len]; omega),
      List.getElem_take]
  rwa [heq_fn] at hcomp

/-! ### Part 4: Polynomial-Time Certificates for `gfHalfDeg` and `gfHash3Bits` -/

private theorem mapWithInput_gf {α β γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {list : γ → List α} {f : γ × α → β}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (hf : ComputableInPolyTime f (encPair encIn encA) encB) :
    ComputableInPolyTime (fun x => (list x).map fun a => f (x, a)) encIn (encList encB) :=
  mapWithInput hlist hf

private theorem bitsOfList_poly :
    ComputableInPolyTime (fun l : List Bool => l) (encList encBool) encBits :=
  (bits_encList_polyTime encBool).2

theorem computableInPolyTime_gfHalfDeg :
    ComputableInPolyTime gfHalfDeg encUnary encUnary := by
  let step : ℕ → ℕ → ℕ → ℕ := fun ℓ cur _ => if ℓ ≤ 2 * cur then cur else 3 * cur
  have hfold_eq : ∀ fuel ℓ cur,
      (List.range fuel).foldl (step ℓ) cur = gfHalfDegAux fuel ℓ cur := by
    intro fuel
    induction fuel with
    | zero => intro _ _; rfl
    | succ fuel ih =>
      intro ℓ cur
      have hrange : List.range (fuel + 1) = 0 :: (List.range fuel).map (· + 1) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        cases i <;> simp
      rw [hrange, List.foldl_cons, List.foldl_map]
      have hst : (fun x y => step ℓ x (y + 1)) = step ℓ := rfl
      rw [hst]
      simp only [gfHalfDegAux]
      by_cases h : ℓ ≤ 2 * cur
      · have hs : step ℓ cur 0 = cur := by simp [step, h]
        rw [hs, ite_eq_left_of_eq_true _ _ (eq_true h), ih ℓ cur, gfHalfDegAux_of_le fuel ℓ cur h]
      · have hs : step ℓ cur 0 = 3 * cur := by simp [step, h]
        rw [hs, ite_eq_right_of_eq_false _ _ (eq_false h), ih ℓ (3 * cur)]
  have hstep_pt : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => step p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary := by
    let encS := encPair (encPair encUnary encUnary) encUnary
    have hℓ : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encS encUnary :=
      (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hcur : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encS encUnary :=
      (snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary)
    have hle := binary_le' (unary_to_binary.comp hℓ)
      (unary_to_binary.comp (unary_mul' (const 2) hcur))
    exact (hle.ite' hcur (unary_mul' (const 3) hcur)).of_enc_eq fun p => congrArg encUnary <| by
      dsimp only [step, Function.comp_apply]
      by_cases h : p.1.1 ≤ 2 * p.1.2 <;> simp [h]
  let inv : ℕ → List ℕ → ℕ → Prop := fun ℓ _ acc => acc ≤ max 1 (3 * ℓ)
  have hbase : ∀ ℓ, inv ℓ [] 1 := fun _ => le_max_left _ _
  have hpres : ∀ ℓ consumed acc a, consumed ++ [a] <+: List.range (ℓ + 1) → inv ℓ consumed acc →
      inv ℓ (consumed ++ [a]) (step ℓ acc a) := by
    intro ℓ _ acc _ _ hinv
    dsimp only [inv, step] at hinv ⊢
    split_ifs with h
    · exact hinv
    · have : 3 * acc ≤ 3 * ℓ := by omega
      exact this.trans (le_max_right _ _)
  have hsize : PolyBounded (fun ℓ : ℕ => (encUnary ℓ).length) (fun ℓ => max 1 (3 * ℓ)) := by
    have hL : PolyBounded (fun ℓ : ℕ => (encUnary ℓ).length) (fun ℓ => ℓ) := by
      simpa [encUnary_apply] using (PolyBounded.self (size := fun ℓ : ℕ => (encUnary ℓ).length))
    exact ((PolyBounded.const 3).mul hL |>.add (.const 1)).mono fun ℓ => by omega
  have hbound : ∀ ℓ consumed acc, consumed <+: List.range (ℓ + 1) → inv ℓ consumed acc →
      (encUnary acc).length ≤ max 1 (3 * ℓ) := by
    intro ℓ _ acc _ hinv; simpa only [encUnary_apply, List.length_replicate] using hinv
  have hf := (foldlWith_spec (encA := encUnary) (step := step)
    id' (range.comp (unary_add' id' (const 1))) (const 1) hstep_pt
    inv hbase hpres hsize hbound).1
  exact hf.of_enc_eq fun ℓ => congrArg encUnary (hfold_eq (ℓ + 1) ℓ 1).symm

theorem computableInPolyTime_gfAdd :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => gfAdd p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let encIn := encPair encUnary (encPair encBits encBits)
  have hd : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) encIn encUnary :=
    fst encUnary (encPair encBits encBits)
  have ha : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) encIn encBits :=
    (fst encBits encBits).comp (snd encUnary (encPair encBits encBits))
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) encIn encBits :=
    (snd encBits encBits).comp (snd encUnary (encPair encBits encBits))
  have hp := fst encIn encUnary
  have hi := snd encIn encUnary
  have hbit := bool_xor.comp ((bitsGetDWithInput (ha.comp hp) hi false).prod
    (bitsGetDWithInput (hb.comp hp) hi false))
  exact (bitsOfList_poly.comp (mapWithInput_gf (range.comp hd) hbit)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_gfMulX :
    ComputableInPolyTime (fun p : ℕ × List Bool => gfMulX p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encIn := encPair encUnary encBits
  have hh := fst encUnary encBits
  have ha := snd encUnary encBits
  have hd := unary_mul' (const 2) hh
  have htop := bitsGetDWithInput ha (unary_sub' hd (const 1)) false
  have hp := fst encIn encUnary
  have hi := snd encIn encUnary
  have hprev := bitsGetDWithInput (ha.comp hp) (unary_sub' hi (const 1)) false
  have htop' := htop.comp hp
  have hbit := (unary_beq hi (const 0)).ite' htop'
    ((unary_beq hi (hh.comp hp)).ite' (bool_xor.comp (hprev.prod htop')) hprev)
  exact (bitsOfList_poly.comp (mapWithInput_gf (range.comp hd) hbit)).of_enc_eq fun ⟨h, a⟩ =>
    congrArg encBits <| List.map_congr_left fun i _ => by
      dsimp only [Function.comp_apply]; simp [beq_iff_eq]

theorem computableInPolyTime_gfMul :
    ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => gfMul p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encBits encBits)) encBits := by
  let encIn := encPair encUnary (encPair encBits encBits)
  have hh : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.1) encIn encUnary :=
    fst encUnary (encPair encBits encBits)
  have ha : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.1) encIn encBits :=
    (fst encBits encBits).comp (snd encUnary (encPair encBits encBits))
  have hb : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => p.2.2) encIn encBits :=
    (snd encBits encBits).comp (snd encUnary (encPair encBits encBits))
  have hd := unary_mul' (const 2) hh
  have hinit : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => List.replicate (2 * p.1) false) encIn encBits :=
    (bitsOfList_poly.comp (ComputableInPolyTime.replicate hd (const false))).of_enc_eq fun _ => rfl
  let step : (ℕ × List Bool × List Bool) → List Bool → ℕ → List Bool := fun par acc j =>
    let acc' := gfMulX par.1 acc
    if par.2.1.getD (2 * par.1 - 1 - j) false then gfAdd (2 * par.1) acc' par.2.2 else acc'
  have hstep_pt : ComputableInPolyTime
      (fun q : ((ℕ × List Bool × List Bool) × List Bool) × ℕ => step q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encBits) encUnary) encBits := by
    have hpar := (fst encIn encBits).comp (fst (encPair encIn encBits) encUnary)
    have hacc := (snd encIn encBits).comp (fst (encPair encIn encBits) encUnary)
    have hj := snd (encPair encIn encBits) encUnary
    have hhS := hh.comp hpar
    have hdS := hd.comp hpar
    have haS := ha.comp hpar
    have hbS := hb.comp hpar
    have hacc' := computableInPolyTime_gfMulX.comp (hhS.prod hacc)
    have hbit := bitsGetDWithInput haS (unary_sub' (unary_sub' hdS (const 1)) hj) false
    have hadded := computableInPolyTime_gfAdd.comp (hdS.prod (hacc'.prod hbS))
    exact (hbit.ite' hadded hacc').of_enc_eq fun _ => rfl
  let inv : (ℕ × List Bool × List Bool) → List ℕ → List Bool → Prop :=
    fun par _ acc => acc.length = 2 * par.1
  have hbase : ∀ par, inv par [] (List.replicate (2 * par.1) false) := fun _ => by simp [inv]
  have hpres : ∀ par consumed acc j, consumed ++ [j] <+: List.range (2 * par.1) →
      inv par consumed acc → inv par (consumed ++ [j]) (step par acc j) := by
    intro par _ acc j _ _
    dsimp only [inv, step]
    split_ifs
    · exact gfAdd_length (2 * par.1) _ _
    · exact gfMulX_length par.1 _
  have hsize : PolyBounded (fun p : ℕ × List Bool × List Bool => (encIn p).length)
      (fun p => 2 * p.1) := by
    have h1 (p : ℕ × List Bool × List Bool) : p.1 ≤ (encIn p).length := by
      have h := length_le_encPair_left encUnary (encPair encBits encBits) p
      simpa only [encUnary_apply, List.length_replicate] using h
    exact ((PolyBounded.const 2).mul PolyBounded.self).mono fun p => by
      have := h1 p; omega
  have hbound : ∀ par consumed acc, consumed <+: List.range (2 * par.1) → inv par consumed acc →
      (encBits acc).length ≤ 2 * par.1 := by
    intro par _ acc _ hinv; simpa only [encBits_apply] using hinv.le
  exact (foldlWith_spec (encA := encUnary) (step := step)
    id' (range.comp hd) hinit hstep_pt inv hbase hpres hsize hbound).1

theorem computableInPolyTime_gfHash3Bits :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => gfHash3Bits p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encBits encBits)) encBits := by
  let encIn := encPair (encPair encUnary encUnary) (encPair encBits encBits)
  have h1 := fst (encPair encUnary encUnary) (encPair encBits encBits)
  have h2 := snd (encPair encUnary encUnary) (encPair encBits encBits)
  have hh := (fst encUnary encUnary).comp h1
  have hk := (snd encUnary encUnary).comp h1
  have hseed := (fst encBits encBits).comp h2
  have hx := (snd encBits encBits).comp h2
  have hd := unary_mul' (const 2) hh
  have ha := bitsTakeWithInput hseed hd
  have hb := bitsTakeWithInput (bitsDropWithInput hseed hd) hd
  have hc := bitsTakeWithInput (bitsDropWithInput hseed (unary_mul' (const 2) hd)) hd
  have hx2 := computableInPolyTime_gfMul.comp (hh.prod (hx.prod hx))
  have hax2 := computableInPolyTime_gfMul.comp (hh.prod (ha.prod hx2))
  have hbx := computableInPolyTime_gfMul.comp (hh.prod (hb.prod hx))
  have hsum := computableInPolyTime_gfAdd.comp
    (hd.prod (hax2.prod (computableInPolyTime_gfAdd.comp (hd.prod (hbx.prod hc)))))
  exact (bitsTakeWithInput hsum hk).of_enc_eq fun _ => rfl

end CslibFrontier.Probability
