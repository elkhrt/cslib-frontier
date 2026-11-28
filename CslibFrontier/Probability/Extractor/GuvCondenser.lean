module

public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Foundations.FieldTheory.Finite.TrinomialCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Binomial GUV Condenser over Trinomial Binary Fields

Constructs the Guruswami–Umans–Vadhan (GUV) polynomial-evaluation condenser over the explicit
trinomial binary fields `Cslib.TrinomialField a` (degree `w = 2 * 3 ^ a`) using the explicit
irreducible binomial modulus `E(Y) = Y ^ (3 ^ r) - ζ`, where `ζ = AdjoinRoot.root (trinomial a)`
is a primitive `3 ^ (a + 1)`-th root of unity.

Because `CharP (TrinomialField a) 2` and `D = 3 ^ r` is odd, squaring a degree-`< D` polynomial
modulo `Y ^ D - ζ` has zero index collisions: coefficient `j < D` equals `c_{j / 2} ^ 2` for even
`j` and `ζ * c_{(j + D) / 2} ^ 2` for odd `j`. Iterating `b` squarings computes
`f(Y) ^ (2 ^ b) mod E(Y)` in deterministic polynomial time.

## Main definitions

* `CslibFrontier.Probability.Extractor.guvModulus`: explicit irreducible binomial `X ^ (3 ^ r) - C
  ζ`.
* `CslibFrontier.Probability.Extractor.guvSquareCoeffs`, `guvCondBits`: zero-collision
  polynomial-time
  bit-list realization of the GUV condenser.
* `CslibFrontier.Probability.Extractor.guvCond`: mathematical GUV condenser on fixed-length bit
  strings.

## Main results

* `CslibFrontier.Probability.Extractor.irreducible_guvModulus`: irreducibility of `X ^ (3 ^ r) - C
  ζ` over
  `Cslib.TrinomialField a` for all `a, r : ℕ`.
* `CslibFrontier.Probability.Extractor.isSource_guvCond`: min-entropy condensing guarantee for
  `guvCond`.
* `CslibFrontier.Probability.Extractor.guvCondBits_ofFn`: exact agreement of `guvCondBits` and
  `guvCond`.
* `CslibFrontier.Probability.Extractor.computableInPolyTime_guvCondBits`: polynomial-time
  certificate.
-/

public section

namespace CslibFrontier.Probability.Extractor

open CslibFrontier.Foundations.FieldTheory.Finite

open Cslib Cslib.BinaryField Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open Finset Polynomial Turing.MultiTapeTM ComputableInPolyTime
open scoped NNReal

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Explicit irreducible binomial `X ^ (3 ^ r) - C ζ` over `TrinomialField a` -/

/-- The primitive `3 ^ (a + 1)`-th root of unity `ζ = AdjoinRoot.root (trinomial a)`. -/
@[expose] noncomputable def trinomialRoot (a : ℕ) : TrinomialField a :=
  AdjoinRoot.root (trinomial a)

/-- The explicit GUV extension modulus `E(Y) = Y ^ (3 ^ r) - C ζ` over `TrinomialField a`. -/
@[expose] noncomputable def guvModulus (a r : ℕ) : Polynomial (TrinomialField a) :=
  X ^ (3 ^ r) - C (trinomialRoot a)

/-- `guvModulus a r` is monic. -/
theorem monic_guvModulus (a r : ℕ) : (guvModulus a r).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by positivity)

/-- `guvModulus a r` has degree `3 ^ r`. -/
theorem natDegree_guvModulus (a r : ℕ) : (guvModulus a r).natDegree = 3 ^ r :=
  Polynomial.natDegree_X_pow_sub_C (trinomialRoot a)

/-- In `TrinomialField a`, `ζ ^ (3 ^ (a + 1)) = 1`. -/
private theorem trinomialRoot_pow_succ (a : ℕ) :
    (trinomialRoot a) ^ (3 ^ (a + 1)) = 1 := by
  have h0 : aeval (trinomialRoot a) ((X ^ (3 ^ a) + 1) * trinomial a) = 0 := by
    rw [map_mul, trinomialRoot, AdjoinRoot.aeval_eq (trinomial a), AdjoinRoot.mk_self, mul_zero]
  rw [mul_trinomial_eq, map_add, map_pow, aeval_X, map_one] at h0
  exact CharTwo.add_eq_zero.mp h0

/-- In `TrinomialField a`, `ζ ^ (3 ^ a) ≠ 1`. -/
private theorem trinomialRoot_pow_ne_one (a : ℕ) :
    (trinomialRoot a) ^ (3 ^ a) ≠ 1 := by
  intro h
  have h1 : 3 ^ a < 2 * 3 ^ a := by have := Nat.one_le_pow a 3 (by decide); omega
  have h0 : 0 < 2 * 3 ^ a := by omega
  have hne : (⟨3 ^ a, h1⟩ : Fin (2 * 3 ^ a)) ≠ ⟨0, h0⟩ := by
    intro heq
    have hv : (3 ^ a : ℕ) = 0 := congrArg Fin.val heq
    have := Nat.one_le_pow a 3 (by decide)
    omega
  have hb1 : TrinomialField.basis a ⟨3 ^ a, h1⟩ = (trinomialRoot a) ^ (3 ^ a) :=
    TrinomialField.basis_apply a ⟨3 ^ a, h1⟩
  have hb0 : TrinomialField.basis a ⟨0, h0⟩ = 1 := by
    rw [TrinomialField.basis_apply a ⟨0, h0⟩, pow_zero]
  exact hne ((TrinomialField.basis a).injective (by rw [hb1, hb0, h]))

/-- **Irreducibility of `Y ^ (3 ^ r) - ζ` over `TrinomialField a`** for all `a, r : ℕ`. -/
theorem irreducible_guvModulus (a r : ℕ) : Irreducible (guvModulus a r) := by
  have hmon : (guvModulus a r).Monic := monic_guvModulus a r
  have hdeg : (guvModulus a r).natDegree = 3 ^ r := natDegree_guvModulus a r
  have hne0 : guvModulus a r ≠ 0 := hmon.ne_zero
  have hnu : ¬ IsUnit (guvModulus a r) := by
    intro hu
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at hd0
    exact absurd hd0 (by positivity)
  refine ⟨hnu, fun p q hpq => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hpu, hqu⟩ := hboth
  have hp0 : p ≠ 0 := fun h => hne0 (hpq.trans (by rw [h, zero_mul]))
  have hq0 : q ≠ 0 := fun h => hne0 (hpq.trans (by rw [h, mul_zero]))
  obtain ⟨g, hg_irr, hgdvd_p⟩ := WfDvdMonoid.exists_irreducible_factor hpu hp0
  have hgdvd : g ∣ guvModulus a r := hgdvd_p.trans ⟨q, hpq⟩
  have hg_pos : 0 < g.natDegree := by
    by_contra hle
    have hg0d : g.natDegree = 0 := by omega
    have hg0 : g ≠ 0 := hg_irr.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg0d] at hg0
    exact hg_irr.not_isUnit (Polynomial.eq_C_of_natDegree_eq_zero hg0d ▸
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hg0 (by simp [h]))))
  have hq_pos : 0 < q.natDegree := by
    by_contra hle
    have hq0d : q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq0d] at hqu hq0
    exact hqu (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h => hq0 (by simp [h]))))
  have hg_lt : g.natDegree < 3 ^ r := by
    have h1 : g.natDegree ≤ p.natDegree := Polynomial.natDegree_le_of_dvd hgdvd_p hp0
    have h2 : p.natDegree + q.natDegree = 3 ^ r := by
      rw [← hdeg, hpq, Polynomial.natDegree_mul hp0 hq0]
    omega
  -- Pass to the finite field extension `L = AdjoinRoot g` over `TrinomialField a`.
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let L := AdjoinRoot g
  let : Field L := AdjoinRoot.instField
  let pb := AdjoinRoot.powerBasis hg_irr.ne_zero
  let : Fintype L := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  let β : L := AdjoinRoot.root g
  have hβ_pow : β ^ (3 ^ r) = algebraMap (TrinomialField a) L (trinomialRoot a) := by
    have h0 : AdjoinRoot.mk g (guvModulus a r) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr hgdvd
    rw [guvModulus, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
    exact h0
  have hβ_pow_one : β ^ (3 ^ (a + r + 1)) = 1 := by
    have hexp : 3 ^ (a + r + 1) = 3 ^ r * 3 ^ (a + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp, pow_mul, hβ_pow, ← map_pow, trinomialRoot_pow_succ, map_one]
  have hβ_pow_ne : β ^ (3 ^ (a + r)) ≠ 1 := by
    have hexp : 3 ^ (a + r) = 3 ^ r * 3 ^ a := by rw [← pow_add]; congr 1; omega
    rw [hexp, pow_mul, hβ_pow, ← map_pow]
    intro heq
    have h1 : (trinomialRoot a) ^ (3 ^ a) = 1 :=
      (algebraMap (TrinomialField a) L).injective (heq.trans (map_one _).symm)
    exact trinomialRoot_pow_ne_one a h1
  have hord_β : orderOf β = 3 ^ (a + r + 1) := by
    have hdvd : orderOf β ∣ 3 ^ (a + r + 1) := orderOf_dvd_of_pow_eq_one hβ_pow_one
    obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
    by_cases hj : j ≤ a + r
    · exfalso
      have hdvd2 : orderOf β ∣ 3 ^ (a + r) := by
        rw [hj_eq]; exact Nat.pow_dvd_pow 3 hj
      exact hβ_pow_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd2)
    · have : j = a + r + 1 := by omega
      rw [hj_eq, this]
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hβ_pow_one
    exact zero_ne_one hβ_pow_one
  let u : Lˣ := Units.mk0 β hβ0
  have hord_u : orderOf u = 3 ^ (a + r + 1) := by
    rw [← orderOf_units, Units.val_mk0, hord_β]
  have hcard_L : Fintype.card L = 2 ^ (2 * 3 ^ a * g.natDegree) := by
    have h1 : Fintype.card L = (Fintype.card (TrinomialField a)) ^ g.natDegree := by
      rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin]
      rfl
    rw [h1, TrinomialField.card a, ← pow_mul]
  have hcard_units : Fintype.card Lˣ = 2 ^ (2 * 3 ^ a * g.natDegree) - 1 := by
    rw [Fintype.card_units, hcard_L]
  have hdvd_card : 3 ^ (a + r + 1) ∣ 2 ^ (2 * 3 ^ a * g.natDegree) - 1 := by
    rw [← hord_u, ← hcard_units]
    exact orderOf_dvd_card
  have h2_pow : (2 : ZMod (3 ^ (a + r + 1))) ^ (2 * 3 ^ a * g.natDegree) = 1 := by
    have hcast : ((2 ^ (2 * 3 ^ a * g.natDegree) - 1 : ℕ) : ZMod (3 ^ (a + r + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_card
    have hge1 : 1 ≤ 2 ^ (2 * 3 ^ a * g.natDegree) := Nat.one_le_pow _ 2 two_pos
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  have hord_dvd : orderOf (2 : ZMod (3 ^ (a + r + 1))) ∣ 2 * 3 ^ a * g.natDegree :=
    orderOf_dvd_of_pow_eq_one h2_pow
  rw [orderOf_two_zmod_three_pow (a + r)] at hord_dvd
  have hfactor : 2 * 3 ^ (a + r) = (2 * 3 ^ a) * 3 ^ r := by rw [pow_add]; ring
  rw [hfactor] at hord_dvd
  have h3r_dvd : 3 ^ r ∣ g.natDegree :=
    (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 * 3 ^ a)).mp hord_dvd
  have h3r_le : 3 ^ r ≤ g.natDegree := Nat.le_of_dvd hg_pos h3r_dvd
  omega

/-- For `1 ≤ r`, `guvModulus a r` has no roots in `TrinomialField a`. -/
theorem eval_guvModulus_ne_zero {a r : ℕ} (hr : 1 ≤ r) (y : TrinomialField a) :
    (guvModulus a r).eval y ≠ 0 := by
  intro heval
  have hdvd : (X - C y) ∣ guvModulus a r := Polynomial.dvd_iff_isRoot.mpr heval
  rcases (irreducible_guvModulus a r).dvd_iff.mp hdvd with hu | hassoc
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact one_ne_zero hdeg
  · obtain ⟨u, hu⟩ := hassoc
    have hu_deg : (u : Polynomial (TrinomialField a)).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    have hdeg := congrArg Polynomial.natDegree hu
    rw [Polynomial.natDegree_mul (monic_guvModulus a r).ne_zero u.ne_zero, hu_deg, add_zero,
      natDegree_guvModulus, Polynomial.natDegree_X_sub_C] at hdeg
    have hge : 3 ≤ 3 ^ r := by
      calc 3 = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega

/-! ### 2. Zero-collision squaring modulo `Y ^ (3 ^ r) - ζ` -/

/-- One step of squaring a coefficient list of length `D = 3 ^ r` (odd) modulo `Y ^ D + ζ`:
coordinate `j` becomes `c_{j/2} ^ 2` for even `j` and `ζ * c_{(j + D)/2} ^ 2` for odd `j`. -/
@[expose] def guvSquareCoeffs (tab : List (List (List Bool))) (coeffs : List (List Bool)) :
    List (List Bool) :=
  let D := coeffs.length
  (List.range D).map fun j =>
    if j % 2 == 0 then
      let c := coeffs.getD (j / 2) []
      fieldMul tab c c
    else
      let c := coeffs.getD ((j + D) / 2) []
      fieldMul tab [false, true] (fieldMul tab c c)

/-- `guvSquareCoeffs` preserves the coefficient-list length `D`. -/
@[simp]
theorem length_guvSquareCoeffs (tab : List (List (List Bool))) (coeffs : List (List Bool)) :
    (guvSquareCoeffs tab coeffs).length = coeffs.length := by
  simp [guvSquareCoeffs]

/-- Every coefficient produced by `guvSquareCoeffs` has length `tab.length`. -/
theorem length_mem_guvSquareCoeffs {tab : List (List (List Bool))} {coeffs : List (List Bool)}
    {w : List Bool} (hw : w ∈ guvSquareCoeffs tab coeffs) : w.length = tab.length := by
  simp only [guvSquareCoeffs, List.mem_map, List.mem_range] at hw
  obtain ⟨j, _, rfl⟩ := hw
  split_ifs <;> simp [length_fieldMul]

/-- `[false, true]` represents `trinomialRoot a` in `TrinomialField.basis a`. -/
private theorem fieldOfBits_trinomialRoot (a : ℕ) :
    fieldOfBits (TrinomialField.basis a) [false, true] = trinomialRoot a := by
  have h1 : 1 < 2 * 3 ^ a := by have := Nat.one_le_pow a 3 (by decide); omega
  rw [fieldOfBits, BinaryField.ofBits, Fintype.sum_eq_single (⟨1, h1⟩ : Fin (2 * 3 ^ a))]
  · simp [TrinomialField.basis_apply, trinomialRoot, bitEquiv_symm_true]
  · intro u hu
    rcases eq_or_ne u.1 0 with h0 | hne0
    · simp [h0, bitEquiv_symm_false]
    · have hge2 : 2 ≤ u.1 := by
        have : u.1 ≠ 1 := fun h => hu (Fin.ext h)
        omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
        bitEquiv_symm_false, zero_smul]

/-- The polynomial over `TrinomialField a` associated to a coefficient list `coeffs`. -/
private noncomputable def polyOfCoeffLists (a : ℕ) (coeffs : List (List Bool)) :
    Polynomial (TrinomialField a) :=
  ∑ i : Fin coeffs.length, C (fieldOfBits (TrinomialField.basis a) coeffs[i.1]) * X ^ i.1

private theorem degree_polyOfCoeffLists_lt (a : ℕ) (coeffs : List (List Bool)) :
    (polyOfCoeffLists a coeffs).degree < coeffs.length := by
  unfold polyOfCoeffLists
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  refine (Polynomial.degree_C_mul_X_pow_le i.1 _).trans_lt ?_
  exact_mod_cast i.2

private theorem eval_polyOfCoeffLists (a : ℕ) (coeffs : List (List Bool)) (y : List Bool) :
    (polyOfCoeffLists a coeffs).eval (fieldOfBits (TrinomialField.basis a) y) =
      fieldOfBits (TrinomialField.basis a) (hornerBits (trinomialTable a) coeffs y) := by
  rw [fieldOfBits_hornerBits (isMulTable_trinomialTable a), polyOfCoeffLists]
  change (Polynomial.evalRingHom (fieldOfBits (TrinomialField.basis a) y)) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

private theorem sum_sq_char_two {R : Type*} [CommRing R] [CharP R 2] {ι : Type*}
    (s : Finset ι) (f : ι → R) : (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, ih]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    rw [h2, zero_mul, zero_mul, add_zero]

/-- Correctness of one zero-collision squaring step modulo `guvModulus a r`:
`polyOfCoeffLists a (guvSquareCoeffs (trinomialTable a) coeffs) ≡ (polyOfCoeffLists a coeffs) ^ 2`
modulo `guvModulus a r`. -/
private theorem mk_polyOfCoeffLists_guvSquareCoeffs (a r : ℕ) {coeffs : List (List Bool)}
    (hlen : coeffs.length = 3 ^ r) :
    AdjoinRoot.mk (guvModulus a r)
        (polyOfCoeffLists a (guvSquareCoeffs (trinomialTable a) coeffs)) =
      (AdjoinRoot.mk (guvModulus a r) (polyOfCoeffLists a coeffs)) ^ 2 := by
  set D := 3 ^ r
  have hD_odd : D % 2 = 1 := by
    have : Odd (3 ^ r) := Odd.pow (by decide : Odd 3)
    exact Nat.odd_iff.mp this
  have htab := isMulTable_trinomialTable a
  have : Fact (Irreducible (guvModulus a r)) := ⟨irreducible_guvModulus a r⟩
  let : Field (AdjoinRoot (guvModulus a r)) := AdjoinRoot.instField
  have hX_pow : AdjoinRoot.mk (guvModulus a r) (X ^ D) =
      AdjoinRoot.mk (guvModulus a r) (C (trinomialRoot a)) := by
    have h0 : AdjoinRoot.mk (guvModulus a r) (X ^ D - C (trinomialRoot a)) = 0 :=
      AdjoinRoot.mk_self
    rwa [map_sub, sub_eq_zero] at h0
  have : CharP (AdjoinRoot (guvModulus a r)) 2 :=
    charP_of_injective_algebraMap (AdjoinRoot.of (guvModulus a r)).injective 2
  have hmk_sq : (AdjoinRoot.mk (guvModulus a r) (polyOfCoeffLists a coeffs)) ^ 2 =
      ∑ i : Fin coeffs.length,
        AdjoinRoot.mk (guvModulus a r)
          (C (fieldOfBits (TrinomialField.basis a) coeffs[i.1] ^ 2) * X ^ (2 * i.1)) := by
    rw [polyOfCoeffLists, map_sum, sum_sq_char_two]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, mul_pow, ← map_pow, ← map_pow, ← map_pow, ← pow_mul, mul_comm i.1 2]
  rw [hmk_sq, polyOfCoeffLists, map_sum]
  have hlen_sq : (guvSquareCoeffs (trinomialTable a) coeffs).length = D := by
    rw [length_guvSquareCoeffs, hlen]
  have hbij_fwd (j : Fin D) : (if j.1 % 2 = 0 then j.1 / 2 else (j.1 + D) / 2) < D := by
    split_ifs <;> omega
  let e : Fin (guvSquareCoeffs (trinomialTable a) coeffs).length ≃ Fin coeffs.length :=
    { toFun := fun j => ⟨if j.1 % 2 = 0 then j.1 / 2 else (j.1 + D) / 2, by
        rw [hlen]; exact hbij_fwd ⟨j.1, hlen_sq ▸ j.2⟩⟩
      invFun := fun i => ⟨if 2 * i.1 < D then 2 * i.1 else 2 * i.1 - D, by
        rw [hlen_sq]; have hi : i.1 < D := hlen ▸ i.2; split_ifs <;> omega⟩
      left_inv := fun j => by
        apply Fin.ext
        have hj : j.1 < D := hlen_sq ▸ j.2
        dsimp only
        by_cases he : j.1 % 2 = 0
        · have h2 : 2 * (j.1 / 2) = j.1 := by omega
          simp only [he, ↓reduceIte, h2, hj]
        · have h2 : 2 * ((j.1 + D) / 2) = j.1 + D := by omega
          simp only [he, ↓reduceIte, h2, show ¬ j.1 + D < D by omega]
          omega
      right_inv := fun i => by
        apply Fin.ext
        have hi : i.1 < D := hlen ▸ i.2
        dsimp only
        by_cases hl : 2 * i.1 < D
        · simp only [hl, ↓reduceIte, show (2 * i.1) % 2 = 0 by omega]
          omega
        · simp only [hl, ↓reduceIte, show ¬ (2 * i.1 - D) % 2 = 0 by omega]
          omega }
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have hj_lt : j.1 < coeffs.length := by rw [hlen, ← hlen_sq]; exact j.2
  have hget : (guvSquareCoeffs (trinomialTable a) coeffs)[j.1] =
      if j.1 % 2 == 0 then
        fieldMul (trinomialTable a) (coeffs.getD (j.1 / 2) []) (coeffs.getD (j.1 / 2) [])
      else
        fieldMul (trinomialTable a) [false, true]
          (fieldMul (trinomialTable a) (coeffs.getD ((j.1 + coeffs.length) / 2) [])
            (coeffs.getD ((j.1 + coeffs.length) / 2) [])) := by
    simp [guvSquareCoeffs]
  rw [hget]
  by_cases he : j.1 % 2 = 0
  · have hidx : (e j).1 = j.1 / 2 := by simp [e, he]
    have h2 : 2 * (e j).1 = j.1 := by omega
    have hlt_c : j.1 / 2 < coeffs.length := by omega
    have hc_get : coeffs.getD (j.1 / 2) [] = coeffs[(e j).1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_c, Option.getD_some]
      congr 1; exact hidx.symm
    simp only [he, beq_self_eq_true, ↓reduceIte, hc_get, fieldOfBits_fieldMul htab, ← sq, h2]
  · have hidx : (e j).1 = (j.1 + D) / 2 := by simp [e, he]
    have h2 : 2 * (e j).1 = D + j.1 := by omega
    have hlt_c : (j.1 + coeffs.length) / 2 < coeffs.length := by rw [hlen]; omega
    have hc_get : coeffs.getD ((j.1 + coeffs.length) / 2) [] = coeffs[(e j).1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_c, Option.getD_some]
      congr 1; rw [hidx, hlen]
    have hbe : (j.1 % 2 == 0) = false := beq_false_of_ne he
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, hc_get, fieldOfBits_fieldMul htab,
      fieldOfBits_trinomialRoot, ← sq, h2, pow_add, map_mul, hX_pow]
    ring

/-- Polynomial-time certificate for one squaring step `guvSquareCoeffs`. -/
@[fun_prop]
theorem computableInPolyTime_guvSquareCoeffs :
    ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) => guvSquareCoeffs p.1 p.2)
      (encPair encTable (encList encBits)) (encList encBits) := by
  unfold guvSquareCoeffs
  set encP := encPair encTable (encList encBits)
  have hlen : ComputableInPolyTime
      (fun p : List (List (List Bool)) × List (List Bool) => p.2.length) encP encUnary := by
    fun_prop
  refine mapWithInput (range.comp hlen) ?_
  set encQ := encPair encP encUnary
  have hcond : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List (List Bool)) × ℕ => (q.2 % 2 == 0))
      encQ encBool := by fun_prop
  have htab : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List (List Bool)) × ℕ => q.1.1) encQ encTable := by
    fun_prop
  have hlist : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List (List Bool)) × ℕ => q.1.2)
      encQ (encList encBits) := by fun_prop
  have heven_idx : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List (List Bool)) × ℕ => q.2 / 2) encQ encUnary := by
    fun_prop
  have hodd_idx : ComputableInPolyTime
      (fun q : (List (List (List Bool)) × List (List Bool)) × ℕ => (q.2 + q.1.2.length) / 2)
      encQ encUnary := by fun_prop
  have hce := listGetDWithInput hlist heven_idx []
  have hco := listGetDWithInput hlist hodd_idx []
  have hthen := computableInPolyTime_fieldMul' htab hce hce
  have helse := computableInPolyTime_fieldMul' htab (const [false, true])
    (computableInPolyTime_fieldMul' htab hco hco)
  exact ComputableInPolyTime.ite hcond hthen helse

/-- Iterated `2 ^ b`-th powering of a degree-`< D` polynomial coefficient list mod `Y ^ D + ζ`. -/
@[expose] def guvPowCoeffs (tab : List (List (List Bool))) (b : ℕ) (coeffs : List (List Bool)) :
    List (List Bool) :=
  (guvSquareCoeffs tab)^[b] coeffs

private theorem length_guvPowCoeffs (tab : List (List (List Bool))) (b : ℕ)
    (coeffs : List (List Bool)) : (guvPowCoeffs tab b coeffs).length = coeffs.length := by
  induction b generalizing coeffs with
  | zero => rfl
  | succ b ih =>
    rw [guvPowCoeffs, Function.iterate_succ_apply]
    exact (ih _).trans (length_guvSquareCoeffs tab coeffs)

private theorem mk_polyOfCoeffLists_guvPowCoeffs (a r b : ℕ) {coeffs : List (List Bool)}
    (hlen : coeffs.length = 3 ^ r) :
    AdjoinRoot.mk (guvModulus a r)
        (polyOfCoeffLists a (guvPowCoeffs (trinomialTable a) b coeffs)) =
      (AdjoinRoot.mk (guvModulus a r) (polyOfCoeffLists a coeffs)) ^ (2 ^ b) := by
  induction b generalizing coeffs with
  | zero => simp [guvPowCoeffs]
  | succ b ih =>
    have hstep : guvPowCoeffs (trinomialTable a) (b + 1) coeffs =
        guvPowCoeffs (trinomialTable a) b (guvSquareCoeffs (trinomialTable a) coeffs) :=
      Function.iterate_succ_apply _ _ _
    rw [hstep, ih ((length_guvSquareCoeffs _ _).trans hlen),
      mk_polyOfCoeffLists_guvSquareCoeffs a r hlen, ← pow_mul, ← pow_succ']

/-- Executable polynomial-time bit-list realization of the GUV condenser:
given unary `(limb, D, b, M)` and bit strings `(x, y)`, splits `x` into `D` chunks of width
`2 * limb`, computes `M` iterated `(2 ^ b)`-th powers modulo `Y ^ D + ζ`, evaluates each at `y`,
and concatenates the `M` resulting `(2 * limb)`-bit words. -/
@[expose] def guvCondBits (limb D b M : ℕ) (x y : List Bool) : List Bool :=
  let tab := trinomialTableOfLimb limb
  let w := 2 * limb
  let p0 := Cslib.BitString.listRows D w x
  let st := (List.replicate M true).foldl
    (fun (acc : List (List Bool) × List Bool) _ =>
      (guvPowCoeffs tab b acc.1, acc.2 ++ hornerBits tab acc.1 y))
    (p0, [])
  st.2

/-- Length of `guvCondBits limb D b M x y` equals `M * (2 * limb)` when `1 ≤ limb`. -/
theorem length_guvCondBits {limb : ℕ} (hlimb : 1 ≤ limb) (D b M : ℕ) (x y : List Bool) :
    (guvCondBits limb D b M x y).length = M * (2 * limb) := by
  unfold guvCondBits
  have htab : (trinomialTableOfLimb limb).length = 2 * limb := length_trinomialTableOfLimb hlimb
  have hloop : ∀ k : ℕ,
      (((List.replicate k true).foldl
        (fun (acc : List (List Bool) × List Bool) _ =>
          (guvPowCoeffs (trinomialTableOfLimb limb) b acc.1,
            acc.2 ++ hornerBits (trinomialTableOfLimb limb) acc.1 y))
        (Cslib.BitString.listRows D (2 * limb) x, [])).2).length = k * (2 * limb) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_append, ih, length_hornerBits, htab]
      ring
  exact hloop M

private theorem guvCondBits_loop_spec (limb D b M : ℕ) (x y : List Bool) :
    let tab := trinomialTableOfLimb limb
    let p0 := Cslib.BitString.listRows D (2 * limb) x
    let st := (List.replicate M true).foldl
      (fun (acc : List (List Bool) × List Bool) _ =>
        (guvPowCoeffs tab b acc.1, acc.2 ++ hornerBits tab acc.1 y))
      (p0, [])
    st.1 = (guvPowCoeffs tab b)^[M] p0 ∧
      st.2 = ((List.range M).map fun j =>
        hornerBits tab ((guvPowCoeffs tab b)^[j] p0) y).flatten := by
  induction M with
  | zero => simp
  | succ M ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton]
    refine ⟨?_, ?_⟩
    · rw [ih.1, Function.iterate_succ_apply']
    · rw [ih.1, ih.2]

private theorem length_encList_eq_of_const {w : ℕ} (l : List (List Bool))
    (hl : ∀ u ∈ l, u.length = w) : (encList encBits l).length = l.length * (2 * w + 1) := by
  induction l with
  | nil => simp
  | cons u us ih =>
    simp only [encList_cons, List.length_append, length_frame, encBits_apply,
      hl u List.mem_cons_self, ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)), List.length_cons]
    ring

private theorem length_le_encList_length {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

private theorem computableInPolyTime_guvPowCoeffs_uniform :
    ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List (List Bool) =>
        guvPowCoeffs p.1.1 p.1.2 p.2)
      (encPair (encPair encTable encUnary) (encList encBits)) (encList encBits) := by
  unfold guvPowCoeffs
  set encIn := encPair (encPair encTable encUnary) (encList encBits)
  have htab : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List (List Bool) => p.1.1) encIn encTable := by
    simpa only [Function.comp_def] using (fst _ _).fst'
  have hb : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List (List Bool) => p.1.2) encIn encUnary := by
    simpa only [Function.comp_def] using (fst _ _).snd'
  have hinit : ComputableInPolyTime
      (fun p : (List (List (List Bool)) × ℕ) × List (List Bool) => p.2)
      encIn (encList encBits) := snd _ _
  have hB : PolyBounded (fun p : (List (List (List Bool)) × ℕ) × List (List Bool) =>
      (encIn p).length)
      (fun p => (encList encBits p.2).length + p.2.length * (2 * p.1.1.length + 1)) := by
    refine PolyBounded.of_forall_le 4 2 fun p => ?_
    have henc : (encIn p).length =
        2 * (2 * (encList (encList encBits) p.1.1).length + 1 + p.1.2) + 1 +
          (encList encBits p.2).length := by
      simp [encIn, encTable, encUnary_apply]
    set N := (encIn p).length
    have h1 : (encList encBits p.2).length ≤ N := by omega
    have h2 : p.2.length ≤ N := (length_le_encList_length encBits p.2).trans h1
    have h3 : p.1.1.length ≤ N :=
      (length_le_encList_length (encList encBits) p.1.1).trans (by omega)
    have hmul : p.2.length * (2 * p.1.1.length + 1) ≤ (N + 1) * (2 * (N + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1_sq : (encList encBits p.2).length ≤ (N + 1) ^ 2 :=
      h1.trans (by nlinarith)
    have hmul_sq : p.2.length * (2 * p.1.1.length + 1) ≤ 2 * (N + 1) ^ 2 := by
      calc p.2.length * (2 * p.1.1.length + 1)
          ≤ (N + 1) * (2 * (N + 1)) := hmul
        _ = 2 * (N + 1) ^ 2 := by ring
    omega
  have hres := iterateWith (encPar := encTable) (encState := encList encBits)
    (par := fun p => p.1.1) (count := fun p => p.1.2) (init := fun p => p.2)
    (step := guvSquareCoeffs) htab hb hinit computableInPolyTime_guvSquareCoeffs hB fun p i _ => by
      cases i with
      | zero =>
        exact Nat.le_add_right _ _
      | succ i =>
        rw [Function.iterate_succ_apply',
          length_encList_eq_of_const _ (fun w hw => length_mem_guvSquareCoeffs hw),
          length_guvSquareCoeffs,
          show ((guvSquareCoeffs p.1.1)^[i] p.2).length = p.2.length from
            length_guvPowCoeffs p.1.1 i p.2]
        exact Nat.le_add_left _ _
  exact hres

/-- **Polynomial-time certificate for `guvCondBits`**: computable in polynomial time uniformly
in unary `(limb, D, b, M)` and bit strings `(x, y)`. -/
@[fun_prop]
theorem computableInPolyTime_guvCondBits :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        guvCondBits p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
        (encPair encBits encBits)) encBits := by
  unfold guvCondBits
  set encIn := encPair (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))
    (encPair encBits encBits)
  set encPar := encPair encTable (encPair encUnary encBits)
  set encState := encPair (encList encBits) encBits
  have hpar : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        (trinomialTableOfLimb p.1.1.1, p.1.2.1, p.2.2)) encIn encPar := by fun_prop
  have hlist : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        List.replicate p.1.2.2 true) encIn encBits := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
        (Cslib.BitString.listRows p.1.1.2 (2 * p.1.1.1) p.2.1, ([] : List Bool)))
      encIn encState := by
    have hrows : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
          Cslib.BitString.listRows p.1.1.2 (2 * p.1.1.1) p.2.1) encIn (encList encBits) :=
      bitsRowsWithInput (by fun_prop) (by fun_prop) (by fun_prop)
    exact hrows.prod (const [])
  let step (par : List (List (List Bool)) × ℕ × List Bool)
      (acc : List (List Bool) × List Bool) (_ : Bool) : List (List Bool) × List Bool :=
    (guvPowCoeffs par.1 par.2.1 acc.1, acc.2 ++ hornerBits par.1 acc.1 par.2.2)
  have hstep : ComputableInPolyTime
      (fun r : ((List (List (List Bool)) × ℕ × List Bool) × (List (List Bool) × List Bool)) ×
        Bool => step r.1.1 r.1.2 r.2)
      (encPair (encPair encPar encState) encBool) encState := by
    unfold step
    set encR := encPair (encPair encPar encState) encBool
    have htab : ComputableInPolyTime
        (fun r : ((List (List (List Bool)) × ℕ × List Bool) × (List (List Bool) × List Bool)) ×
          Bool => r.1.1.1) encR encTable := by fun_prop
    have hb : ComputableInPolyTime
        (fun r : ((List (List (List Bool)) × ℕ × List Bool) × (List (List Bool) × List Bool)) ×
          Bool => r.1.1.2.1) encR encUnary := by fun_prop
    have hy : ComputableInPolyTime
        (fun r : ((List (List (List Bool)) × ℕ × List Bool) × (List (List Bool) × List Bool)) ×
          Bool => r.1.1.2.2) encR encBits := by fun_prop
    have hacc1 : ComputableInPolyTime
        (fun r : ((List (List (List Bool)) × ℕ × List Bool) × (List (List Bool) × List Bool)) ×
          Bool => r.1.2.1) encR (encList encBits) := by fun_prop
    have hacc2 : ComputableInPolyTime
        (fun r : ((List (List (List Bool)) × ℕ × List Bool) × (List (List Bool) × List Bool)) ×
          Bool => r.1.2.2) encR encBits := by fun_prop
    have hpow : ComputableInPolyTime
        (fun r : ((List (List (List Bool)) × ℕ × List Bool) × (List (List Bool) × List Bool)) ×
          Bool => guvPowCoeffs r.1.1.1 r.1.1.2.1 r.1.2.1) encR (encList encBits) := by
      simpa only [Function.comp_def] using
        computableInPolyTime_guvPowCoeffs_uniform.comp ((htab.prod hb).prod hacc1)
    have hev := computableInPolyTime_hornerBits' htab hacc1 hy
    exact hpow.prod (bitsAppend hacc2 hev)
  have hB : PolyBounded
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) => (encIn p).length)
      (fun p => 2 * (p.1.1.2 * (2 * (2 * p.1.1.1 + 2) + 1)) + 1 +
        p.1.2.2 * (2 * p.1.1.1 + 2)) := by
    have hcomp : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) =>
          2 * (p.1.1.2 * (2 * (2 * p.1.1.1 + 2) + 1)) + 1 + p.1.2.2 * (2 * p.1.1.1 + 2))
        encIn encUnary := by fun_prop
    exact hcomp.polyBounded
  have hfold := foldlWith (encA := encBool) (encL := encBits)
    (step := step) hpar hlist hinit hstep hB fun p k hk => by
      simp only [List.take_replicate, encState, length_encPair, encBits_apply]
      set m := min k p.1.2.2
      have hm_le : m ≤ p.1.2.2 := Nat.min_le_right k p.1.2.2
      have hspec := guvCondBits_loop_spec p.1.1.1 p.1.1.2 p.1.2.1 m p.2.1 p.2.2
      set tab := trinomialTableOfLimb p.1.1.1
      set p0 := Cslib.BitString.listRows p.1.1.2 (2 * p.1.1.1) p.2.1
      have htab_le : tab.length ≤ 2 * p.1.1.1 + 2 := length_trinomialTableOfLimb_le p.1.1.1
      have hp0_len : p0.length = p.1.1.2 := by simp [p0, Cslib.BitString.listRows]
      have hp0_mem : ∀ w ∈ p0, w.length = 2 * p.1.1.1 := by
        intro w hw
        simp only [p0, Cslib.BitString.listRows, List.mem_map, List.mem_range] at hw
        obtain ⟨_, _, rfl⟩ := hw
        simp
      have hiter_len : ∀ j, ((guvPowCoeffs tab p.1.2.1)^[j] p0).length = p.1.1.2 := by
        intro j
        induction j with
        | zero => exact hp0_len
        | succ j ih => rw [Function.iterate_succ_apply', length_guvPowCoeffs, ih]
      have hiter_mem : ∀ j, ∀ w ∈ (guvPowCoeffs tab p.1.2.1)^[j] p0,
          w.length ≤ 2 * p.1.1.1 + 2 := by
        rcases Nat.eq_zero_or_pos p.1.2.1 with hb0 | hbpos
        · have hiter_id : ∀ j, (guvPowCoeffs tab p.1.2.1)^[j] p0 = p0 := by
            intro j
            induction j with
            | zero => rfl
            | succ j ih =>
              rw [Function.iterate_succ_apply', ih, hb0, guvPowCoeffs, Function.iterate_zero_apply]
          intro j w hw
          rw [hiter_id j] at hw
          exact (hp0_mem w hw).le.trans (by omega)
        · intro j
          cases j with
          | zero => intro w hw; exact (hp0_mem w hw).le.trans (by omega)
          | succ j =>
            intro w hw
            rw [Function.iterate_succ_apply'] at hw
            have hsucc : p.1.2.1 = (p.1.2.1 - 1) + 1 := by omega
            rw [hsucc, guvPowCoeffs, Function.iterate_succ_apply'] at hw
            exact (length_mem_guvSquareCoeffs hw).le.trans htab_le
      have hlen_enc_le : ∀ (l : List (List Bool)), (∀ w ∈ l, w.length ≤ 2 * p.1.1.1 + 2) →
          (encList encBits l).length ≤ l.length * (2 * (2 * p.1.1.1 + 2) + 1) := by
        intro l hl
        induction l with
        | nil => simp
        | cons w ws ih =>
          simp only [encList_cons, List.length_append, length_frame, encBits_apply,
            List.length_cons]
          have hw := hl w List.mem_cons_self
          have hws := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
          nlinarith
      have h1 : (encList encBits ((List.replicate m true).foldl
          (step (tab, p.1.2.1, p.2.2)) (p0, [])).1).length ≤
          p.1.1.2 * (2 * (2 * p.1.1.1 + 2) + 1) := by
        have hst1 : ((List.replicate m true).foldl
            (step (tab, p.1.2.1, p.2.2)) (p0, [])).1 = (guvPowCoeffs tab p.1.2.1)^[m] p0 :=
          hspec.1
        rw [hst1]
        exact (hlen_enc_le _ (hiter_mem m)).trans (by rw [hiter_len m])
      have h2 : (((List.replicate m true).foldl
          (step (tab, p.1.2.1, p.2.2)) (p0, [])).2).length ≤ p.1.2.2 * (2 * p.1.1.1 + 2) := by
        have hst2 : ((List.replicate m true).foldl
            (step (tab, p.1.2.1, p.2.2)) (p0, [])).2 =
            ((List.range m).map fun j =>
              hornerBits tab ((guvPowCoeffs tab p.1.2.1)^[j] p0) p.2.2).flatten :=
          hspec.2
        rw [hst2, List.length_flatten, List.map_map]
        have hsum : ((List.range m).map (fun j =>
            (hornerBits tab ((guvPowCoeffs tab p.1.2.1)^[j] p0) p.2.2).length)).sum =
            m * tab.length := by
          have hconst : (List.range m).map (fun j =>
              (hornerBits tab ((guvPowCoeffs tab p.1.2.1)^[j] p0) p.2.2).length) =
              List.replicate m tab.length := by
            apply List.ext_getElem (by simp)
            intro j hj _
            simp [length_hornerBits]
          rw [hconst, List.sum_replicate, smul_eq_mul]
        rw [show ((List.map (List.length ∘ fun j =>
            hornerBits tab ((guvPowCoeffs tab p.1.2.1)^[j] p0) p.2.2) (List.range m)).sum) =
            m * tab.length from hsum]
        exact Nat.mul_le_mul hm_le htab_le
      omega
  exact hfold.snd'

/-! ### 3. Mathematical GUV condenser and min-entropy condensing proof -/

/-- Mathematical GUV condenser on fixed-length bit strings:
maps `x : BitString n` and seed `y : BitString (2 * 3 ^ a)` to `M` blocks of `2 * 3 ^ a` bits
(via `guvCondBits`). -/
@[expose] def guvCond (n a r b M : ℕ) (x : BitString n) (y : BitString (2 * 3 ^ a)) :
    BitString (M * (2 * 3 ^ a)) :=
  Cslib.BitString.ofList (M * (2 * 3 ^ a)) (guvCondBits (3 ^ a) (3 ^ r) b M (List.ofFn x)
    (List.ofFn y))

/-- Exact agreement between `guvCondBits` and `guvCond` on `List.ofFn`. -/
theorem guvCondBits_ofFn (n a r b M : ℕ) (x : BitString n) (y : BitString (2 * 3 ^ a)) :
    guvCondBits (3 ^ a) (3 ^ r) b M (List.ofFn x) (List.ofFn y) =
      List.ofFn (guvCond n a r b M x y) := by
  symm
  exact Cslib.BitString.ofFn_ofList
    (length_guvCondBits (Nat.one_le_pow a 3 (by decide)) (3 ^ r) b M (List.ofFn x) (List.ofFn y))

/-- The `j`-th output block of `guvCond` viewed in `TrinomialField a`. -/
private noncomputable def guvPoly (n a r b : ℕ) (x : BitString n) (j : ℕ) :
    Polynomial (TrinomialField a) :=
  polyOfCoeffLists a ((guvPowCoeffs (trinomialTable a) b)^[j]
    (Cslib.BitString.listRows (3 ^ r) (2 * 3 ^ a) (List.ofFn x)))

private theorem degree_guvPoly_lt (n a r b : ℕ) (x : BitString n) (j : ℕ) :
    (guvPoly n a r b x j).degree < (3 ^ r : ℕ) := by
  have hlen : ((guvPowCoeffs (trinomialTable a) b)^[j]
      (Cslib.BitString.listRows (3 ^ r) (2 * 3 ^ a) (List.ofFn x))).length = 3 ^ r := by
    induction j with
    | zero => simp [Cslib.BitString.listRows]
    | succ j ih => rw [Function.iterate_succ_apply', length_guvPowCoeffs, ih]
  rw [← hlen]
  exact degree_polyOfCoeffLists_lt a _

private theorem mk_guvPoly (n a r b : ℕ) (x : BitString n) (j : ℕ) :
    AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x j) =
      (AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x 0)) ^ ((2 ^ b) ^ j) := by
  have hlen_all : ∀ k : ℕ, ((guvPowCoeffs (trinomialTable a) b)^[k]
      (Cslib.BitString.listRows (3 ^ r) (2 * 3 ^ a) (List.ofFn x))).length = 3 ^ r := by
    intro k
    induction k with
    | zero => simp [Cslib.BitString.listRows]
    | succ k ih => rw [Function.iterate_succ_apply', length_guvPowCoeffs, ih]
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : guvPoly n a r b x (j + 1) =
        polyOfCoeffLists a (guvPowCoeffs (trinomialTable a) b
          ((guvPowCoeffs (trinomialTable a) b)^[j]
            (Cslib.BitString.listRows (3 ^ r) (2 * 3 ^ a) (List.ofFn x)))) := by
      rw [guvPoly, Function.iterate_succ_apply']
    rw [hstep, mk_polyOfCoeffLists_guvPowCoeffs a r b (hlen_all j)]
    exact (congrArg (· ^ (2 ^ b)) ih).trans (by rw [← pow_mul, pow_succ])

private theorem guvPoly_zero_injective {n a r b : ℕ} (hn : n ≤ 3 ^ r * (2 * 3 ^ a)) :
    Function.Injective
      (fun x : BitString n => AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x 0)) := by
  intro x y hmk
  dsimp only at hmk
  have h0 : AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x 0 - guvPoly n a r b y 0) = 0 := by
    rw [map_sub, hmk, sub_self]
  have hdvd : guvModulus a r ∣ guvPoly n a r b x 0 - guvPoly n a r b y 0 :=
    AdjoinRoot.mk_eq_zero.mp h0
  have hsub_deg : (guvPoly n a r b x 0 - guvPoly n a r b y 0).degree < (guvModulus a r).degree := by
    rw [Polynomial.degree_eq_natDegree (monic_guvModulus a r).ne_zero, natDegree_guvModulus]
    exact (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (degree_guvPoly_lt n a r b x 0) (degree_guvPoly_lt n a r b y 0))
  have hpeq : guvPoly n a r b x 0 = guvPoly n a r b y 0 := by
    by_contra hne
    have hge := Polynomial.degree_le_of_dvd hdvd (sub_ne_zero.mpr hne)
    exact not_lt_of_ge hge hsub_deg
  funext i
  have hw0 : 0 < 2 * 3 ^ a := by positivity
  have hq_lt : i.1 / (2 * 3 ^ a) < 3 ^ r := (Nat.div_lt_iff_lt_mul hw0).mpr (lt_of_lt_of_le i.2 hn)
  have hcoeff := congrArg (fun p => p.coeff (i.1 / (2 * 3 ^ a))) hpeq
  have hget_coeff (z : BitString n) :
      (guvPoly n a r b z 0).coeff (i.1 / (2 * 3 ^ a)) =
        fieldOfBits (TrinomialField.basis a)
          (Cslib.BitString.listRow (2 * 3 ^ a) (i.1 / (2 * 3 ^ a)) (List.ofFn z)) := by
    unfold guvPoly polyOfCoeffLists
    simp only [Function.iterate_zero_apply]
    change (Polynomial.lcoeff (TrinomialField a) (i.1 / (2 * 3 ^ a))) _ = _
    rw [map_sum]
    have hlen : (Cslib.BitString.listRows (3 ^ r) (2 * 3 ^ a) (List.ofFn z)).length = 3 ^ r := by
      simp [Cslib.BitString.listRows]
    rw [Finset.sum_eq_single (⟨i.1 / (2 * 3 ^ a), hlen.symm ▸ hq_lt⟩ :
        Fin (Cslib.BitString.listRows (3 ^ r) (2 * 3 ^ a) (List.ofFn z)).length)]
    · simp [Polynomial.lcoeff_apply, Cslib.BitString.listRows]
    · intro k _ hk
      have hne : k.1 ≠ i.1 / (2 * 3 ^ a) := fun h => hk (Fin.ext h)
      simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hget_coeff x, hget_coeff y] at hcoeff
  have hbit := congrArg (fun v => TrinomialField.equivBits a v
    ⟨i.1 % (2 * 3 ^ a), Nat.mod_lt i.1 hw0⟩) hcoeff
  simp only [equivBits_fieldOfBits_trinomial,
    Cslib.BitString.getD_listRow (Nat.mod_lt i.1 hw0)] at hbit
  have hidx : i.1 / (2 * 3 ^ a) * (2 * 3 ^ a) + i.1 % (2 * 3 ^ a) = i.1 := by
    rw [mul_comm]; exact Nat.div_add_mod i.1 (2 * 3 ^ a)
  have hlt_len : i.1 / (2 * 3 ^ a) * (2 * 3 ^ a) + i.1 % (2 * 3 ^ a) < n := hidx.symm ▸ i.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt_len]), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlt_len]), Option.getD_some,
    List.getElem_ofFn, List.getElem_ofFn] at hbit
  simpa only [Fin.ext_iff, hidx] using hbit

/-- Decoding `BitString (M * (2 * 3 ^ a))` as `Fin M → TrinomialField a`. -/
private noncomputable def guvOutEquiv (a M : ℕ) :
    BitString (M * (2 * 3 ^ a)) ≃ (Fin M → TrinomialField a) :=
  (Cslib.BitString.blocksEquiv (m := M) (k := 2 * 3 ^ a)).trans
    (Equiv.piCongrRight fun _ => (TrinomialField.equivBits a).toEquiv.symm)

private theorem guvOutEquiv_guvCond (n a r b M : ℕ) (x : BitString n)
    (y : BitString (2 * 3 ^ a)) (j : Fin M) :
    guvOutEquiv a M (guvCond n a r b M x y) j =
      (guvPoly n a r b x j.1).eval ((TrinomialField.equivBits a).symm y) := by
  rw [← fieldOfBits_trinomial_ofFn a y, guvPoly, eval_polyOfCoeffLists]
  apply (TrinomialField.equivBits a).injective
  simp only [guvOutEquiv, Equiv.trans_apply, Equiv.piCongrRight_apply, AddEquiv.toEquiv_eq_coe]
  change (TrinomialField.equivBits a)
      ((TrinomialField.equivBits a).symm
        (Cslib.BitString.blocksEquiv (m := M) (k := 2 * 3 ^ a) (guvCond n a r b M x y) j)) = _
  rw [AddEquiv.apply_symm_apply]
  funext k
  rw [equivBits_fieldOfBits_trinomial]
  set tab := trinomialTable a
  set p0 := Cslib.BitString.listRows (3 ^ r) (2 * 3 ^ a) (List.ofFn x)
  have hspec := (guvCondBits_loop_spec (3 ^ a) (3 ^ r) b M (List.ofFn x) (List.ofFn y)).2
  have hblock : Cslib.BitString.blocksEquiv (m := M) (k := 2 * 3 ^ a)
      (guvCond n a r b M x y) j k =
      (guvCondBits (3 ^ a) (3 ^ r) b M (List.ofFn x) (List.ofFn y)).getD
        (j.1 * (2 * 3 ^ a) + k.1) false := by
    simp [Cslib.BitString.blocksEquiv_apply, Cslib.BitString.block_apply, guvCond,
      Cslib.BitString.ofList, Nat.add_comm, Nat.mul_comm]
  rw [hblock]
  have hcond_eq : guvCondBits (3 ^ a) (3 ^ r) b M (List.ofFn x) (List.ofFn y) =
      ((List.range M).map fun t =>
        hornerBits tab ((guvPowCoeffs tab b)^[t] p0) (List.ofFn y)).flatten := hspec
  rw [hcond_eq]
  have hflat_get : ∀ (L : List (List Bool)), (∀ u ∈ L, u.length = 2 * 3 ^ a) →
      ∀ (j' : ℕ) (hj' : j' < L.length),
        L.flatten.getD (j' * (2 * 3 ^ a) + k.1) false = L[j'].getD k.1 false := by
    intro L
    induction L with
    | nil => intro _ j' hj'; simp at hj'
    | cons u us ih =>
      intro hL j' hj'
      have hu : u.length = 2 * 3 ^ a := hL u List.mem_cons_self
      cases j' with
      | zero =>
        simp only [Nat.zero_mul, zero_add, List.flatten_cons, List.getElem_cons_zero,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (hu.symm ▸ k.2)]
      | succ j' =>
        simp only [List.flatten_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
        have hge : u.length ≤ (j' + 1) * (2 * 3 ^ a) + k.1 := by rw [hu]; nlinarith
        rw [List.getElem?_append_right hge, hu,
          show (j' + 1) * (2 * 3 ^ a) + k.1 - 2 * 3 ^ a = j' * (2 * 3 ^ a) + k.1 by
            rw [Nat.add_mul, one_mul]; omega]
        simpa only [List.getD_eq_getElem?_getD] using
          ih (fun v hv => hL v (List.mem_cons_of_mem _ hv)) j' (by simp at hj'; omega)
  have hall_len : ∀ u ∈ (List.range M).map (fun t =>
      hornerBits tab ((guvPowCoeffs tab b)^[t] p0) (List.ofFn y)), u.length = 2 * 3 ^ a := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
    rw [length_hornerBits, length_trinomialTable]
  rw [hflat_get _ hall_len j.1 (by simp [j.2]), List.getElem_map, List.getElem_range]

/-- Base-`h` integer value of an exponent vector `e : Fin M → Fin h`. -/
private def baseHVal {M h : ℕ} (e : Fin M → Fin h) : ℕ :=
  ∑ j : Fin M, (e j).1 * h ^ j.1

private theorem baseHVal_lt {M h : ℕ} (e : Fin M → Fin h) : baseHVal e < h ^ M := by
  induction M with
  | zero => simp [baseHVal]
  | succ M ih =>
    unfold baseHVal
    rw [Fin.sum_univ_castSucc, pow_succ]
    have h1 : ∑ j : Fin M, (e j.castSucc).1 * h ^ j.1 < h ^ M := ih (fun j => e j.castSucc)
    have h2 : (e (Fin.last M)).1 + 1 ≤ h := (e (Fin.last M)).2
    have h3 : (e (Fin.last M)).1 * h ^ M + h ^ M ≤ h ^ M * h := by
      calc (e (Fin.last M)).1 * h ^ M + h ^ M
          = ((e (Fin.last M)).1 + 1) * h ^ M := by ring
        _ ≤ h * h ^ M := Nat.mul_le_mul_right _ h2
        _ = h ^ M * h := mul_comm _ _
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private theorem baseHVal_injective {M h : ℕ} : Function.Injective (@baseHVal M h) := by
  induction M with
  | zero => intro e₁ e₂ _; funext i; exact i.elim0
  | succ M ih =>
    intro e₁ e₂ heq
    have hpos : 0 < h ^ M := by
      rcases Nat.eq_zero_or_pos h with rfl | hh
      · exact (e₁ (Fin.last M)).elim0
      · positivity
    have hsplit (e : Fin (M + 1) → Fin h) :
        baseHVal e = baseHVal (fun j : Fin M => e j.castSucc) +
          (e (Fin.last M)).1 * h ^ M := by
      simp [baseHVal, Fin.sum_univ_castSucc]
    rw [hsplit e₁, hsplit e₂] at heq
    have h1 := baseHVal_lt (fun j : Fin M => e₁ j.castSucc)
    have h2 := baseHVal_lt (fun j : Fin M => e₂ j.castSucc)
    have hdiv := congrArg (· / h ^ M) heq
    have hmod := congrArg (· % h ^ M) heq
    rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, zero_add, zero_add] at hdiv
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    have hpre := ih hmod
    funext i
    refine Fin.lastCases (Fin.ext hdiv) (fun j => congrFun hpre j) i

/-- **Multivariate polynomial vanishing lemma for GUV**: given `A` of size `< D_Y * h ^ M` over
`TrinomialField a` and `1 ≤ r`, there exists a family `q₀ : (Fin M → Fin h) → (TrinomialField a)[Y]`
of polynomials of degree `< D_Y` not all divisible by `guvModulus a r`, such that
`∑ e, (q₀ e).eval y * ∏ j, (z j) ^ (e j) = 0` for every `(y, z) ∈ A`. -/
private theorem exists_guv_vanishing_poly {a r D_Y M h : ℕ} (hr : 1 ≤ r)
    (A : Finset (TrinomialField a × (Fin M → TrinomialField a)))
    (hA : #A < D_Y * h ^ M) :
    ∃ q₀ : (Fin M → Fin h) → Polynomial (TrinomialField a),
      (∃ e, ¬ guvModulus a r ∣ q₀ e) ∧
      (∀ e, (q₀ e).degree < D_Y) ∧
      (∀ p ∈ A, ∑ e : Fin M → Fin h, (q₀ e).eval p.1 * ∏ j : Fin M, (p.2 j) ^ (e j).1 = 0) := by
  let V := (Fin D_Y × (Fin M → Fin h)) → TrinomialField a
  let W := A → TrinomialField a
  let evalMap : V →ₗ[TrinomialField a] W :=
    { toFun := fun c p =>
        ∑ idx : Fin D_Y × (Fin M → Fin h),
          c idx * p.1.1 ^ idx.1.1 * ∏ j : Fin M, (p.1.2 j) ^ (idx.2 j).1
      map_add' := fun c₁ c₂ => by
        funext p
        change ∑ idx, (c₁ idx + c₂ idx) * p.1.1 ^ idx.1.1 * _ =
          (∑ idx, c₁ idx * p.1.1 ^ idx.1.1 * _) + ∑ idx, c₂ idx * p.1.1 ^ idx.1.1 * _
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun s c => by
        funext p
        change ∑ idx, (s * c idx) * p.1.1 ^ idx.1.1 * _ =
          s * ∑ idx, c idx * p.1.1 ^ idx.1.1 * _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring }
  have hfin_V : Module.finrank (TrinomialField a) V = D_Y * h ^ M := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  have hfin_W : Module.finrank (TrinomialField a) W = #A := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hker_pos : 0 < Module.finrank (TrinomialField a) (LinearMap.ker evalMap) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker evalMap
    have hrange_le : Module.finrank (TrinomialField a) (LinearMap.range evalMap) ≤
        Module.finrank (TrinomialField a) W := Submodule.finrank_le _
    omega
  obtain ⟨c, hc_mem, hc_ne⟩ : ∃ c ∈ LinearMap.ker evalMap, c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hbot : LinearMap.ker evalMap = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx => hall x hx
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  let qInit : (Fin M → Fin h) → Polynomial (TrinomialField a) := fun e =>
    ∑ d : Fin D_Y, C (c (d, e)) * X ^ d.1
  have hqInit_ne : ∃ e, qInit e ≠ 0 := by
    have ⟨idx, hidx⟩ : ∃ idx, c idx ≠ 0 := by
      by_contra hall; push Not at hall; exact hc_ne (funext hall)
    refine ⟨idx.2, fun h0 => hidx ?_⟩
    have hcoeff := congrArg (fun p => p.coeff idx.1.1) h0
    simp only [qInit, Polynomial.coeff_zero] at hcoeff
    change (Polynomial.lcoeff (TrinomialField a) idx.1.1)
      (∑ d : Fin D_Y, C (c (d, idx.2)) * X ^ d.1) = 0 at hcoeff
    rw [map_sum] at hcoeff
    rw [Finset.sum_eq_single idx.1] at hcoeff
    · simpa [Polynomial.lcoeff_apply] using hcoeff
    · intro d _ hd
      have hne : d.1 ≠ idx.1.1 := fun h => hd (Fin.ext h)
      simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hqInit_deg : ∀ e, (qInit e).degree < D_Y := by
    intro e
    unfold qInit
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro d _
    exact (Polynomial.degree_C_mul_X_pow_le d.1 _).trans_lt (by exact_mod_cast d.2)
  have hqInit_vanish : ∀ p ∈ A,
      ∑ e : Fin M → Fin h, (qInit e).eval p.1 * ∏ j : Fin M, (p.2 j) ^ (e j).1 = 0 := by
    intro p hp
    have hev := congrFun (LinearMap.mem_ker.mp hc_mem) ⟨p, hp⟩
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hev
    rw [Fintype.sum_prod_type_right] at hev
    rw [← hev]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [qInit]
    change (Polynomial.evalRingHom p.1) (∑ d : Fin D_Y, C (c (d, e)) * X ^ d.1) * _ = _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  set E := guvModulus a r
  have hE_mon : E.Monic := monic_guvModulus a r
  have hE_deg : E.natDegree = 3 ^ r := natDegree_guvModulus a r
  have hE_pos : 0 < E.natDegree := by rw [hE_deg]; positivity
  have hdescend : ∀ N : ℕ, ∀ q : (Fin M → Fin h) → Polynomial (TrinomialField a),
      (∑ e : Fin M → Fin h, (q e).natDegree) = N →
      (∃ e, q e ≠ 0) →
      (∀ e, (q e).degree < D_Y) →
      (∀ p ∈ A, ∑ e : Fin M → Fin h, (q e).eval p.1 * ∏ j : Fin M, (p.2 j) ^ (e j).1 = 0) →
      ∃ q₀ : (Fin M → Fin h) → Polynomial (TrinomialField a),
        (∃ e, ¬ E ∣ q₀ e) ∧
        (∀ e, (q₀ e).degree < D_Y) ∧
        (∀ p ∈ A, ∑ e : Fin M → Fin h, (q₀ e).eval p.1 * ∏ j : Fin M, (p.2 j) ^ (e j).1 = 0) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro q hN hne hdeg hvan
      by_cases hall : ∀ e, E ∣ q e
      · let q' : (Fin M → Fin h) → Polynomial (TrinomialField a) := fun e => q e /ₘ E
        have hmul (e : Fin M → Fin h) : E * q' e = q e := by
          have hrem := Polynomial.modByMonic_add_div (q e) E
          rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hE_mon).mpr (hall e), zero_add] at hrem
        have hne' : ∃ e, q' e ≠ 0 := by
          obtain ⟨e, he⟩ := hne
          exact ⟨e, fun h0 => he (by rw [← hmul e, h0, mul_zero])⟩
        have hdeg_le (e : Fin M → Fin h) : (q' e).natDegree ≤ (q e).natDegree := by
          by_cases h0 : q' e = 0
          · simp [h0]
          · rw [← hmul e, Polynomial.natDegree_mul hE_mon.ne_zero h0]; omega
        have hdeg' : ∀ e, (q' e).degree < D_Y := by
          intro e
          by_cases h0 : q' e = 0
          · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree h0]
            have hqe0 : q e ≠ 0 := fun h => h0 (by
              have := hmul e
              rw [h] at this
              exact (mul_eq_zero.mp this).resolve_left hE_mon.ne_zero)
            have hlt := hdeg e
            rw [Polynomial.degree_eq_natDegree hqe0] at hlt
            exact lt_of_le_of_lt (by exact_mod_cast hdeg_le e) hlt
        have hvan' : ∀ p ∈ A,
            ∑ e : Fin M → Fin h, (q' e).eval p.1 * ∏ j : Fin M, (p.2 j) ^ (e j).1 = 0 := by
          intro p hp
          have hEv : E.eval p.1 ≠ 0 := eval_guvModulus_ne_zero hr p.1
          apply (mul_eq_zero.mp ?_).resolve_left hEv
          rw [Finset.mul_sum]
          have heq : ∑ e : Fin M → Fin h,
              E.eval p.1 * ((q' e).eval p.1 * ∏ j : Fin M, (p.2 j) ^ (e j).1) =
              ∑ e : Fin M → Fin h, (q e).eval p.1 * ∏ j : Fin M, (p.2 j) ^ (e j).1 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← mul_assoc, ← Polynomial.eval_mul, hmul e]
          rw [heq]
          exact hvan p hp
        have hsum_lt : ∑ e : Fin M → Fin h, (q' e).natDegree < N := by
          rw [← hN]
          obtain ⟨e₀, he₀⟩ := hne'
          refine Finset.sum_lt_sum (fun e _ => hdeg_le e) ⟨e₀, Finset.mem_univ _, ?_⟩
          rw [← hmul e₀, Polynomial.natDegree_mul hE_mon.ne_zero he₀]
          omega
        exact ih _ hsum_lt q' rfl hne' hdeg' hvan'
      · push Not at hall
        exact ⟨q, hall, hdeg, hvan⟩
  exact hdescend _ qInit rfl hqInit_ne hqInit_deg hqInit_vanish

/-- **GUV Condenser Min-Entropy Theorem**:
for any `n, a, r, b, M, eLog` with `1 ≤ r`, `1 ≤ eLog`,
`n ≤ 3 ^ r * (2 * 3 ^ a)`, `eLog + 2 ≤ 2 * 3 ^ a`,
`M * b + eLog + 2 ≤ k`, and `M * 3 ^ r * 2 ^ b * 2 ^ (eLog + 2) ≤ 2 ^ (2 * 3 ^ a)`,
for every `k`-source `src` on `BitString n`, the seed-output pair `(Y, guvCond src Y)` is a
`((2 * 3 ^ a + M * b : ℕ) - eLog - 3, 2 ^ (-eLog))`-source. -/
theorem isSource_guvCond {n a r b M eLog : ℕ} (hr : 1 ≤ r) (heLog : 1 ≤ eLog)
    (hn : n ≤ 3 ^ r * (2 * 3 ^ a)) (heLog_w : eLog + 2 ≤ 2 * 3 ^ a)
    {k : ℝ} (hM_k : ((M * b : ℕ) : ℝ) + (eLog : ℝ) + 2 ≤ k)
    (hw_bound : (M : ℝ) * (3 ^ r : ℝ) * (2 : ℝ) ^ b * (2 : ℝ) ^ (eLog + 2) ≤
      (2 : ℝ) ^ (2 * 3 ^ a))
    (src : PMF (BitString n)) (hsrc : k ≤ minEntropy src) :
    IsSource
      (src.bind fun x => (PMF.uniformOfFintype (BitString (2 * 3 ^ a))).map fun y =>
        (y, guvCond n a r b M x y))
      (((2 * 3 ^ a + M * b : ℕ) : ℝ) - (eLog : ℝ) - 3)
      ⟨(2 : ℝ) ^ (-(eLog : ℤ)), by positivity⟩ := by
  classical
  set w := 2 * 3 ^ a
  set D := 3 ^ r
  set h := 2 ^ b
  set D_Y := 2 ^ (w - eLog - 2)
  set δ : ℝ := (2 : ℝ) ^ (-(eLog : ℤ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ eLog := pow_le_pow_right₀ one_le_two heLog
    rw [show δ = ((2 : ℝ) ^ eLog)⁻¹ by simp [δ, zpow_neg], one_div]
    exact inv_anti₀ two_pos (by simpa using h1)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
  set J := src.bind fun x => (PMF.uniformOfFintype (BitString w)).map fun y =>
    (y, guvCond n a r b M x y)
  set k_out : ℝ := ((w + M * b : ℕ) : ℝ) - (eLog : ℝ) - 2
  have hk_out_pow : (2 : ℝ) ^ k_out = (D_Y : ℝ) * (h : ℝ) ^ M := by
    have hcast : k_out = ((w - eLog - 2 + M * b : ℕ) : ℝ) := by
      simp only [k_out]
      push_cast [Nat.cast_sub (show eLog ≤ w by omega),
        Nat.cast_sub (show 2 ≤ w - eLog by omega)]
      ring
    rw [hcast, Real.rpow_natCast, pow_add, mul_comm M b, pow_mul]
    simp only [D_Y, h, Nat.cast_pow, Nat.cast_ofNat]
  let S_heavy : Finset (BitString w × BitString (M * w)) :=
    Finset.univ.filter fun p => (2 : ℝ) ^ (-k_out) < (J p).toReal
  have hS_card : #S_heavy < D_Y * h ^ M := by
    by_cases hempty : S_heavy = ∅
    · rw [hempty, Finset.card_empty]
      have : 0 < D_Y := Nat.two_pow_pos _
      have : 0 < h ^ M := by positivity
      positivity
    · have hne : S_heavy.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      have hsum_gt : (#S_heavy : ℝ) * (2 : ℝ) ^ (-k_out) < ∑ p ∈ S_heavy, (J p).toReal := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_lt_sum_of_nonempty hne fun p hp => (Finset.mem_filter.mp hp).2
      have hsum_le : ∑ p ∈ S_heavy, (J p).toReal ≤ 1 := by
        calc ∑ p ∈ S_heavy, (J p).toReal
            ≤ ∑ p : BitString w × BitString (M * w), (J p).toReal :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
          _ = 1 := PMF.sum_toReal J
      have hlt_r : (#S_heavy : ℝ) < (2 : ℝ) ^ k_out := by
        rw [Real.rpow_neg zero_le_two] at hsum_gt
        have h1 : (#S_heavy : ℝ) * ((2 : ℝ) ^ k_out)⁻¹ < 1 := lt_of_lt_of_le hsum_gt hsum_le
        rwa [mul_inv_lt_iff₀ (by positivity), one_mul] at h1
      rw [hk_out_pow] at hlt_r
      exact_mod_cast hlt_r
  let φ : BitString w × BitString (M * w) ≃ TrinomialField a × (Fin M → TrinomialField a) :=
    Equiv.prodCongr (TrinomialField.equivBits a).toEquiv.symm (guvOutEquiv a M)
  let A : Finset (TrinomialField a × (Fin M → TrinomialField a)) := S_heavy.map φ.toEmbedding
  have hA_card : #A < D_Y * h ^ M := by rw [Finset.card_map]; exact hS_card
  obtain ⟨q₀, ⟨e₀, hne_dvd⟩, hq₀_deg, hq₀_van⟩ := exists_guv_vanishing_poly hr A hA_card
  have : Fact (Irreducible (guvModulus a r)) := ⟨irreducible_guvModulus a r⟩
  let K := AdjoinRoot (guvModulus a r)
  let : Field K := AdjoinRoot.instField
  let P : Polynomial K :=
    ∑ e : Fin M → Fin h, C (AdjoinRoot.mk (guvModulus a r) (q₀ e)) * Polynomial.X ^ baseHVal e
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hc := congrArg (fun p => p.coeff (baseHVal e₀)) hP0
    simp only [P, Polynomial.coeff_zero] at hc
    change (Polynomial.lcoeff K (baseHVal e₀)) _ = 0 at hc
    rw [map_sum, Finset.sum_eq_single e₀] at hc
    · simp only [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] at hc
      exact hne_dvd (AdjoinRoot.mk_eq_zero.mp hc)
    · intro e _ he
      have hne_val : baseHVal e ≠ baseHVal e₀ := fun h => he (baseHVal_injective h)
      simp [Polynomial.lcoeff_apply, coeff_C_mul, coeff_X_pow, hne_val.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_deg : P.natDegree < h ^ M := by
    have hdeg_lt : P.degree < (h ^ M : ℕ) := by
      unfold P
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro e _
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast baseHVal_lt e)
    rw [Polynomial.degree_eq_natDegree hP_ne] at hdeg_lt
    exact_mod_cast hdeg_lt
  let BadX : Finset (BitString n) :=
    Finset.univ.filter fun x => P.eval (AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x 0)) = 0
  have hBadX_card : #BadX ≤ h ^ M := by
    let img := BadX.image fun x => AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x 0)
    have hcard_eq : #BadX = #img :=
      (Finset.card_image_of_injective BadX (guvPoly_zero_injective hn)).symm
    have hsub : img.val ⊆ P.roots := by
      intro α hα
      have hmem : α ∈ img := hα
      rcases Finset.mem_image.mp hmem with ⟨x, hx, rfl⟩
      exact (Polynomial.mem_roots hP_ne).mpr (Finset.mem_filter.mp hx).2
    have hle : #img ≤ P.roots.card :=
      Multiset.card_le_card ((Multiset.le_iff_subset img.nodup).mpr hsub)
    calc #BadX = #img := hcard_eq
      _ ≤ P.roots.card := hle
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ h ^ M := hP_deg.le
  have hGood_y (x : BitString n) (hx : x ∉ BadX) :
      (#(Finset.univ.filter fun y : BitString w => (y, guvCond n a r b M x y) ∈ S_heavy) : ℝ) /
        (2 : ℝ) ^ w ≤ δ / 2 := by
    let Rx : Polynomial (TrinomialField a) :=
      ∑ e : Fin M → Fin h, q₀ e * ∏ j : Fin M, (guvPoly n a r b x j.1) ^ (e j).1
    have hRx_ne : Rx ≠ 0 := by
      intro h0
      have hmk0 : AdjoinRoot.mk (guvModulus a r) Rx = 0 := by rw [h0, map_zero]
      have hmk_eq : AdjoinRoot.mk (guvModulus a r) Rx =
          P.eval (AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x 0)) := by
        simp only [Rx, P]
        rw [map_sum]
        change _ = (Polynomial.evalRingHom _) _
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C,
          Polynomial.eval_X, map_mul, map_prod, map_pow]
        congr 1
        have hprod : (∏ j : Fin M, AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x j.1) ^
            (e j).1) = ∏ j : Fin M,
            (AdjoinRoot.mk (guvModulus a r) (guvPoly n a r b x 0)) ^ ((e j).1 * h ^ j.1) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [mk_guvPoly, ← pow_mul, mul_comm]
        rw [hprod, Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hmk_eq] at hmk0
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hmk0⟩)
    have hRx_deg : Rx.natDegree ≤ D_Y + M * D * h := by
      have hdeg_le : Rx.degree ≤ ((D_Y + M * D * h : ℕ) : WithBot ℕ) := by
        unfold Rx
        refine (Polynomial.degree_sum_le _ _).trans ?_
        rw [Finset.sup_le_iff]
        intro e _
        refine (Polynomial.degree_mul_le _ _).trans ?_
        have h1 : (q₀ e).degree ≤ (D_Y : WithBot ℕ) := (hq₀_deg e).le
        have h2 : (∏ j : Fin M, (guvPoly n a r b x j.1) ^ (e j).1).degree ≤
            ((M * D * h : ℕ) : WithBot ℕ) := by
          refine (Polynomial.degree_prod_le _ _).trans ?_
          calc ∑ j : Fin M, ((guvPoly n a r b x j.1) ^ (e j).1).degree
              ≤ ∑ j : Fin M, ((D * h : ℕ) : WithBot ℕ) := by
                refine Finset.sum_le_sum fun j _ => (Polynomial.degree_pow_le _ _).trans ?_
                have hdj : (guvPoly n a r b x j.1).degree ≤ (D : WithBot ℕ) :=
                  (degree_guvPoly_lt n a r b x j.1).le
                have hej : (e j).1 ≤ h := (e j).2.le
                have hns : (e j).1 • (guvPoly n a r b x j.1).degree ≤ (e j).1 • (D : WithBot ℕ) :=
                  nsmul_le_nsmul_right hdj (e j).1
                refine hns.trans ?_
                have : (e j).1 • (D : WithBot ℕ) = (((e j).1 * D : ℕ) : WithBot ℕ) := by
                  simp [nsmul_eq_mul]
                rw [this]
                exact_mod_cast (show (e j).1 * D ≤ D * h by
                  rw [mul_comm]; exact Nat.mul_le_mul_left D hej)
            _ = ((M * (D * h) : ℕ) : WithBot ℕ) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_mul]
            _ = ((M * D * h : ℕ) : WithBot ℕ) := by rw [mul_assoc]
        exact (add_le_add h1 h2).trans_eq (by push_cast; rfl)
      rw [Polynomial.degree_eq_natDegree hRx_ne] at hdeg_le
      exact_mod_cast hdeg_le
    let goodSet := Finset.univ.filter fun y : BitString w => (y, guvCond n a r b M x y) ∈ S_heavy
    let rootImg := goodSet.image (TrinomialField.equivBits a).symm
    have hcard_good : #goodSet ≤ D_Y + M * D * h := by
      have hsub : rootImg.val ⊆ Rx.roots := by
        intro α hα
        have hmem : α ∈ rootImg := hα
        rcases Finset.mem_image.mp hmem with ⟨y, hy, rfl⟩
        have hyS : (y, guvCond n a r b M x y) ∈ S_heavy := (Finset.mem_filter.mp hy).2
        have hφA : φ (y, guvCond n a r b M x y) ∈ A := Finset.mem_map.mpr ⟨_, hyS, rfl⟩
        have hvan := hq₀_van _ hφA
        refine (Polynomial.mem_roots hRx_ne).mpr ?_
        change (Polynomial.evalRingHom ((TrinomialField.equivBits a).symm y)) Rx = 0
        rw [map_sum]
        refine (Finset.sum_congr rfl fun e _ => ?_).trans hvan
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
          Polynomial.eval_pow, φ, Equiv.prodCongr_apply, Prod.map_apply, AddEquiv.toEquiv_eq_coe]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [guvOutEquiv_guvCond]
      calc #goodSet = #rootImg :=
            (Finset.card_image_of_injective goodSet
              (TrinomialField.equivBits a).symm.injective).symm
        _ ≤ Rx.roots.card := Multiset.card_le_card ((Multiset.le_iff_subset rootImg.nodup).mpr hsub)
        _ ≤ Rx.natDegree := Polynomial.card_roots' Rx
        _ ≤ D_Y + M * D * h := hRx_deg
    have hDY_div : (D_Y : ℝ) / (2 : ℝ) ^ w = δ / 4 := by
      have hpow : (2 : ℝ) ^ w = (D_Y : ℝ) * (2 : ℝ) ^ (eLog + 2) := by
        simp only [D_Y, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_add, show w - eLog - 2 + (eLog + 2) = w by omega]
      rw [hpow, div_mul_eq_div_div, div_self (by positivity), one_div,
        show δ = ((2 : ℝ) ^ eLog)⁻¹ by simp [δ, zpow_neg], pow_add]
      ring
    have hMDh_div : ((M * D * h : ℕ) : ℝ) / (2 : ℝ) ^ w ≤ δ / 4 := by
      rw [show δ = ((2 : ℝ) ^ eLog)⁻¹ by simp [δ, zpow_neg], div_le_iff₀ (by positivity)]
      have h4 : ((2 : ℝ) ^ eLog)⁻¹ / 4 = ((2 : ℝ) ^ (eLog + 2))⁻¹ := by
        rw [pow_add]; field_simp; norm_num
      rw [h4, mul_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have hw' : (M : ℝ) * (3 ^ r : ℝ) * (2 : ℝ) ^ b * (2 : ℝ) ^ (eLog + 2) ≤ (2 : ℝ) ^ w :=
        hw_bound
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, D, h]
      linarith
    calc (#goodSet : ℝ) / (2 : ℝ) ^ w
        ≤ ((D_Y + M * D * h : ℕ) : ℝ) / (2 : ℝ) ^ w := by gcongr
      _ = (D_Y : ℝ) / (2 : ℝ) ^ w + ((M * D * h : ℕ) : ℝ) / (2 : ℝ) ^ w := by
          push_cast; rw [add_div]
      _ ≤ δ / 4 + δ / 4 := add_le_add hDY_div.le hMDh_div
      _ = δ / 2 := by ring
  have hheavy_le : (J.toOuterMeasure {p | (2 : ℝ) ^ (-k_out) < (J p).toReal}).toReal ≤ δ := by
    have hJ_meas : (J.toOuterMeasure {p | (2 : ℝ) ^ (-k_out) < (J p).toReal}).toReal =
        ∑ x : BitString n, (src x).toReal *
          ((#(Finset.univ.filter fun y : BitString w =>
              (y, guvCond n a r b M x y) ∈ S_heavy) : ℝ) / (2 : ℝ) ^ w) := by
      rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.toOuterMeasure_ne_top _ _))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      congr 1
      have hcard_w : (Fintype.card (BitString w) : ℝ) = (2 : ℝ) ^ w := by
        simp [Fintype.card_bool, Fintype.card_fin]
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_heavy, Finset.mem_filter, Finset.mem_univ,
        true_and]
      split_ifs
      · rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_w,
          Nat.cast_one, one_div]
      · simp
    rw [hJ_meas]
    have hbad_mass : ∑ x ∈ BadX, (src x).toReal ≤ δ / 4 := by
      calc ∑ x ∈ BadX, (src x).toReal
          ≤ ∑ _x ∈ BadX, (2 : ℝ) ^ (-k) :=
            Finset.sum_le_sum fun x _ => (le_minEntropy_iff src).mp hsrc x
        _ = (#BadX : ℝ) * (2 : ℝ) ^ (-k) := by simp
        _ ≤ (h ^ M : ℝ) * (2 : ℝ) ^ (-k) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hBadX_card) (by positivity)
        _ ≤ δ / 4 := by
            have hpow_le : (2 : ℝ) ^ (((M * b : ℕ) : ℝ) + (eLog : ℝ) + 2) ≤ (2 : ℝ) ^ k :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hM_k
            have hleft : (h ^ M : ℝ) = (2 : ℝ) ^ ((M * b : ℕ) : ℝ) := by
              rw [Real.rpow_natCast, mul_comm M b, pow_mul]; simp [h]
            rw [hleft, Real.rpow_neg zero_le_two, mul_inv_le_iff₀ (by positivity)]
            have hδ4 : δ / 4 = ((2 : ℝ) ^ ((eLog : ℝ) + 2))⁻¹ := by
              rw [show δ = ((2 : ℝ) ^ (eLog : ℝ))⁻¹ by simp [δ, Real.rpow_natCast, zpow_neg],
                Real.rpow_add two_pos]
              norm_num; field_simp
            rw [hδ4, inv_mul_eq_div, le_div_iff₀ (by positivity)]
            calc (2 : ℝ) ^ ((M * b : ℕ) : ℝ) * (2 : ℝ) ^ ((eLog : ℝ) + 2)
                = (2 : ℝ) ^ (((M * b : ℕ) : ℝ) + (eLog : ℝ) + 2) := by
                  rw [← Real.rpow_add two_pos]; ring_nf
              _ ≤ (2 : ℝ) ^ k := hpow_le
    calc ∑ x : BitString n, (src x).toReal *
            ((#(Finset.univ.filter fun y : BitString w =>
                (y, guvCond n a r b M x y) ∈ S_heavy) : ℝ) / (2 : ℝ) ^ w)
        ≤ ∑ x : BitString n,
            ((if x ∈ BadX then (src x).toReal else 0) + (src x).toReal * (δ / 2)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : x ∈ BadX
          · rw [ite_eq_left hx]
            have hfrac_le : (#(Finset.univ.filter fun y : BitString w =>
                (y, guvCond n a r b M x y) ∈ S_heavy) : ℝ) / (2 : ℝ) ^ w ≤ 1 := by
              rw [div_le_one (by positivity)]
              have hc : #(Finset.univ.filter fun y : BitString w =>
                  (y, guvCond n a r b M x y) ∈ S_heavy) ≤ Fintype.card (BitString w) :=
                Finset.card_le_univ _
              simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
                (Nat.cast_le (α := ℝ)).mpr hc
            have h0 : 0 ≤ (src x).toReal := ENNReal.toReal_nonneg
            have h0d : 0 ≤ (src x).toReal * (δ / 2) := mul_nonneg h0 (by positivity)
            nlinarith [mul_le_of_le_one_right h0 hfrac_le]
          · rw [ite_eq_right hx, zero_add]
            exact mul_le_mul_of_nonneg_left (hGood_y x hx) ENNReal.toReal_nonneg
      _ = (∑ x ∈ BadX, (src x).toReal) + δ / 2 := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.univ_inter, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
      _ ≤ δ / 4 + δ / 2 := add_le_add hbad_mass le_rfl
      _ ≤ δ := by linarith
  set δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hδnn : (δnn : ℝ) = δ := rfl
  have hsrc_out := isSource_of_heavy_le J (k := k_out) (δ := δnn) hδ_lt_one hheavy_le
  have hlog : (-1 : ℝ) ≤ Real.logb 2 (1 - δ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
    norm_num
    linarith
  exact hsrc_out.mono (by rw [hδnn]; simp only [k_out, w]; linarith) le_rfl

end CslibFrontier.Probability.Extractor
