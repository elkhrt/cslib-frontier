module

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.KWiseIndependent.Polynomial

import CslibFrontier.Probability.PMF.Expect

/-!
# Explicit `k`-wise independent Boolean hash families over binary fields

Constructs an explicit `k`-wise independent family of Boolean strings `Fin m → Bool` from degree
`< k` polynomials over the explicit binary field `Cslib.BinaryField (polyFieldDeg m)`, where
`polyFieldDeg m = ⌊log₂(max 1 m)⌋ + 1` ensures `m < 2 ^ polyFieldDeg m ≤ 2 * (m + 1)`.

Evaluating `Cslib.Probability.polynomialHash` on the embedded domain `Fin m ↪ BinaryField w` and
projecting onto coordinate `0` in the power basis yields a `k`-wise independent hash family
(`CslibFrontier.Probability.isKWiseIndependentHash_polyBoolHash`) with seed-space size at most
`(2 * (m + 1)) ^ k` (`CslibFrontier.Probability.card_polyBoolHash_seed_le`). Pushing forward the
uniform seed distribution produces a `k`-wise independent Boolean distribution in the Fourier
sense (`CslibFrontier.Probability.isKWiseIndependent_uniformOfFintype_map`,
`CslibFrontier.Probability.isKWiseIndependent_polyBoolHash`).

## Main definitions

* `CslibFrontier.Probability.polyFieldDeg`: minimal binary-field degree strictly exceeding `m`.
* `CslibFrontier.Probability.polyBoolHash`: `k`-wise independent polynomial hash family mapping
  seeds in `Fin k → BinaryField (polyFieldDeg m)` to bitstrings `Fin m → Bool`.

## Main results

* `CslibFrontier.Probability.card_polyBoolHash_seed_le`: the seed space has cardinality at most
  `(2 * (m + 1)) ^ k`.
* `CslibFrontier.Probability.isKWiseIndependentHash_polyBoolHash`: `polyBoolHash m k` is a
  `k`-wise independent hash family.
* `CslibFrontier.Probability.isKWiseIndependent_uniformOfFintype_map`: any `k`-wise independent
  Boolean hash family induces a `k`-wise independent `PMF (Fin m → Bool)`.
* `CslibFrontier.Probability.isKWiseIndependent_polyBoolHash`: the uniform distribution over
  seeds of `polyBoolHash m k` is `k`-wise independent.
-/

public section

namespace CslibFrontier.Probability

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-- Binary-field degree `w = ⌊log₂(max 1 m)⌋ + 1` ensuring `m < 2 ^ w ≤ 2 * (m + 1)`. -/
def polyFieldDeg (m : ℕ) : ℕ := Nat.log 2 (max 1 m) + 1

/-- `polyFieldDeg m` is always nonzero. -/
theorem polyFieldDeg_ne_zero (m : ℕ) : polyFieldDeg m ≠ 0 := by
  unfold polyFieldDeg; omega

/-- Strict field-size lower bound `m < 2 ^ polyFieldDeg m`. -/
theorem lt_two_pow_polyFieldDeg (m : ℕ) : m < 2 ^ polyFieldDeg m := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max 1 m)
  unfold polyFieldDeg
  omega

/-- Field-size upper bound `2 ^ polyFieldDeg m ≤ 2 * (m + 1)`. -/
theorem two_pow_polyFieldDeg_le (m : ℕ) : 2 ^ polyFieldDeg m ≤ 2 * (m + 1) := by
  have h := Nat.pow_log_le_self 2 (by omega : max 1 m ≠ 0)
  unfold polyFieldDeg
  rw [pow_succ']
  omega

/-- Explicit `k`-wise independent Boolean hash family over `Cslib.BinaryField (polyFieldDeg m)`
obtained by evaluating degree-`< k` polynomials on `Fin m ↪ BinaryField (polyFieldDeg m)` and
taking the constant power-basis coordinate in `ZMod 2 ≃ Bool`. -/
noncomputable def polyBoolHash (m k : ℕ)
    (c : Fin k → BinaryField (polyFieldDeg m)) (i : Fin m) : Bool :=
  bitEquiv ((BinaryField.basis (polyFieldDeg_ne_zero m)).coord
    ⟨0, Nat.pos_of_ne_zero (polyFieldDeg_ne_zero m)⟩
    (polynomialHash c ((BinaryField.equivFin (polyFieldDeg_ne_zero m)).symm
      ⟨i.val, lt_trans i.isLt (lt_two_pow_polyFieldDeg m)⟩)))

/-- Seed-space cardinality of `polyBoolHash m k` is at most `(2 * (m + 1)) ^ k`. -/
theorem card_polyBoolHash_seed_le (m k : ℕ) :
    Fintype.card (Fin k → BinaryField (polyFieldDeg m)) ≤ (2 * (m + 1)) ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, BinaryField.card (polyFieldDeg_ne_zero m)]
  exact Nat.pow_le_pow_left (two_pow_polyFieldDeg_le m) k

/-- `polyBoolHash m k` is a `k`-wise independent hash family. -/
theorem isKWiseIndependentHash_polyBoolHash (m k : ℕ) :
    IsKWiseIndependentHash k (polyBoolHash m k) := by
  have hw := polyFieldDeg_ne_zero m
  have h1 : IsKWiseIndependentHash k
      (polynomialHash : (Fin k → BinaryField (polyFieldDeg m)) →
        BinaryField (polyFieldDeg m) → BinaryField (polyFieldDeg m)) :=
    isKWiseIndependentHash_polynomialHash k
  let emb : Fin m → BinaryField (polyFieldDeg m) :=
    fun i ↦ (BinaryField.equivFin hw).symm ⟨i.val, lt_trans i.isLt (lt_two_pow_polyFieldDeg m)⟩
  have hemb : Function.Injective emb := by
    intro a b hab
    have hfin := (BinaryField.equivFin hw).symm.injective hab
    have hv : a.val = b.val := congrArg (fun x : Fin (2 ^ polyFieldDeg m) ↦ x.val) hfin
    exact Fin.ext hv
  have h2 := h1.comp hemb
  let i0 : Fin (polyFieldDeg m) := ⟨0, Nat.pos_of_ne_zero hw⟩
  let π : BinaryField (polyFieldDeg m) →+ ZMod 2 :=
    ((BinaryField.basis hw).coord i0).toAddMonoidHom
  have hπ : Function.Surjective π := by
    intro z
    refine ⟨z • BinaryField.basis hw i0, ?_⟩
    change (BinaryField.basis hw).coord i0 (z • BinaryField.basis hw i0) = z
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have h3 := h2.comp_surjective_addMonoidHom π hπ
  exact h3.map_equiv bitEquiv.toEquiv

/-- Pushing forward the uniform distribution on seeds through any `k`-wise independent Boolean
hash family yields a `k`-wise independent `PMF (Fin m → Bool)`. -/
theorem isKWiseIndependent_uniformOfFintype_map {ι : Type*} [Fintype ι] [Nonempty ι]
    {m k : ℕ} {h : ι → Fin m → Bool} (hh : IsKWiseIndependentHash k h) :
    IsKWiseIndependent k ((uniformOfFintype ι).map h) := by
  intro S hSne hSle
  change |∑ b : Fin m → Bool, (((uniformOfFintype ι).map h) b).toReal * chi ℝ S b| ≤ 0
  rw [sum_map_mul]
  have hunif : ∀ i : ι, ((uniformOfFintype ι) i).toReal = (Fintype.card ι : ℝ)⁻¹ := fun i ↦ by
    simp [uniformOfFintype_apply]
  simp_rw [hunif, ← mul_sum, inv_mul_eq_div, ← Fintype.expect_eq_sum_div_card]
  have hprod : (𝔼 i : ι, chi ℝ S (h i)) = ∏ u ∈ S, 𝔼 b : Bool, signVal b := by
    simp_rw [chi_eq_prod_signVal]
    exact hh.expect_prod hSle (fun _ b ↦ signVal b)
  have hzero : 𝔼 b : Bool, signVal b = 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [signVal]
  obtain ⟨u₀, hu₀⟩ := hSne
  rw [hprod, prod_eq_zero hu₀ hzero, abs_zero]

/-- The uniform distribution over seeds of `polyBoolHash m k` is `k`-wise independent. -/
theorem isKWiseIndependent_polyBoolHash (m k : ℕ) :
    IsKWiseIndependent k
      ((uniformOfFintype (Fin k → BinaryField (polyFieldDeg m))).map (polyBoolHash m k)) :=
  isKWiseIndependent_uniformOfFintype_map (isKWiseIndependentHash_polyBoolHash m k)

end CslibFrontier.Probability
