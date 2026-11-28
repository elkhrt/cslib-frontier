/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Logics.Propositional.ResLin.Closure

import CslibFrontier.Probability.PMF
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gadget Equidistribution and Conditional Fooling of Amortized Closure

This module proves Fourier-analytic equidistribution and conditional fooling bounds for
blockwise gadget maps `G = g^n : (ι × κ → ZMod 2) → (ι → Bool)` on safe and closure-restricted
affine spaces:

- **Inner-product gadget Fourier norm bound** (`HasFourierNormLe`, `innerProductGadget`,
  `inner_product_fourier_norm`, `inner_product_fourier_norm_rpow`): `‖\widehat{IP}‖_∞ ≤ 2^{-m}`.
- **Row-reduced pivot bases and exponential-sum equidistribution** (`crucial_observation`,
  `expSumTerm_expect_eq_zero_of_not_subset`, `abs_expSumTerm_expect_le`,
  `exponential_sum`, `equidistribution`, `uniform_coset`).
- **Safe and multi-step conditional fooling** (`fooling_nice_subspaces`, `increase_by_one`,
  `extended_version`, `conditional_fooling_sharp`, `conditional_fooling`,
  `conditional_fooling_liftedDist`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResLin

open Finset
open scoped BigOperators Matrix

private local instance instFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Gadget Fourier Norm and Inner Product Gadget -/

section GadgetFourier

/-- A Boolean gadget `g: (κ → Bool) → Bool` has Fourier `ℓ_∞` norm at most `γ` if every
Walsh–Fourier coefficient of `x ↦ (-1)^{g(x)}` has magnitude at most `γ`. -/
def HasFourierNormLe {κ : Type*} [Fintype κ] [DecidableEq κ] (g : (κ → Bool) → Bool) (γ : ℝ) :
    Prop :=
  ∀ S : Finset κ, |Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (g x)) S| ≤ γ

theorem HasFourierNormLe.abs_fourierCoeff_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (h : HasFourierNormLe g γ) (S : Finset κ) :
    |Cslib.BitString.fourierCoeff (fun x ↦ Cslib.BitString.signVal (g x)) S| ≤ γ :=
  h S

/-- The inner product gadget `IP(x₁, …, x_m, y₁, …, y_m) = ∑_{i=1}^m x_i y_i (mod 2)` on
`b = 2 m` bits. -/
def innerProductGadget (m : ℕ) (x : Fin (2 * m) → Bool) : Bool :=
  Cslib.parityOn Finset.univ fun i : Fin m ↦
    x ⟨i.1, by omega⟩ && x ⟨m + i.1, by omega⟩

private lemma innerProduct_pair_sum (s t : Bool) :
    |(∑ p : Bool × Bool,
      Cslib.BitString.signVal (p.1 && p.2) *
        (if s then Cslib.BitString.signVal p.1 else 1) *
        (if t then Cslib.BitString.signVal p.2 else 1)) / 4| = (1 / 2 : ℝ) := by
  cases s <;> cases t <;>
    simp [Fintype.sum_prod_type, Cslib.BitString.signVal] <;> norm_num

/-- Fourier norm bound for `innerProductGadget`: for the inner product
gadget `IP` on `b = 2 m` bits, `‖\widehat{IP}‖_∞ ≤ 2^{-m} = 2^{-b/2}`. -/
theorem inner_product_fourier_norm (m : ℕ) :
    HasFourierNormLe (innerProductGadget m) ((1 / 2 : ℝ) ^ m) := by
  intro S
  rw [Cslib.BitString.fourierCoeff_eq_sum, Fintype.card_fin]
  -- Reindex `Fin (2 * m) → Bool` as `Fin m → Bool × Bool`.
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (by ring))
  let pairEquiv : (Fin (2 * m) → Bool) ≃ (Fin m → Bool × Bool) :=
    { toFun := fun x i ↦ (x ⟨i.1, by omega⟩, x ⟨m + i.1, by omega⟩)
      invFun := fun f k ↦
        if h : k.1 < m then (f ⟨k.1, h⟩).1 else (f ⟨k.1 - m, by omega⟩).2
      left_inv := fun x ↦ by
        ext k
        by_cases h : k.1 < m
        · simp [h]
        · simp [h, show m + (k.1 - m) = k.1 by omega]
      right_inv := fun f ↦ by
        ext i
        · simp [i.2]
        · have hnot : ¬ (m + i.1 < m) := by omega
          simp [hnot] }
  let gTerm : Fin m → Bool × Bool → ℝ := fun i p ↦
    Cslib.BitString.signVal (p.1 && p.2) *
      (if (⟨i.1, by omega⟩ : Fin (2 * m)) ∈ S then Cslib.BitString.signVal p.1 else 1) *
      (if (⟨m + i.1, by omega⟩ : Fin (2 * m)) ∈ S then Cslib.BitString.signVal p.2 else 1)
  have hterm : ∀ x : Fin (2 * m) → Bool,
      Cslib.BitString.signVal (innerProductGadget m x) * Cslib.BitString.chi ℝ S x =
      ∏ i : Fin m, gTerm i (pairEquiv x i) := by
    intro x
    have hsign_ip : Cslib.BitString.signVal (innerProductGadget m x) =
        ∏ i : Fin m, Cslib.BitString.signVal ((pairEquiv x i).1 && (pairEquiv x i).2) := by
      rw [innerProductGadget, ← Cslib.BitString.chi_eq_signVal_parityOn,
        Cslib.BitString.chi_eq_prod_signVal]
      rfl
    have hchi : Cslib.BitString.chi ℝ S x =
        ∏ i : Fin m,
          (if (⟨i.1, by omega⟩ : Fin (2 * m)) ∈ S then
              Cslib.BitString.signVal (pairEquiv x i).1 else 1) *
          (if (⟨m + i.1, by omega⟩ : Fin (2 * m)) ∈ S then
              Cslib.BitString.signVal (pairEquiv x i).2 else 1) := by
      rw [Cslib.BitString.chi_eq_prod_univ]
      have hfactor : ∀ k : Fin (2 * m),
          (if k ∈ S then (-1 : ℝ) ^ (x k).toNat else 1) =
          (if k ∈ S then Cslib.BitString.signVal (x k) else 1) := by
        intro k; split_ifs <;> simp [Cslib.BitString.signVal_eq_neg_one_pow]
      simp_rw [hfactor]
      rw [← Equiv.prod_comp e, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have he1 : e (Sum.inl i) = ⟨i.1, by omega⟩ := by
        ext; simp [e, finSumFinEquiv]
      have he2 : e (Sum.inr i) = ⟨m + i.1, by omega⟩ := by
        ext; simp [e, finSumFinEquiv]; omega
      rw [he1, he2]; rfl
    rw [hsign_ip, hchi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [gTerm]; ring
  have hsum : ∑ x : Fin (2 * m) → Bool,
      Cslib.BitString.signVal (innerProductGadget m x) * Cslib.BitString.chi ℝ S x =
      ∏ i : Fin m, ∑ p : Bool × Bool, gTerm i p := by
    simp_rw [hterm]
    rw [Equiv.sum_comp pairEquiv (fun f ↦ ∏ i : Fin m, gTerm i (f i)), ← Fintype.prod_sum]
  rw [hsum]
  have hpow : (2 : ℝ) ^ (2 * m) = ∏ _i : Fin m, (4 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul]
    norm_num
  rw [hpow, ← Finset.prod_div_distrib, Finset.abs_prod]
  have hprod_eq : ∏ i : Fin m, |(∑ p : Bool × Bool, gTerm i p) / 4| = (1 / 2 : ℝ) ^ m := by
    calc ∏ i : Fin m, |(∑ p : Bool × Bool, gTerm i p) / 4|
        = ∏ _i : Fin m, (1 / 2 : ℝ) :=
          Finset.prod_congr rfl fun i _ ↦ by
            simpa only [gTerm, decide_eq_true_iff] using
              innerProduct_pair_sum (decide ((⟨i.1, by omega⟩ : Fin (2 * m)) ∈ S))
                (decide ((⟨m + i.1, by omega⟩ : Fin (2 * m)) ∈ S))
      _ = (1 / 2 : ℝ) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact le_of_eq hprod_eq

theorem inner_product_fourier_norm_rpow (m : ℕ) :
    HasFourierNormLe (innerProductGadget m) ((2 : ℝ) ^ (-((2 * m : ℕ) : ℝ) / 2)) := by
  have h := inner_product_fourier_norm m
  have heq : ((1 / 2 : ℝ) ^ m) = (2 : ℝ) ^ (-((2 * m : ℕ) : ℝ) / 2) := by
    have h1 : (-((2 * m : ℕ) : ℝ) / 2) = -(m : ℝ) := by push_cast; ring
    rw [h1, Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow]
  rwa [heq] at h

theorem gadget_surjective_of_fourier_lt_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (hg : HasFourierNormLe g γ) (hγ : γ < 1) :
    ∀ b : Bool, ∃ v : κ → Bool, g v = b := by
  intro b
  by_contra hnot
  push Not at hnot
  have hconst : ∀ v : κ → Bool, g v = !b := fun v ↦ by
    cases hgv : g v <;> cases b <;> simp_all
  have h0 := hg ∅
  rw [Cslib.BitString.fourierCoeff_empty] at h0
  have hexp : 𝔼 v : κ → Bool, Cslib.BitString.signVal (g v) = Cslib.BitString.signVal (!b) := by
    simp_rw [hconst]
    exact Fintype.expect_const _
  rw [hexp, Cslib.BitString.abs_signVal] at h0
  linarith

end GadgetFourier

/-! ### 2. Row-Reduced Pivot Basis and Exponential Sum -/

section ExponentialSum

variable {ι κ : Type*}

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Sign character `(-1)^a: ℝ` on `ZMod 2`. -/
def signZMod2 (a : ZMod 2) : ℝ :=
  Cslib.BitString.signVal (zmod2ToBool a)

@[simp] theorem signZMod2_zero : signZMod2 0 = 1 := by
  simp [signZMod2, Cslib.BitString.signVal]

@[simp] theorem signZMod2_one : signZMod2 1 = -1 := by
  simp [signZMod2, Cslib.BitString.signVal]

theorem signZMod2_add (a b : ZMod 2) : signZMod2 (a + b) = signZMod2 a * signZMod2 b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [h11, signZMod2, Cslib.BitString.signVal]

theorem signZMod2_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    signZMod2 (∑ a ∈ s, f a) = ∏ a ∈ s, signZMod2 (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, signZMod2_add, ih]

theorem abs_signZMod2 (a : ZMod 2) : |signZMod2 a| = 1 :=
  Cslib.BitString.abs_signVal _

theorem indicator_eq_one_add_signZMod2 (a b : ZMod 2) :
    (if a = b then (1 : ℝ) else 0) = (1 + signZMod2 (a + b)) / 2 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [h11]

theorem indicator_bool_eq_one_add_signVal (a b : Bool) :
    (if a = b then (1 : ℝ) else 0) =
      (1 + Cslib.BitString.signVal a * Cslib.BitString.signVal b) / 2 := by
  cases a <;> cases b <;> simp [Cslib.BitString.signVal]

/-- Elementary geometric bound: if `0 ≤ r` and `2 * n * r ≤ 1`, then `(1 + r)^k ≤ 1 + 2 * k * r`
for all `k ≤ n`. -/
private theorem one_add_pow_le_one_add_two_mul {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (hnr : 2 * (n : ℝ) * r ≤ 1) : ∀ k ≤ n, (1 + r) ^ k ≤ 1 + 2 * (k : ℝ) * r := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := by omega
    have hih := ih hk'
    have hkr : 2 * (k : ℝ) * r ≤ 1 := by
      have : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk'
      nlinarith
    calc (1 + r) ^ (k + 1) = (1 + r) ^ k * (1 + r) := pow_succ _ _
      _ ≤ (1 + 2 * (k : ℝ) * r) * (1 + r) := mul_le_mul_of_nonneg_right hih (by linarith)
      _ = 1 + (2 * (k : ℝ) + 1) * r + (2 * (k : ℝ) * r) * r := by ring
      _ ≤ 1 + (2 * (k : ℝ) + 1) * r + 1 * r := by nlinarith
      _ = 1 + 2 * ((k + 1 : ℕ) : ℝ) * r := by push_cast; ring

/-- **Row-reduced pivot basis for a safe affine space**:
for a nonempty safe affine subspace `A` of codimension `m`, there exist `m` pivot blocks `P`,
one column `c p` in each block `p ∈ P`, and defining linear forms `ℓ: P → (ι × κ → ZMod 2)`
spanning `affineEquations A` with `ℓ p (q, c q) = δ_{p, q}`. -/
theorem exists_pivot_basis_of_isSafeAffine [Fintype ι] [Fintype κ] [DecidableEq ι]
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    (hne : (A : Set (ι × κ → ZMod 2)).Nonempty)
    (hsafe : IsSafeAffine A) :
    ∃ (P : Finset ι) (c : P → κ) (ℓ : P → (ι × κ → ZMod 2)) (rhs : P → ZMod 2),
      #P = affineCodim A ∧
      (∀ p : P, ℓ p ∈ affineEquations A) ∧
      (∀ p q : P, ℓ p (q.1, c q) = if q = p then 1 else 0) ∧
      (∀ x : ι × κ → ZMod 2, x ∈ A ↔ ∀ p : P, ℓ p ⬝ᵥ x = rhs p) := by
  classical
  obtain ⟨P, hPcard, hPacc⟩ :=
    (isSafeSubspace_iff_exists_acceptable (affineEquations A)).mp ((isSafeAffine_iff A).mp hsafe)
  obtain ⟨c, hc_ind⟩ := (isAcceptable_iff (affineEquations A) P).mp hPacc
  let W := affineEquations A
  let φ : W →ₗ[ZMod 2] (P → ZMod 2) :=
    { toFun := fun w p ↦ w.1 (p.1, c p)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- `φ` is surjective because `φ.dualMap` maps basis vectors to linearly independent
  -- `evalFunctional W (p, c p)`, so `φ.dualMap` is injective.
  have hsurj : Function.Surjective φ := by
    have hdual_inj : Function.Injective φ.dualMap := by
      rw [injective_iff_map_eq_zero]
      intro ψ hψ
      have hψ_exp : ψ = ∑ p : P, ψ (Pi.single p 1) • dotLinearMap (Pi.single p 1) := by
        apply LinearMap.ext
        intro v
        have hv : v = ∑ p : P, v p • Pi.single p (1 : ZMod 2) := by
          ext q; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        simp [map_sum, mul_comm]
      have hmap : φ.dualMap ψ =
          ∑ p : P, ψ (Pi.single p 1) • evalFunctional W (p.1, c p) := by
        conv_lhs => rw [hψ_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul]
        congr 1
        ext w; simp [φ, dotLinearMap_apply, single_dotProduct, evalFunctional_apply]
      rw [hmap] at hψ
      have hzero := Fintype.linearIndependent_iff.mp hc_ind (fun p ↦ ψ (Pi.single p 1)) hψ
      rw [hψ_exp]
      exact Finset.sum_eq_zero fun p _ ↦ by rw [hzero p, zero_smul]
    -- A linear map between finite-dimensional spaces with injective dual map is surjective.
    have hrn_dual := LinearMap.finrank_range_add_finrank_ker φ.dualMap
    have hker0 : Module.finrank (ZMod 2) (LinearMap.ker φ.dualMap) = 0 := by
      rw [LinearMap.ker_eq_bot.mpr hdual_inj, finrank_bot]
    have hker_eq : LinearMap.ker φ.dualMap = (LinearMap.range φ).dualAnnihilator := by
      ext ψ
      simp only [LinearMap.mem_ker, Submodule.mem_dualAnnihilator, LinearMap.ext_iff,
        LinearMap.dualMap_apply, LinearMap.zero_apply]
      exact ⟨fun h _ ⟨w, hw⟩ ↦ hw ▸ h w, fun h w ↦ h (φ w) ⟨w, rfl⟩⟩
    have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range φ)
    rw [← hker_eq, hker0, add_zero] at hann
    have htop : LinearMap.range φ = ⊤ :=
      Submodule.eq_top_of_finrank_eq hann
    exact LinearMap.range_eq_top.mp htop
  have hdim_eq : Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) (P → ZMod 2) := by
    rw [Module.finrank_pi, Fintype.card_coe, hPcard]
  have hbij : Function.Bijective φ :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr hsurj, hsurj⟩
  let e : W ≃ₗ[ZMod 2] (P → ZMod 2) := LinearEquiv.ofBijective φ hbij
  let ℓ : P → (ι × κ → ZMod 2) := fun p ↦ (e.symm (Pi.single p 1)).1
  obtain ⟨x₀, hx₀⟩ := hne
  let rhs : P → ZMod 2 := fun p ↦ ℓ p ⬝ᵥ x₀
  have hpivot : ∀ p q : P, ℓ p (q.1, c q) = if q = p then 1 else 0 := by
    intro p q
    have h1 : (e (e.symm (Pi.single p (1 : ZMod 2))) : P → ZMod 2) q =
        (Pi.single p (1 : ZMod 2) : P → ZMod 2) q :=
      congrFun (e.apply_symm_apply (Pi.single p (1 : ZMod 2))) q
    rw [Pi.single_apply] at h1
    exact h1
  refine ⟨P, c, ℓ, rhs, hPcard.trans (affineCodim_eq_finrank A).symm,
    fun p ↦ (e.symm (Pi.single p 1)).2, hpivot, fun x ↦ ?_⟩
  rw [mem_affine_iff_dotProduct_eq hx₀]
  constructor
  · intro h p; exact h (ℓ p) (e.symm (Pi.single p 1)).2
  · intro h w hw
    have hw_eq : (⟨w, hw⟩ : W) = ∑ p : P, e ⟨w, hw⟩ p • e.symm (Pi.single p 1) := by
      apply e.injective
      ext q
      simp [map_sum, map_smul, Finset.sum_apply, Pi.single_apply]
    have hw_val : w = ∑ p : P, e ⟨w, hw⟩ p • ℓ p := by
      have := congrArg Subtype.val hw_eq
      simpa [ℓ] using this
    rw [hw_val, sum_dotProduct, sum_dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [smul_dotProduct, smul_dotProduct, h p]

/-- Pivot-block non-containment observation: for a row-reduced
pivot basis `ℓ: P → (ι × κ → ZMod 2)` and any subset `T ⊆ P`, `∑_{q ∈ T} ℓ q` has entry `1` at
pivot coordinate `(p, c p)` for every `p ∈ T`. -/
theorem crucial_observation [DecidableEq ι] {P : Finset ι} {c : P → κ}
    {ℓ : P → (ι × κ → ZMod 2)}
    (hpivot : ∀ p q : P, ℓ p (q.1, c q) = if q = p then 1 else 0)
    (T : Finset P) {p : P} (hp : p ∈ T) :
    (∑ q ∈ T, ℓ q) (p.1, c p) = 1 := by
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single p]
  · simp [hpivot]
  · intro q _ hqp
    have : p ≠ q := hqp.symm
    simp [hpivot, this]
  · intro h; exact absurd hp h

/-- Exponential-sum term `f_{S, T}(x) = (-1)^{∑_{i ∈ S} g(x(i)) + ∑_{p ∈ T} ⟨ℓ_p, x⟩}`. -/
def expSumTerm [Fintype ι] [Fintype κ] (g : (κ → Bool) → Bool) {P : Finset ι}
    (ℓ : P → (ι × κ → ZMod 2))
    (S : Finset ι) (T : Finset P) (x : ι × κ → ZMod 2) : ℝ :=
  (∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i))) *
    signZMod2 ((∑ p ∈ T, ℓ p) ⬝ᵥ x)

/-- Vanishing character-sum lemma: if some `p ∈ T` lies outside
`S`, then `𝔼_x [f_{S, T}(x)] = 0`. -/
theorem expSumTerm_expect_eq_zero_of_not_subset [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (g : (κ → Bool) → Bool)
    {P : Finset ι} {c : P → κ} {ℓ : P → (ι × κ → ZMod 2)}
    (hpivot : ∀ p q : P, ℓ p (q.1, c q) = if q = p then 1 else 0)
    (S : Finset ι) (T : Finset P) {p : P} (hpT : p ∈ T) (hpS : p.1 ∉ S) :
    ∑ x : ι × κ → ZMod 2, expSumTerm g ℓ S T x = 0 := by
  classical
  let u : ι × κ := (p.1, c p)
  have hLu : (∑ q ∈ T, ℓ q) u = 1 := crucial_observation hpivot T hpT
  have hflip : ∀ x : ι × κ → ZMod 2,
      expSumTerm g ℓ S T (x + Pi.single u 1) = -expSumTerm g ℓ S T x := by
    intro x
    unfold expSumTerm
    have hprod : ∏ i ∈ S, Cslib.BitString.signVal (g (blockBits (x + Pi.single u 1) i)) =
        ∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : i ≠ p.1 := fun h ↦ hpS (h ▸ hi)
      congr 2
      ext j
      have hij : (i, j) ≠ (p.1, c p) := fun h ↦ hne (Prod.mk.inj h).1
      simp [blockBits_apply, u, Pi.single_eq_of_ne hij]
    have hdot : (∑ q ∈ T, ℓ q) ⬝ᵥ (x + Pi.single u 1) = (∑ q ∈ T, ℓ q) ⬝ᵥ x + 1 := by
      rw [dotProduct_add, dotProduct_single, hLu, mul_one]
    rw [hprod, hdot, signZMod2_add, signZMod2_one]
    ring
  let inv : (ι × κ → ZMod 2) ≃ (ι × κ → ZMod 2) := Equiv.addRight (Pi.single u 1)
  have hsum_eq : ∑ x : ι × κ → ZMod 2, expSumTerm g ℓ S T x =
      -(∑ x : ι × κ → ZMod 2, expSumTerm g ℓ S T x) := by
    calc ∑ x, expSumTerm g ℓ S T x
        = ∑ x, expSumTerm g ℓ S T (inv x) := (Equiv.sum_comp inv _).symm
      _ = ∑ x, -expSumTerm g ℓ S T x := Finset.sum_congr rfl fun x _ ↦ hflip x
      _ = -(∑ x, expSumTerm g ℓ S T x) :=
          Finset.sum_neg_distrib (f := fun x ↦ expSumTerm g ℓ S T x)
  linarith

/-- Character-sum discrepancy bound: if `‖\hat{g}‖_∞ ≤ γ`
(with `0 ≤ γ`), then `|𝔼_x [f_{S, T}(x)]| ≤ γ ^ #S`. -/
theorem abs_expSumTerm_expect_le [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) {P : Finset ι} (ℓ : P → (ι × κ → ZMod 2))
    (S : Finset ι) (T : Finset P) :
    |(∑ x : ι × κ → ZMod 2, expSumTerm g ℓ S T x) / (2 : ℝ) ^ (Fintype.card ι * Fintype.card κ)| ≤
      γ ^ #S := by
  classical
  let L : ι × κ → ZMod 2 := ∑ q ∈ T, ℓ q
  by_cases hout : ∃ i ∉ S, ∃ j : κ, L (i, j) ≠ 0
  · obtain ⟨i₀, hi₀S, j₀, hL0⟩ := hout
    have hL1 : L (i₀, j₀) = 1 := by
      rcases zmod2_eq_zero_or_one (L (i₀, j₀)) with h0 | h1
      · exact absurd h0 hL0
      · exact h1
    let u : ι × κ := (i₀, j₀)
    have hflip : ∀ x : ι × κ → ZMod 2,
        expSumTerm g ℓ S T (x + Pi.single u 1) = -expSumTerm g ℓ S T x := by
      intro x
      unfold expSumTerm
      have hprod : ∏ i ∈ S, Cslib.BitString.signVal (g (blockBits (x + Pi.single u 1) i)) =
          ∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i)) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ i₀ := fun h ↦ hi₀S (h ▸ hi)
        congr 2; ext j
        have hij : (i, j) ≠ (i₀, j₀) := fun h ↦ hne (Prod.mk.inj h).1
        simp [blockBits_apply, u, Pi.single_eq_of_ne hij]
      have hdot : L ⬝ᵥ (x + Pi.single u 1) = L ⬝ᵥ x + 1 := by
        rw [dotProduct_add, dotProduct_single, hL1, mul_one]
      change (∏ i ∈ S, Cslib.BitString.signVal (g (blockBits (x + Pi.single u 1) i))) *
        signZMod2 (L ⬝ᵥ (x + Pi.single u 1)) =
        -((∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i))) * signZMod2 (L ⬝ᵥ x))
      rw [hprod, hdot, signZMod2_add, signZMod2_one]; ring
    let inv : (ι × κ → ZMod 2) ≃ (ι × κ → ZMod 2) := Equiv.addRight (Pi.single u 1)
    have hsum_zero : ∑ x : ι × κ → ZMod 2, expSumTerm g ℓ S T x = 0 := by
      have h1 : ∑ x, expSumTerm g ℓ S T x = -(∑ x, expSumTerm g ℓ S T x) := by
        calc ∑ x, expSumTerm g ℓ S T x
            = ∑ x, expSumTerm g ℓ S T (inv x) := (Equiv.sum_comp inv _).symm
          _ = ∑ x, -expSumTerm g ℓ S T x := Finset.sum_congr rfl fun x _ ↦ hflip x
          _ = -(∑ x, expSumTerm g ℓ S T x) :=
              Finset.sum_neg_distrib (f := fun x ↦ expSumTerm g ℓ S T x)
      linarith
    rw [hsum_zero, zero_div, abs_zero]
    exact pow_nonneg hγ _
  · push Not at hout
    -- Factor across the `ι` independent blocks via `Equiv.curry`.
    let curry : (ι × κ → ZMod 2) ≃ (ι → κ → ZMod 2) := Equiv.curry ι κ (ZMod 2)
    let hblk : ι → (κ → ZMod 2) → ℝ := fun i v ↦
      (if i ∈ S then Cslib.BitString.signVal (g (boolOfVec v)) else 1) *
        signZMod2 (blockVec L i ⬝ᵥ v)
    have hterm : ∀ x : ι × κ → ZMod 2,
        expSumTerm g ℓ S T x = ∏ i : ι, hblk i (curry x i) := by
      intro x
      unfold expSumTerm
      have hdot_split : L ⬝ᵥ x = ∑ i : ι, blockVec L i ⬝ᵥ curry x i := by
        simp only [dotProduct, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [blockVec_apply]; rfl
      have hprodS : ∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i)) =
          ∏ i : ι, if i ∈ S then
            Cslib.BitString.signVal (g (boolOfVec (curry x i))) else 1 := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
        refine Finset.prod_congr rfl fun i _ ↦ rfl
      change (∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i))) * signZMod2 (L ⬝ᵥ x) = _
      rw [hprodS, hdot_split, signZMod2_sum, ← Finset.prod_mul_distrib]
    have hsum : ∑ x : ι × κ → ZMod 2, expSumTerm g ℓ S T x =
        ∏ i : ι, ∑ v : κ → ZMod 2, hblk i v := by
      simp_rw [hterm]
      rw [Equiv.sum_comp curry (fun f ↦ ∏ i : ι, hblk i (f i)), ← Fintype.prod_sum]
    rw [hsum]
    have hpow : (2 : ℝ) ^ (Fintype.card ι * Fintype.card κ) =
        ∏ _i : ι, (2 : ℝ) ^ Fintype.card κ := by
      rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
    rw [hpow, ← Finset.prod_div_distrib, Finset.abs_prod]
    have hle_each : ∀ i : ι,
        |(∑ v : κ → ZMod 2, hblk i v) / (2 : ℝ) ^ Fintype.card κ| ≤
          if i ∈ S then γ else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        let U : Finset κ := Finset.univ.filter fun j ↦ L (i, j) = 1
        have hconv : (∑ v : κ → ZMod 2, hblk i v) / (2 : ℝ) ^ Fintype.card κ =
            Cslib.BitString.fourierCoeff (fun b ↦ Cslib.BitString.signVal (g b)) U := by
          rw [Cslib.BitString.fourierCoeff_eq_sum]
          congr 1
          rw [← Equiv.sum_comp (piBoolEquivPiZMod2 κ)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [hblk, hi, ↓reduceIte, piBoolEquivPiZMod2_apply, boolOfVec_vecOfBool]
          congr 1
          have hsign_chi : signZMod2 (blockVec L i ⬝ᵥ vecOfBool b) =
              Cslib.BitString.chi ℝ U b := by
            rw [dotProduct, signZMod2_sum, Cslib.BitString.chi_eq_prod_univ]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, blockVec_apply,
              vecOfBool_apply]
            rcases zmod2_eq_zero_or_one (L (i, j)) with hL | hL <;>
              cases b j <;> simp [hL, signZMod2, Cslib.BitString.signVal]
          exact hsign_chi
        rw [hconv]
        exact hg U
      · simp only [hi, ↓reduceIte]
        have hL0 : blockVec L i = 0 := by ext j; rw [blockVec_apply]; exact hout i hi j
        have hsum1 : ∑ v : κ → ZMod 2, hblk i v = (2 : ℝ) ^ Fintype.card κ := by
          simp only [hblk, hi, ↓reduceIte, hL0, zero_dotProduct, signZMod2_zero,
            Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
            mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [hsum1, div_self (by positivity), abs_one]
    calc ∏ i : ι, |(∑ v : κ → ZMod 2, hblk i v) / (2 : ℝ) ^ Fintype.card κ|
        ≤ ∏ i : ι, (if i ∈ S then γ else 1) := by
          gcongr with i _
          exact hle_each i
      _ = γ ^ #S := by
          rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- Exponential-sum discrepancy bound:
for a nonempty safe affine subspace `A ⊆ 𝔽₂^{nb}` of codimension `m`, a gadget `g` with
`‖\hat{g}‖_∞ ≤ γ`, and `4 * n * γ ≤ 1`, for every `z ∈ 𝔽₂^n`:
`|Pr_{x ~ 𝔽₂^{nb}}[x ∈ A ∧ G(x) = z] - 1 / 2^(n + m)| ≤ (4 * n * γ) / 2^(n + m)`. -/
theorem exponential_sum [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ ≤ 1)
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    (hne : (A : Set (ι × κ → ZMod 2)).Nonempty)
    (hsafe : IsSafeAffine A) (z : ι → Bool) :
    |(uniformProb (Finset.univ : Finset (ι × κ → ZMod 2))
        (fun x ↦ x ∈ A ∧ liftMap g x = z)) -
        1 / (2 : ℝ) ^ (Fintype.card ι + affineCodim A)| ≤
      (4 * (Fintype.card ι : ℝ) * γ) / (2 : ℝ) ^ (Fintype.card ι + affineCodim A) := by
  classical
  obtain ⟨P, c, ℓ, rhs, hPcard, _, hpivot, hmemA⟩ := exists_pivot_basis_of_isSafeAffine hne hsafe
  set n := Fintype.card ι
  set m := affineCodim A
  set b := Fintype.card κ
  -- Step 1: Indicator expansion `1_{x ∈ A ∧ G(x) = z}`.
  have hind : ∀ x : ι × κ → ZMod 2,
      (if x ∈ A ∧ liftMap g x = z then (1 : ℝ) else 0) =
      (1 / (2 : ℝ) ^ (n + m)) *
        ∑ ST : Finset ι × Finset P,
          ((∏ i ∈ ST.1, Cslib.BitString.signVal (z i)) * signZMod2 (∑ p ∈ ST.2, rhs p)) *
            expSumTerm g ℓ ST.1 ST.2 x := by
    intro x
    have hprod_G : (if liftMap g x = z then (1 : ℝ) else 0) =
        (1 / (2 : ℝ) ^ n) *
          ∑ S : Finset ι, (∏ i ∈ S, Cslib.BitString.signVal (z i)) *
            (∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i))) := by
      have h1 : (if liftMap g x = z then (1 : ℝ) else 0) =
          ∏ i : ι, (if g (blockBits x i) = z i then (1 : ℝ) else 0) := by
        by_cases h : liftMap g x = z
        · simp only [h, ↓reduceIte]
          symm; refine Finset.prod_eq_one fun i _ ↦ ?_
          have hi := congrFun h i
          rw [liftMap_apply] at hi
          simp [hi]
        · simp only [h, ↓reduceIte]
          have hex : ∃ i : ι, g (blockBits x i) ≠ z i := by
            by_contra hall; push Not at hall
            exact h (funext fun i ↦ by rw [liftMap_apply]; exact hall i)
          obtain ⟨i, hi⟩ := hex
          symm; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [h1]
      simp_rw [indicator_bool_eq_one_add_signVal]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, div_eq_inv_mul,
        ← one_div, Finset.prod_one_add]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.prod_mul_distrib, mul_comm]
    have hprod_A : (if x ∈ A then (1 : ℝ) else 0) =
        (1 / (2 : ℝ) ^ m) *
          ∑ T : Finset P, signZMod2 (∑ p ∈ T, rhs p) *
            signZMod2 ((∑ p ∈ T, ℓ p) ⬝ᵥ x) := by
      have h1 : (if x ∈ A then (1 : ℝ) else 0) =
          ∏ p : P, (if ℓ p ⬝ᵥ x = rhs p then (1 : ℝ) else 0) := by
        by_cases h : x ∈ A
        · simp only [h, ↓reduceIte]
          symm; refine Finset.prod_eq_one fun p _ ↦ by simp [(hmemA x).mp h p]
        · simp only [h, ↓reduceIte]
          have hex : ∃ p : P, ℓ p ⬝ᵥ x ≠ rhs p := by
            by_contra hall; push Not at hall; exact h ((hmemA x).mpr hall)
          obtain ⟨p, hp⟩ := hex
          symm; exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])
      rw [h1]
      simp_rw [indicator_eq_one_add_signZMod2]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hPcard,
        div_eq_inv_mul, ← one_div, Finset.prod_one_add]
      congr 1
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      have hsum_dot : (∑ p ∈ T, ℓ p) ⬝ᵥ x = ∑ p ∈ T, ℓ p ⬝ᵥ x := sum_dotProduct _ _ _
      rw [hsum_dot, signZMod2_sum, signZMod2_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ by rw [signZMod2_add, mul_comm]
    have hsplit : (if x ∈ A ∧ liftMap g x = z then (1 : ℝ) else 0) =
        (if liftMap g x = z then (1 : ℝ) else 0) * (if x ∈ A then (1 : ℝ) else 0) := by
      by_cases h1 : x ∈ A <;> by_cases h2 : liftMap g x = z <;> simp [h1, h2]
    rw [hsplit, hprod_G, hprod_A]
    rw [show (1 / (2 : ℝ) ^ n) *
          (∑ S : Finset ι, (∏ i ∈ S, Cslib.BitString.signVal (z i)) *
            (∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i)))) *
        ((1 / (2 : ℝ) ^ m) * (∑ T : Finset P, signZMod2 (∑ p ∈ T, rhs p) *
          signZMod2 ((∑ p ∈ T, ℓ p) ⬝ᵥ x))) =
        (1 / (2 : ℝ) ^ (n + m)) *
          ((∑ S : Finset ι, (∏ i ∈ S, Cslib.BitString.signVal (z i)) *
            (∏ i ∈ S, Cslib.BitString.signVal (g (blockBits x i)))) *
          (∑ T : Finset P, signZMod2 (∑ p ∈ T, rhs p) *
            signZMod2 ((∑ p ∈ T, ℓ p) ⬝ᵥ x))) by
      rw [pow_add]; ring]
    congr 1
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun ⟨S, T⟩ _ ↦ by
      unfold expSumTerm; ring
  -- Step 2: Average over all `x: ι × κ → ZMod 2` and peel off `(∅, ∅)`.
  have hcard_univ : (#(Finset.univ : Finset (ι × κ → ZMod 2)) : ℝ) = (2 : ℝ) ^ (n * b) := by
    simp [n, b, ZMod.card, Fintype.card_prod]
  have hprob_eq : uniformProb (Finset.univ : Finset (ι × κ → ZMod 2))
      (fun x ↦ x ∈ A ∧ liftMap g x = z) - 1 / (2 : ℝ) ^ (n + m) =
      (1 / (2 : ℝ) ^ (n + m)) *
        ∑ ST ∈ (Finset.univ : Finset (Finset ι × Finset P)).erase (∅, ∅),
          ((∏ i ∈ ST.1, Cslib.BitString.signVal (z i)) * signZMod2 (∑ p ∈ ST.2, rhs p)) *
            ((∑ x : ι × κ → ZMod 2, expSumTerm g ℓ ST.1 ST.2 x) / (2 : ℝ) ^ (n * b)) := by
    rw [uniformProb_eq_div]
    rw [hcard_univ, Finset.card_filter, Nat.cast_sum]
    have hite : ∀ x : ι × κ → ZMod 2,
        ((if x ∈ A ∧ liftMap g x = z then 1 else 0 : ℕ) : ℝ) =
        (if x ∈ A ∧ liftMap g x = z then (1 : ℝ) else 0) := fun x ↦ by split_ifs <;> simp
    simp_rw [hite, hind]
    rw [← Finset.mul_sum, Finset.sum_comm, mul_div_assoc, Finset.sum_div]
    have hsplit0 := Finset.add_sum_erase (Finset.univ : Finset (Finset ι × Finset P))
      (fun ST ↦ (∑ x : ι × κ → ZMod 2,
        ((∏ i ∈ ST.1, Cslib.BitString.signVal (z i)) * signZMod2 (∑ p ∈ ST.2, rhs p)) *
          expSumTerm g ℓ ST.1 ST.2 x) / (2 : ℝ) ^ (n * b))
      (Finset.mem_univ (∅, ∅))
    rw [← hsplit0]
    have h00 : (∑ x : ι × κ → ZMod 2,
        ((∏ i ∈ (∅ : Finset ι), Cslib.BitString.signVal (z i)) *
          signZMod2 (∑ p ∈ (∅ : Finset P), rhs p)) *
          expSumTerm g ℓ ∅ ∅ x) / (2 : ℝ) ^ (n * b) = 1 := by
      have hexp0 : ∀ x : ι × κ → ZMod 2, expSumTerm g ℓ ∅ ∅ x = 1 := fun x ↦ by
        simp [expSumTerm]
      simp_rw [hexp0, Finset.prod_empty, Finset.sum_empty, signZMod2_zero, mul_one,
        Finset.sum_const, nsmul_eq_mul, mul_one, hcard_univ]
      exact div_self (by positivity)
    rw [h00, mul_add, mul_one, add_sub_cancel_left]
    congr 1
    refine Finset.sum_congr rfl fun ST _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [hprob_eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 : ℝ) ^ (n + m)),
    one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  -- Step 3: Bound the sum over `(S, T) ≠ (∅, ∅)` by `∑_{S ≠ ∅} 2^{#S} * γ^{#S}`.
  have htri : |∑ ST ∈ (Finset.univ : Finset (Finset ι × Finset P)).erase (∅, ∅),
        ((∏ i ∈ ST.1, Cslib.BitString.signVal (z i)) * signZMod2 (∑ p ∈ ST.2, rhs p)) *
          ((∑ x : ι × κ → ZMod 2, expSumTerm g ℓ ST.1 ST.2 x) / (2 : ℝ) ^ (n * b))| ≤
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
        (2 : ℝ) ^ #S * γ ^ #S := by
    calc _ ≤ ∑ ST ∈ (Finset.univ : Finset (Finset ι × Finset P)).erase (∅, ∅),
          |((∏ i ∈ ST.1, Cslib.BitString.signVal (z i)) * signZMod2 (∑ p ∈ ST.2, rhs p)) *
            ((∑ x : ι × κ → ZMod 2, expSumTerm g ℓ ST.1 ST.2 x) / (2 : ℝ) ^ (n * b))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ ST ∈ (Finset.univ : Finset (Finset ι × Finset P)).erase (∅, ∅),
          |(∑ x : ι × κ → ZMod 2, expSumTerm g ℓ ST.1 ST.2 x) / (2 : ℝ) ^ (n * b)| := by
        refine Finset.sum_congr rfl fun ST _ ↦ ?_
        rw [abs_mul, abs_mul, Finset.abs_prod, abs_signZMod2, mul_one]
        have : ∏ i ∈ ST.1, |Cslib.BitString.signVal (z i)| = 1 :=
          Finset.prod_eq_one fun i _ ↦ Cslib.BitString.abs_signVal _
        rw [this, one_mul]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset ι)).erase ∅,
          ∑ T : Finset P,
            if (∀ p ∈ T, p.1 ∈ S) then γ ^ #S else 0 := by
        -- Split `S = ∅` (`vanishing`), and bound each `(S, T)` by `discrepancy`.
        have hreidx : ∑ ST ∈ (Finset.univ : Finset (Finset ι × Finset P)).erase (∅, ∅),
            |(∑ x : ι × κ → ZMod 2, expSumTerm g ℓ ST.1 ST.2 x) / (2 : ℝ) ^ (n * b)| ≤
            ∑ S : Finset ι, ∑ T : Finset P,
              if S = ∅ then 0 else if (∀ p ∈ T, p.1 ∈ S) then γ ^ #S else 0 := by
          have hsub : (Finset.univ : Finset (Finset ι × Finset P)).erase (∅, ∅) ⊆ Finset.univ :=
            Finset.erase_subset _ _
          have hsplit_univ : ∑ S : Finset ι, ∑ T : Finset P,
              (if S = ∅ then 0 else if (∀ p ∈ T, p.1 ∈ S) then γ ^ #S else 0) =
              ∑ ST : Finset ι × Finset P,
                (if ST.1 = ∅ then 0 else if (∀ p ∈ ST.2, p.1 ∈ ST.1) then γ ^ #ST.1 else 0) :=
            (Fintype.sum_prod_type' _).symm
          rw [hsplit_univ]
          refine (Finset.sum_le_sum ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ST _ _ ↦ by
              split_ifs <;> [exact le_refl 0; exact pow_nonneg hγ _; exact le_refl 0]))
          intro ST hST
          have hne_pair : ST ≠ (∅, ∅) := (Finset.mem_erase.mp hST).1
          split_ifs with hS hTS
          · have hTne : ST.2.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hTe; exact hne_pair (Prod.ext hS hTe)
            obtain ⟨p, hp⟩ := hTne
            have h0 := expSumTerm_expect_eq_zero_of_not_subset g hpivot ST.1 ST.2 hp
              (by rw [hS]; exact Finset.notMem_empty _)
            rw [show (∑ x : ι × κ → ZMod 2, expSumTerm g ℓ ST.1 ST.2 x) = 0 by convert h0]
            simp
          · exact abs_expSumTerm_expect_le hγ hg ℓ ST.1 ST.2
          · push Not at hTS
            obtain ⟨p, hpT, hpS⟩ := hTS
            have h0 := expSumTerm_expect_eq_zero_of_not_subset g hpivot ST.1 ST.2 hpT hpS
            rw [show (∑ x : ι × κ → ZMod 2, expSumTerm g ℓ ST.1 ST.2 x) = 0 by convert h0]
            simp
        refine hreidx.trans_eq ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
        simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        simp only [hSne, ↓reduceIte]
      _ ≤ ∑ S ∈ (Finset.univ : Finset (Finset ι)).erase ∅, (2 : ℝ) ^ #S * γ ^ #S := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hγ _)
        let PS : Finset P := Finset.univ.filter fun p : P ↦ p.1 ∈ S
        have hfilt : (Finset.univ.filter fun T : Finset P ↦ ∀ p ∈ T, p.1 ∈ S) = PS.powerset := by
          ext T; simp [PS, Finset.subset_iff]
        rw [hfilt, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        have hPS_le : #PS ≤ #S := by
          have hinj : #(PS.image Subtype.val) = #PS :=
            Finset.card_image_of_injective PS Subtype.val_injective
          rw [← hinj]
          refine Finset.card_le_card ?_
          intro x hx
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hp).2
        exact pow_le_pow_right₀ (by norm_num) hPS_le
  -- Step 4: Evaluate `∑_{S ≠ ∅} (2 γ)^{#S} = (1 + 2 γ)^n - 1 ≤ 4 n γ`.
  have hbinom : ∑ S ∈ (Finset.univ : Finset (Finset ι)).erase ∅, (2 : ℝ) ^ #S * γ ^ #S =
      (1 + 2 * γ) ^ n - 1 := by
    have hfull : ∑ S : Finset ι, (2 * γ) ^ #S = (1 + 2 * γ) ^ n := by
      have h := Finset.prod_one_add (s := (Finset.univ : Finset ι)) (f := fun _ ↦ (2 * γ : ℝ))
      simpa [Finset.prod_const, Finset.card_univ, n] using h.symm
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Finset ι))
      (fun S : Finset ι ↦ (2 * γ) ^ #S) (Finset.mem_univ ∅)
    have hmul : ∀ S : Finset ι, (2 : ℝ) ^ #S * γ ^ #S = (2 * γ) ^ #S := fun S ↦
      (mul_pow 2 γ #S).symm
    simp_rw [hmul]
    simp only [Finset.card_empty, pow_zero] at hsplit
    linarith
  have hgeom := one_add_pow_le_one_add_two_mul (r := 2 * γ) (by positivity)
    (n := n) (by linarith) n le_rfl
  linarith

/-- Safe affine-space equidistribution:
if `A` is a nonempty safe affine space, `‖\hat{g}‖_∞ ≤ γ`, and `4 n γ ≤ 1`, then
`|Pr_{x ~ A}[G(x) = z] - 1 / 2^n| ≤ (4 n γ) / 2^n`. -/
theorem equidistribution [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ ≤ 1)
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    (hne : (A : Set (ι × κ → ZMod 2)).Nonempty)
    (hsafe : IsSafeAffine A) (z : ι → Bool) :
    |uniformProb (@Finset.filter _ (· ∈ A) (Classical.decPred _) Finset.univ)
        (fun x ↦ liftMap g x = z) - 1 / (2 : ℝ) ^ Fintype.card ι| ≤
      (4 * (Fintype.card ι : ℝ) * γ) / (2 : ℝ) ^ Fintype.card ι := by
  classical
  set n := Fintype.card ι
  set m := affineCodim A
  set b := Fintype.card κ
  have hexp := exponential_sum hγ hg hsmall hne hsafe z
  have hcardA : (#(Finset.univ.filter (· ∈ A)) : ℝ) = (2 : ℝ) ^ (n * b - m) := by
    have h1 : #(Finset.univ.filter (· ∈ A)) = Nat.card A := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (· ∈ A)).symm
    rw [h1, card_affineSubspace A hne]
    simp [n, b, m, Fintype.card_prod]
  have hm_le : m ≤ n * b := by
    have := affineCodim_add_finrank_direction A
    simp only [Fintype.card_prod] at this
    dsimp only [m, n, b]
    omega
  have hcard_univ : (#(Finset.univ : Finset (ι × κ → ZMod 2)) : ℝ) = (2 : ℝ) ^ (n * b) := by
    simp [n, b, ZMod.card, Fintype.card_prod]
  have hfilt : (Finset.univ.filter (· ∈ A)).filter (fun x ↦ liftMap g x = z) =
      Finset.univ.filter (fun x ↦ x ∈ A ∧ liftMap g x = z) := by
    ext x; simp
  have hrel : uniformProb (Finset.univ.filter (· ∈ A)) (fun x ↦ liftMap g x = z) =
      (2 : ℝ) ^ m * uniformProb (Finset.univ : Finset (ι × κ → ZMod 2))
        (fun x ↦ x ∈ A ∧ liftMap g x = z) := by
    rw [uniformProb_eq_div, uniformProb_eq_div]
    rw [hfilt, hcardA, hcard_univ]
    have hpow : (2 : ℝ) ^ (n * b) = (2 : ℝ) ^ m * (2 : ℝ) ^ (n * b - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm_le]
    rw [hpow]
    field_simp
  rw [hrel]
  have h1 : (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ (n + m)) = 1 / (2 : ℝ) ^ n := by
    rw [pow_add]; field_simp
  have h2 : (2 : ℝ) ^ m * ((4 * (n : ℝ) * γ) / (2 : ℝ) ^ (n + m)) =
      (4 * (n : ℝ) * γ) / (2 : ℝ) ^ n := by
    rw [pow_add]; field_simp
  rw [← h1, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ m), ← h2]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Every safe affine space intersects every preimage fiber `G⁻¹(z)` when `4 n γ < 1`. -/
theorem preimageFiber_inter_safe_nonempty [Fintype ι] [Fintype κ] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ < 1)
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    (hne : (A : Set (ι × κ → ZMod 2)).Nonempty)
    (hsafe : IsSafeAffine A) (z : ι → Bool) :
    ∃ x ∈ A, liftMap g x = z := by
  classical
  have h := equidistribution hγ hg hsmall.le hne hsafe z
  have hlow := (abs_le.mp h).1
  have hpos : 0 < uniformProb (Finset.univ.filter (· ∈ A)) (fun x ↦ liftMap g x = z) := by
    have hgt : 0 < (1 - 4 * (Fintype.card ι : ℝ) * γ) / (2 : ℝ) ^ Fintype.card ι :=
      div_pos (by linarith) (by positivity)
    rw [sub_div] at hgt
    linarith
  rw [uniformProb_eq_div] at hpos
  have hcard_pos : 0 < #((Finset.univ.filter (· ∈ A)).filter (fun x ↦ liftMap g x = z)) := by
    by_contra h0
    have heq0 : #((Finset.univ.filter (· ∈ A)).filter (fun x ↦ liftMap g x = z)) = 0 := by omega
    simp [heq0] at hpos
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_filter] at hx
  exact ⟨x, hx.1.2, hx.2⟩

/-- Uniformity across gadget fibers: for a nonempty safe
affine space `A` of codimension `m` and `δ = 4 n γ < 1`,
`(1 - δ) / ((1 + δ) * 2^m) ≤ Pr_{x ~ G⁻¹(z)}[x ∈ A] ≤ (1 + δ) / ((1 - δ) * 2^m)`. -/
theorem uniform_coset [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ < 1)
    {A : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)}
    (hne : (A : Set (ι × κ → ZMod 2)).Nonempty)
    (hsafe : IsSafeAffine A) (z : ι → Bool) :
    let δ := 4 * (Fintype.card ι : ℝ) * γ
    (1 - δ) / (1 + δ) * (1 / (2 : ℝ) ^ affineCodim A) ≤
      uniformProb (preimageFiber g z) (· ∈ A) ∧
    uniformProb (preimageFiber g z) (· ∈ A) ≤
      (1 + δ) / (1 - δ) * (1 / (2 : ℝ) ^ affineCodim A) := by
  classical
  set δ := 4 * (Fintype.card ι : ℝ) * γ
  set n := Fintype.card ι
  set m := affineCodim A
  have hδnn : 0 ≤ δ := by positivity
  have h1mδ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by linarith
  obtain ⟨P, c, ℓ, rhs, hPcard, hℓW, hpivot, hmemA⟩ := exists_pivot_basis_of_isSafeAffine hne hsafe
  -- Define the `2^m` translates `coset t = {x | ∀ p: P, ℓ p ⬝ᵥ x = t p}`.
  let coset : (P → ZMod 2) → AffineSubspace (ZMod 2) (ι × κ → ZMod 2) := fun t ↦
    { carrier := {x | ∀ p : P, ℓ p ⬝ᵥ x = t p}
      smul_vsub_vadd_mem' := fun k p₁ p₂ p₃ h₁ h₂ h₃ p ↦ by
        change ℓ p ⬝ᵥ (k • (p₁ - p₂) + p₃) = t p
        rw [dotProduct_add, dotProduct_smul, dotProduct_sub, h₁ p, h₂ p, h₃ p, sub_self,
          smul_zero, zero_add] }
  have hcoset_rhs : coset rhs = A := by
    ext x; exact (hmemA x).symm
  have hcoset_ne : ∀ t : P → ZMod 2, (coset t : Set (ι × κ → ZMod 2)).Nonempty := by
    intro t
    -- Explicit point `x_t` supported on the pivot coordinates `(p.1, c p)`!
    let xt : ι × κ → ZMod 2 := ∑ p : P, t p • Pi.single (p.1, c p) 1
    refine ⟨xt, fun q ↦ ?_⟩
    change ℓ q ⬝ᵥ (∑ p : P, t p • Pi.single (p.1, c p) 1) = t q
    rw [dotProduct_sum]
    rw [Finset.sum_eq_single q]
    · simp [dotProduct_smul, dotProduct_single, hpivot q q]
    · intro p _ hpq
      simp [dotProduct_smul, dotProduct_single, hpivot q p, hpq]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hcoset_dir : ∀ t : P → ZMod 2, (coset t).direction = A.direction := by
    intro t
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨xt, hxt⟩ := hcoset_ne t
    ext v
    rw [← AffineSubspace.mk'_eq hx₀, ← AffineSubspace.mk'_eq hxt]
    have h1 : v ∈ (AffineSubspace.mk' xt (coset t).direction).direction ↔
        v + xt ∈ coset t := by
      rw [AffineSubspace.direction_mk']
      constructor
      · intro hv
        rw [← AffineSubspace.mk'_eq hxt]
        exact AffineSubspace.vadd_mem_mk' xt hv
      · intro hv; rw [← AffineSubspace.mk'_eq hxt, AffineSubspace.mem_mk'] at hv; simpa using hv
    have h2 : v ∈ (AffineSubspace.mk' x₀ A.direction).direction ↔ v + x₀ ∈ A := by
      rw [AffineSubspace.direction_mk']
      constructor
      · intro hv
        rw [← AffineSubspace.mk'_eq hx₀]
        exact AffineSubspace.vadd_mem_mk' x₀ hv
      · intro hv; rw [← AffineSubspace.mk'_eq hx₀, AffineSubspace.mem_mk'] at hv; simpa using hv
    rw [h1, h2, hmemA]
    change (∀ p : P, ℓ p ⬝ᵥ (v + xt) = t p) ↔ (∀ p : P, ℓ p ⬝ᵥ (v + x₀) = rhs p)
    constructor <;> intro h p
    · have hp := h p
      rw [dotProduct_add, hxt p] at hp
      have hv0 : ℓ p ⬝ᵥ v = 0 := add_right_cancel (hp.trans (zero_add _).symm)
      rw [dotProduct_add, hv0, zero_add, (hmemA x₀).mp hx₀ p]
    · have hp := h p
      rw [dotProduct_add, (hmemA x₀).mp hx₀ p] at hp
      have hv0 : ℓ p ⬝ᵥ v = 0 := add_right_cancel (hp.trans (zero_add _).symm)
      rw [dotProduct_add, hv0, zero_add, hxt p]
  have hcoset_safe : ∀ t : P → ZMod 2, IsSafeAffine (coset t) := by
    intro t
    rw [isSafeAffine_iff, affineEquations_eq_dotOrth, hcoset_dir t, ← affineEquations_eq_dotOrth]
    exact (isSafeAffine_iff A).mp hsafe
  have hcoset_codim : ∀ t : P → ZMod 2, affineCodim (coset t) = m := by
    intro t
    rw [affineCodim_eq_finrank, affineEquations_eq_dotOrth, hcoset_dir t,
      ← affineEquations_eq_dotOrth, ← affineCodim_eq_finrank]
  -- Apply `exponential_sum` to every coset `coset t`.
  let N_tot : ℝ := (#(Finset.univ : Finset (ι × κ → ZMod 2)) : ℝ)
  have hNpos : 0 < N_tot := Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
  let S_t : (P → ZMod 2) → Finset (ι × κ → ZMod 2) := fun t ↦
    Finset.univ.filter fun x ↦ x ∈ coset t ∧ liftMap g x = z
  have hSt_bounds : ∀ t : P → ZMod 2,
      (1 - δ) / (2 : ℝ) ^ (n + m) * N_tot ≤ (#(S_t t) : ℝ) ∧
      (#(S_t t) : ℝ) ≤ (1 + δ) / (2 : ℝ) ^ (n + m) * N_tot := by
    intro t
    have hexp := exponential_sum hγ hg hsmall.le (hcoset_ne t) (hcoset_safe t) z
    rw [hcoset_codim t] at hexp
    have hab := abs_le.mp hexp
    rw [uniformProb_eq_div] at hab
    have hlow : (1 - δ) / (2 : ℝ) ^ (n + m) ≤ (#(S_t t) : ℝ) / N_tot := by
      rw [sub_div]; dsimp only [S_t, N_tot, δ, n]; linarith
    have hhigh : (#(S_t t) : ℝ) / N_tot ≤ (1 + δ) / (2 : ℝ) ^ (n + m) := by
      rw [add_div]; dsimp only [S_t, N_tot, δ, n]; linarith
    exact ⟨(le_div_iff₀ hNpos).mp hlow, (div_le_iff₀ hNpos).mp hhigh⟩
  -- `preimageFiber g z` is the disjoint union of `S_t t` over all `t: P → ZMod 2`.
  have hpart : (#(preimageFiber g z) : ℝ) = ∑ t : P → ZMod 2, (#(S_t t) : ℝ) := by
    have hnat : #(preimageFiber g z) = ∑ t : P → ZMod 2, #(S_t t) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [mem_preimageFiber, Finset.mem_biUnion, Finset.mem_univ, true_and, S_t,
          Finset.mem_filter]
        exact ⟨fun hz ↦ ⟨fun p ↦ ℓ p ⬝ᵥ x, fun _ ↦ rfl, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
      · intro t₁ _ t₂ _ hne_t
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        apply hne_t
        ext p
        exact ((Finset.mem_filter.mp h1).2.1 p).symm.trans ((Finset.mem_filter.mp h2).2.1 p)
    exact_mod_cast hnat
  have hfilt_eq : (preimageFiber g z).filter (· ∈ A) = S_t rhs := by
    ext x; simp [S_t, hcoset_rhs, and_comm]
  have hcardP : (Fintype.card (P → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
    simp [ZMod.card, hPcard, m]
  have hsum_low : (2 : ℝ) ^ m * ((1 - δ) / (2 : ℝ) ^ (n + m) * N_tot) ≤
      (#(preimageFiber g z) : ℝ) := by
    rw [hpart, ← hcardP, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun t _ ↦ (hSt_bounds t).1
  have hsum_high : (#(preimageFiber g z) : ℝ) ≤
      (2 : ℝ) ^ m * ((1 + δ) / (2 : ℝ) ^ (n + m) * N_tot) := by
    rw [hpart, ← hcardP, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun t _ ↦ (hSt_bounds t).2
  have hfib_pos : 0 < (#(preimageFiber g z) : ℝ) := by
    have : 0 < (2 : ℝ) ^ m * ((1 - δ) / (2 : ℝ) ^ (n + m) * N_tot) := by positivity
    linarith
  have hnum := hSt_bounds rhs
  rw [uniformProb_eq_div]
  rw [hfilt_eq]
  have hpos_A : 0 < (1 - δ) / (2 : ℝ) ^ (n + m) * N_tot := by positivity
  have hpos_B : 0 < (1 + δ) / (2 : ℝ) ^ (n + m) * N_tot := by positivity
  constructor
  · rw [le_div_iff₀ hfib_pos]
    calc (1 - δ) / (1 + δ) * (1 / (2 : ℝ) ^ m) * (#(preimageFiber g z) : ℝ)
        ≤ (1 - δ) / (1 + δ) * (1 / (2 : ℝ) ^ m) *
            ((2 : ℝ) ^ m * ((1 + δ) / (2 : ℝ) ^ (n + m) * N_tot)) :=
          mul_le_mul_of_nonneg_left hsum_high (by positivity)
      _ = (1 - δ) / (2 : ℝ) ^ (n + m) * N_tot := by field_simp
      _ ≤ (#(S_t rhs) : ℝ) := hnum.1
  · rw [div_le_iff₀ hfib_pos]
    calc (#(S_t rhs) : ℝ)
        ≤ (1 + δ) / (2 : ℝ) ^ (n + m) * N_tot := hnum.2
      _ = (1 + δ) / (1 - δ) * (1 / (2 : ℝ) ^ m) *
            ((2 : ℝ) ^ m * ((1 - δ) / (2 : ℝ) ^ (n + m) * N_tot)) := by field_simp
      _ ≤ (1 + δ) / (1 - δ) * (1 / (2 : ℝ) ^ m) * (#(preimageFiber g z) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_low (by positivity)

/-- Safe conditional fooling: if `B ⊆ A` are
nonempty safe affine spaces with `codim(B) = codim(A) + 1` and `δ = 4 n γ < 1`, then
`Pr_{x ~ G⁻¹(z)}[x ∈ B | x ∈ A] ≤ ((1 + δ) / (1 - δ))² / 2`. -/
theorem fooling_nice_subspaces [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ < 1)
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A)
    (hBne : (B : Set (ι × κ → ZMod 2)).Nonempty)
    (hsafeA : IsSafeAffine A) (hsafeB : IsSafeAffine B)
    (hcodim : affineCodim B = affineCodim A + 1) (z : ι → Bool) :
    let δ := 4 * (Fintype.card ι : ℝ) * γ
    uniformProb (@Finset.filter _ (· ∈ A) (Classical.decPred _) (preimageFiber g z)) (· ∈ B) ≤
      ((1 + δ) / (1 - δ)) ^ 2 / 2 := by
  classical
  set δ := 4 * (Fintype.card ι : ℝ) * γ
  have h1mδ : 0 < 1 - δ := by linarith
  have h1pδ : 0 < 1 + δ := by positivity
  have hAne : (A : Set (ι × κ → ZMod 2)).Nonempty := hBne.mono hBA
  have hA := (uniform_coset hγ hg hsmall hAne hsafeA z).1
  have hB := (uniform_coset hγ hg hsmall hBne hsafeB z).2
  have hfilt : ((preimageFiber g z).filter (· ∈ A)).filter (· ∈ B) =
      (preimageFiber g z).filter (· ∈ B) := by
    ext x; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hBA h2⟩, h2⟩⟩
  have hA_pos : 0 < (#((preimageFiber g z).filter (· ∈ A)) : ℝ) := by
    obtain ⟨x, hxA, hxz⟩ := preimageFiber_inter_safe_nonempty hγ hg hsmall hAne hsafeA z
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨mem_preimageFiber.mpr hxz, hxA⟩⟩)
  have hfib_pos : 0 < (#(preimageFiber g z) : ℝ) :=
    lt_of_lt_of_le hA_pos (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
  rw [uniformProb_eq_div] at hA hB ⊢
  rw [hfilt, div_le_iff₀ hA_pos]
  have hA' : (1 - δ) / (1 + δ) * (1 / (2 : ℝ) ^ affineCodim A) * (#(preimageFiber g z) : ℝ) ≤
      (#((preimageFiber g z).filter (· ∈ A)) : ℝ) := (le_div_iff₀ hfib_pos).mp hA
  have hB' : (#((preimageFiber g z).filter (· ∈ B)) : ℝ) ≤
      (1 + δ) / (1 - δ) * (1 / (2 : ℝ) ^ (affineCodim A + 1)) * (#(preimageFiber g z) : ℝ) := by
    rw [hcodim] at hB
    exact (div_le_iff₀ hfib_pos).mp hB
  calc (#((preimageFiber g z).filter (· ∈ B)) : ℝ)
      ≤ (1 + δ) / (1 - δ) * (1 / (2 : ℝ) ^ (affineCodim A + 1)) *
          (#(preimageFiber g z) : ℝ) := hB'
    _ = ((1 + δ) / (1 - δ)) ^ 2 / 2 *
          ((1 - δ) / (1 + δ) * (1 / (2 : ℝ) ^ affineCodim A) * (#(preimageFiber g z) : ℝ)) := by
        rw [pow_succ]; field_simp
    _ ≤ ((1 + δ) / (1 - δ)) ^ 2 / 2 * (#((preimageFiber g z).filter (· ∈ A)) : ℝ) :=
        mul_le_mul_of_nonneg_left hA' (by positivity)

end ExponentialSum

/-! ### 3. Conditional Fooling -/

section ConditionalFooling

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [DecidableEq κ]

/-- One-step amortized-closure conditional fooling: if `B ⊆ A` with
`codim(B) = codim(A) + 1`, `|\hat{Cl}(B)| = |\hat{Cl}(A)| + 1`, `y` is an extendable closure
assignment for `A`, and `z|_{Cl(A)} = G(y)`, then
`Pr_{x ~ G⁻¹(z) ∩ C_y}[x ∈ B | x ∈ A] ≤ ((1 + δ) / (1 - δ))² / 2`. -/
theorem increase_by_one {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ < 1)
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A)
    (hBne : (B : Set (ι × κ → ZMod 2)).Nonempty)
    (hcodim : affineCodim B = affineCodim A + 1)
    (hClh : #(amortizedClosureAffine B) = #(amortizedClosureAffine A) + 1)
    {y : closureAffine A → κ → ZMod 2} (hext : IsExtendable A (closureAffine A) y)
    {z : ι → Bool} (hz : (liftPartial g (closureAffine A) y).Agrees z) :
    let δ := 4 * (Fintype.card ι : ℝ) * γ
    uniformProb
      (@Finset.filter _ (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y)
        (Classical.decPred _) (preimageFiber g z))
      (· ∈ B) ≤ ((1 + δ) / (1 - δ)) ^ 2 / 2 := by
  classical
  rw [Finset.filter_congr_decidable]
  let S := closureAffine A
  obtain ⟨hextB, hsafeA, hsafeB, hcodim_y⟩ := both_are_nice hBA hBne hcodim hClh hext
  let w : {i : ι // i ∉ S} → Bool := fun i ↦ z i.1
  have hBne_y : (restrictAffine B S y : Set ({i : ι // i ∉ S} × κ → ZMod 2)).Nonempty :=
    isExtendable_iff_restrictAffine_nonempty.mp hextB
  have hBA_y : restrictAffine B S y ≤ restrictAffine A S y :=
    fun x' hx' ↦ mem_restrictAffine.mpr (hBA (mem_restrictAffine.mp hx'))
  have hcard_le : Fintype.card {i : ι // i ∉ S} ≤ Fintype.card ι := Fintype.card_subtype_le _
  have hsmall' : 4 * (Fintype.card {i : ι // i ∉ S} : ℝ) * γ < 1 := by
    have : (Fintype.card {i : ι // i ∉ S} : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard_le
    nlinarith
  have hfool := fooling_nice_subspaces hγ hg hsmall' hBA_y hBne_y hsafeA hsafeB hcodim_y w
  -- Bijection between `{x ∈ G⁻¹(z) | x ∈ C_y ∧ x ∈ A}` and `{x' ∈ G⁻¹(w) | x' ∈ A_y}`.
  have hbij_A : #((preimageFiber g z).filter (fun x ↦ x ∈ A ∧ x ∈ blockCylinder S y)) =
      #((preimageFiber g w).filter (· ∈ restrictAffine A S y)) := by
    refine Finset.card_bij (fun x _ ↦ restrictOutside S x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, mem_preimageFiber] at hx ⊢
      refine ⟨?_, ?_⟩
      · ext ⟨i, hi⟩
        have h := congrFun hx.1 i
        rw [liftMap_apply] at h ⊢
        change g (blockBits (restrictOutside S x) ⟨i, hi⟩) = z i
        rw [← h]; congr 1; ext j
        rw [blockBits_apply, blockBits_apply, restrictOutside_apply]
      · rw [mem_restrictAffine, combineBlocks_restrictOutside hx.2.2]
        exact hx.2.1
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp hx₁).2.2
      have h2 := (Finset.mem_filter.mp hx₂).2.2
      rw [← combineBlocks_restrictOutside h1, ← combineBlocks_restrictOutside h2, heq]
    · intro x' hx'
      rw [Finset.mem_filter, mem_preimageFiber, mem_restrictAffine] at hx'
      refine ⟨combineBlocks S y x', ?_, restrictOutside_combineBlocks y x'⟩
      rw [Finset.mem_filter, mem_preimageFiber]
      refine ⟨?_, hx'.2, combineBlocks_mem_blockCylinder y x'⟩
      ext i
      by_cases hi : i ∈ S
      · have hagree := hz i (g (fun j ↦ zmod2ToBool (y ⟨i, hi⟩ j))) (liftPartial_of_mem g y hi)
        rw [liftMap_apply, hagree]
        congr 1; ext j; rw [blockBits_apply, combineBlocks_mem y x' hi j]
      · have h := congrFun hx'.1 ⟨i, hi⟩
        rw [liftMap_apply] at h ⊢
        change g (blockBits x' ⟨i, hi⟩) = z i at h
        rw [← h]
        congr 1; ext j; rw [blockBits_apply, blockBits_apply, combineBlocks_notMem y x' hi j]
  have hbij_B :
      #(((preimageFiber g z).filter (fun x ↦ x ∈ A ∧ x ∈ blockCylinder S y)).filter (· ∈ B)) =
      #(((preimageFiber g w).filter (· ∈ restrictAffine A S y)).filter
        (· ∈ restrictAffine B S y)) := by
    refine Finset.card_bij (fun x _ ↦ restrictOutside S x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, mem_preimageFiber] at hx ⊢
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · ext ⟨i, hi⟩
        have h := congrFun hx.1.1 i
        rw [liftMap_apply] at h ⊢
        change g (blockBits (restrictOutside S x) ⟨i, hi⟩) = z i
        rw [← h]; congr 1; ext j
        rw [blockBits_apply, blockBits_apply, restrictOutside_apply]
      · rw [mem_restrictAffine, combineBlocks_restrictOutside hx.1.2.2]; exact hx.1.2.1
      · rw [mem_restrictAffine, combineBlocks_restrictOutside hx.1.2.2]; exact hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₁).1).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx₂).1).2.2
      rw [← combineBlocks_restrictOutside h1, ← combineBlocks_restrictOutside h2, heq]
    · intro x' hx'
      rw [Finset.mem_filter, Finset.mem_filter, mem_preimageFiber, mem_restrictAffine,
        mem_restrictAffine] at hx'
      refine ⟨combineBlocks S y x', ?_, restrictOutside_combineBlocks y x'⟩
      rw [Finset.mem_filter, Finset.mem_filter, mem_preimageFiber]
      refine ⟨⟨?_, hx'.1.2, combineBlocks_mem_blockCylinder y x'⟩, hx'.2⟩
      ext i
      by_cases hi : i ∈ S
      · have hagree := hz i (g (fun j ↦ zmod2ToBool (y ⟨i, hi⟩ j))) (liftPartial_of_mem g y hi)
        rw [liftMap_apply, hagree]
        congr 1; ext j; rw [blockBits_apply, combineBlocks_mem y x' hi j]
      · have h := congrFun hx'.1.1 ⟨i, hi⟩
        rw [liftMap_apply] at h ⊢
        change g (blockBits x' ⟨i, hi⟩) = z i at h
        rw [← h]
        congr 1; ext j; rw [blockBits_apply, blockBits_apply, combineBlocks_notMem y x' hi j]
  have hprob_eq :
      uniformProb ((preimageFiber g z).filter (fun x ↦ x ∈ A ∧ x ∈ blockCylinder S y)) (· ∈ B) =
      uniformProb ((preimageFiber g w).filter (· ∈ restrictAffine A S y))
        (· ∈ restrictAffine B S y) := by
    rw [uniformProb_eq_div, uniformProb_eq_div, hbij_A, hbij_B]
  rw [hprob_eq]
  refine hfool.trans ?_
  -- Monotonicity of `((1 + δ) / (1 - δ))^2 / 2` in `δ ∈ [0, 1)`.
  set δ' := 4 * (Fintype.card {i : ι // i ∉ S} : ℝ) * γ
  set δ := 4 * (Fintype.card ι : ℝ) * γ
  have hδle : δ' ≤ δ := by
    have : (Fintype.card {i : ι // i ∉ S} : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_le.mpr hcard_le
    nlinarith
  have hfrac_le : (1 + δ') / (1 - δ') ≤ (1 + δ) / (1 - δ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hnonneg : 0 ≤ (1 + δ') / (1 - δ') := div_nonneg (by positivity) (by linarith)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnonneg hfrac_le 2) (by norm_num)

/-- Partial-closure one-step conditional fooling: the same one-step
conditional fooling bound holds when conditioning only on a subset `S ⊆ Cl(A)`. -/
theorem extended_version {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ < 1)
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A)
    (hBne : (B : Set (ι × κ → ZMod 2)).Nonempty)
    (hcodim : affineCodim B = affineCodim A + 1)
    (hClh : #(amortizedClosureAffine B) = #(amortizedClosureAffine A) + 1)
    {S : Finset ι} (hS : S ⊆ closureAffine A) (y : S → κ → ZMod 2)
    {z : ι → Bool} :
    let δ := 4 * (Fintype.card ι : ℝ) * γ
    uniformProb (@Finset.filter _ (fun x ↦ x ∈ A ∧ x ∈ blockCylinder S y)
      (Classical.decPred _) (preimageFiber g z)) (· ∈ B) ≤ ((1 + δ) / (1 - δ)) ^ 2 / 2 := by
  classical
  rw [Finset.filter_congr_decidable]
  set δ := 4 * (Fintype.card ι : ℝ) * γ
  set C := ((1 + δ) / (1 - δ)) ^ 2 / 2
  set E := (preimageFiber g z).filter (fun x ↦ x ∈ A ∧ x ∈ blockCylinder S y)
  by_cases hEe : E = ∅
  · rw [uniformProb_eq_div]
    simp only [hEe, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, div_zero]
    have : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by positivity) (by linarith)
    positivity
  · have hEpos : 0 < (#E : ℝ) := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEe).card_pos
    rw [uniformProb_eq_div]
    rw [div_le_iff₀ hEpos]
    -- Partition `E` by `y₁ = restrictBlocks (closureAffine A) x`.
    let fiber : (closureAffine A → κ → ZMod 2) → Finset (ι × κ → ZMod 2) := fun y₁ ↦
      E.filter fun x ↦ restrictBlocks (closureAffine A) x = y₁
    have hE_sum : (#E : ℝ) = ∑ y₁ : closureAffine A → κ → ZMod 2, (#(fiber y₁) : ℝ) := by
      have hnat : #E = ∑ y₁ : closureAffine A → κ → ZMod 2, #(fiber y₁) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [fiber]
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      exact_mod_cast hnat
    have hEB_sum : (#(E.filter (· ∈ B)) : ℝ) =
        ∑ y₁ : closureAffine A → κ → ZMod 2, (#((fiber y₁).filter (· ∈ B)) : ℝ) := by
      have hnat : #(E.filter (· ∈ B)) =
          ∑ y₁ : closureAffine A → κ → ZMod 2, #((fiber y₁).filter (· ∈ B)) := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp [fiber]
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x h1 h2
          exact hne ((Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.symm.trans
            (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2)
      exact_mod_cast hnat
    rw [hEB_sum, hE_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y₁ _ ↦ ?_
    by_cases hfe : fiber y₁ = ∅
    · simp [hfe]
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hfe
      have hx₀E := (Finset.mem_filter.mp hx₀).1
      have hx₀r := (Finset.mem_filter.mp hx₀).2
      have hx₀z : liftMap g x₀ = z := mem_preimageFiber.mp (Finset.mem_filter.mp hx₀E).1
      have hx₀A : x₀ ∈ A := (Finset.mem_filter.mp hx₀E).2.1
      have hx₀y : x₀ ∈ blockCylinder S y := (Finset.mem_filter.mp hx₀E).2.2
      have hext₁ : IsExtendable A (closureAffine A) y₁ :=
        isExtendable_iff_restrictAffine_nonempty.mpr
          ⟨restrictOutside (closureAffine A) x₀, by
            rw [SetLike.mem_coe, mem_restrictAffine,
              combineBlocks_restrictOutside (mem_blockCylinder_iff_restrictBlocks.mpr hx₀r)]
            exact hx₀A⟩
      have hz₁ : (liftPartial g (closureAffine A) y₁).Agrees z := by
        rw [← hx₀z, ← hx₀r]; exact liftPartial_restrictBlocks_agrees g _ x₀
      -- Since `y₁` agrees with `y` on `S ⊆ closureAffine A`, `fiber y₁` is the full `y₁` slice!
      have hfib_eq : fiber y₁ =
          (preimageFiber g z).filter
            (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y₁) := by
        ext x
        simp only [fiber, E, Finset.mem_filter, mem_blockCylinder_iff_restrictBlocks]
        constructor
        · rintro ⟨⟨hz', hA', _⟩, hr⟩; exact ⟨hz', hA', hr⟩
        · rintro ⟨hz', hA', hr⟩
          refine ⟨⟨hz', hA', funext fun i ↦ funext fun j ↦ ?_⟩, hr⟩
          have h1 : x (i.1, j) = y₁ ⟨i.1, hS i.2⟩ j :=
            congrFun (congrFun hr ⟨i.1, hS i.2⟩) j
          have h2 : x₀ (i.1, j) = y₁ ⟨i.1, hS i.2⟩ j :=
            congrFun (congrFun hx₀r ⟨i.1, hS i.2⟩) j
          rw [restrictBlocks_apply, h1, ← h2, (mem_blockCylinder.mp hx₀y) i j]
      have hstep := increase_by_one hγ hg hsmall hBA hBne hcodim hClh hext₁ hz₁
      rw [Finset.filter_congr_decidable, ← hfib_eq] at hstep
      have hpos_f : 0 < (#(fiber y₁) : ℝ) :=
        Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hfe).card_pos
      rw [uniformProb_eq_div] at hstep
      exact (div_le_iff₀ hpos_f).mp hstep

/-- Sharp multi-step conditional fooling:
for any `B ⊆ A` with `|\hat{Cl}(B)| = |\hat{Cl}(A)| + k`, extendable closure assignment `y` on
`Cl(A)`, and `z` agreeing with `G(y)` on `Cl(A)`,
`Pr_{x ~ G⁻¹(z) ∩ C_y}[x ∈ B | x ∈ A] ≤ (((1 + δ) / (1 - δ))² / 2)^k`. -/
theorem conditional_fooling_sharp {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ < 1)
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A)
    {k : ℕ} (hClh : #(amortizedClosureAffine B) = #(amortizedClosureAffine A) + k)
    {y : closureAffine A → κ → ZMod 2}
    (z : ι → Bool) :
    let δ := 4 * (Fintype.card ι : ℝ) * γ
    uniformProb
      (@Finset.filter _ (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y)
        (Classical.decPred _) (preimageFiber g z))
      (· ∈ B) ≤ (((1 + δ) / (1 - δ)) ^ 2 / 2) ^ k := by
  classical
  rw [Finset.filter_congr_decidable]
  set δ := 4 * (Fintype.card ι : ℝ) * γ
  set β := ((1 + δ) / (1 - δ)) ^ 2 / 2
  have hβ_nn : 0 ≤ β := by
    have : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by positivity) (by linarith)
    positivity
  set E_fn : AffineSubspace (ZMod 2) (ι × κ → ZMod 2) → Finset (ι × κ → ZMod 2) := fun W ↦
    (preimageFiber g z).filter (fun x ↦ x ∈ W ∧ x ∈ blockCylinder (closureAffine A) y)
  by_cases hEB : E_fn B = ∅
  · rw [uniformProb_eq_div]
    have hfilt : (E_fn A).filter (· ∈ B) = E_fn B := by
      ext x; simp only [E_fn, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, hBA h2, h3⟩, h2⟩⟩
    change (#((E_fn A).filter (· ∈ B)) : ℝ) / (#(E_fn A) : ℝ) ≤ β ^ k
    rw [hfilt, hEB, Finset.card_empty, Nat.cast_zero, zero_div]
    exact pow_nonneg hβ_nn k
  · have hBne : (B : Set (ι × κ → ZMod 2)).Nonempty := by
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hEB
      exact ⟨x, (Finset.mem_filter.mp hx).2.1⟩
    obtain ⟨l, W, hW0, hWl, hWmono, hWcodim⟩ := exists_affine_chain hBA hBne
    -- Induction on `j ≤ l`: `|E_fn (W 0)| ≤ β^(|\hat{Cl}(W 0)| - |\hat{Cl}(W j)|) * |E_fn (W j)|`.
    have hW_sub : ∀ j : Fin (l + 1), B ≤ W j ∧ W j ≤ A := by
      have hmono_le : ∀ {i j : Fin (l + 1)}, i ≤ j → W i ≤ W j := by
        intro i j hij
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
        induction d generalizing j with
        | zero =>
          have : i = j := Fin.ext (by omega)
          subst this; exact le_rfl
        | succ d ih =>
          let j' : Fin l := ⟨i.1 + d, by omega⟩
          have hj'1 : j'.castSucc ≤ j := by change i.1 + d ≤ j.1; omega
          have hstep := hWmono j'
          have hjeq : j'.succ = j := Fin.ext (by simp [j']; omega)
          rw [hjeq] at hstep
          exact (ih (j := j'.castSucc) (by change i.1 ≤ i.1 + d; omega) rfl).trans hstep
      intro j
      exact ⟨hW0 ▸ hmono_le (Fin.zero_le j),
        hWl ▸ hmono_le (Fin.le_last j)⟩
    have hchain : ∀ m : ℕ, ∀ (hm : m ≤ l),
        (#(E_fn (W 0)) : ℝ) ≤
          β ^ (#(amortizedClosureAffine (W 0)) - #(amortizedClosureAffine (W ⟨m, by omega⟩))) *
            (#(E_fn (W ⟨m, by omega⟩)) : ℝ) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        let j : Fin l := ⟨m, by omega⟩
        have hih := ih (by omega)
        have hstep_le : W j.castSucc ≤ W j.succ := hWmono j
        have hstep_codim : affineCodim (W j.castSucc) = affineCodim (W j.succ) + 1 := hWcodim j
        have hstep_ne : (W j.castSucc : Set (ι × κ → ZMod 2)).Nonempty :=
          hBne.mono (hW_sub j.castSucc).1
        have hcont := (amortized_closure_continuity_affine hstep_le hstep_codim).1
        have hmono_clh : #(amortizedClosureAffine (W j.succ)) ≤
            #(amortizedClosureAffine (W j.castSucc)) :=
          Finset.card_le_card (amortizedClosureAffine_mono hstep_le)
        have hmono_0 : #(amortizedClosureAffine (W j.castSucc)) ≤
            #(amortizedClosureAffine (W 0)) :=
          Finset.card_le_card (amortizedClosureAffine_mono (hW0 ▸ (hW_sub j.castSucc).1))
        have hEsub : E_fn (W j.castSucc) ⊆ E_fn (W j.succ) := fun x hx ↦ by
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, hstep_le hx.2.1, hx.2.2⟩
        by_cases hinc : #(amortizedClosureAffine (W j.castSucc)) =
            #(amortizedClosureAffine (W j.succ)) + 1
        · have hSsub : closureAffine A ⊆ closureAffine (W j.succ) :=
            closureAffine_mono (hW_sub j.succ).2
          have hstep_prob := extended_version hγ hg hsmall hstep_le hstep_ne hstep_codim hinc
            hSsub y (z := z)
          have hfilt_step : (E_fn (W j.succ)).filter (· ∈ W j.castSucc) = E_fn (W j.castSucc) := by
            ext x; simp only [E_fn, Finset.mem_filter]
            exact ⟨fun ⟨⟨h1, _, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩,
              fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, hstep_le h2, h3⟩, h2⟩⟩
          have hEpos : 0 < (#(E_fn (W j.succ)) : ℝ) := by
            have hne_s : (E_fn (W j.succ)).Nonempty :=
              (Finset.nonempty_iff_ne_empty.mpr hEB).mono (fun x hx ↦ by
                rw [Finset.mem_filter] at hx ⊢
                exact ⟨hx.1, (hW_sub j.succ).1 hx.2.1, hx.2.2⟩)
            exact Nat.cast_pos.mpr hne_s.card_pos
          have hcard_step : (#(E_fn (W j.castSucc)) : ℝ) ≤ β * (#(E_fn (W j.succ)) : ℝ) := by
            rw [Finset.filter_congr_decidable, uniformProb_eq_div] at hstep_prob
            change (#((E_fn (W j.succ)).filter (· ∈ W j.castSucc)) : ℝ) /
              (#(E_fn (W j.succ)) : ℝ) ≤ β at hstep_prob
            rw [hfilt_step] at hstep_prob
            exact (div_le_iff₀ hEpos).mp hstep_prob
          have hexp_eq : #(amortizedClosureAffine (W 0)) -
              #(amortizedClosureAffine (W ⟨m + 1, by omega⟩)) =
              (#(amortizedClosureAffine (W 0)) -
                #(amortizedClosureAffine (W ⟨m, by omega⟩))) + 1 := by
            change #(amortizedClosureAffine (W 0)) - #(amortizedClosureAffine (W j.succ)) =
              (#(amortizedClosureAffine (W 0)) - #(amortizedClosureAffine (W j.castSucc))) + 1
            omega
          rw [hexp_eq, pow_succ, mul_assoc]
          exact hih.trans (mul_le_mul_of_nonneg_left hcard_step (pow_nonneg hβ_nn _))
        · have heq_clh : #(amortizedClosureAffine (W j.castSucc)) =
              #(amortizedClosureAffine (W j.succ)) := by omega
          have hexp_eq : #(amortizedClosureAffine (W 0)) -
              #(amortizedClosureAffine (W ⟨m + 1, by omega⟩)) =
              #(amortizedClosureAffine (W 0)) - #(amortizedClosureAffine (W ⟨m, by omega⟩)) := by
            change #(amortizedClosureAffine (W 0)) - #(amortizedClosureAffine (W j.succ)) =
              #(amortizedClosureAffine (W 0)) - #(amortizedClosureAffine (W j.castSucc))
            omega
          rw [hexp_eq]
          exact hih.trans (mul_le_mul_of_nonneg_left
            (Nat.cast_le.mpr (Finset.card_le_card hEsub)) (pow_nonneg hβ_nn _))
    have hfinal := hchain l le_rfl
    rw [hW0, hWl, hClh, Nat.add_sub_cancel_left] at hfinal
    have hfilt : (E_fn A).filter (· ∈ B) = E_fn B := by
      ext x; simp only [E_fn, Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, hBA h2, h3⟩, h2⟩⟩
    have hEApos : 0 < (#(E_fn A) : ℝ) := by
      have hneA : (E_fn A).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hEB).mono (fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hBA hx.2.1, hx.2.2⟩)
      exact Nat.cast_pos.mpr hneA.card_pos
    rw [uniformProb_eq_div]
    change (#((E_fn A).filter (· ∈ B)) : ℝ) / (#(E_fn A) : ℝ) ≤ β ^ k
    rw [hfilt, div_le_iff₀ hEApos]
    exact hfinal

/-- Multi-step conditional fooling: when `4 n γ ≤ 1 / 10`,
`Pr_{x ~ G⁻¹(z) ∩ C_y}[x ∈ B | x ∈ A] ≤ (3 / 4)^k`. -/
theorem conditional_fooling {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ ≤ 1 / 10)
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A)
    {k : ℕ} (hClh : #(amortizedClosureAffine B) = #(amortizedClosureAffine A) + k)
    {y : closureAffine A → κ → ZMod 2} (z : ι → Bool) :
    uniformProb
      (@Finset.filter _ (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y)
        (Classical.decPred _) (preimageFiber g z))
      (· ∈ B) ≤ (3 / 4 : ℝ) ^ k := by
  have h1 : 4 * (Fintype.card ι : ℝ) * γ < 1 := by linarith
  have hsharp := conditional_fooling_sharp hγ hg h1 hBA hClh (y := y) z
  refine hsharp.trans (pow_le_pow_left₀ ?_ ?_ k)
  · have : 0 ≤ (1 + 4 * (Fintype.card ι : ℝ) * γ) / (1 - 4 * (Fintype.card ι : ℝ) * γ) :=
      div_nonneg (by positivity) (by linarith)
    positivity
  · set δ := 4 * (Fintype.card ι : ℝ) * γ
    have hfrac : (1 + δ) / (1 - δ) ≤ 11 / 9 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hnonneg : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by positivity) (by linarith)
    have hsq : ((1 + δ) / (1 - δ)) ^ 2 ≤ (11 / 9 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnonneg hfrac 2
    linarith

/-- Lifted-distribution mixture version of `conditional_fooling_sharp`: for any distribution
`μ: PMF (ι → Bool)` supported on assignments agreeing with `G(y)` on `Cl(A)`,
`Pr_{x ← G⁻¹(μ)}[x ∈ B | x ∈ A ∩ C_y] ≤ (((1 + δ) / (1 - δ))² / 2)^k`. -/
theorem conditional_fooling_liftedDist {g : (κ → Bool) → Bool} {γ : ℝ} (hγ : 0 ≤ γ)
    (hg : HasFourierNormLe g γ) (hsmall : 4 * (Fintype.card ι : ℝ) * γ < 1)
    (hsurj : ∀ b : Bool, ∃ v : κ → Bool, g v = b)
    {A B : AffineSubspace (ZMod 2) (ι × κ → ZMod 2)} (hBA : B ≤ A)
    {k : ℕ} (hClh : #(amortizedClosureAffine B) = #(amortizedClosureAffine A) + k)
    {y : closureAffine A → κ → ZMod 2} (μ : PMF (ι → Bool)) :
    let δ := 4 * (Fintype.card ι : ℝ) * γ
    condProb (liftedDist g hsurj μ)
      (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y) (· ∈ B) ≤
      (((1 + δ) / (1 - δ)) ^ 2 / 2) ^ k := by
  classical
  set δ := 4 * (Fintype.card ι : ℝ) * γ
  set β := ((1 + δ) / (1 - δ)) ^ 2 / 2
  have hβ_nn : 0 ≤ β := by
    have : 0 ≤ (1 + δ) / (1 - δ) := div_nonneg (by positivity) (by linarith)
    positivity
  -- Express `liftedDist g hsurj μ x` explicitly via `preimageFiber`.
  have hmass : ∀ x : ι × κ → ZMod 2,
      (liftedDist g hsurj μ x).toReal =
        (μ (liftMap g x)).toReal / (#(preimageFiber g (liftMap g x)) : ℝ) :=
    liftedDist_apply_toReal g hsurj μ
  -- Rewrite sums over `x` as double sums over `z` and `x ∈ preimageFiber g z`.
  have hsum_by_z : ∀ (P : (ι × κ → ZMod 2) → Prop) [DecidablePred P],
      ∑ x ∈ Finset.univ.filter P, (liftedDist g hsurj μ x).toReal =
      ∑ z : ι → Bool, (μ z).toReal * uniformProb (preimageFiber g z) P := by
    intro P _
    have hpart : Finset.univ.filter P =
        (Finset.univ : Finset (ι → Bool)).biUnion fun z ↦ (preimageFiber g z).filter P := by
      ext x; simp
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hterm : ∀ x ∈ (preimageFiber g z).filter P,
          (liftedDist g hsurj μ x).toReal = (μ z).toReal / (#(preimageFiber g z) : ℝ) := by
        intro x hx
        have hxz : liftMap g x = z := mem_preimageFiber.mp (Finset.mem_filter.mp hx).1
        rw [hmass, hxz]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, uniformProb_eq_div]
      ring
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((mem_preimageFiber.mp (Finset.mem_filter.mp h1).1).symm.trans
        (mem_preimageFiber.mp (Finset.mem_filter.mp h2).1))
  rw [condProb_eq_div]
  rw [hsum_by_z, hsum_by_z]
  by_cases hden : (∑ z : ι → Bool, (μ z).toReal *
      uniformProb (preimageFiber g z)
        (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y)) = 0
  · rw [hden, div_zero]
    exact pow_nonneg hβ_nn k
  · have hden_pos : 0 < ∑ z : ι → Bool, (μ z).toReal *
        uniformProb (preimageFiber g z)
          (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y) := by
      refine lt_of_le_of_ne ?_ (Ne.symm hden)
      exact Finset.sum_nonneg fun z _ ↦
        mul_nonneg ENNReal.toReal_nonneg (uniformProb_nonneg _ _)
    rw [div_le_iff₀ hden_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    rw [← mul_assoc, mul_comm (β ^ k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hpoint := conditional_fooling_sharp hγ hg hsmall hBA hClh (y := y) z
    rw [Finset.filter_congr_decidable, uniformProb_eq_div] at hpoint
    rw [uniformProb_eq_div, uniformProb_eq_div]
    set S_z := (preimageFiber g z).filter (fun x ↦ x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y)
    have hfilt : (preimageFiber g z).filter
        (fun x ↦ (x ∈ A ∧ x ∈ blockCylinder (closureAffine A) y) ∧ x ∈ B) =
        S_z.filter (· ∈ B) := by
      ext x; simp [S_z, and_assoc]
    rw [hfilt]
    by_cases hSze : S_z = ∅
    · simp [hSze]
    · have hSz_pos : 0 < (#S_z : ℝ) :=
        Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSze).card_pos
      have hcard_le : (#(S_z.filter (· ∈ B)) : ℝ) ≤ β ^ k * (#S_z : ℝ) :=
        (div_le_iff₀ hSz_pos).mp hpoint
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hcard_le (Nat.cast_nonneg _)

end ConditionalFooling

end CslibFrontier.Logics.Propositional.ResLin
