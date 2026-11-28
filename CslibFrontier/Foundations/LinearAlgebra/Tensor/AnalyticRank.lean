module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Multilinear.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bias and Analytic Rank of Multilinear Forms over Finite Fields

This module defines Fourier bias and analytic rank for multilinear forms over finite fields and
proves character independence via the kernel probability formula, subtensor bias domination,
supermultiplicativity of tensor bias, and subadditivity of analytic rank.

## Main definitions

* `CslibFrontier.Foundations.LinearAlgebra.Tensor.funcBias`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.tensorBias`,
  `CslibFrontier.Foundations.LinearAlgebra.Tensor.analyticRank`: character bias, real-valued
  tensor bias, and analytic rank of a multilinear form over a finite field.

## Main results

* `funcBias_tensor_eq_prob`, `tensorBias_pos`: character independence and positivity of tensor
  bias via kernel probability.
* `funcBias_add_independent_le`: single-variable bias domination under independent perturbations.
* `lovett_bias_le`: bias domination for sums of lower-order subtensors.
* `tensorBias_mul_le_add`, `analyticRank_add_le`: supermultiplicativity of tensor bias and
  subadditivity of analytic rank.
-/

public section

namespace CslibFrontier.Foundations.LinearAlgebra.Tensor

/-! ### Bias and analytic rank over finite fields -/

section AnalyticRankDef

/-- Every finite field admits a nontrivial complex additive character. -/
theorem exists_nontrivial_addChar (F : Type*) [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, χ ≠ 0 := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists F
  have hp0 : p ≠ 0 := by
    intro h0
    subst h0
    have : CharZero F := CharP.charP_to_charZero F
    have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact not_finite F
  have : NeZero p := ⟨hp0⟩
  have hprime : Fact p.Prime := CharP.char_is_prime_of_pos F p
  have hp : p.Prime := hprime.out
  let : Algebra (ZMod p) F := RingHom.toAlgebra (ZMod.castHom (dvd_refl p) F)
  let b := Module.finBasis (ZMod p) F
  have hpos : 0 < Module.finrank (ZMod p) F := Module.finrank_pos
  let f : F →+ ZMod p := (b.coord ⟨0, hpos⟩).toAddMonoidHom
  let ψ : AddChar (ZMod p) ℂ :=
    { toFun := fun x ↦ Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by
        rw [← Complex.exp_add]
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        let q : ℕ := (x.val + y.val) / p
        have hmod : ((x + y).val : ℂ) + (q : ℂ) * (p : ℂ) =
            (x.val : ℂ) + (y.val : ℂ) := by
          have hnat : (x + y).val + q * p = x.val + y.val := by
            rw [ZMod.val_add, mul_comm]
            exact Nat.mod_add_div (x.val + y.val) p
          exact_mod_cast hnat
        have hsub : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) - (q : ℂ) * (p : ℂ) := by
          linear_combination hmod
        have hexp : 2 * ↑Real.pi * Complex.I * (↑(x + y).val : ℂ) / ↑p =
            (2 * ↑Real.pi * Complex.I * (↑x.val : ℂ) / ↑p +
              2 * ↑Real.pi * Complex.I * (↑y.val : ℂ) / ↑p) +
            ((-(q : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          rw [hsub]
          push_cast
          field_simp [hpC]
          ring
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-(q : ℤ), hexp⟩ }
  let χ : AddChar F ℂ := ψ.compAddMonoidHom f
  refine ⟨χ, fun h0 ↦ ?_⟩
  have h1 : χ (b ⟨0, hpos⟩) = 1 := by
    have := congrFun (congrArg DFunLike.coe h0) (b ⟨0, hpos⟩)
    simpa using this
  have hf1 : f (b ⟨0, hpos⟩) = 1 := by simp [f, b]
  have hψ1 : ψ 1 = 1 := by simpa [χ, hf1] using h1
  have hval1 : (1 : ZMod p).val = 1 := ZMod.val_one p
  have harg : Complex.exp (2 * Real.pi * Complex.I * (1 : ℂ) / (p : ℂ)) = 1 := by
    change Complex.exp (2 * Real.pi * Complex.I * ((1 : ZMod p).val : ℂ) / (p : ℂ)) = 1 at hψ1
    rwa [hval1, Nat.cast_one] at hψ1
  rw [Complex.exp_eq_one_iff] at harg
  obtain ⟨k, hk⟩ := harg
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hkp : (1 : ℂ) / (p : ℂ) = (k : ℂ) := by
    have : 2 * Real.pi * Complex.I * ((1 : ℂ) / (p : ℂ)) =
        2 * Real.pi * Complex.I * (k : ℂ) := by
      calc 2 * Real.pi * Complex.I * ((1 : ℂ) / (p : ℂ))
          = 2 * Real.pi * Complex.I * 1 / (p : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = 2 * Real.pi * Complex.I * (k : ℂ) := by ring
    exact mul_left_cancel₀ hpi this
  have hkp_re : (1 : ℝ) / (p : ℝ) = (k : ℝ) := by
    have := congrArg Complex.re hkp
    simpa using this
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0lt : (0 : ℝ) < (k : ℝ) := by rw [← hkp_re]; positivity
  have hlt1 : (k : ℝ) < 1 := by
    rw [← hkp_re, div_lt_one (by linarith)]
    linarith
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast h0lt
  have hk_lt1 : k < 1 := by exact_mod_cast hlt1
  omega

/-- Every complex additive character on a finite additive group takes values on the unit circle. -/
theorem norm_addChar_eq_one {A : Type*} [AddCommGroup A] [Finite A]
    (χ : AddChar A ℂ) (a : A) : ‖χ a‖ = 1 := by
  have : Fintype A := Fintype.ofFinite A
  have hpow : (χ a) ^ Fintype.card (Multiplicative A) = 1 := by
    have h1 : (Multiplicative.ofAdd a) ^ Fintype.card (Multiplicative A) = 1 := pow_card_eq_one
    have h2 := congrArg χ.toMonoidHom h1
    rw [map_pow, map_one] at h2
    exact h2
  have hnorm : ‖χ a‖ ^ Fintype.card (Multiplicative A) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card (Multiplicative A) := Fintype.card_pos
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖χ a‖ ^ Fintype.card (Multiplicative A) < 1 :=
      pow_lt_one₀ (norm_nonneg _) hlt hpos.ne'
    linarith
  · have : 1 < ‖χ a‖ ^ Fintype.card (Multiplicative A) := one_lt_pow₀ hgt hpos.ne'
    linarith

/-- Orthogonality of a nontrivial additive character on a finite field: $\sum_{a \in \mathbb{F}}
\chi(a) = 0$. -/
theorem sum_addChar_eq_zero {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) :
    ∑ a : F, χ a = 0 := by
  have hex : ∃ b : F, χ b ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (AddChar.ext _ _ hall)
  obtain ⟨b, hb⟩ := hex
  have hshift : χ b * ∑ a : F, χ a = ∑ a : F, χ a := by
    rw [Finset.mul_sum]
    simp_rw [← AddChar.map_add_eq_mul]
    exact Fintype.sum_equiv (Equiv.addLeft b) _ _ fun _ ↦ rfl
  have hsub : (χ b - 1) * ∑ a : F, χ a = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hb)

/-- The expectation of $\chi(\ell(x))$ over a finite vector space $V$ for a nonzero linear
functional $\ell : V \to \mathbb{F}$ vanishes. -/
theorem sum_addChar_linearMap_of_ne_zero {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) {ℓ : V →ₗ[F] F} (hℓ : ℓ ≠ 0) :
    ∑ x : V, χ (ℓ x) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : V, ℓ v ≠ 0 := by
    by_contra hall; push Not at hall; exact hℓ (LinearMap.ext hall)
  obtain ⟨b, hb⟩ : ∃ b : F, χ b ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (AddChar.ext _ _ hall)
  let w : V := (b * (ℓ v)⁻¹) • v
  have hw : ℓ w = b := by
    simp [w, map_smul, smul_eq_mul, inv_mul_cancel_right₀ hv]
  have hshift : χ b * ∑ x : V, χ (ℓ x) = ∑ x : V, χ (ℓ x) := by
    rw [Finset.mul_sum]
    calc ∑ x : V, χ b * χ (ℓ x)
        = ∑ x : V, χ (ℓ (w + x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_add, hw, AddChar.map_add_eq_mul]
      _ = ∑ x : V, χ (ℓ x) := Fintype.sum_equiv (Equiv.addLeft w) _ _ fun _ ↦ rfl
  have hsub : (χ b - 1) * ∑ x : V, χ (ℓ x) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hb)

/-- Combined character-sum formula for linear forms. -/
theorem sum_addChar_linearMap {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (ℓ : V →ₗ[F] F) [Decidable (ℓ = 0)] :
    ∑ x : V, χ (ℓ x) = if ℓ = 0 then (Fintype.card V : ℂ) else 0 := by
  split_ifs with h0
  · simp [h0]
  · exact sum_addChar_linearMap_of_ne_zero hχ h0

/-- The bias $\mathrm{bias}_\chi(f) = \mathbb{E}_{x} \chi(f(x))$ of a function
$f : X \to \mathbb{F}$ with respect to a complex additive character $\chi$
over a finite domain. -/
noncomputable def funcBias {F X : Type*} [AddMonoid F] [Fintype X]
    (χ : AddChar F ℂ) (f : X → F) : ℂ :=
  (Fintype.card X : ℂ)⁻¹ * ∑ x : X, χ (f x)

theorem funcBias_norm_le_one {F X : Type*} [AddCommGroup F] [Finite F]
    [Fintype X] [Nonempty X] (χ : AddChar F ℂ) (f : X → F) :
    ‖funcBias χ f‖ ≤ 1 := by
  rw [funcBias, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ x : X, χ (f x)‖ ≤ (Fintype.card X : ℝ) := by
    calc ‖∑ x : X, χ (f x)‖
        ≤ ∑ x : X, ‖χ (f x)‖ := norm_sum_le _ _
      _ = ∑ _x : X, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ norm_addChar_eq_one χ (f x)
      _ = Fintype.card X := by simp
  have hpos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_le_iff₀ hpos, mul_one]
  exact hsum

/-- Fixing the first $d$ inputs of a $(d+1)$-tensor yields a linear form in the last coordinate. -/
def lastLinearForm {F : Type*} [CommSemiring F] {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]
    (T : MultilinearMap (RingHom.id F) V F) (x : (i : Fin d) → V i.castSucc) :
    V (Fin.last d) →ₗ[F] F :=
  T.toLinearMap (Fin.snoc (fun i ↦ x i) 0) (Fin.last d)

theorem lastLinearForm_apply {F : Type*} [CommSemiring F] {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)]
    (T : MultilinearMap (RingHom.id F) V F) (x : (i : Fin d) → V i.castSucc) (z : V (Fin.last d)) :
    lastLinearForm T x z = T (Fin.snoc x z) := by
  change T (Function.update (Fin.snoc x 0) (Fin.last d) z) = T (Fin.snoc x z)
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · rw [Function.update_of_ne (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Kernel probability formula: for any $(d+1)$-tensor $T$ over
a finite field $\mathbb{F}$ and any nontrivial additive character $\chi$,
$\mathrm{bias}_\chi(T) = \Pr_{x_1,\dots,x_d}[T(x_1,\dots,x_d,\cdot) \equiv 0]$.
In particular, $\mathrm{bias}_\chi(T)$ is a nonnegative real number independent of $\chi$. -/
theorem funcBias_tensor_eq_prob {F : Type*} [Field F]
    {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (T : MultilinearMap (RingHom.id F) V F) :
    funcBias χ T =
      (Nat.card {x : (i : Fin d) → V i.castSucc // lastLinearForm T x = 0} : ℂ) /
        (Fintype.card ((i : Fin d) → V i.castSucc) : ℂ) := by
  classical
  let e : ((i : Fin (d + 1)) → V i) ≃
      ((i : Fin d) → V i.castSucc) × V (Fin.last d) :=
    { toFun := fun x ↦ (fun i ↦ x i.castSucc, x (Fin.last d))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun x ↦ by
        funext i
        refine Fin.lastCases (by simp) (fun j ↦ by simp) i
      right_inv := fun ⟨x, z⟩ ↦ by
        ext i
        · simp
        · simp }
  have hcard : Fintype.card ((i : Fin (d + 1)) → V i) =
      Fintype.card ((i : Fin d) → V i.castSucc) * Fintype.card (V (Fin.last d)) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hsum : ∑ x : (i : Fin (d + 1)) → V i, χ (T x) =
      ∑ p : ((i : Fin d) → V i.castSucc) × V (Fin.last d), χ (T (Fin.snoc p.1 p.2)) :=
    Fintype.sum_equiv e (fun x ↦ χ (T x)) (fun p ↦ χ (T (Fin.snoc p.1 p.2))) fun x ↦ by
      have hx : Fin.snoc (fun i : Fin d ↦ x i.castSucc) (x (Fin.last d)) = x := e.left_inv x
      simp only [e, Equiv.coe_fn_mk, hx]
  rw [funcBias, hcard, Nat.cast_mul, mul_inv, hsum, Fintype.sum_prod_type]
  have hinner : ∀ x : (i : Fin d) → V i.castSucc,
      ∑ z : V (Fin.last d), χ (T (Fin.snoc x z)) =
        if lastLinearForm T x = 0 then (Fintype.card (V (Fin.last d)) : ℂ) else 0 := fun x ↦ by
    simp_rw [← lastLinearForm_apply]
    exact sum_addChar_linearMap hχ (lastLinearForm T x)
  simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard_sub :
      (Finset.univ.filter fun x : (i : Fin d) → V i.castSucc ↦ lastLinearForm T x = 0).card =
        Nat.card {x : (i : Fin d) → V i.castSucc // lastLinearForm T x = 0} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard_sub]
  have hne : (Fintype.card (V (Fin.last d)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_inv_mul]
  field_simp [hne]

/-- The real-valued bias $\mathrm{bias}(T) \in [0, 1]$ of a $d$-tensor over a finite field,
independent of the choice of nontrivial additive character. -/
noncomputable def tensorBias {F : Type*} [Field F] [Finite F]
    {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) : ℝ :=
  (funcBias (Classical.choose (exists_nontrivial_addChar F)) T).re

/-- For any $(d+1)$-tensor $T$ and any nontrivial additive character $\chi$,
$\mathrm{funcBias}\ \chi\ T = (\mathrm{tensorBias}\ T : \mathbb{C})$. -/
theorem funcBias_eq_ofReal_tensorBias {F : Type*} [Field F] [Finite F]
    {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0) (T : MultilinearMap (RingHom.id F) V F) :
    funcBias χ T = (tensorBias T : ℂ) := by
  have h1 := funcBias_tensor_eq_prob hχ T
  have h2 := funcBias_tensor_eq_prob (Classical.choose_spec (exists_nontrivial_addChar F)) T
  have hreal : ((Nat.card {x : (i : Fin d) → V i.castSucc // lastLinearForm T x = 0} : ℂ) /
      (Fintype.card ((i : Fin d) → V i.castSucc) : ℂ)) =
      (((Nat.card {x : (i : Fin d) → V i.castSucc // lastLinearForm T x = 0} : ℝ) /
        (Fintype.card ((i : Fin d) → V i.castSucc) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [tensorBias, h2, h1, hreal, Complex.ofReal_re]

theorem tensorBias_eq_prob {F : Type*} [Field F] [Finite F]
    {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) :
    tensorBias T =
      (Nat.card {x : (i : Fin d) → V i.castSucc // lastLinearForm T x = 0} : ℝ) /
        (Fintype.card ((i : Fin d) → V i.castSucc) : ℝ) := by
  have h := funcBias_tensor_eq_prob (Classical.choose_spec (exists_nontrivial_addChar F)) T
  have hreal : ((Nat.card {x : (i : Fin d) → V i.castSucc // lastLinearForm T x = 0} : ℂ) /
      (Fintype.card ((i : Fin d) → V i.castSucc) : ℂ)) =
      (((Nat.card {x : (i : Fin d) → V i.castSucc // lastLinearForm T x = 0} : ℝ) /
        (Fintype.card ((i : Fin d) → V i.castSucc) : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [tensorBias, h, hreal, Complex.ofReal_re]

theorem tensorBias_nonneg {F : Type*} [Field F] [Finite F]
    {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) :
    0 ≤ tensorBias T := by
  rw [tensorBias_eq_prob]
  positivity

theorem tensorBias_le_one {F : Type*} [Field F] [Finite F]
    {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) :
    tensorBias T ≤ 1 := by
  classical
  rw [tensorBias_eq_prob]
  have hpos : (0 : ℝ) < Fintype.card ((i : Fin d) → V i.castSucc) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact_mod_cast Finset.card_filter_le _ _

/-- For every $d$-tensor with $d \ge 2$, $\mathrm{bias}(T) > 0$ (since setting $x_1 = 0$ makes
$T(0, x_2, \dots, x_d) = 0$). -/
theorem tensorBias_pos {F : Type*} [Field F] [Finite F]
    {d : ℕ} {V : Fin (d + 2) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) :
    0 < tensorBias T := by
  classical
  rw [tensorBias_eq_prob]
  refine div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Nat.card_eq_fintype_card]
  have h0 : lastLinearForm T (0 : (i : Fin (d + 1)) → V i.castSucc) = 0 := by
    ext z
    rw [lastLinearForm_apply, LinearMap.zero_apply]
    have h0' : Fin.snoc (0 : (i : Fin (d + 1)) → V i.castSucc) z 0 = 0 := by
      rw [show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl, Fin.snoc_castSucc]
      rfl
    exact T.map_coord_zero 0 h0'
  have : Nonempty {x : (i : Fin (d + 1)) → V i.castSucc // lastLinearForm T x = 0} :=
    ⟨⟨0, h0⟩⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

@[simp] theorem tensorBias_zero {F : Type*} [Field F] [Finite F]
    {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)] :
    tensorBias (0 : MultilinearMap (RingHom.id F) V F) = 1 := by
  classical
  rw [tensorBias_eq_prob, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : (Finset.univ.filter fun x : (i : Fin d) → V i.castSucc ↦
      lastLinearForm (0 : MultilinearMap (RingHom.id F) V F) x = 0) = Finset.univ := by
    ext x
    simp [lastLinearForm, LinearMap.ext_iff]
  rw [hfilt, Finset.card_univ, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- The *analytic rank* $\mathrm{AR}(T) = -\log_{|\mathbb{F}|} \mathrm{bias}(T)$ of a $d$-tensor
over a finite field $\mathbb{F}$. -/
noncomputable def analyticRank {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) : ℝ :=
  -Real.logb (Fintype.card F : ℝ) (tensorBias T)

theorem analyticRank_eq {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) :
    analyticRank T = -Real.logb (Fintype.card F : ℝ) (tensorBias T) := by
  rfl

@[simp] theorem analyticRank_zero {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)] :
    analyticRank (0 : MultilinearMap (RingHom.id F) V F) = 0 := by
  simp [analyticRank]

theorem analyticRank_nonneg {F : Type*} [Field F] [Fintype F]
    {d : ℕ} {V : Fin (d + 2) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T : MultilinearMap (RingHom.id F) V F) :
    0 ≤ analyticRank T := by
  rw [analyticRank, neg_nonneg]
  have h1 : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  exact Real.logb_nonpos h1 (tensorBias_pos T).le (tensorBias_le_one T)

end AnalyticRankDef

/-! ### Single-variable bias domination -/

section SingleStep

/-- Single-variable bias inequality: if
$A(x, y) = L(y)(x)$ is linear in $x$ and $B(x, y) = A(x, y) + W_0(y)$ with $W_0$ independent
of $x$, then $|\mathrm{bias}_\chi(B)| \le \mathrm{bias}_\chi(A)$ (with $\mathrm{bias}_\chi(A)
\in \mathbb{R}_{\ge 0}$). -/
theorem funcBias_add_independent_le {F X Y : Type*} [Field F] [Finite F]
    [AddCommGroup X] [Module F X] [Fintype X] [Fintype Y] [Nonempty Y]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0)
    (L : Y → (X →ₗ[F] F)) (W₀ : Y → F) :
    ‖funcBias χ (fun p : X × Y ↦ L p.2 p.1 + W₀ p.2)‖ ≤
      (funcBias χ (fun p : X × Y ↦ L p.2 p.1)).re ∧
    (funcBias χ (fun p : X × Y ↦ L p.2 p.1)).im = 0 := by
  classical
  have hbias_fn (g : Y → F) :
      funcBias χ (fun p : X × Y ↦ L p.2 p.1 + g p.2) =
        (Fintype.card Y : ℂ)⁻¹ *
          ∑ y ∈ Finset.univ.filter (fun y : Y ↦ L y = 0), χ (g y) := by
    rw [funcBias, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type_right]
    have hinner (y : Y) :
        ∑ x : X, χ (L y x + g y) =
          χ (g y) * if L y = 0 then (Fintype.card X : ℂ) else 0 := by
      simp_rw [AddChar.map_add_eq_mul, mul_comm (χ (L y _)) (χ (g y)), ← Finset.mul_sum,
        sum_addChar_linearMap hχ (L y)]
    simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.sum_mul]
    have hX : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hX]
  have hA : funcBias χ (fun p : X × Y ↦ L p.2 p.1) =
      ((Finset.univ.filter (fun y : Y ↦ L y = 0)).card : ℂ) / (Fintype.card Y : ℂ) := by
    have h0 := hbias_fn 0
    simp only [Pi.zero_apply, add_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h0
    rw [h0, div_eq_inv_mul]
  have hAre : (funcBias χ (fun p : X × Y ↦ L p.2 p.1)).re =
      ((Finset.univ.filter (fun y : Y ↦ L y = 0)).card : ℝ) / (Fintype.card Y : ℝ) := by
    rw [hA]; norm_cast
  have hAim : (funcBias χ (fun p : X × Y ↦ L p.2 p.1)).im = 0 := by
    rw [hA]; norm_cast
  refine ⟨?_, hAim⟩
  rw [hbias_fn W₀, hAre, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ y ∈ Finset.univ.filter (fun y : Y ↦ L y = 0), χ (W₀ y)‖
      ≤ ∑ y ∈ Finset.univ.filter (fun y : Y ↦ L y = 0), ‖χ (W₀ y)‖ := norm_sum_le _ _
    _ = ∑ _y ∈ Finset.univ.filter (fun y : Y ↦ L y = 0), (1 : ℝ) :=
        Finset.sum_congr rfl fun y _ ↦ norm_addChar_eq_one χ (W₀ y)
    _ = ((Finset.univ.filter (fun y : Y ↦ L y = 0)).card : ℝ) := by simp

end SingleStep

/-! ### Subtensor bias domination -/

section LovettLemma

variable {F : Type*} [Field F] [Finite F] {d : ℕ} {V : Fin d → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]

private def subTensorSum
    (R : ∀ I : Finset (Fin d),
      MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ∈ I} ↦ V j.1) F)
    (S : Finset (Fin d)) (x : ∀ i, V i) : F :=
  ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin d) ↦ S ⊆ I), R I (fun j ↦ x j.1)

private def subTensorLinearAt
    {I : Finset (Fin d)} (i : Fin d) (hiI : i ∈ I)
    (T : MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ∈ I} ↦ V j.1) F)
    (y : (j : {j : Fin d // j ≠ i}) → V j.1) : V i →ₗ[F] F :=
  T.toLinearMap (fun j ↦ if hj : j.1 = i then 0 else y ⟨j.1, hj⟩) ⟨i, hiI⟩

omit [Finite F] [∀ i, Fintype (V i)] in
private lemma subTensorLinearAt_apply
    {I : Finset (Fin d)} (i : Fin d) (hiI : i ∈ I)
    (T : MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ∈ I} ↦ V j.1) F)
    (y : (j : {j : Fin d // j ≠ i}) → V j.1) (v : V i) :
    subTensorLinearAt i hiI T y v =
      T (fun j ↦ if hj : j.1 = i then hj ▸ v else y ⟨j.1, hj⟩) := by
  classical
  change T (Function.update (fun j : {j : Fin d // j ∈ I} ↦
      if hj : j.1 = i then 0 else y ⟨j.1, hj⟩) ⟨i, hiI⟩ v) = _
  congr 1
  funext j
  by_cases hj : j.1 = i
  · have hjeq : j = ⟨i, hiI⟩ := Subtype.ext hj
    subst hjeq
    simp
  · have hne : j ≠ ⟨i, hiI⟩ := fun h ↦ hj (congrArg Subtype.val h)
    simp [Function.update_of_ne hne, hj]

omit [Finite F] in
private lemma funcBias_comp_equiv {X X' : Type*} [Fintype X] [Fintype X']
    (χ : AddChar F ℂ) (e : X ≃ X') (f : X' → F) :
    funcBias χ (f ∘ e) = funcBias χ f := by
  simp only [funcBias, Fintype.card_congr e, Function.comp_apply]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma funcBias_subTensorSum_step
    {χ : AddChar F ℂ} (hχ : χ ≠ 0)
    (R : ∀ I : Finset (Fin d),
      MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ∈ I} ↦ V j.1) F)
    (S : Finset (Fin d)) (i : Fin d) :
    ‖funcBias χ (subTensorSum R S)‖ ≤
      (funcBias χ (subTensorSum R (insert i S))).re ∧
    (funcBias χ (subTensorSum R (insert i S))).im = 0 := by
  classical
  let Y := (j : {j : Fin d // j ≠ i}) → V j.1
  let e : (∀ j, V j) ≃ V i × Y :=
    { toFun := fun x ↦ (x i, fun j ↦ x j.1)
      invFun := fun p j ↦ if hj : j = i then hj ▸ p.1 else p.2 ⟨j, hj⟩
      left_inv := fun x ↦ by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      right_inv := fun ⟨v, y⟩ ↦ by
        refine Prod.ext (by simp) ?_
        funext j
        simp [j.2] }
  let L : Y → (V i →ₗ[F] F) := fun y ↦
    ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin d) ↦ insert i S ⊆ I)).attach,
      subTensorLinearAt i ((Finset.mem_filter.mp I.2).2 (Finset.mem_insert_self i S)) (R I.1) y
  let W₀ : Y → F := fun y ↦
    ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin d) ↦ S ⊆ I ∧ i ∉ I)).attach,
      R I.1 (fun j ↦ y ⟨j.1, fun h ↦ by
        have hj := j.2
        rw [h] at hj
        exact (Finset.mem_filter.mp I.2).2.2 hj⟩)
  have hA : (fun p : V i × Y ↦ L p.2 p.1) ∘ e = subTensorSum R (insert i S) := by
    funext x
    simp only [Function.comp_apply, L, LinearMap.sum_apply, subTensorLinearAt_apply,
      subTensorSum, e, Equiv.coe_fn_mk]
    rw [Finset.sum_attach
      (f := fun I ↦ R I (fun j ↦ if hj : j.1 = i then hj ▸ x i else x j.1))]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    congr 1; funext j
    by_cases hj : j.1 = i
    · cases j with | mk jv hjv => dsimp only at hj ⊢; subst hj; simp
    · simp [hj]
  have hB : (fun p : V i × Y ↦ L p.2 p.1 + W₀ p.2) ∘ e = subTensorSum R S := by
    funext x
    have hL : L (e x).2 (e x).1 = subTensorSum R (insert i S) x := congrFun hA x
    change L (e x).2 (e x).1 + W₀ (e x).2 = subTensorSum R S x
    rw [hL]
    simp only [W₀, subTensorSum, e, Equiv.coe_fn_mk]
    rw [Finset.sum_attach (f := fun I ↦ R I (fun j ↦ x j.1))]
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext I
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.insert_subset_iff]
      tauto
    · rw [Finset.disjoint_left]
      intro I hI1 hI2
      exact (Finset.mem_filter.mp hI2).2.2
        ((Finset.mem_filter.mp hI1).2 (Finset.mem_insert_self i S))
  have hstep := funcBias_add_independent_le hχ L W₀
  rw [← funcBias_comp_equiv χ e, hB] at hstep
  rw [← funcBias_comp_equiv χ e, hA] at hstep
  exact hstep

private lemma funcBias_subTensorSum_subset
    {χ : AddChar F ℂ} (hχ : χ ≠ 0)
    (R : ∀ I : Finset (Fin d),
      MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ∈ I} ↦ V j.1) F)
    (T : Finset (Fin d)) (hT : T.Nonempty) :
    ‖funcBias χ (subTensorSum R ∅)‖ ≤ (funcBias χ (subTensorSum R T)).re ∧
    (funcBias χ (subTensorSum R T)).im = 0 := by
  classical
  induction T using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hT).elim
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨hle, _⟩ := ih hs
      obtain ⟨hstep, him⟩ := funcBias_subTensorSum_step hχ R s a
      refine ⟨?_, him⟩
      calc ‖funcBias χ (subTensorSum R ∅)‖
          ≤ (funcBias χ (subTensorSum R s)).re := hle
        _ ≤ ‖funcBias χ (subTensorSum R s)‖ := Complex.re_le_norm _
        _ ≤ (funcBias χ (subTensorSum R (insert a s))).re := hstep
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact funcBias_subTensorSum_step hχ R ∅ a

/-- Subtensor bias domination: for a family of $|I|$-tensors $R_I$
($I \subseteq [d]$, $d \ge 1$) and $R(x) = \sum_{I \subseteq [d]} R_I(x_I)$, for any nontrivial
additive character $\chi$ we have $|\mathrm{bias}_\chi(R)| \le \mathrm{bias}(R_{[d]})$. -/
theorem lovett_bias_le {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    {χ : AddChar F ℂ} (hχ : χ ≠ 0)
    (R : ∀ I : Finset (Fin (d + 1)),
      MultilinearMap (RingHom.id F) (fun j : {j : Fin (d + 1) // j ∈ I} ↦ V j.1) F)
    (Rtop : MultilinearMap (RingHom.id F) V F)
    (htop : ∀ x, R Finset.univ (fun j ↦ x j.1) = Rtop x) :
    ‖funcBias χ (fun x : ∀ i, V i ↦ ∑ I : Finset (Fin (d + 1)), R I (fun j ↦ x j.1))‖ ≤
      tensorBias Rtop := by
  have hsub := funcBias_subTensorSum_subset hχ R Finset.univ Finset.univ_nonempty
  have h0 : subTensorSum R ∅ =
      fun x : ∀ i, V i ↦ ∑ I : Finset (Fin (d + 1)), R I (fun j ↦ x j.1) := by
    funext x
    simp [subTensorSum]
  have huniv : subTensorSum R Finset.univ = (Rtop : (∀ i, V i) → F) := by
    funext x
    simp only [subTensorSum]
    have hfilt : Finset.univ.filter (fun I : Finset (Fin (d + 1)) ↦ Finset.univ ⊆ I) =
        {Finset.univ} := by
      ext I
      simp [Finset.univ_subset_iff]
    rw [hfilt, Finset.sum_singleton, htop]
  rw [h0, huniv, funcBias_eq_ofReal_tensorBias hχ Rtop, Complex.ofReal_re] at hsub
  exact hsub.1

end LovettLemma

/-! ### Bias supermultiplicativity and subadditivity of analytic rank -/

section Subadditivity

variable {F : Type*} [Field F]

private def mixVec {d : ℕ} {V : Fin d → Type*} (I : Finset (Fin d))
    (x y : ∀ i, V i) : ∀ i, V i :=
  fun i ↦ if i ∈ I then x i else y i

private lemma multilinear_add_expansion {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (S : MultilinearMap (RingHom.id F) V F) (x y : ∀ i, V i) :
    S (x + y) = ∑ I : Finset (Fin d), S (mixVec I x y) := by
  classical
  suffices h : ∀ (A : Finset (Fin d)) (z : ∀ i, V i),
      S (fun i ↦ if i ∈ A then x i + z i else z i) =
        ∑ I ∈ A.powerset, S (mixVec I x z) by
    have hu := h Finset.univ y
    simp only [Finset.mem_univ, ↓reduceIte, Finset.powerset_univ] at hu
    exact hu
  intro A
  induction A using Finset.induction with
  | empty =>
    intro z
    have hm : mixVec ∅ x z = z := funext fun _ ↦ rfl
    simp [hm]
  | @insert a A ha ih =>
    intro z
    have h1 : (fun i ↦ if i ∈ insert a A then x i + z i else z i) =
        Function.update (fun i ↦ if i ∈ A then x i + z i else z i) a (x a + z a) := by
      funext i
      by_cases hia : i = a
      · subst hia; simp
      · simp [hia]
    rw [h1, S.map_update_add, Finset.sum_powerset_insert ha, add_comm]
    congr 1
    · have hz : Function.update (fun i ↦ if i ∈ A then x i + z i else z i) a (z a) =
          (fun i ↦ if i ∈ A then x i + z i else z i) := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [Function.update_of_ne hia]
      rw [hz, ih z]
    · have hx : Function.update (fun i ↦ if i ∈ A then x i + z i else z i) a (x a) =
          (fun i ↦ if i ∈ A then x i + Function.update z a (x a) i
            else Function.update z a (x a) i) := by
        funext i
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [Function.update_of_ne hia]
      rw [hx, ih (Function.update z a (x a))]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia; simp [mixVec]
      · simp [mixVec, hia]

private def subTensorOfFix {d : ℕ} {V : Fin d → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (S : MultilinearMap (RingHom.id F) V F) (I : Finset (Fin d)) (y : ∀ i, V i) :
    MultilinearMap (RingHom.id F) (fun j : {j : Fin d // j ∈ I} ↦ V j.1) F where
  toFun x := S (fun i ↦ if hi : i ∈ I then x ⟨i, hi⟩ else y i)
  map_update_add' := fun {_} x k u v ↦ by
    have hupd (w : V k.1) :
        (fun i ↦ if hi : i ∈ I then Function.update x k w ⟨i, hi⟩ else y i) =
          Function.update (fun i ↦ if hi : i ∈ I then x ⟨i, hi⟩ else y i) k.1 w := by
      funext i
      by_cases hik : i = k.1
      · subst hik; simp [k.2]
      · have hne : ∀ hi : i ∈ I, (⟨i, hi⟩ : {j // j ∈ I}) ≠ k :=
          fun _ h ↦ hik (congrArg Subtype.val h)
        by_cases hi : i ∈ I <;> simp [hi, hik, Function.update_of_ne, hne]
    rw [hupd (u + v), hupd u, hupd v, S.map_update_add]
  map_update_smul' := fun {_} x k c u ↦ by
    have hupd (w : V k.1) :
        (fun i ↦ if hi : i ∈ I then Function.update x k w ⟨i, hi⟩ else y i) =
          Function.update (fun i ↦ if hi : i ∈ I then x ⟨i, hi⟩ else y i) k.1 w := by
      funext i
      by_cases hik : i = k.1
      · subst hik; simp [k.2]
      · have hne : ∀ hi : i ∈ I, (⟨i, hi⟩ : {j // j ∈ I}) ≠ k :=
          fun _ h ↦ hik (congrArg Subtype.val h)
        by_cases hi : i ∈ I <;> simp [hi, hik, Function.update_of_ne, hne]
    rw [hupd (c • u), hupd u, S.map_update_smul]

/-- Bias supermultiplicativity: for any $(d+1)$-tensors $T, S$,
$\mathrm{bias}(T)\,\mathrm{bias}(S) \le \mathrm{bias}(T + S)$. -/
theorem tensorBias_mul_le_add [Finite F] {d : ℕ} {V : Fin (d + 1) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T S : MultilinearMap (RingHom.id F) V F) :
    tensorBias T * tensorBias S ≤ tensorBias (T + S) := by
  classical
  obtain ⟨χ, hχ⟩ := exists_nontrivial_addChar F
  let X := ∀ i : Fin (d + 1), V i
  have hprod : ((tensorBias T * tensorBias S : ℝ) : ℂ) =
      (Fintype.card X : ℂ)⁻¹ *
        ∑ y : X, funcBias χ (fun x : X ↦ T x + S (x + y)) := by
    push_cast
    rw [← funcBias_eq_ofReal_tensorBias hχ T, ← funcBias_eq_ofReal_tensorBias hχ S]
    simp only [funcBias]
    have hshift (x : X) : ∑ y : X, χ (S (x + y)) = ∑ y : X, χ (S y) :=
      Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
    calc ((Fintype.card X : ℂ)⁻¹ * ∑ x : X, χ (T x)) *
          ((Fintype.card X : ℂ)⁻¹ * ∑ y : X, χ (S y))
        = (Fintype.card X : ℂ)⁻¹ * ((Fintype.card X : ℂ)⁻¹ *
            ∑ x : X, ∑ y : X, χ (T x) * χ (S y)) := by
          rw [mul_mul_mul_comm, Finset.sum_mul_sum, mul_assoc]
      _ = (Fintype.card X : ℂ)⁻¹ * ((Fintype.card X : ℂ)⁻¹ *
            ∑ x : X, ∑ y : X, χ (T x + S (x + y))) := by
          congr 2
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.mul_sum, ← hshift x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ (AddChar.map_add_eq_mul χ _ _).symm
      _ = (Fintype.card X : ℂ)⁻¹ *
            ∑ y : X, ((Fintype.card X : ℂ)⁻¹ * ∑ x : X, χ (T x + S (x + y))) := by
          rw [Finset.sum_comm, Finset.mul_sum]
  have hbound (y : X) :
      ‖funcBias χ (fun x : X ↦ T x + S (x + y))‖ ≤ tensorBias (T + S) := by
    let R : ∀ I : Finset (Fin (d + 1)),
        MultilinearMap (RingHom.id F) (fun j : {j : Fin (d + 1) // j ∈ I} ↦ V j.1) F := fun I ↦
      if hI : I = Finset.univ then
        subTensorOfFix (T + S) I y
      else
        subTensorOfFix S I y
    have hRtop : ∀ x : X, R Finset.univ (fun j ↦ x j.1) = (T + S) x := fun x ↦ by
      simp only [R, ↓reduceDIte, subTensorOfFix, MultilinearMap.coe_mk]
      congr 1; funext i; simp
    have hRsum : (fun x : X ↦ T x + S (x + y)) =
        fun x ↦ ∑ I : Finset (Fin (d + 1)), R I (fun j ↦ x j.1) := by
      funext x
      rw [multilinear_add_expansion S x y]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ Finset.univ),
        ← Finset.add_sum_erase Finset.univ (fun I ↦ R I (fun j ↦ x j.1))
          (Finset.mem_univ Finset.univ)]
      have htop_eq : T x + S (mixVec Finset.univ x y) = R Finset.univ (fun j ↦ x j.1) := by
        rw [hRtop x, add_apply]
        congr 2; funext i; simp [mixVec]
      rw [← add_assoc, htop_eq]
      congr 1
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      have hne : I ≠ Finset.univ := Finset.ne_of_mem_erase hI
      simp only [R, hne, ↓reduceDIte, subTensorOfFix, MultilinearMap.coe_mk]
      rfl
    rw [hRsum]
    exact lovett_bias_le hχ R (T + S) hRtop
  have hnn : 0 ≤ tensorBias T * tensorBias S :=
    mul_nonneg (tensorBias_nonneg T) (tensorBias_nonneg S)
  have hnorm : tensorBias T * tensorBias S =
      ‖((tensorBias T * tensorBias S : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [hnorm, hprod, norm_mul, norm_inv, Complex.norm_natCast]
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card X : ℝ)⁻¹ * ‖∑ y : X, funcBias χ (fun x : X ↦ T x + S (x + y))‖
      ≤ (Fintype.card X : ℝ)⁻¹ * ∑ y : X, ‖funcBias χ (fun x : X ↦ T x + S (x + y))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card X : ℝ)⁻¹ * ∑ _y : X, tensorBias (T + S) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hbound y) (by positivity)
    _ = tensorBias (T + S) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hcard_pos.ne']

/-- Subadditivity of analytic rank:
$\mathrm{AR}(T + S) \le \mathrm{AR}(T) + \mathrm{AR}(S)$ for any $d$-tensors ($d \ge 2$). -/
theorem analyticRank_add_le [Fintype F] {d : ℕ} {V : Fin (d + 2) → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Fintype (V i)]
    (T S : MultilinearMap (RingHom.id F) V F) :
    analyticRank (T + S) ≤ analyticRank T + analyticRank S := by
  simp only [analyticRank]
  have hq : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hT : 0 < tensorBias T := tensorBias_pos T
  have hS : 0 < tensorBias S := tensorBias_pos S
  have hmul : tensorBias T * tensorBias S ≤ tensorBias (T + S) := tensorBias_mul_le_add T S
  have hlog : Real.logb (Fintype.card F) (tensorBias T * tensorBias S) ≤
      Real.logb (Fintype.card F) (tensorBias (T + S)) :=
    Real.logb_le_logb_of_le hq (mul_pos hT hS) hmul
  rw [Real.logb_mul hT.ne' hS.ne'] at hlog
  linarith

end Subadditivity

end CslibFrontier.Foundations.LinearAlgebra.Tensor
