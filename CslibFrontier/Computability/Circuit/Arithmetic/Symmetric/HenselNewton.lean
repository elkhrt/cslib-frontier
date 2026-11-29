module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import CslibFrontier.Computability.Circuit.Arithmetic.OracleComplexity
import Mathlib.Algebra.Polynomial.Roots

/-!
# Multivariate Hensel Lifting, Newton's Method, and Shifted Vieta Roots

Develops multivariate formal power-series Hensel lifting and applies it to Vieta polynomials:

* Congruence modulo powers of the maximal ideal `I = (u_1, …, u_n)` in `MvPowerSeries`
  (`ModIdealPow`) and its characterization via `MvPolynomial.idealOfVars σ R ^ d`.
* Multivariate Hensel lifting via Newton's iteration (`newtonSeq`, `henselRoot`,
  `newtonSeq_modIdealPow`, `exists_roots_mvPowerSeries_of_simple_roots`) with quadratic
  convergence `A^{(k)} ≡ A mod I^{2^k}`.
* Power-series roots `A_1, …, A_n ∈ ℂ[[e_1, …, e_n]]` of the shifted Vieta polynomial
  `y^n - e_1 y^{n-1} + … + (-1)^n (e_n + (-1)^{n-1})` (`shiftedVietaPoly`, `vietaRoot`,
  `shiftedVietaPoly_eq_prod`, `aeval_symPoly_vietaRoot`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open Finset

/-! ### Congruence modulo powers of the maximal ideal `I = (u_1, …, u_n)` -/

section ModIdealPow

variable {σ R : Type*} [CommRing R]

/-- Congruence `A ≡ B mod I^d` in `MvPowerSeries σ R`, where `I = (u_1, …, u_n)` is the maximal
ideal of positive-degree power series: all coefficients of total degree `< d` coincide. -/
@[expose] def ModIdealPow (d : ℕ) (A B : MvPowerSeries σ R) : Prop :=
  ∀ e : σ →₀ ℕ, e.degree < d → MvPowerSeries.coeff e A = MvPowerSeries.coeff e B

/-- Equivalence of `ModIdealPow d` on polynomials with membership in `idealOfVars σ R ^ d`. -/
theorem modIdealPow_coe_iff {d : ℕ} {p q : MvPolynomial σ R} :
    ModIdealPow d (p : MvPowerSeries σ R) (q : MvPowerSeries σ R) ↔
      p - q ∈ MvPolynomial.idealOfVars σ R ^ d := by
  rw [ModIdealPow, MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro h e he
    rw [MvPolynomial.coeff_sub, sub_eq_zero]
    exact h e he
  · intro h e he
    have h0 := h e he
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at h0
    exact h0

/-- Reflexivity of `ModIdealPow`. -/
theorem ModIdealPow.refl (d : ℕ) (A : MvPowerSeries σ R) : ModIdealPow d A A :=
  fun _ _ ↦ rfl

/-- Symmetry of `ModIdealPow`. -/
theorem ModIdealPow.symm {d : ℕ} {A B : MvPowerSeries σ R} (h : ModIdealPow d A B) :
    ModIdealPow d B A :=
  fun e he ↦ (h e he).symm

/-- Transitivity of `ModIdealPow`. -/
theorem ModIdealPow.trans {d : ℕ} {A B C : MvPowerSeries σ R}
    (h₁ : ModIdealPow d A B) (h₂ : ModIdealPow d B C) : ModIdealPow d A C :=
  fun e he ↦ (h₁ e he).trans (h₂ e he)

/-- Monotonicity of `ModIdealPow` in the exponent `d`. -/
theorem ModIdealPow.mono {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) {A B : MvPowerSeries σ R}
    (h : ModIdealPow d₂ A B) : ModIdealPow d₁ A B :=
  fun e he ↦ h e (lt_of_lt_of_le he hle)

/-- `A ≡ B mod I^d` iff `A - B ≡ 0 mod I^d`. -/
theorem modIdealPow_iff_sub_zero {d : ℕ} {A B : MvPowerSeries σ R} :
    ModIdealPow d A B ↔ ModIdealPow d (A - B) 0 := by
  simp only [ModIdealPow, map_sub, map_zero, sub_eq_zero]

/-- Congruence mod `I^d` for `d ≥ 1` implies equality of constant terms. -/
theorem ModIdealPow.constantCoeff_eq {d : ℕ} (hd : 1 ≤ d) {A B : MvPowerSeries σ R}
    (h : ModIdealPow d A B) : MvPowerSeries.constantCoeff A = MvPowerSeries.constantCoeff B := by
  have h0 : (0 : σ →₀ ℕ).degree < d := by
    rw [map_zero]
    omega
  simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using h 0 h0

/-- Congruence mod `I^1` is equivalent to equality of constant terms. -/
theorem modIdealPow_one_iff {A B : MvPowerSeries σ R} :
    ModIdealPow 1 A B ↔ MvPowerSeries.constantCoeff A = MvPowerSeries.constantCoeff B := by
  constructor
  · exact ModIdealPow.constantCoeff_eq le_rfl
  · intro h e he
    have he0 : e = 0 := by
      have hdeg0 : e.degree = 0 := Nat.lt_one_iff.mp he
      ext i
      rw [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hi
      have hmem : i ∈ e.support := Finsupp.mem_support_iff.mpr hi
      have hle : e i ≤ e.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
      omega
    subst he0
    simpa [MvPowerSeries.coeff_zero_eq_constantCoeff] using h

/-- Addition preserves `ModIdealPow`. -/
theorem ModIdealPow.add {d : ℕ} {A₁ A₂ B₁ B₂ : MvPowerSeries σ R}
    (h₁ : ModIdealPow d A₁ B₁) (h₂ : ModIdealPow d A₂ B₂) :
    ModIdealPow d (A₁ + A₂) (B₁ + B₂) := fun e he ↦ by
  rw [map_add, map_add, h₁ e he, h₂ e he]

/-- Subtraction preserves `ModIdealPow`. -/
theorem ModIdealPow.sub {d : ℕ} {A₁ A₂ B₁ B₂ : MvPowerSeries σ R}
    (h₁ : ModIdealPow d A₁ B₁) (h₂ : ModIdealPow d A₂ B₂) :
    ModIdealPow d (A₁ - A₂) (B₁ - B₂) := fun e he ↦ by
  rw [map_sub, map_sub, h₁ e he, h₂ e he]

/-- Multiplication adds vanishing orders: `A ∈ I^a` and `B ∈ I^b` implies `A * B ∈ I^{a + b}`. -/
theorem ModIdealPow.mul_zero {a b : ℕ} {A B : MvPowerSeries σ R}
    (hA : ModIdealPow a A 0) (hB : ModIdealPow b B 0) :
    ModIdealPow (a + b) (A * B) 0 := by
  classical
  intro e he
  rw [MvPowerSeries.coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree < a + b := by
    rw [← map_add, hx]
    exact he
  by_cases h1 : x.1.degree < a
  · rw [hA x.1 h1, map_zero, MulZeroClass.zero_mul]
  · have h2 : x.2.degree < b := by omega
    rw [hB x.2 h2, map_zero, MulZeroClass.mul_zero]

/-- Squaring doubles the vanishing order: `A ∈ I^a` implies `A^2 ∈ I^{2a}`. -/
theorem ModIdealPow.sq_zero {a : ℕ} {A : MvPowerSeries σ R} (hA : ModIdealPow a A 0) :
    ModIdealPow (2 * a) (A ^ 2) 0 := by
  rw [sq, two_mul]
  exact hA.mul_zero hA

/-- Multiplying an `I^d`-small series by any power series remains `I^d`-small. -/
theorem ModIdealPow.mul_right_zero {d : ℕ} {A : MvPowerSeries σ R}
    (hA : ModIdealPow d A 0) (B : MvPowerSeries σ R) : ModIdealPow d (A * B) 0 := by
  have hB : ModIdealPow 0 B 0 := fun _ h ↦ absurd h (Nat.not_lt_zero _)
  simpa using hA.mul_zero hB

/-- Multiplying any power series by an `I^d`-small series remains `I^d`-small. -/
theorem ModIdealPow.mul_left_zero {d : ℕ} {B : MvPowerSeries σ R}
    (A : MvPowerSeries σ R) (hB : ModIdealPow d B 0) : ModIdealPow d (A * B) 0 := by
  rw [mul_comm]
  exact hB.mul_right_zero A

/-- Multiplication preserves `ModIdealPow`. -/
theorem ModIdealPow.mul {d : ℕ} {A₁ A₂ B₁ B₂ : MvPowerSeries σ R}
    (h₁ : ModIdealPow d A₁ B₁) (h₂ : ModIdealPow d A₂ B₂) :
    ModIdealPow d (A₁ * A₂) (B₁ * B₂) := by
  rw [modIdealPow_iff_sub_zero] at h₁ h₂ ⊢
  have hdecomp : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) := by ring
  rw [hdecomp]
  simpa using (h₁.mul_right_zero A₂).add (h₂.mul_left_zero B₁)

/-- Powers preserve `ModIdealPow`. -/
theorem ModIdealPow.pow {d : ℕ} {A B : MvPowerSeries σ R} (h : ModIdealPow d A B) (m : ℕ) :
    ModIdealPow d (A ^ m) (B ^ m) := by
  induction m with
  | zero => simp [ModIdealPow.refl]
  | succ m ih => simpa [pow_succ] using ih.mul h

/-- Finite sums preserve `ModIdealPow`. -/
theorem ModIdealPow.sum {ι : Type*} (s : Finset ι) {d : ℕ}
    {A B : ι → MvPowerSeries σ R} (h : ∀ i ∈ s, ModIdealPow d (A i) (B i)) :
    ModIdealPow d (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ModIdealPow.refl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Univariate polynomial evaluation preserves `ModIdealPow`. -/
theorem ModIdealPow.polyEval {d : ℕ} (P : Polynomial (MvPowerSeries σ R))
    {A B : MvPowerSeries σ R} (h : ModIdealPow d A B) :
    ModIdealPow d (P.eval A) (P.eval B) := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact ih₁.add ih₂
  | monomial m c =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact (ModIdealPow.refl d c).mul (h.pow m)

/-- Multivariate polynomial evaluation (`MvPolynomial.aeval`) preserves `ModIdealPow`. -/
theorem ModIdealPow.aeval {τ : Type*} {d : ℕ} (f : MvPolynomial τ R)
    {A B : τ → MvPowerSeries σ R} (h : ∀ i, ModIdealPow d (A i) (B i)) :
    ModIdealPow d (MvPolynomial.aeval A f) (MvPolynomial.aeval B f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [ModIdealPow.refl]
  | add p q ihp ihq =>
    rw [map_add, map_add]
    exact ihp.add ihq
  | mul_X p i ihp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ihp.mul (h i)

/-- If two polynomials agree modulo `I^{d + 1}` and `q` has total degree at most `d`, then the
degree-`≤ d` homogeneous truncation of `p` equals `q`. -/
theorem sum_homogeneousComponent_eq_of_modIdealPow {d : ℕ} {p q : MvPolynomial σ R}
    (hmod : ModIdealPow (d + 1) (p : MvPowerSeries σ R) (q : MvPowerSeries σ R))
    (hdeg : q.totalDegree ≤ d) :
    ∑ r ∈ range (d + 1), MvPolynomial.homogeneousComponent r p = q := by
  ext e
  rw [MvPolynomial.coeff_sum]
  by_cases he : e.degree ≤ d
  · rw [Finset.sum_eq_single e.degree]
    · simp only [MvPolynomial.coeff_homogeneousComponent, ↓reduceIte]
      exact hmod e (Nat.lt_succ_of_le he)
    · intro r _ hr
      simp [MvPolynomial.coeff_homogeneousComponent, Ne.symm hr]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le he)) hnot
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne
      have hle : e.degree ≤ q.totalDegree :=
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      omega
    · intro r hr
      simp only [MvPolynomial.coeff_homogeneousComponent]
      have hr' := Finset.mem_range.mp hr
      rw [ite_eq_right]
      omega

end ModIdealPow

/-! ### Polynomial Taylor remainder over an arbitrary commutative ring -/

section TaylorRemainder

variable {S : Type*} [CommRing S]

private theorem pow_add_taylor (a h : S) (n : ℕ) :
    ∃ q : S, (a + h) ^ n = a ^ n + h * ((n : S) * a ^ (n - 1)) + h ^ 2 * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      refine ⟨((m + 1 : ℕ) : S) * a ^ m + (a + h) * q, ?_⟩
      rw [pow_succ, hq]
      push_cast
      ring

/-- First-order polynomial Taylor expansion with quadratic remainder over any commutative ring:
`P(a + h) = P(a) + h · P'(a) + h^2 · q` for some `q`. -/
theorem poly_taylor_remainder (P : Polynomial S) (a h : S) :
    ∃ q : S, P.eval (a + h) = P.eval a + h * P.derivative.eval a + h ^ 2 * q := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.derivative_add,
      Polynomial.eval_add, hq₁, hq₂]
    ring
  | monomial n c =>
    obtain ⟨q, hq⟩ := pow_add_taylor a h n
    refine ⟨c * q, ?_⟩
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, hq]
    ring

end TaylorRemainder

/-! ### Multivariate Hensel Lifting and Newton's Method -/

section HenselNewton

variable {σ K : Type*} [Field K]

/-- Constant-term specialization `F(y, 0, …, 0) ∈ K[y]` of `F ∈ (K[[u]])[y]`. -/
noncomputable def polyAtZero (F : Polynomial (MvPowerSeries σ K)) : Polynomial K :=
  F.map MvPowerSeries.constantCoeff

theorem constantCoeff_eval (F : Polynomial (MvPowerSeries σ K)) (A : MvPowerSeries σ K) :
    MvPowerSeries.constantCoeff (F.eval A) =
      (polyAtZero F).eval (MvPowerSeries.constantCoeff A) := by
  rw [polyAtZero, Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂]
  rfl

theorem polyAtZero_derivative (F : Polynomial (MvPowerSeries σ K)) :
    polyAtZero F.derivative = (polyAtZero F).derivative := by
  rw [polyAtZero, polyAtZero, Polynomial.derivative_map]

/-- Exact formal power-series Newton iteration:
`A^{(0)} = α`, `A^{(k+1)} = A^{(k)} - F(A^{(k)}) / F'(A^{(k)})` in `K[[u]]`. -/
noncomputable def newtonSeq (F : Polynomial (MvPowerSeries σ K)) (α : K) :
    ℕ → MvPowerSeries σ K
  | 0 => MvPowerSeries.C α
  | k + 1 =>
    let A := newtonSeq F α k
    A - F.eval A * (F.derivative.eval A)⁻¹

private theorem newtonSeq_props {F : Polynomial (MvPowerSeries σ K)} {α : K}
    (hroot : (polyAtZero F).eval α = 0)
    (hsimple : (polyAtZero F).derivative.eval α ≠ 0) :
    ∀ k : ℕ,
      MvPowerSeries.constantCoeff (newtonSeq F α k) = α ∧
      ModIdealPow (2 ^ k) (F.eval (newtonSeq F α k)) 0 := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [newtonSeq], ?_⟩
    rw [pow_zero, modIdealPow_one_iff, map_zero, constantCoeff_eval]
    simpa [newtonSeq] using hroot
  | succ k ih =>
    obtain ⟨hconst, heval⟩ := ih
    set A := newtonSeq F α k
    set u := F.derivative.eval A
    have hu0 : MvPowerSeries.constantCoeff u ≠ 0 := by
      rw [constantCoeff_eval, polyAtZero_derivative, hconst]
      exact hsimple
    set h := -(F.eval A * u⁻¹)
    have hh_zero : ModIdealPow (2 ^ k) h 0 := by
      have hm := heval.mul_right_zero u⁻¹
      simpa [h, modIdealPow_iff_sub_zero] using (ModIdealPow.refl (2 ^ k) 0).sub hm
    have hconst_next : MvPowerSeries.constantCoeff (A + h) = α := by
      have hh0 : MvPowerSeries.constantCoeff h = 0 := by
        have := hh_zero.constantCoeff_eq Nat.one_le_two_pow
        simpa using this
      rw [map_add, hconst, hh0, add_zero]
    obtain ⟨q, hq⟩ := poly_taylor_remainder F A h
    have hcancel : F.eval A + h * u = 0 := by
      simp only [h, neg_mul, mul_assoc, MvPowerSeries.inv_mul_cancel u hu0, mul_one,
        add_neg_cancel]
    have hFeval : F.eval (A + h) = h ^ 2 * q := by
      rw [hq, hcancel, zero_add]
    have hmod_next : ModIdealPow (2 ^ (k + 1)) (F.eval (A + h)) 0 := by
      rw [hFeval, pow_succ']
      exact (hh_zero.sq_zero).mul_right_zero q
    have hnext_eq : newtonSeq F α (k + 1) = A + h := by
      simp [newtonSeq, A, u, h, sub_eq_add_neg]
    rw [hnext_eq]
    exact ⟨hconst_next, hmod_next⟩

/-- Stepwise stabilization of `newtonSeq`: `A^{(k+1)} ≡ A^{(k)} mod I^{2^k}`. -/
theorem newtonSeq_succ_modIdealPow {F : Polynomial (MvPowerSeries σ K)} {α : K}
    (hroot : (polyAtZero F).eval α = 0)
    (hsimple : (polyAtZero F).derivative.eval α ≠ 0) (k : ℕ) :
    ModIdealPow (2 ^ k) (newtonSeq F α (k + 1)) (newtonSeq F α k) := by
  have heval := (newtonSeq_props hroot hsimple k).2
  rw [modIdealPow_iff_sub_zero]
  have hsub : newtonSeq F α (k + 1) - newtonSeq F α k =
      -(F.eval (newtonSeq F α k) * (F.derivative.eval (newtonSeq F α k))⁻¹) := by
    simp [newtonSeq]
  rw [hsub]
  have hm := heval.mul_right_zero (F.derivative.eval (newtonSeq F α k))⁻¹
  simpa using (ModIdealPow.refl (2 ^ k) 0).sub hm

private theorem newtonSeq_modIdealPow_of_le {F : Polynomial (MvPowerSeries σ K)} {α : K}
    (hroot : (polyAtZero F).eval α = 0)
    (hsimple : (polyAtZero F).derivative.eval α ≠ 0) {k m : ℕ} (hkm : k ≤ m) :
    ModIdealPow (2 ^ k) (newtonSeq F α m) (newtonSeq F α k) := by
  induction m, hkm using Nat.le_induction with
  | base => exact ModIdealPow.refl _ _
  | succ m hkm ih =>
    have hstep : ModIdealPow (2 ^ k) (newtonSeq F α (m + 1)) (newtonSeq F α m) :=
      (newtonSeq_succ_modIdealPow hroot hsimple m).mono (Nat.pow_le_pow_right (by omega) hkm)
    exact hstep.trans ih

/-- The unique Hensel-lifted power-series root `A ∈ K[[u]]` of `F` with constant term `α`. -/
noncomputable def henselRoot (F : Polynomial (MvPowerSeries σ K)) (α : K) :
    MvPowerSeries σ K :=
  fun e ↦ MvPowerSeries.coeff e (newtonSeq F α e.degree)

/-- Quadratic convergence of multivariate formal power-series Newton iteration:
`A^{(k)} ≡ A mod I^{2^k}` for every `k : ℕ`. -/
theorem newtonSeq_modIdealPow {F : Polynomial (MvPowerSeries σ K)} {α : K}
    (hroot : (polyAtZero F).eval α = 0)
    (hsimple : (polyAtZero F).derivative.eval α ≠ 0) (k : ℕ) :
    ModIdealPow (2 ^ k) (newtonSeq F α k) (henselRoot F α) := by
  intro e he
  change MvPowerSeries.coeff e (newtonSeq F α k) =
    MvPowerSeries.coeff e (newtonSeq F α e.degree)
  by_cases hle : k ≤ e.degree
  · exact (newtonSeq_modIdealPow_of_le hroot hsimple hle e he).symm
  · have hlt : e.degree < k := Nat.lt_of_not_ge hle
    exact newtonSeq_modIdealPow_of_le hroot hsimple (le_of_lt hlt) e Nat.lt_two_pow_self

/-- The constant term of `henselRoot F α` is `α`. -/
theorem constantCoeff_henselRoot {F : Polynomial (MvPowerSeries σ K)} {α : K}
    (hroot : (polyAtZero F).eval α = 0)
    (hsimple : (polyAtZero F).derivative.eval α ≠ 0) :
    MvPowerSeries.constantCoeff (henselRoot F α) = α := by
  have h1 := (newtonSeq_modIdealPow hroot hsimple 0).constantCoeff_eq le_rfl
  rw [← h1]
  exact (newtonSeq_props hroot hsimple 0).1

/-- `henselRoot F α` is an exact root of `F` in `K[[u]]`. -/
theorem eval_henselRoot {F : Polynomial (MvPowerSeries σ K)} {α : K}
    (hroot : (polyAtZero F).eval α = 0)
    (hsimple : (polyAtZero F).derivative.eval α ≠ 0) :
    F.eval (henselRoot F α) = 0 := by
  ext e
  rw [map_zero]
  have h1 := (ModIdealPow.polyEval F (newtonSeq_modIdealPow hroot hsimple e.degree)).symm
  have h2 := (newtonSeq_props hroot hsimple e.degree).2
  exact (h1.trans h2) e Nat.lt_two_pow_self

/-- Uniqueness of the Hensel-lifted root: any root `B ∈ K[[u]]` of `F` with constant term `α`
equals `henselRoot F α`. -/
theorem henselRoot_unique {F : Polynomial (MvPowerSeries σ K)} {α : K}
    (hroot : (polyAtZero F).eval α = 0)
    (hsimple : (polyAtZero F).derivative.eval α ≠ 0)
    {B : MvPowerSeries σ K} (hB_root : F.eval B = 0)
    (hB_const : MvPowerSeries.constantCoeff B = α) :
    B = henselRoot F α := by
  have hstep : ∀ k : ℕ, ModIdealPow (2 ^ k) B (henselRoot F α) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, modIdealPow_one_iff, hB_const, constantCoeff_henselRoot hroot hsimple]
    | succ k ih =>
      set A := henselRoot F α
      set h := B - A
      have hh : ModIdealPow (2 ^ k) h 0 := modIdealPow_iff_sub_zero.mp ih
      obtain ⟨q, hq⟩ := poly_taylor_remainder F A h
      have hAh : A + h = B := by ring
      rw [hAh, hB_root, eval_henselRoot hroot hsimple, zero_add] at hq
      have hu0 : MvPowerSeries.constantCoeff (F.derivative.eval A) ≠ 0 := by
        rw [constantCoeff_eval, polyAtZero_derivative, constantCoeff_henselRoot hroot hsimple]
        exact hsimple
      have hmul : h = -(h ^ 2 * q) * (F.derivative.eval A)⁻¹ := by
        have h1 : h * F.derivative.eval A = -(h ^ 2 * q) := eq_neg_of_add_eq_zero_left hq.symm
        calc
          h = h * (F.derivative.eval A * (F.derivative.eval A)⁻¹) := by
                rw [MvPowerSeries.mul_inv_cancel _ hu0, mul_one]
          _ = (h * F.derivative.eval A) * (F.derivative.eval A)⁻¹ := by ring
          _ = -(h ^ 2 * q) * (F.derivative.eval A)⁻¹ := by rw [h1]
      rw [modIdealPow_iff_sub_zero]
      change ModIdealPow (2 ^ (k + 1)) h 0
      rw [hmul, pow_succ']
      have hsq : ModIdealPow (2 * 2 ^ k) (-(h ^ 2 * q)) 0 := by
        have hm := (hh.sq_zero).mul_right_zero q
        simpa using (ModIdealPow.refl (2 * 2 ^ k) 0).sub hm
      exact hsq.mul_right_zero (F.derivative.eval A)⁻¹
  ext e
  exact hstep e.degree e Nat.lt_two_pow_self

/-- Multivariate Hensel splitting: let `F ∈ (K[[u]])[y]` be
monic of degree `m`, and suppose `F(y, 0) = ∏ i : Fin m, (y - α_i)` splits into `m` distinct
roots `α_0, …, α_{m-1} ∈ K`. Then there exist `m` power series `A_0, …, A_{m-1} ∈ K[[u]]` with
constant terms `α_i` such that `F(A_i) = 0` for all `i` and `F(y) = ∏ i, (y - A_i)`. -/
theorem exists_roots_mvPowerSeries_of_simple_roots {m : ℕ}
    (F : Polynomial (MvPowerSeries σ K))
    (hmonic : F.Monic) (hdeg : F.natDegree = m)
    (α : Fin m → K) (hinj : Function.Injective α)
    (hsplit : polyAtZero F = ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))) :
    ∃ A : Fin m → MvPowerSeries σ K,
      (∀ i, MvPowerSeries.constantCoeff (A i) = α i) ∧
      (∀ i, F.eval (A i) = 0) ∧
      F = ∏ i : Fin m, (Polynomial.X - Polynomial.C (A i)) := by
  have hroot : ∀ i : Fin m, (polyAtZero F).eval (α i) = 0 := by
    intro i
    rw [hsplit, ← Polynomial.coe_evalRingHom, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hsimple : ∀ i : Fin m, (polyAtZero F).derivative.eval (α i) ≠ 0 := by
    intro i
    have hprod_deriv :
        (∏ j : Fin m, (Polynomial.X - Polynomial.C (α j))).derivative.eval (α i) =
          ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
      have hfac : (∏ j : Fin m, (Polynomial.X - Polynomial.C (α j))) =
          (Polynomial.X - Polynomial.C (α i)) *
            ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (α j)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      rw [hfac, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, Polynomial.eval_one, one_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
        ← Polynomial.coe_evalRingHom, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ by simp
    rw [hsplit, hprod_deriv]
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun heq ↦ ?_
    exact (Finset.ne_of_mem_erase hj).symm (hinj heq)
  let A : Fin m → MvPowerSeries σ K := fun i ↦ henselRoot F (α i)
  have hA_const : ∀ i, MvPowerSeries.constantCoeff (A i) = α i :=
    fun i ↦ constantCoeff_henselRoot (hroot i) (hsimple i)
  have hA_root : ∀ i, F.eval (A i) = 0 :=
    fun i ↦ eval_henselRoot (hroot i) (hsimple i)
  have hdvd : ∀ s : Finset (Fin m),
      (∏ i ∈ s, (Polynomial.X - Polynomial.C (A i))) ∣ F := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      obtain ⟨Q, hQ⟩ := ih
      set P₁ := ∏ i ∈ s, (Polynomial.X - Polynomial.C (A i))
      have hP₁_unit : IsUnit (P₁.eval (A j)) := by
        rw [← Polynomial.coe_evalRingHom, map_prod]
        have hfac_unit : ∀ i ∈ s,
            IsUnit ((Polynomial.evalRingHom (A j)) (Polynomial.X - Polynomial.C (A i))) := by
          intro i hi
          rw [Polynomial.coe_evalRingHom, MvPowerSeries.isUnit_iff_constantCoeff,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub,
            hA_const j, hA_const i]
          refine isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
          exact hj (hinj heq ▸ hi)
        have hprod_unit : ∀ t : Finset (Fin m),
            (∀ i ∈ t, IsUnit ((Polynomial.evalRingHom (A j)) (Polynomial.X - Polynomial.C (A i)))) →
              IsUnit (∏ i ∈ t,
                (Polynomial.evalRingHom (A j)) (Polynomial.X - Polynomial.C (A i))) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp
          | @insert a t hat iht =>
            intro ht
            rw [Finset.prod_insert hat]
            exact (ht a (Finset.mem_insert_self a t)).mul
              (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
        exact hprod_unit s hfac_unit
      have hQ_root : Q.eval (A j) = 0 := by
        have h0 : P₁.eval (A j) * Q.eval (A j) = 0 := by
          rw [← Polynomial.eval_mul, ← hQ, hA_root j]
        exact hP₁_unit.mul_right_eq_zero.mp h0
      obtain ⟨Q', hQ'⟩ := Polynomial.dvd_iff_isRoot.mpr hQ_root
      refine ⟨Q', ?_⟩
      rw [Finset.prod_insert hj, hQ, hQ']
      ring
  obtain ⟨Q, hQ⟩ := hdvd Finset.univ
  set P := ∏ i : Fin m, (Polynomial.X - Polynomial.C (A i))
  have hP_monic : P.Monic := Polynomial.monic_prod_X_sub_C A Finset.univ
  have hP_deg : P.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C (A i))]
    simp
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hmonic.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hdegPQ : (P * Q).natDegree = P.natDegree + Q.natDegree :=
      hP_monic.natDegree_mul' hQ_ne
    rw [← hQ, hdeg, hP_deg] at hdegPQ
    omega
  have hQ_C : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have hQ_c0 : Q.coeff 0 = 1 := by
    have hm := congrArg (fun R ↦ R.coeff m) hQ
    rw [hQ_C, Polynomial.coeff_mul_C] at hm
    have hFm : F.coeff m = 1 := by
      rw [← hdeg]
      exact hmonic
    have hPm : P.coeff m = 1 := by
      rw [← hP_deg]
      exact hP_monic
    rw [hPm, one_mul] at hm
    exact hm.symm.trans hFm
  have hQ_one : Q = 1 := by rw [hQ_C, hQ_c0, map_one]
  exact ⟨A, hA_const, hA_root, by rw [hQ, hQ_one, mul_one]⟩

end HenselNewton

/-! ### Vieta's formula and the shifted Vieta polynomial -/

section VietaShifted

/-- Vieta expansion over any commutative ring `R`:
`∏ i ∈ s, (X - C (f i)) = ∑ k ∈ range (s.card + 1), C ((-1)^k * esymm k) * X^(s.card - k)`. -/
theorem prod_X_sub_C_eq_sum_esymm {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → R) :
    ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) =
      ∑ k ∈ range (s.card + 1),
        Polynomial.C ((-1 : R) ^ k * (s.val.map f).esymm k) * Polynomial.X ^ (s.card - k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Multiset.esymm_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha,
      Finset.insert_val_of_notMem ha, Multiset.map_cons]
    have hrec : ∀ k : ℕ,
        ((f a ::ₘ s.val.map f).esymm (k + 1)) =
          (s.val.map f).esymm (k + 1) + f a * (s.val.map f).esymm k := by
      intro k
      rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
        Multiset.map_map]
      congr 1
      simp only [Function.comp_def, Multiset.prod_cons, Multiset.esymm]
      rw [← Multiset.sum_map_mul_left]
    have eval_sum : ∀ (m : ℕ) (c : ℕ → R) (j : ℕ),
        (∑ k ∈ range (m + 1),
          (Polynomial.C (c k) * Polynomial.X ^ (m - k)).coeff j) =
          if j ≤ m then c (m - j) else 0 := by
      intro m c j
      by_cases hj : j ≤ m
      · rw [ite_eq_left hj, Finset.sum_eq_single (m - j)]
        · have heq : j = m - (m - j) := by omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left heq, mul_one]
        · intro k hk hne
          have hk' := Finset.mem_range.mp hk
          have hne' : j ≠ m - k := by omega
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne', mul_zero]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [ite_eq_right hj]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := Finset.mem_range.mp hk
        have hne' : j ≠ m - k := by omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne', mul_zero]
    ext d
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    conv_rhs => rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
    have hR := eval_sum (s.card + 1)
      (fun k ↦ (-1 : R) ^ k * (f a ::ₘ s.val.map f).esymm k) d
    have hL2 : (∑ k ∈ range (s.card + 1),
        Polynomial.C ((-1 : R) ^ k * (s.val.map f).esymm k) * Polynomial.X ^ (s.card - k)).coeff d =
        if d ≤ s.card then (-1 : R) ^ (s.card - d) * (s.val.map f).esymm (s.card - d) else 0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      exact eval_sum s.card (fun k ↦ (-1 : R) ^ k * (s.val.map f).esymm k) d
    cases d with
    | zero =>
      have hX0 : ∀ p : Polynomial R, (Polynomial.X * p).coeff 0 = 0 := fun p ↦ by
        simp [Polynomial.coeff_mul]
      rw [hX0, hR, hL2]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, zero_sub]
      rw [hrec s.card, Multiset.esymm_of_card_lt (n := s.card + 1) (by simp), zero_add, pow_succ]
      ring
    | succ d' =>
      rw [Polynomial.coeff_X_mul, hR, hL2]
      have hL1 : (∑ k ∈ range (s.card + 1),
          Polynomial.C ((-1 : R) ^ k * (s.val.map f).esymm k) *
            Polynomial.X ^ (s.card - k)).coeff d' =
          if d' ≤ s.card then (-1 : R) ^ (s.card - d') * (s.val.map f).esymm (s.card - d')
          else 0 := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply]
        exact eval_sum s.card (fun k ↦ (-1 : R) ^ k * (s.val.map f).esymm k) d'
      rw [hL1]
      by_cases hd1 : d' + 1 ≤ s.card
      · have hd0 : d' ≤ s.card := by omega
        have hd2 : d' + 1 ≤ s.card + 1 := by omega
        simp only [hd0, hd1, hd2, ↓reduceIte]
        have hidx1 : s.card + 1 - (d' + 1) = s.card - d' := by omega
        have hidx2 : s.card - d' = (s.card - (d' + 1)) + 1 := by omega
        rw [hidx1, hidx2, hrec (s.card - (d' + 1)), pow_succ]
        ring
      · by_cases hd0 : d' ≤ s.card
        · have heq : d' = s.card := by omega
          subst heq
          simp [Multiset.esymm_zero]
        · have hd2 : ¬ d' + 1 ≤ s.card + 1 := by omega
          simp [hd0, hd1, hd2]

/-- The shifted Vieta polynomial over `ℂ[e_1, …, e_n]`:
`F(y, e_1, …, e_n) = y^n - e_1 y^{n-1} + … + (-1)^n (e_n + (-1)^{n-1})
                   = y^n - 1 + ∑_{k=0}^{n-1} (-1)^{k+1} e_{k+1} y^{n-1-k}`. -/
noncomputable def shiftedVietaPolyMv (n : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  Polynomial.X ^ n - 1 +
    ∑ k : Fin n,
      Polynomial.C (MvPolynomial.C ((-1 : ℂ) ^ (k.1 + 1)) * MvPolynomial.X k) *
        Polynomial.X ^ (n - 1 - k.1)

/-- The shifted Vieta polynomial viewed in `(ℂ[[e_1, …, e_n]])[y]`. -/
noncomputable def shiftedVietaPoly (n : ℕ) : Polynomial (MvPowerSeries (Fin n) ℂ) :=
  (shiftedVietaPolyMv n).map MvPolynomial.coeToMvPowerSeries.ringHom

/-- The `n`-th roots of unity `ζ_j = exp(2π i j / n)` in `ℂ`. -/
noncomputable def unityRoot (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ))

private theorem unityRoot_pow (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    unityRoot n j ^ n = 1 := by
  rw [unityRoot, ← Complex.exp_nat_mul]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (n : ℂ) * (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) =
      (j.1 : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]
  rw [heq, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem unityRoot_injective (n : ℕ) (hn : 1 ≤ n) : Function.Injective (unityRoot n) := by
  intro i j hij
  have hn0 : n ≠ 0 := by omega
  have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((i.1 : ℂ) - (j.1 : ℂ)) / (n : ℂ)) = 1 := by
    have heq : 2 * Real.pi * Complex.I * ((i.1 : ℂ) - (j.1 : ℂ)) / (n : ℂ) =
        2 * Real.pi * Complex.I * (i.1 : ℂ) / (n : ℂ) -
          2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ) := by ring
    rw [heq, Complex.exp_sub, ← unityRoot, ← unityRoot, hij,
      div_self (by rw [unityRoot]; exact Complex.exp_ne_zero _)]
  by_cases hle : j.1 ≤ i.1
  · have hnat : ((i.1 - j.1 : ℕ) : ℂ) = (i.1 : ℂ) - (j.1 : ℂ) := Nat.cast_sub hle
    rw [← hnat] at hdiv
    have hdvd : n ∣ i.1 - j.1 := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn0).mp hdiv
    have hlt : i.1 - j.1 < n := by omega
    have h0 : i.1 - j.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  · have hle' : i.1 ≤ j.1 := by omega
    have hdiv' : Complex.exp (2 * Real.pi * Complex.I * ((j.1 - i.1 : ℕ) : ℂ) / (n : ℂ)) = 1 := by
      have hneg : 2 * Real.pi * Complex.I * ((j.1 - i.1 : ℕ) : ℂ) / (n : ℂ) =
          -(2 * Real.pi * Complex.I * ((i.1 : ℂ) - (j.1 : ℂ)) / (n : ℂ)) := by
        rw [Nat.cast_sub hle']
        ring
      rw [hneg, Complex.exp_neg, hdiv, inv_one]
    have hdvd : n ∣ j.1 - i.1 := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hn0).mp hdiv'
    have hlt : j.1 - i.1 < n := by omega
    have h0 : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)

private theorem shiftedVietaPoly_monic (n : ℕ) (hn : 1 ≤ n) :
    (shiftedVietaPoly n).Monic ∧ (shiftedVietaPoly n).natDegree = n := by
  have hsum_deg :
      (∑ k : Fin n,
        Polynomial.C (MvPowerSeries.C ((-1 : ℂ) ^ (k.1 + 1)) * MvPowerSeries.X k) *
          Polynomial.X ^ (n - 1 - k.1)).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ ↦ ?_
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    have hk := k.2
    exact Nat.cast_lt.mpr (by omega)
  have hrest_deg :
      ((-1 : Polynomial (MvPowerSeries (Fin n) ℂ)) +
        ∑ k : Fin n,
          Polynomial.C (MvPowerSeries.C ((-1 : ℂ) ^ (k.1 + 1)) * MvPowerSeries.X k) *
            Polynomial.X ^ (n - 1 - k.1)).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ hsum_deg)
    have h1 : (-1 : Polynomial (MvPowerSeries (Fin n) ℂ)).degree ≤ 0 := by
      rw [Polynomial.degree_neg]
      exact Polynomial.degree_one_le
    exact h1.trans_lt (by exact_mod_cast (by omega : 0 < n))
  have hF_eq : shiftedVietaPoly n =
      Polynomial.X ^ n +
        ((-1 : Polynomial (MvPowerSeries (Fin n) ℂ)) +
          ∑ k : Fin n,
            Polynomial.C (MvPowerSeries.C ((-1 : ℂ) ^ (k.1 + 1)) * MvPowerSeries.X k) *
              Polynomial.X ^ (n - 1 - k.1)) := by
    rw [shiftedVietaPoly, shiftedVietaPolyMv, Polynomial.map_add, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_sum]
    rw [sub_eq_add_neg, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  rw [hF_eq]
  have hXn_monic : (Polynomial.X ^ n : Polynomial (MvPowerSeries (Fin n) ℂ)).Monic :=
    Polynomial.monic_X_pow n
  have hXn_deg : (Polynomial.X ^ n : Polynomial (MvPowerSeries (Fin n) ℂ)).degree = n :=
    Polynomial.degree_X_pow n
  have hlt : ((-1 : Polynomial (MvPowerSeries (Fin n) ℂ)) +
      ∑ k : Fin n,
        Polynomial.C (MvPowerSeries.C ((-1 : ℂ) ^ (k.1 + 1)) * MvPowerSeries.X k) *
          Polynomial.X ^ (n - 1 - k.1)).degree <
      (Polynomial.X ^ n : Polynomial (MvPowerSeries (Fin n) ℂ)).degree :=
    hXn_deg ▸ hrest_deg
  refine ⟨hXn_monic.add_of_left hlt, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

private theorem polyAtZero_shiftedVietaPoly (n : ℕ) :
    polyAtZero (shiftedVietaPoly n) = Polynomial.X ^ n - 1 := by
  rw [polyAtZero, shiftedVietaPoly, Polynomial.map_map, shiftedVietaPolyMv, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.map_sum]
  have hzero : (∑ k : Fin n,
      (Polynomial.C (MvPolynomial.C ((-1 : ℂ) ^ (k.1 + 1)) * MvPolynomial.X k) *
        Polynomial.X ^ (n - 1 - k.1)).map
        (MvPowerSeries.constantCoeff.comp MvPolynomial.coeToMvPowerSeries.ringHom)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Polynomial.map_mul, Polynomial.map_C]
  rw [hzero, add_zero]

private theorem X_pow_sub_one_eq_prod_unityRoot (n : ℕ) (hn : 1 ≤ n) :
    (Polynomial.X ^ n - 1 : Polynomial ℂ) =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (unityRoot n j)) := by
  set P := ∏ j : Fin n, (Polynomial.X - Polynomial.C (unityRoot n j))
  have hP_monic : P.Monic := Polynomial.monic_prod_X_sub_C _ Finset.univ
  have hP_deg : P.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp
  have hdvd : P ∣ (Polynomial.X ^ n - 1 : Polynomial ℂ) := by
    refine Finset.prod_dvd_of_coprime ?_ fun j _ ↦ ?_
    · intro i _ j _ hij
      exact Polynomial.pairwise_coprime_X_sub_C (unityRoot_injective n hn) hij
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, unityRoot_pow n hn j, sub_self]
  obtain ⟨Q, hQ⟩ := hdvd
  have hF_monic : (Polynomial.X ^ n - 1 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (by omega)
  have hF_deg : (Polynomial.X ^ n - 1 : Polynomial ℂ).natDegree = n := by
    rw [← map_one Polynomial.C, Polynomial.natDegree_X_pow_sub_C]
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hF_monic.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have := hP_monic.natDegree_mul' hQ_ne
    rw [← hQ, hF_deg, hP_deg] at this
    omega
  have hQ_C : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ_deg
  have hQ_c0 : Q.coeff 0 = 1 := by
    have hm := congrArg (fun R : Polynomial ℂ ↦ R.coeff n) hQ
    rw [hQ_C, Polynomial.coeff_mul_C] at hm
    have hFm : (Polynomial.X ^ n - 1 : Polynomial ℂ).coeff n = 1 := by
      simpa [hF_deg] using hF_monic.coeff_natDegree
    have hPm : P.coeff n = 1 := by
      rw [← hP_deg]
      exact hP_monic
    rw [hPm, one_mul] at hm
    exact hm.symm.trans hFm
  have hQ_one : Q = 1 := by rw [hQ_C, hQ_c0, map_one]
  rw [hQ, hQ_one, mul_one]

/-- The `i`-th power-series root `A_i ∈ ℂ[[e_1, …, e_n]]` of the shifted Vieta polynomial
`F(y, e_1, …, e_n)`. -/
noncomputable def vietaRoot (n : ℕ) (i : Fin n) : MvPowerSeries (Fin n) ℂ :=
  henselRoot (shiftedVietaPoly n) (unityRoot n i)

theorem polyAtZero_shiftedVietaPoly_eval_unityRoot {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (polyAtZero (shiftedVietaPoly n)).eval (unityRoot n i) = 0 := by
  rw [polyAtZero_shiftedVietaPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, unityRoot_pow n hn i, sub_self]

theorem polyAtZero_shiftedVietaPoly_deriv_unityRoot {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (polyAtZero (shiftedVietaPoly n)).derivative.eval (unityRoot n i) ≠ 0 := by
  rw [polyAtZero_shiftedVietaPoly, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
    Polynomial.derivative_one, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ ?_)
  exact Complex.exp_ne_zero _

/-- Each `vietaRoot n i` is a formal power-series root of the shifted
Vieta polynomial `F(y, e_1, …, e_n)`. -/
theorem eval_vietaRoot {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (shiftedVietaPoly n).eval (vietaRoot n i) = 0 :=
  eval_henselRoot (polyAtZero_shiftedVietaPoly_eval_unityRoot hn i)
    (polyAtZero_shiftedVietaPoly_deriv_unityRoot hn i)

/-- The constant term of `vietaRoot n i` is the `i`-th root of unity `unityRoot n i`. -/
theorem constantCoeff_vietaRoot {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    MvPowerSeries.constantCoeff (vietaRoot n i) = unityRoot n i :=
  constantCoeff_henselRoot (polyAtZero_shiftedVietaPoly_eval_unityRoot hn i)
    (polyAtZero_shiftedVietaPoly_deriv_unityRoot hn i)

/-- Complete factorization of the shifted Vieta polynomial over `ℂ[[e_1, …, e_n]]`:
`F(y, e) = ∏ i : Fin n, (y - vietaRoot n i)`. -/
theorem shiftedVietaPoly_eq_prod {n : ℕ} (hn : 1 ≤ n) :
    shiftedVietaPoly n = ∏ i : Fin n, (Polynomial.X - Polynomial.C (vietaRoot n i)) := by
  obtain ⟨hmonic, hdeg⟩ := shiftedVietaPoly_monic n hn
  have hsplit : polyAtZero (shiftedVietaPoly n) =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (unityRoot n j)) :=
    (polyAtZero_shiftedVietaPoly n).trans (X_pow_sub_one_eq_prod_unityRoot n hn)
  obtain ⟨A, hA_const, hA_root, hA_prod⟩ :=
    exists_roots_mvPowerSeries_of_simple_roots (shiftedVietaPoly n) hmonic hdeg
      (unityRoot n) (unityRoot_injective n hn) hsplit
  have hA_eq : A = vietaRoot n := funext fun i ↦
    henselRoot_unique (polyAtZero_shiftedVietaPoly_eval_unityRoot hn i)
      (polyAtZero_shiftedVietaPoly_deriv_unityRoot hn i) (hA_root i) (hA_const i)
  rw [← hA_eq]
  exact hA_prod

/-- The shifted polynomial `f(e_1, …, e_{n-1}, e_n + (-1)^{n-1})`. -/
noncomputable def shiftLast {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval
    (fun k : Fin n ↦ if k.1 + 1 = n then MvPolynomial.X k + MvPolynomial.C ((-1 : ℂ) ^ (n - 1))
      else MvPolynomial.X k) f

/-- The inverse shift `f(e_1, …, e_{n-1}, e_n - (-1)^{n-1})`. -/
@[expose] noncomputable def unshiftLast {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval
    (fun k : Fin n ↦ if k.1 + 1 = n then MvPolynomial.X k - MvPolynomial.C ((-1 : ℂ) ^ (n - 1))
      else MvPolynomial.X k) f

/-- Explicit evaluation formula for `unshiftLast`. -/
theorem unshiftLast_eq_aeval {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    unshiftLast f = MvPolynomial.aeval
      (fun k : Fin n ↦ if k.1 + 1 = n then MvPolynomial.X k - MvPolynomial.C ((-1 : ℂ) ^ (n - 1))
        else MvPolynomial.X k) f := rfl

/-- Unshifting `shiftLast f` recovers `f`. -/
theorem unshiftLast_shiftLast {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    unshiftLast (shiftLast f) = f := by
  change ((MvPolynomial.aeval _).comp (MvPolynomial.aeval _)) f = f
  have hcomp : (MvPolynomial.aeval
      (fun k : Fin n ↦ if k.1 + 1 = n then MvPolynomial.X k - MvPolynomial.C ((-1 : ℂ) ^ (n - 1))
        else MvPolynomial.X k)).comp
      (MvPolynomial.aeval
        (fun k : Fin n ↦ if k.1 + 1 = n
          then MvPolynomial.X k + MvPolynomial.C ((-1 : ℂ) ^ (n - 1))
          else MvPolynomial.X k)) =
      AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
    split_ifs with hk
    · simp [hk]
    · simp [hk]
  rw [hcomp, AlgHom.id_apply]

/-- General degree bound for `MvPolynomial.aeval`: if every substituted polynomial has total degree
at most `B`, then `(aeval g f).totalDegree ≤ B * f.totalDegree`. -/
theorem totalDegree_aeval_le_mul {σ τ R : Type*} [CommSemiring R] {B : ℕ}
    {g : σ → MvPolynomial τ R} (hg : ∀ i, (g i).totalDegree ≤ B) (f : MvPolynomial σ R) :
    (MvPolynomial.aeval g f).totalDegree ≤ B * f.totalDegree := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ d.support, (g i ^ d i).totalDegree
        ≤ ∑ i ∈ d.support, d i * (g i).totalDegree :=
          Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow (g i) (d i)
    _ ≤ ∑ i ∈ d.support, d i * B :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (d i) (hg i)
    _ = d.degree * B := by
          rw [← Finset.sum_mul]
          rfl
    _ = B * d.degree := mul_comm _ _
    _ ≤ B * f.totalDegree := Nat.mul_le_mul_left B (MvPolynomial.le_totalDegree hd)

/-- Shifting the last variable does not increase total degree: `deg(shiftLast f) ≤ deg(f)`. -/
theorem totalDegree_shiftLast_le {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    (shiftLast f).totalDegree ≤ f.totalDegree := by
  have h := totalDegree_aeval_le_mul (B := 1)
    (g := fun k : Fin n ↦ if k.1 + 1 = n
      then MvPolynomial.X k + MvPolynomial.C ((-1 : ℂ) ^ (n - 1)) else MvPolynomial.X k)
    (fun k ↦ by
      split_ifs
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]; omega
      · rw [MvPolynomial.totalDegree_X]) f
  simpa only [shiftLast, one_mul] using h

/-- Vieta evaluation identity: substituting the `n` formal power-series roots
`vietaRoot n 0, …, vietaRoot n (n-1)` into `symPoly f` produces
`(shiftLast f : MvPowerSeries (Fin n) ℂ) = f(e_1, …, e_{n-1}, e_n + (-1)^{n-1})`. -/
theorem aeval_symPoly_vietaRoot {n : ℕ} (hn : 1 ≤ n) (f : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.aeval (vietaRoot n) (symPoly f) =
      (shiftLast f : MvPowerSeries (Fin n) ℂ) := by
  have hesymm : ∀ k : Fin n,
      (Finset.univ.val.map (vietaRoot n)).esymm (k.1 + 1) =
        if k.1 + 1 = n then MvPowerSeries.X k + MvPowerSeries.C ((-1 : ℂ) ^ (n - 1))
        else MvPowerSeries.X k := by
    intro k
    have hcoeff := congrArg (fun P : Polynomial (MvPowerSeries (Fin n) ℂ) ↦
      P.coeff (n - 1 - k.1)) (shiftedVietaPoly_eq_prod hn)
    rw [prod_X_sub_C_eq_sum_esymm] at hcoeff
    simp only [Finset.card_univ, Fintype.card_fin] at hcoeff
    have hR : (∑ j ∈ range (n + 1),
        Polynomial.C ((-1 : MvPowerSeries (Fin n) ℂ) ^ j *
          (Finset.univ.val.map (vietaRoot n)).esymm j) *
          Polynomial.X ^ (n - j)).coeff (n - 1 - k.1) =
        (-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1) *
          (Finset.univ.val.map (vietaRoot n)).esymm (k.1 + 1) := by
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single (k.1 + 1)]
      · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_left (by omega), mul_one]
      · intro j hj hne
        have hj' := Finset.mem_range.mp hj
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (by omega), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hL : (shiftedVietaPoly n).coeff (n - 1 - k.1) =
        (-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1) * MvPowerSeries.X k -
          (if k.1 + 1 = n then (1 : MvPowerSeries (Fin n) ℂ) else 0) := by
      rw [shiftedVietaPoly, shiftedVietaPolyMv, Polynomial.map_add, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_sum,
        Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        ite_eq_right (by omega), zero_sub, Polynomial.coeff_one, ← Polynomial.lcoeff_apply,
        map_sum]
      have hsum : (∑ j : Fin n,
          Polynomial.lcoeff (MvPowerSeries (Fin n) ℂ) (n - 1 - k.1)
            ((Polynomial.C (MvPolynomial.C ((-1 : ℂ) ^ (j.1 + 1)) * MvPolynomial.X j) *
              Polynomial.X ^ (n - 1 - j.1)).map MvPolynomial.coeToMvPowerSeries.ringHom)) =
          (-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1) * MvPowerSeries.X k := by
        rw [Finset.sum_eq_single k]
        · rw [Polynomial.lcoeff_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl,
            mul_one, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
            MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X,
            map_pow, map_neg, map_one]
        · intro j _ hjk
          have hne : n - 1 - k.1 ≠ n - 1 - j.1 := by
            intro h
            apply hjk
            exact Fin.ext (by omega)
          rw [Polynomial.lcoeff_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne,
            mul_zero]
        · intro hnot
          exact absurd (Finset.mem_univ k) hnot
      rw [hsum]
      by_cases hk : k.1 + 1 = n
      · have h0 : n - 1 - k.1 = 0 := by omega
        simp [hk, h0, add_comm, sub_eq_add_neg]
      · have hne0 : n - 1 - k.1 ≠ 0 := by omega
        simp [hk, hne0]
    rw [hL, hR] at hcoeff
    have hmul := congrArg (fun z : MvPowerSeries (Fin n) ℂ ↦
      (-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1) * z) hcoeff
    have hsq1 : ((-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1)) *
        ((-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1)) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hRHS : (-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1) *
        ((-1 : MvPowerSeries (Fin n) ℂ) ^ (k.1 + 1) *
          (Finset.univ.val.map (vietaRoot n)).esymm (k.1 + 1)) =
        (Finset.univ.val.map (vietaRoot n)).esymm (k.1 + 1) := by
      rw [← mul_assoc, hsq1, one_mul]
    rw [hRHS] at hmul
    rw [← hmul]
    split_ifs with hk
    · rw [mul_sub, ← mul_assoc, hsq1, one_mul, mul_one, hk, sub_eq_add_neg]
      congr 1
      have hsign : -((-1 : MvPowerSeries (Fin n) ℂ) ^ n) =
          (-1 : MvPowerSeries (Fin n) ℂ) ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      rw [hsign]
      simp [map_pow]
    · rw [sub_zero, ← mul_assoc, hsq1, one_mul]
  rw [symPoly_eq_aeval, shiftLast]
  change ((MvPolynomial.aeval (vietaRoot n)).comp
    (MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℂ (i.1 + 1))) f =
    ((MvPolynomial.coeToMvPowerSeries.algHom ℂ).comp (MvPolynomial.aeval _)) f
  congr 1
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hesymm k]
  have hneg : ((-1 : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) = -1 := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_neg, map_one]
  split_ifs <;> simp [MvPolynomial.coeToMvPowerSeries.algHom_apply, map_pow, hneg]

/-- Explicit formula for `shiftedVietaPolyMv n` evaluated at `y` in `MvPolynomial (Fin n) ℂ`. -/
theorem eval_shiftedVietaPolyMv {n : ℕ} (y : MvPolynomial (Fin n) ℂ) :
    (shiftedVietaPolyMv n).eval y =
      y ^ n - 1 + ∑ k : Fin n,
        MvPolynomial.C ((-1 : ℂ) ^ (k.1 + 1)) * MvPolynomial.X k * y ^ (n - 1 - k.1) := by
  rw [shiftedVietaPolyMv, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Explicit formula for `(shiftedVietaPolyMv n).derivative` evaluated at `y`. -/
theorem eval_deriv_shiftedVietaPolyMv {n : ℕ} (y : MvPolynomial (Fin n) ℂ) :
    (shiftedVietaPolyMv n).derivative.eval y =
      MvPolynomial.C (n : ℂ) * y ^ (n - 1) + ∑ k : Fin n,
        MvPolynomial.C (((-1 : ℂ) ^ (k.1 + 1)) * ((n - 1 - k.1 : ℕ) : ℂ)) *
          MvPolynomial.X k * y ^ (n - 1 - k.1 - 1) := by
  rw [shiftedVietaPolyMv, Polynomial.derivative_add, Polynomial.derivative_sub,
    Polynomial.derivative_X_pow, Polynomial.derivative_one, sub_zero, Polynomial.derivative_sum,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum]
  refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [map_mul, map_natCast]
  ring

/-- Coercing `(shiftedVietaPolyMv n).eval D` to `MvPowerSeries` equals evaluating
`shiftedVietaPoly n` at `(D : MvPowerSeries (Fin n) ℂ)`. -/
theorem coe_eval_shiftedVietaPolyMv (n : ℕ) (D : MvPolynomial (Fin n) ℂ) :
    (((shiftedVietaPolyMv n).eval D : MvPolynomial (Fin n) ℂ) : MvPowerSeries (Fin n) ℂ) =
      (shiftedVietaPoly n).eval (D : MvPowerSeries (Fin n) ℂ) := by
  rw [shiftedVietaPoly, Polynomial.eval_map, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    Polynomial.eval, Polynomial.hom_eval₂]
  rfl

/-- Coercing `(shiftedVietaPolyMv n).derivative.eval D` to `MvPowerSeries` equals evaluating
`(shiftedVietaPoly n).derivative` at `(D : MvPowerSeries (Fin n) ℂ)`. -/
theorem coe_eval_deriv_shiftedVietaPolyMv (n : ℕ) (D : MvPolynomial (Fin n) ℂ) :
    (((shiftedVietaPolyMv n).derivative.eval D : MvPolynomial (Fin n) ℂ) :
      MvPowerSeries (Fin n) ℂ) =
      (shiftedVietaPoly n).derivative.eval (D : MvPowerSeries (Fin n) ℂ) := by
  rw [shiftedVietaPoly, Polynomial.derivative_map, Polynomial.eval_map,
    ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, Polynomial.eval, Polynomial.hom_eval₂]
  rfl

end VietaShifted

end CslibFrontier.Computability.Circuit.Arithmetic
