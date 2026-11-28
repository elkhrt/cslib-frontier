module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Ordinary Differential Equations and Function-Algebra Schemas for Implicit Complexity

This standalone module develops reusable mathematical foundations for implicit computational
complexity via discrete ordinary differential equations ($\lambda$-ODEs) and multi-arity function
algebras over $\mathbb{N}$ and arbitrary rings $R$.

## Main definitions

* `CslibFrontier.Computability.Complexity.DiscreteODE.forwardDiff`: discrete forward difference
  $\Delta f(x) = f(x + 1) - f(x)$.
* `CslibFrontier.Computability.Complexity.DiscreteODE.IsLambdaODE`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.lambdaODESolution`: solution predicate and
  canonical recursive solution for discrete $\lambda$-ODE initial value problems.
* `CslibFrontier.Computability.Complexity.DiscreteODE.intSign`: threshold sign function
  $\mathrm{sg} : \mathbb{Z} \to \{0, 1\}$.
* `CslibFrontier.Computability.Complexity.DiscreteODE.IsConjunctiveODE`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.IsDisjunctiveODE`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.IsCountingODE`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.IsModCountingODE`: bounded-quantifier,
  counting, and modular-counting discrete ODE schemas.
* `CslibFrontier.Computability.Complexity.DiscreteODE.natSizeIter`: dyadic jump-point iteration
  along binary length `Nat.size`.
* `CslibFrontier.Computability.Complexity.DiscreteODE.FuncClass`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.PredClass`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.algClosure`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.restrictedAlgClosure`: multi-arity function
  and predicate classes with standard and restricted-composition closures.
* `CslibFrontier.Computability.Complexity.DiscreteODE.SgPolyExpr`: syntactic $\mathrm{sg}$-poly
  expressions with `RecUnderSign` and uniform recursive-value-independent growth bounds.
* `CslibFrontier.Computability.Complexity.DiscreteODE.IsCRN`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.IsFCRN`,
  `CslibFrontier.Computability.Complexity.DiscreteODE.IsBoundedRec`: concatenation recursion on
  notation, full concatenation recursion on notation, and $k$-bounded primitive recursion.

## Main results

* `existsUnique_isLambdaODE`: existence and uniqueness of solutions to discrete $\lambda$-ODE IVPs.
* `linear_ivp_closed_form`: product-sum closed form for linear discrete IVPs over commutative rings.
* `IsConjunctiveODE.eq_one_iff`, `IsDisjunctiveODE.eq_one_iff`, `IsCountingODE.eq_add_sum`,
  `IsModCountingODE.eq_mod_sum`: exact bounded-search and counting characterizations.
* `IsLambdaODE.eq_natSizeIter`, `lengthODE1_closed_form`: jump-point reduction along binary length.
* `algClosure_induction`, `restrictedAlgClosure_induction`,
  `restrictedAlgClosure_eq_of_unary_bridge`: closure induction and unary-bridge invariance.
* `SgPolyExpr.natAbs_eval_le_of_recUnderSign`, `SgPolyExpr.magnitudeBound_le_poly`: uniform
  polynomial growth bounds for sign-guarded expressions.
-/

public section

namespace CslibFrontier.Computability.Complexity.DiscreteODE

section GeneralLambdaODE

universe u v

variable {Y : Type u} {R : Type v}

/-- The forward discrete difference $\Delta f(x) = f(x + 1) - f(x)$ of a sequence
$f : \mathbb{N} \to R$. -/
def forwardDiff [Sub R] (f : ℕ → R) (x : ℕ) : R :=
  f (x + 1) - f x

/-- Telescoping sum of forward differences over `Finset.range x`. -/
theorem sum_forwardDiff_range [AddCommGroup R] (f : ℕ → R) (x : ℕ) :
    ∑ i ∈ Finset.range x, forwardDiff f i = f x - f 0 := by
  induction x with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ x ih =>
    rw [Finset.sum_range_succ, ih]
    unfold forwardDiff
    abel

/-- Solution predicate for a discrete $\lambda$-ODE initial value problem over a ring $R$. -/
structure IsLambdaODE [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R)
    (f : ℕ → Y → R) : Prop where
  /-- Initial condition at $x = 0$. -/
  init : ∀ y, f 0 y = g y
  /-- Discrete $\lambda$-derivative step equation for every $x \in \mathbb{N}$. -/
  step : ∀ x y, f (x + 1) y - f x y = (lam (x + 1) y - lam x y) * u x y (f x y)

/-- Canonical recursive solution of the discrete $\lambda$-ODE initial value problem. -/
def lambdaODESolution [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R) :
    ℕ → Y → R
  | 0, y => g y
  | x + 1, y =>
    lambdaODESolution g lam u x y +
      (lam (x + 1) y - lam x y) * u x y (lambdaODESolution g lam u x y)

@[simp]
theorem lambdaODESolution_zero [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R)
    (y : Y) :
    lambdaODESolution g lam u 0 y = g y := by
  unfold lambdaODESolution
  rfl

@[simp]
theorem lambdaODESolution_succ [Ring R] (g : Y → R) (lam : ℕ → Y → R) (u : ℕ → Y → R → R)
    (x : ℕ) (y : Y) :
    lambdaODESolution g lam u (x + 1) y =
      lambdaODESolution g lam u x y +
        (lam (x + 1) y - lam x y) * u x y (lambdaODESolution g lam u x y) := by
  conv_lhs => unfold lambdaODESolution

/-- `lambdaODESolution g lam u` satisfies `IsLambdaODE g lam u`. -/
theorem isLambdaODE_lambdaODESolution [Ring R] (g : Y → R) (lam : ℕ → Y → R)
    (u : ℕ → Y → R → R) :
    IsLambdaODE g lam u (lambdaODESolution g lam u) where
  init y := lambdaODESolution_zero g lam u y
  step x y := by
    rw [lambdaODESolution_succ]
    exact add_sub_cancel_left _ _

/-- Every solution of `IsLambdaODE g lam u` agrees with `lambdaODESolution g lam u`. -/
theorem IsLambdaODE.eq_lambdaODESolution [Ring R] {g : Y → R} {lam : ℕ → Y → R}
    {u : ℕ → Y → R → R} {f : ℕ → Y → R} (hf : IsLambdaODE g lam u f) :
    f = lambdaODESolution g lam u := by
  funext x y
  induction x with
  | zero => rw [lambdaODESolution_zero]; exact hf.init y
  | succ x ih =>
    have hstep := hf.step x y
    rw [lambdaODESolution_succ, ← ih]
    exact eq_add_of_sub_eq' hstep

/-- Every discrete $\lambda$-ODE initial value problem admits a unique solution. -/
theorem existsUnique_isLambdaODE [Ring R] (g : Y → R) (lam : ℕ → Y → R)
    (u : ℕ → Y → R → R) :
    ∃! f, IsLambdaODE g lam u f :=
  ⟨lambdaODESolution g lam u, isLambdaODE_lambdaODESolution g lam u,
    fun _ hf ↦ hf.eq_lambdaODESolution⟩

/-- Recurrence form of a discrete $\lambda$-ODE solution. -/
theorem IsLambdaODE.apply_succ [Ring R] {g : Y → R} {lam : ℕ → Y → R}
    {u : ℕ → Y → R → R} {f : ℕ → Y → R} (hf : IsLambdaODE g lam u f) (x : ℕ) (y : Y) :
    f (x + 1) y = f x y + (lam (x + 1) y - lam x y) * u x y (f x y) :=
  eq_add_of_sub_eq' (hf.step x y)

/-- Invariance of a $\lambda$-ODE solution across flat steps of $\lambda$. -/
theorem IsLambdaODE.apply_succ_of_lam_eq [Ring R] {g : Y → R} {lam : ℕ → Y → R}
    {u : ℕ → Y → R → R} {f : ℕ → Y → R} (hf : IsLambdaODE g lam u f) {x : ℕ} {y : Y}
    (hlam : lam (x + 1) y = lam x y) :
    f (x + 1) y = f x y := by
  rw [hf.apply_succ, hlam, sub_self, zero_mul, add_zero]

/-- Closed-form product-sum formula for linear discrete IVPs over any commutative ring. -/
theorem linear_ivp_closed_form [CommRing R] {g : Y → R} {a b f : ℕ → Y → R}
    (hinit : ∀ y, f 0 y = g y)
    (hstep : ∀ x y, f (x + 1) y - f x y = a x y * f x y + b x y) (x : ℕ) (y : Y) :
    f x y =
      g y * (∏ t ∈ Finset.range x, (1 + a t y)) +
        ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y := by
  induction x with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, Finset.sum_empty, add_zero]
    exact hinit y
  | succ x ih =>
    have hrec : f (x + 1) y = (1 + a x y) * f x y + b x y := by
      have hs := hstep x y
      calc
        f (x + 1) y = f x y + (a x y * f x y + b x y) := eq_add_of_sub_eq' hs
        _ = (1 + a x y) * f x y + b x y := by ring
    rw [hrec, ih, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self,
      Finset.prod_empty, one_mul]
    have hsum :
        (1 + a x y) * ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y =
          ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) (x + 1), (1 + a t y)) * b u y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hle : u + 1 ≤ x := Nat.succ_le_of_lt (Finset.mem_range.mp hu)
      rw [Finset.prod_Ico_succ_top hle]
      ring
    calc
      (1 + a x y) * (g y * ∏ t ∈ Finset.range x, (1 + a t y) +
            ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y) + b x y
        = g y * ((∏ t ∈ Finset.range x, (1 + a t y)) * (1 + a x y)) +
            (1 + a x y) * ∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) x, (1 + a t y)) * b u y +
            b x y := by ring
      _ = g y * ((∏ t ∈ Finset.range x, (1 + a t y)) * (1 + a x y)) +
            (∑ u ∈ Finset.range x, (∏ t ∈ Finset.Ico (u + 1) (x + 1), (1 + a t y)) * b u y +
              b x y) := by rw [hsum, add_assoc]

end GeneralLambdaODE

section IntegerSchemas

universe u

variable {Y : Type u}

/-- Integer threshold sign function taking value $1$ on positive integers and $0$ otherwise. -/
def intSign (z : ℤ) : ℤ :=
  if 0 < z then 1 else 0

theorem intSign_eq_zero_or_one (z : ℤ) : intSign z = 0 ∨ intSign z = 1 := by
  unfold intSign; split_ifs <;> simp

/-- Conjunctive discrete ODE schema ($\mathrm{ODE}_\wedge$). -/
structure IsConjunctiveODE (g : Y → ℕ) (k₁ : ℕ → Y → ℤ) (f : ℕ → Y → ℕ) : Prop where
  init_le_one : ∀ y, g y ≤ 1
  coeff_mem : ∀ x y, k₁ x y = -1 ∨ k₁ x y = 0
  init : ∀ y, f 0 y = g y
  step : ∀ x y, (f (x + 1) y : ℤ) - (f x y : ℤ) = (f x y : ℤ) * k₁ x y

theorem IsConjunctiveODE.eq_one_iff {g : Y → ℕ} {k₁ : ℕ → Y → ℤ} {f : ℕ → Y → ℕ}
    (hf : IsConjunctiveODE g k₁ f) (x : ℕ) (y : Y) :
    f x y = 1 ↔ g y = 1 ∧ ∀ i < x, k₁ i y = 0 := by
  induction x with
  | zero =>
    rw [hf.init y]
    exact ⟨fun hg ↦ ⟨hg, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩, fun h ↦ h.1⟩
  | succ x ih =>
    have hmul : (f (x + 1) y : ℤ) = (f x y : ℤ) * (1 + k₁ x y) := by
      have := hf.step x y; linarith
    constructor
    · intro h1
      rw [h1] at hmul
      rcases hf.coeff_mem x y with hk | hk
      · rw [hk] at hmul; omega
      · rw [hk] at hmul
        obtain ⟨hg, hall⟩ := ih.mp (by omega)
        refine ⟨hg, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hall i hlt
        · exact hk
    · rintro ⟨hg, hall⟩
      have hfx : f x y = 1 := ih.mpr ⟨hg, fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)⟩
      have hkx : k₁ x y = 0 := hall x (Nat.lt_succ_self x)
      rw [hfx, hkx] at hmul; omega

/-- Disjunctive discrete ODE schema ($\mathrm{ODE}_\vee$). -/
structure IsDisjunctiveODE (g : Y → ℕ) (k₂ : ℕ → Y → ℕ) (f : ℕ → Y → ℕ) : Prop where
  init_le_one : ∀ y, g y ≤ 1
  coeff_le_one : ∀ x y, k₂ x y ≤ 1
  init : ∀ y, f 0 y = g y
  step : ∀ x y, (f (x + 1) y : ℤ) - (f x y : ℤ) = -(f x y : ℤ) * (k₂ x y : ℤ) + (k₂ x y : ℤ)

theorem IsDisjunctiveODE.le_one {g : Y → ℕ} {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsDisjunctiveODE g k₂ f) (x : ℕ) (y : Y) : f x y ≤ 1 := by
  induction x with
  | zero => rw [hf.init y]; exact hf.init_le_one y
  | succ x ih =>
    have hs := hf.step x y
    have hkc : k₂ x y = 0 ∨ k₂ x y = 1 := by have := hf.coeff_le_one x y; omega
    rcases hkc with hk | hk <;> rw [hk] at hs <;> omega

theorem IsDisjunctiveODE.eq_one_iff {g : Y → ℕ} {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsDisjunctiveODE g k₂ f) (x : ℕ) (y : Y) :
    f x y = 1 ↔ g y = 1 ∨ ∃ i < x, k₂ i y = 1 := by
  induction x with
  | zero =>
    rw [hf.init y]; simp only [not_lt_zero, false_and, exists_false, or_false]
  | succ x ih =>
    have hs := hf.step x y
    have hfx := hf.le_one x y
    have hkc : k₂ x y = 0 ∨ k₂ x y = 1 := by have := hf.coeff_le_one x y; omega
    have hnext : f (x + 1) y = 1 ↔ f x y = 1 ∨ k₂ x y = 1 := by
      rcases hkc with hk | hk <;> rw [hk] at hs ⊢ <;> omega
    rw [hnext, ih]
    constructor
    · rintro ((hg | ⟨i, hi, hki⟩) | hkx)
      · exact Or.inl hg
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hki⟩
      · exact Or.inr ⟨x, Nat.lt_succ_self x, hkx⟩
    · rintro (hg | ⟨i, hi, hki⟩)
      · exact Or.inl (Or.inl hg)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl (Or.inr ⟨i, hlt, hki⟩)
        · exact Or.inr hki

/-- Additive counting discrete ODE schema ($\mathrm{ODE}_\#$). -/
structure IsCountingODE (g : Y → ℕ) (k₂ : ℕ → Y → ℕ) (f : ℕ → Y → ℕ) : Prop where
  init_le_one : ∀ y, g y ≤ 1
  coeff_le_one : ∀ x y, k₂ x y ≤ 1
  init : ∀ y, f 0 y = g y
  step : ∀ x y, (f (x + 1) y : ℤ) - (f x y : ℤ) = (k₂ x y : ℤ)

theorem IsCountingODE.eq_add_sum {g : Y → ℕ} {k₂ : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsCountingODE g k₂ f) (x : ℕ) (y : Y) :
    f x y = g y + ∑ u ∈ Finset.range x, k₂ u y := by
  induction x with
  | zero => simp only [hf.init y, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ x ih =>
    have hs := hf.step x y
    have hstep : f (x + 1) y = f x y + k₂ x y := by omega
    rw [hstep, ih, Finset.sum_range_succ, add_assoc]

/-- Modulo-$m$ counting discrete ODE schema ($\mathrm{ODE}_{\mathrm{cmod}\text{-}m}$). -/
structure IsModCountingODE (m : ℕ) (g : Y → ℕ) (k : ℕ → Y → ℕ) (f : ℕ → Y → ℕ) : Prop where
  one_lt_mod : 1 < m
  init_lt_mod : ∀ y, g y < m
  coeff_le_one : ∀ x y, k x y ≤ 1
  init : ∀ y, f 0 y = g y
  step : ∀ x y,
    (f (x + 1) y : ℤ) - (f x y : ℤ) =
      -(m : ℤ) * (((f x y : ℤ) + (k x y : ℤ)) / (m : ℤ)) + (k x y : ℤ)

theorem IsModCountingODE.eq_mod_sum {m : ℕ} {g : Y → ℕ} {k : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsModCountingODE m g k f) (x : ℕ) (y : Y) :
    f x y = (g y + ∑ u ∈ Finset.range x, k u y) % m := by
  have hsucc : ∀ t, f (t + 1) y = (f t y + k t y) % m := fun t ↦ by
    have hs := hf.step t y
    have hdiv := Int.emod_def ((f t y : ℤ) + (k t y : ℤ)) (m : ℤ)
    have hcast : (((f t y + k t y) % m : ℕ) : ℤ) = ((f t y : ℤ) + (k t y : ℤ)) % (m : ℤ) := by
      push_cast; rfl
    exact Nat.cast_injective (R := ℤ) (by rw [hcast, hdiv]; linarith)
  induction x with
  | zero =>
    simp only [hf.init y, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (Nat.mod_eq_of_lt (hf.init_lt_mod y)).symm
  | succ x ih =>
    rw [hsucc x, ih, Finset.sum_range_succ, ← add_assoc, Nat.mod_add_mod]

end IntegerSchemas

section BinaryLengthScale

universe u v

variable {Y : Type u} {R : Type v}

theorem natSize_succ_eq (x : ℕ) :
    (x + 1).size = if x + 1 = 2 ^ x.size then x.size + 1 else x.size := by
  have hxlt : x < 2 ^ x.size := Nat.size_le.mp le_rfl
  by_cases hpow : x + 1 = 2 ^ x.size
  · simp only [hpow, ↓reduceIte]; exact Nat.size_pow
  · simp only [hpow, ↓reduceIte]
    have hlt : x + 1 < 2 ^ x.size := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hxlt) hpow
    exact le_antisymm (Nat.size_le.mpr hlt) (Nat.size_le_size (Nat.le_succ x))

/-- Dyadic jump-point iteration along binary length `Nat.size`. -/
def natSizeIter [Add R] (g : Y → R) (u : ℕ → Y → R → R) : ℕ → Y → R
  | 0, y => g y
  | m + 1, y => natSizeIter g u m y + u (2 ^ m - 1) y (natSizeIter g u m y)

/-- Jump-point reduction theorem for discrete ODEs along the binary length scale `Nat.size`. -/
theorem IsLambdaODE.eq_natSizeIter [Ring R] {g : Y → R} {u : ℕ → Y → R → R} {f : ℕ → Y → R}
    (hf : IsLambdaODE g (fun x _ ↦ (x.size : R)) u f) (x : ℕ) (y : Y) :
    f x y = natSizeIter g u x.size y := by
  induction x with
  | zero =>
    have hz : (0 : ℕ).size = 0 := Nat.eq_zero_of_le_zero (Nat.size_le.mpr (by decide))
    rw [hz]; exact hf.init y
  | succ x ih =>
    have hsz := natSize_succ_eq x
    by_cases hpow : x + 1 = 2 ^ x.size
    · have hsz1 : (x + 1).size = x.size + 1 := by rw [hsz]; simp only [hpow, ↓reduceIte]
      have hx : x = 2 ^ x.size - 1 := by omega
      rw [hf.apply_succ, hsz1, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_mul, ih]
      change _ = natSizeIter g u x.size y + u (2 ^ x.size - 1) y (natSizeIter g u x.size y)
      exact congrArg (natSizeIter g u x.size y + u · y (natSizeIter g u x.size y)) hx
    · have hsz0 : (x + 1).size = x.size := by rw [hsz]; simp only [hpow, ↓reduceIte]
      rw [hf.apply_succ_of_lam_eq (by simp only [hsz0]), ih, hsz0]

/-- Explicit closed form of linear length-ODEs $\partial f / \partial \ell = f + k$. -/
theorem lengthODE1_closed_form {g : Y → ℕ} {k : ℕ → Y → ℕ} {f : ℕ → Y → ℕ}
    (hf : IsLambdaODE (fun y ↦ (g y : ℤ)) (fun x _ ↦ (x.size : ℤ))
      (fun x y z ↦ z + (k x y : ℤ)) (fun x y ↦ (f x y : ℤ)))
    (x : ℕ) (y : Y) :
    f x y =
      2 ^ x.size * g y +
        ∑ m ∈ Finset.range x.size, 2 ^ (x.size - 1 - m) * k (2 ^ m - 1) y := by
  have hiter := hf.eq_natSizeIter x y
  suffices hgen : ∀ L : ℕ,
      natSizeIter (fun y ↦ (g y : ℤ)) (fun x y z ↦ z + (k x y : ℤ)) L y =
        ((2 ^ L * g y + ∑ m ∈ Finset.range L, 2 ^ (L - 1 - m) * k (2 ^ m - 1) y : ℕ) : ℤ) by
    rw [hgen x.size] at hiter
    exact Int.ofNat.inj hiter
  intro L
  induction L with
  | zero => simp [natSizeIter]
  | succ L ihL =>
    change natSizeIter _ _ L y + (natSizeIter _ _ L y + (k (2 ^ L - 1) y : ℤ)) = _
    rw [ihL]
    have hsum :
        ∑ m ∈ Finset.range (L + 1), 2 ^ (L - m) * k (2 ^ m - 1) y =
          2 * (∑ m ∈ Finset.range L, 2 ^ (L - 1 - m) * k (2 ^ m - 1) y) + k (2 ^ L - 1) y := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + k (2 ^ L - 1) y) (Finset.sum_congr rfl fun m hm ↦ ?_)
      have hlt : m < L := Finset.mem_range.mp hm
      have hexp : L - m = (L - 1 - m) + 1 := by omega
      rw [hexp, pow_succ]; ring
    simp only [Nat.add_sub_cancel]
    rw [hsum, pow_succ]; push_cast; ring

end BinaryLengthScale

section FunctionAlgebras

/-- Multi-arity numerical function class assigning to each arity $p$ a set of functions
$(\mathrm{Fin}\ p \to \mathbb{N}) \to \mathbb{N}$. -/
abbrev FuncClass : Type :=
  ∀ p : ℕ, Set ((Fin p → ℕ) → ℕ)

/-- Multi-arity predicate class assigning to each arity $p$ a set of predicates. -/
abbrev PredClass : Type :=
  ∀ p : ℕ, Set (Set (Fin p → ℕ))

/-- An operator on multi-arity numerical function classes. -/
abbrev FuncOp : Type :=
  FuncClass → FuncClass

/-- Closure of `outer` under multi-arity composition whose inner functions come from `inner`. -/
@[expose]
def IsClosedUnderComp (inner outer : FuncClass) : Prop :=
  ∀ ⦃m p : ℕ⦄ (h : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin p → ℕ) → ℕ),
    h ∈ outer m → (∀ i, g i ∈ inner p) → (fun x ↦ h (fun i ↦ g i x)) ∈ outer p

/-- Standard function-algebra closure under arbitrary composition and operators in `ops`. -/
def algClosure (B : FuncClass) (ops : Set FuncOp) : FuncClass :=
  sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp F F ∧ ∀ op ∈ ops, op F ≤ F }

/-- Restricted-composition closure where inner composed functions must come from the base `B`. -/
def restrictedAlgClosure (B : FuncClass) (ops : Set FuncOp) : FuncClass :=
  sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp B F ∧ ∀ op ∈ ops, op F ≤ F }

theorem le_algClosure (B : FuncClass) (ops : Set FuncOp) : B ≤ algClosure B ops :=
  le_sInf fun _ hF ↦ hF.1

theorem algClosure_closed_comp (B : FuncClass) (ops : Set FuncOp) :
    IsClosedUnderComp (algClosure B ops) (algClosure B ops) := by
  intro m p h g hh hg
  change (fun x ↦ h (fun i ↦ g i x)) ∈
    (sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp F F ∧ ∀ op ∈ ops, op F ≤ F }) p
  rw [sInf_apply]
  refine Set.mem_iInter.mpr fun ⟨F, hF⟩ ↦ ?_
  have hle : algClosure B ops ≤ F := sInf_le hF
  exact hF.2.1 h g (hle m hh) fun i ↦ hle p (hg i)

theorem algClosure_closed_op {B : FuncClass} {ops : Set FuncOp} {op : FuncOp}
    (hop_mem : op ∈ ops) (hop_mono : Monotone op) :
    op (algClosure B ops) ≤ algClosure B ops :=
  le_sInf fun _ hF ↦ (hop_mono (sInf_le hF)).trans (hF.2.2 op hop_mem)

theorem algClosure_le {B F : FuncClass} {ops : Set FuncOp}
    (hBF : B ≤ F) (hcomp : IsClosedUnderComp F F) (hops : ∀ op ∈ ops, op F ≤ F) :
    algClosure B ops ≤ F :=
  sInf_le ⟨hBF, hcomp, hops⟩

theorem le_restrictedAlgClosure (B : FuncClass) (ops : Set FuncOp) :
    B ≤ restrictedAlgClosure B ops :=
  le_sInf fun _ hF ↦ hF.1

theorem restrictedAlgClosure_closed_comp (B : FuncClass) (ops : Set FuncOp) :
    IsClosedUnderComp B (restrictedAlgClosure B ops) := by
  intro m p h g hh hg
  change (fun x ↦ h (fun i ↦ g i x)) ∈
    (sInf { F : FuncClass | B ≤ F ∧ IsClosedUnderComp B F ∧ ∀ op ∈ ops, op F ≤ F }) p
  rw [sInf_apply]
  refine Set.mem_iInter.mpr fun ⟨F, hF⟩ ↦ ?_
  have hle : restrictedAlgClosure B ops ≤ F := sInf_le hF
  exact hF.2.1 h g (hle m hh) hg

theorem restrictedAlgClosure_closed_op {B : FuncClass} {ops : Set FuncOp} {op : FuncOp}
    (hop_mem : op ∈ ops) (hop_mono : Monotone op) :
    op (restrictedAlgClosure B ops) ≤ restrictedAlgClosure B ops :=
  le_sInf fun _ hF ↦ (hop_mono (sInf_le hF)).trans (hF.2.2 op hop_mem)

theorem restrictedAlgClosure_le {B F : FuncClass} {ops : Set FuncOp}
    (hBF : B ≤ F) (hcomp : IsClosedUnderComp B F) (hops : ∀ op ∈ ops, op F ≤ F) :
    restrictedAlgClosure B ops ≤ F :=
  sInf_le ⟨hBF, hcomp, hops⟩

/-- Structural induction principle for `algClosure B ops` under monotone operators. -/
theorem algClosure_induction {B : FuncClass} {ops : Set FuncOp}
    (hmono : ∀ op ∈ ops, Monotone op)
    {P : ∀ p, ((Fin p → ℕ) → ℕ) → Prop}
    (hbase : ∀ p f, f ∈ B p → P p f)
    (hcomp : ∀ {m p : ℕ} (h : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin p → ℕ) → ℕ),
      h ∈ algClosure B ops m → P m h →
      (∀ i, g i ∈ algClosure B ops p) → (∀ i, P p (g i)) →
      P p (fun x ↦ h (fun i ↦ g i x)))
    (hops : ∀ op ∈ ops, ∀ p f,
      f ∈ op (fun q ↦ { h ∈ algClosure B ops q | P q h }) p → P p f) :
    ∀ p f, f ∈ algClosure B ops p → P p f := by
  let S : FuncClass := fun q ↦ { h ∈ algClosure B ops q | P q h }
  have hS_le : S ≤ algClosure B ops := fun _ _ hf ↦ hf.1
  have hle : algClosure B ops ≤ S :=
    algClosure_le (fun p f hf ↦ ⟨le_algClosure B ops p hf, hbase p f hf⟩)
      (fun _ _ h g hh hg ↦ ⟨algClosure_closed_comp B ops h g hh.1 (fun i ↦ (hg i).1),
        hcomp h g hh.1 hh.2 (fun i ↦ (hg i).1) (fun i ↦ (hg i).2)⟩)
      (fun op hop p f hf ↦ ⟨algClosure_closed_op hop (hmono op hop) p (hmono op hop hS_le p hf),
        hops op hop p f hf⟩)
  exact fun p f hf ↦ (hle p hf).2

/-- Structural induction principle for `restrictedAlgClosure B ops` under monotone operators. -/
theorem restrictedAlgClosure_induction {B : FuncClass} {ops : Set FuncOp}
    (hmono : ∀ op ∈ ops, Monotone op)
    {P : ∀ p, ((Fin p → ℕ) → ℕ) → Prop}
    (hbase : ∀ p f, f ∈ B p → P p f)
    (hcomp : ∀ {m p : ℕ} (h : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin p → ℕ) → ℕ),
      h ∈ restrictedAlgClosure B ops m → P m h → (∀ i, g i ∈ B p) →
      P p (fun x ↦ h (fun i ↦ g i x)))
    (hops : ∀ op ∈ ops, ∀ p f,
      f ∈ op (fun q ↦ { h ∈ restrictedAlgClosure B ops q | P q h }) p → P p f) :
    ∀ p f, f ∈ restrictedAlgClosure B ops p → P p f := by
  let S : FuncClass := fun q ↦ { h ∈ restrictedAlgClosure B ops q | P q h }
  have hS_le : S ≤ restrictedAlgClosure B ops := fun _ _ hf ↦ hf.1
  have hle : restrictedAlgClosure B ops ≤ S :=
    restrictedAlgClosure_le (fun p f hf ↦ ⟨le_restrictedAlgClosure B ops p hf, hbase p f hf⟩)
      (fun _ _ h g hh hg ↦
        ⟨restrictedAlgClosure_closed_comp B ops h g hh.1 hg, hcomp h g hh.1 hh.2 hg⟩)
      (fun op hop p f hf ↦
        ⟨restrictedAlgClosure_closed_op hop (hmono op hop) p (hmono op hop hS_le p hf),
         hops op hop p f hf⟩)
  exact fun p f hf ↦ (hle p hf).2

/-- Invariance of restricted-composition closures under mutual unary translation from a shared
composition- and projection-closed sub-basis. -/
theorem restrictedAlgClosure_eq_of_unary_bridge {C B₁ B₂ : FuncClass} {ops : Set FuncOp}
    (hmono : ∀ op ∈ ops, Monotone op)
    (hCB₁ : C ≤ B₁) (hCB₂ : C ≤ B₂)
    (hproj : ∀ p (i : Fin p), (fun x : Fin p → ℕ ↦ x i) ∈ C p)
    (hcompC : IsClosedUnderComp C C)
    (h₁₂ : ∀ p (g : (Fin p → ℕ) → ℕ), g ∈ B₁ p →
      g ∈ B₂ p ∨ ∃ (u : (Fin 1 → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
        u ∈ C 1 ∧ g' ∈ B₂ p ∧ ∀ x, g x = u (Fin.cons (g' x) Fin.elim0))
    (h₂₁ : ∀ p (g : (Fin p → ℕ) → ℕ), g ∈ B₂ p →
      g ∈ B₁ p ∨ ∃ (u : (Fin 1 → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
        u ∈ C 1 ∧ g' ∈ B₁ p ∧ ∀ x, g x = u (Fin.cons (g' x) Fin.elim0)) :
    restrictedAlgClosure B₁ ops = restrictedAlgClosure B₂ ops := by
  have hone : ∀ {A₁ A₂ : FuncClass}, C ≤ A₂ →
      (∀ p (g : (Fin p → ℕ) → ℕ), g ∈ A₁ p →
        g ∈ A₂ p ∨ ∃ (u : (Fin 1 → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
          u ∈ C 1 ∧ g' ∈ A₂ p ∧ ∀ x, g x = u (Fin.cons (g' x) Fin.elim0)) →
      restrictedAlgClosure A₁ ops ≤ restrictedAlgClosure A₂ ops := by
    intro A₁ A₂ hCA₂ hbr p0 f0 hf0
    refine restrictedAlgClosure_induction (P := fun q g ↦ g ∈ restrictedAlgClosure A₂ ops q)
      hmono ?_ ?_ ?_ p0 f0 hf0
    · intro p f hf
      rcases hbr p f hf with hf2 | ⟨u, g', huC, hg'2, hfg⟩
      · exact le_restrictedAlgClosure A₂ ops p hf2
      · have hcomp := restrictedAlgClosure_closed_comp A₂ ops u (fun _ : Fin 1 ↦ g')
          (le_restrictedAlgClosure A₂ ops 1 (hCA₂ 1 huC)) (fun _ ↦ hg'2)
        have heq : f = fun x ↦ u (fun _ ↦ g' x) := funext fun x ↦ by
          rw [hfg x]; exact congrArg u (funext fun i ↦ Fin.cases rfl (fun j ↦ j.elim0) i)
        exact heq ▸ hcomp
    · intro m p h g _ hhR₂ hgA₁
      have hchoice : ∀ i : Fin m, ∃ (w : (Fin m → ℕ) → ℕ) (g' : (Fin p → ℕ) → ℕ),
          w ∈ A₂ m ∧ g' ∈ A₂ p ∧ ∀ (z : Fin m → ℕ) (x : Fin p → ℕ),
            (z i = g' x → w z = g i x) := fun i ↦ by
        rcases hbr p (g i) (hgA₁ i) with hgi2 | ⟨u, g', huC, hg'2, hgi⟩
        · exact ⟨fun z ↦ z i, g i, hCA₂ m (hproj m i), hgi2, fun _ _ hzx ↦ hzx⟩
        · let w : (Fin m → ℕ) → ℕ := fun z ↦ u (Fin.cons (z i) Fin.elim0)
          have hwC : w ∈ C m := by
            have hc := hcompC u (fun _ : Fin 1 ↦ fun z : Fin m → ℕ ↦ z i) huC (fun _ ↦ hproj m i)
            have hweq : w = fun z ↦ u (fun _ ↦ z i) := funext fun z ↦
              congrArg u (funext fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j)
            exact hweq ▸ hc
          refine ⟨w, g', hCA₂ m hwC, hg'2, fun z x hzx ↦ ?_⟩
          change u (Fin.cons (z i) Fin.elim0) = g i x; rw [hzx, hgi x]
      choose w g' hwA₂ hg'A₂ hspec using hchoice
      have hh' := restrictedAlgClosure_closed_comp A₂ ops h w hhR₂ hwA₂
      have hh'' := restrictedAlgClosure_closed_comp A₂ ops (fun z ↦ h (fun i ↦ w i z)) g' hh' hg'A₂
      have heq : (fun x ↦ h (fun i ↦ g i x)) = fun x ↦ h (fun i ↦ w i (fun j ↦ g' j x)) :=
        funext fun x ↦ congrArg h (funext fun i ↦ (hspec i (fun j ↦ g' j x) x rfl).symm)
      rwa [heq]
    · intro op hop p f hf
      have hsub :
          (fun q ↦ { h ∈ restrictedAlgClosure A₁ ops q | h ∈ restrictedAlgClosure A₂ ops q }) ≤
            restrictedAlgClosure A₂ ops := fun _ _ hh ↦ hh.2
      exact restrictedAlgClosure_closed_op hop (hmono op hop) p (hmono op hop hsub p hf)
  exact le_antisymm (hone hCB₂ h₁₂) (hone hCB₁ h₂₁)

/-- Syntactic $\mathrm{sg}$-polynomial expressions in $n$ parameter variables and one recursive
variable. -/
inductive SgPolyExpr (n : ℕ) : Type
  | const (c : ℤ) : SgPolyExpr n
  | var (i : Fin n) : SgPolyExpr n
  | recVar : SgPolyExpr n
  | add (e₁ e₂ : SgPolyExpr n) : SgPolyExpr n
  | sub (e₁ e₂ : SgPolyExpr n) : SgPolyExpr n
  | mul (e₁ e₂ : SgPolyExpr n) : SgPolyExpr n
  | sg (e : SgPolyExpr n) : SgPolyExpr n
  deriving DecidableEq

namespace SgPolyExpr

def eval {n : ℕ} : SgPolyExpr n → (Fin n → ℤ) → ℤ → ℤ
  | .const c, _, _ => c
  | .var i, vars, _ => vars i
  | .recVar, _, recVal => recVal
  | .add e₁ e₂, vars, recVal => e₁.eval vars recVal + e₂.eval vars recVal
  | .sub e₁ e₂, vars, recVal => e₁.eval vars recVal - e₂.eval vars recVal
  | .mul e₁ e₂, vars, recVal => e₁.eval vars recVal * e₂.eval vars recVal
  | .sg e, vars, recVal => intSign (e.eval vars recVal)

/-- Syntactic guard asserting that `recVar` occurs only inside `sg(...)` subexpressions. -/
def RecUnderSign {n : ℕ} : SgPolyExpr n → Prop
  | .const _ => True
  | .var _ => True
  | .recVar => False
  | .add e₁ e₂ => e₁.RecUnderSign ∧ e₂.RecUnderSign
  | .sub e₁ e₂ => e₁.RecUnderSign ∧ e₂.RecUnderSign
  | .mul e₁ e₂ => e₁.RecUnderSign ∧ e₂.RecUnderSign
  | .sg _ => True

theorem RecUnderSign.const {n : ℕ} (c : ℤ) : (SgPolyExpr.const (n := n) c).RecUnderSign := by
  unfold RecUnderSign; trivial

theorem RecUnderSign.var {n : ℕ} (i : Fin n) : (SgPolyExpr.var i).RecUnderSign := by
  unfold RecUnderSign; trivial

theorem RecUnderSign.add {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecUnderSign)
    (h₂ : e₂.RecUnderSign) : (SgPolyExpr.add e₁ e₂).RecUnderSign := by
  unfold RecUnderSign; exact ⟨h₁, h₂⟩

theorem RecUnderSign.sub {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecUnderSign)
    (h₂ : e₂.RecUnderSign) : (SgPolyExpr.sub e₁ e₂).RecUnderSign := by
  unfold RecUnderSign; exact ⟨h₁, h₂⟩

theorem RecUnderSign.mul {n : ℕ} {e₁ e₂ : SgPolyExpr n} (h₁ : e₁.RecUnderSign)
    (h₂ : e₂.RecUnderSign) : (SgPolyExpr.mul e₁ e₂).RecUnderSign := by
  unfold RecUnderSign; exact ⟨h₁, h₂⟩

theorem RecUnderSign.sg {n : ℕ} (e : SgPolyExpr n) : (SgPolyExpr.sg e).RecUnderSign := by
  unfold RecUnderSign; trivial

def magnitudeBound {n : ℕ} : SgPolyExpr n → ℕ → ℕ
  | .const c, _ => c.natAbs
  | .var _, M => M
  | .recVar, _ => 0
  | .add e₁ e₂, M => e₁.magnitudeBound M + e₂.magnitudeBound M
  | .sub e₁ e₂, M => e₁.magnitudeBound M + e₂.magnitudeBound M
  | .mul e₁ e₂, M => e₁.magnitudeBound M * e₂.magnitudeBound M
  | .sg _, _ => 1

def polyDeg {n : ℕ} : SgPolyExpr n → ℕ
  | .const _ | .recVar | .sg _ => 0
  | .var _ => 1
  | .add e₁ e₂ | .sub e₁ e₂ => max e₁.polyDeg e₂.polyDeg
  | .mul e₁ e₂ => e₁.polyDeg + e₂.polyDeg

def polyCoeff {n : ℕ} : SgPolyExpr n → ℕ
  | .const c => c.natAbs + 1
  | .var _ | .recVar | .sg _ => 1
  | .add e₁ e₂ | .sub e₁ e₂ => e₁.polyCoeff + e₂.polyCoeff
  | .mul e₁ e₂ => e₁.polyCoeff * e₂.polyCoeff

theorem magnitudeBound_le_poly {n : ℕ} (e : SgPolyExpr n) (M : ℕ) :
    e.magnitudeBound M ≤ e.polyCoeff * (M + 1) ^ e.polyDeg := by
  have hpos : 1 ≤ M + 1 := Nat.succ_pos M
  induction e with
  | const c => simp [magnitudeBound, polyCoeff, polyDeg]
  | var _ => simp [magnitudeBound, polyCoeff, polyDeg]
  | recVar => exact Nat.zero_le _
  | sg _ => simp [magnitudeBound, polyCoeff, polyDeg]
  | add e₁ e₂ ih₁ ih₂ | sub e₁ e₂ ih₁ ih₂ =>
    unfold magnitudeBound polyCoeff polyDeg
    have h₁ := Nat.pow_le_pow_right hpos (le_max_left e₁.polyDeg e₂.polyDeg)
    have h₂ := Nat.pow_le_pow_right hpos (le_max_right e₁.polyDeg e₂.polyDeg)
    calc
      e₁.magnitudeBound M + e₂.magnitudeBound M
        ≤ e₁.polyCoeff * (M + 1) ^ e₁.polyDeg + e₂.polyCoeff * (M + 1) ^ e₂.polyDeg :=
          Nat.add_le_add ih₁ ih₂
      _ ≤ e₁.polyCoeff * (M + 1) ^ max e₁.polyDeg e₂.polyDeg +
            e₂.polyCoeff * (M + 1) ^ max e₁.polyDeg e₂.polyDeg :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
      _ = (e₁.polyCoeff + e₂.polyCoeff) * (M + 1) ^ max e₁.polyDeg e₂.polyDeg := by ring
  | mul e₁ e₂ ih₁ ih₂ =>
    unfold magnitudeBound polyCoeff polyDeg
    calc
      e₁.magnitudeBound M * e₂.magnitudeBound M
        ≤ (e₁.polyCoeff * (M + 1) ^ e₁.polyDeg) * (e₂.polyCoeff * (M + 1) ^ e₂.polyDeg) :=
          Nat.mul_le_mul ih₁ ih₂
      _ = (e₁.polyCoeff * e₂.polyCoeff) * (M + 1) ^ (e₁.polyDeg + e₂.polyDeg) := by
          rw [pow_add]; ring

/-- Uniform recursive-value-independent magnitude bound for sign-guarded `SgPolyExpr`s. -/
theorem natAbs_eval_le_of_recUnderSign {n : ℕ} {e : SgPolyExpr n} (he : e.RecUnderSign)
    {vars : Fin n → ℤ} {M : ℕ} (hvars : ∀ i, (vars i).natAbs ≤ M) (recVal : ℤ) :
    (e.eval vars recVal).natAbs ≤ e.magnitudeBound M := by
  induction e with
  | const c => exact le_rfl
  | var i => exact hvars i
  | recVar => exact False.elim he
  | add e₁ e₂ ih₁ ih₂ =>
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih₁ he.1) (ih₂ he.2))
  | sub e₁ e₂ ih₁ ih₂ =>
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ih₁ he.1) (ih₂ he.2))
  | mul e₁ e₂ ih₁ ih₂ =>
    rw [eval, Int.natAbs_mul]; exact Nat.mul_le_mul (ih₁ he.1) (ih₂ he.2)
  | sg e₀ =>
    rcases intSign_eq_zero_or_one (e₀.eval vars recVal) with h0 | h1
    · simp [eval, magnitudeBound, h0]
    · simp [eval, magnitudeBound, h1]

end SgPolyExpr

/-- Concatenation Recursion on Notation (CRN). -/
structure IsCRN {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : (Fin (p + 1) → ℕ) → ℕ)
    (f : (Fin (p + 1) → ℕ) → ℕ) : Prop where
  h₀_le_one : ∀ x, h₀ x ≤ 1
  h₁_le_one : ∀ x, h₁ x ≤ 1
  init : ∀ y, f (Fin.cons 0 y) = g y
  step_zero : ∀ x y, 0 < x → f (Fin.cons (2 * x) y) = 2 * f (Fin.cons x y) + h₀ (Fin.cons x y)
  step_one : ∀ x y, f (Fin.cons (2 * x + 1) y) = 2 * f (Fin.cons x y) + h₁ (Fin.cons x y)

/-- Full Concatenation Recursion on Notation (FCRN). -/
structure IsFCRN {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h₀ h₁ : (Fin (p + 2) → ℕ) → ℕ)
    (f : (Fin (p + 1) → ℕ) → ℕ) : Prop where
  h₀_le_one : ∀ x, h₀ x ≤ 1
  h₁_le_one : ∀ x, h₁ x ≤ 1
  init : ∀ y, f (Fin.cons 0 y) = g y
  step_zero : ∀ x y, 0 < x →
    f (Fin.cons (2 * x) y) = 2 * f (Fin.cons x y) + h₀ (Fin.cons x (Fin.cons (f (Fin.cons x y)) y))
  step_one : ∀ x y,
    f (Fin.cons (2 * x + 1) y) =
      2 * f (Fin.cons x y) + h₁ (Fin.cons x (Fin.cons (f (Fin.cons x y)) y))

/-- $k$-Bounded Primitive Recursion ($k$-BR). -/
structure IsBoundedRec (k : ℕ) {p : ℕ} (g : (Fin p → ℕ) → ℕ) (h : (Fin (p + 2) → ℕ) → ℕ)
    (f : (Fin (p + 1) → ℕ) → ℕ) : Prop where
  bounded : ∀ x y, f (Fin.cons x y) ≤ k
  init : ∀ y, f (Fin.cons 0 y) = g y
  step : ∀ x y, f (Fin.cons (x + 1) y) = h (Fin.cons x (Fin.cons (f (Fin.cons x y)) y))

end FunctionAlgebras

end CslibFrontier.Computability.Complexity.DiscreteODE
