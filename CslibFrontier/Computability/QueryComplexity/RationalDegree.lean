module

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
public import Mathlib.Algebra.Field.Defs
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Degree and Nondeterministic Degree of Boolean Functions

This module defines approximate rational degree, exact rational degree, and nondeterministic
degree for partial and total Boolean functions on `{0, 1}^n`, proves their core structural
properties (including `rdeg(f) = max(ndeg(f), ndeg(¬f))`, certificate complexity upper bounds,
and invariance under input bit-flips and coordinate permutations), proves the finite-family
linear-combination avoidance lemma over infinite fields, and establishes exact composition formulas
for disjoint conjunctions and disjunctions.

## Main definitions

* `CslibFrontier.Computability.QueryComplexity.approxDegreeOn`: approximate degree on a partial
  domain `D ⊆ {0, 1}^n`.
* `CslibFrontier.Computability.QueryComplexity.approxRationalDegreeOn`: `ε`-approximate rational
  degree on a partial domain `D`.
* `CslibFrontier.Computability.QueryComplexity.rationalDegreeOn`: exact rational degree on `D`.
* `CslibFrontier.Computability.QueryComplexity.nondetDegreeOn`: nondeterministic polynomial degree
  on `D`.

## Main results

* `CslibFrontier.Computability.QueryComplexity.rationalDegreeOn_eq_max_nondetDegreeOn`:
  `rdeg(D, f) = max(ndeg(D, f), ndeg(D, ¬f))`.
* `CslibFrontier.Computability.QueryComplexity.rationalDegree_le_certificateComplexity`:
  `rdeg(f) ≤ C(f)`.
* `CslibFrontier.Computability.QueryComplexity.exists_linearCombination_ne_zero`:
  linear-combination avoidance lemma for finite families of functions over an infinite field.
* `CslibFrontier.Computability.QueryComplexity.nondetDegree_andDisj`,
  `CslibFrontier.Computability.QueryComplexity.nondetDegree_orDisj`,
  `CslibFrontier.Computability.QueryComplexity.rationalDegree_andDisj`,
  `CslibFrontier.Computability.QueryComplexity.rationalDegree_orDisj`:
  exact composition identities for disjoint conjunction and disjunction.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Finset Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

variable {n m : ℕ}

/-! ### Partial-domain approximate degree -/

/-- The `ε`-approximate degree of a partial Boolean function `f` on a domain `D ⊆ {0, 1}ⁿ`
in the `{0, 1}` value convention: the least `d` admitting `p ∈ lowDegree ℝ (Fin n) d`
satisfying `|p(x) - f(x)| ≤ ε` on `D` and `p(x) ∈ [-ε, 1 + ε]` for all `x ∈ {0, 1}ⁿ`. -/
noncomputable def approxDegreeOn (ε : ℝ) (D : Set (BitString n))
    (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d,
    (∀ x ∈ D, |p x - bitVal ℝ (f x)| ≤ ε) ∧
    (∀ x, -ε ≤ p x ∧ p x ≤ 1 + ε)}

/-- A bounded polynomial of degree at most `d` approximating `f` on `D` bounds `approxDegreeOn`. -/
theorem approxDegreeOn_le_of_mem {ε : ℝ} {D : Set (BitString n)} {f : BooleanFunction n}
    {p : BitString n → ℝ} {d : ℕ} (hp : p ∈ lowDegree ℝ (Fin n) d)
    (hD : ∀ x ∈ D, |p x - bitVal ℝ (f x)| ≤ ε)
    (hb : ∀ x, -ε ≤ p x ∧ p x ≤ 1 + ε) :
    approxDegreeOn ε D f ≤ d :=
  Nat.sInf_le ⟨p, hp, hD, hb⟩

/-- For `ε ≥ 0`, `approxDegreeOn ε D f` is attained by a bounded real polynomial of that degree. -/
theorem exists_mem_lowDegree_approxDegreeOn {ε : ℝ} (hε : 0 ≤ ε)
    (D : Set (BitString n)) (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (approxDegreeOn ε D f),
      (∀ x ∈ D, |p x - bitVal ℝ (f x)| ≤ ε) ∧
      (∀ x, -ε ≤ p x ∧ p x ≤ 1 + ε) := by
  refine Nat.sInf_mem (s := {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d,
    (∀ x ∈ D, |p x - bitVal ℝ (f x)| ≤ ε) ∧ (∀ x, -ε ≤ p x ∧ p x ≤ 1 + ε)}) ?_
  refine ⟨n, fun x => bitVal ℝ (f x), ?_, fun x _ => by simpa, fun x => ?_⟩
  · simpa [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x : BitString n =>
      bitVal ℝ (f x))
  · cases hfx : f x <;> simp [hfx, bitVal] <;> constructor <;> linarith

/-- On `Set.univ`, `approxDegreeOn` agrees with `Cslib.QueryComplexity.approxDegree`. -/
theorem approxDegreeOn_univ_eq (ε : ℝ≥0) (f : BooleanFunction n) :
    approxDegreeOn (ε : ℝ) Set.univ f = QueryComplexity.approxDegree ε f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
    refine approxDegreeOn_le_of_mem hp (fun x _ => hpf x) fun x => ?_
    have hx := abs_le.mp (hpf x)
    cases hfx : f x <;> simp [hfx, bitVal] at hx <;> constructor <;> linarith
  · obtain ⟨p, hp, hD, -⟩ := exists_mem_lowDegree_approxDegreeOn ε.coe_nonneg Set.univ f
    exact approxDegree_le_of_mem_lowDegree hp fun x => hD x (Set.mem_univ x)

/-- Monotonicity of `approxDegreeOn` with respect to domain inclusion. -/
theorem approxDegreeOn_mono_domain {ε : ℝ} (hε : 0 ≤ ε) {D₁ D₂ : Set (BitString n)}
    (hsub : D₁ ⊆ D₂) (f : BooleanFunction n) :
    approxDegreeOn ε D₁ f ≤ approxDegreeOn ε D₂ f := by
  obtain ⟨p, hp, hD, hb⟩ := exists_mem_lowDegree_approxDegreeOn hε D₂ f
  exact approxDegreeOn_le_of_mem hp (fun x hx => hD x (hsub hx)) hb

/-- Antitonicity of `approxDegreeOn` in the error parameter `ε`. -/
theorem approxDegreeOn_antitone {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂)
    (D : Set (BitString n)) (f : BooleanFunction n) :
    approxDegreeOn ε₂ D f ≤ approxDegreeOn ε₁ D f := by
  obtain ⟨p, hp, hD, hb⟩ := exists_mem_lowDegree_approxDegreeOn hε₁ D f
  exact approxDegreeOn_le_of_mem hp (fun x hx => (hD x hx).trans h) fun x =>
    ⟨by linarith [(hb x).1], by linarith [(hb x).2]⟩

/-! ### Approximate and exact rational degree -/

/-- The `ε`-approximate rational degree `rdeg_ε(f)` of a partial Boolean function `f` on
`D ⊆ {0, 1}ⁿ` in the `{0, 1}` value convention: the least `d` admitting real polynomials
`p, q ∈ lowDegree ℝ (Fin n) d` such that `q(x) ≠ 0` and `|p(x) / q(x) - f(x)| ≤ ε` for all
`x ∈ D`. -/
noncomputable def approxRationalDegreeOn (ε : ℝ) (D : Set (BitString n))
    (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∃ q ∈ lowDegree ℝ (Fin n) d,
    ∀ x ∈ D, q x ≠ 0 ∧ |p x / q x - bitVal ℝ (f x)| ≤ ε}

/-- The `ε`-approximate rational degree of a total Boolean function. -/
noncomputable abbrev approxRationalDegree (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  approxRationalDegreeOn ε Set.univ f

/-- The exact rational degree `rdeg(f)` of a partial Boolean function on `D`. -/
noncomputable abbrev rationalDegreeOn (D : Set (BitString n))
    (f : BooleanFunction n) : ℕ :=
  approxRationalDegreeOn 0 D f

/-- The exact rational degree `rdeg(f)` of a total Boolean function. -/
noncomputable abbrev rationalDegree (f : BooleanFunction n) : ℕ :=
  rationalDegreeOn Set.univ f

/-- Witnessing `approxRationalDegreeOn ε D f ≤ d`. -/
theorem approxRationalDegreeOn_le_of_mem {ε : ℝ} {D : Set (BitString n)}
    {f : BooleanFunction n} {p q : BitString n → ℝ} {d : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hq : q ∈ lowDegree ℝ (Fin n) d)
    (h : ∀ x ∈ D, q x ≠ 0 ∧ |p x / q x - bitVal ℝ (f x)| ≤ ε) :
    approxRationalDegreeOn ε D f ≤ d :=
  Nat.sInf_le ⟨p, hp, q, hq, h⟩

/-- Attainment of `approxRationalDegreeOn ε D f` for `0 ≤ ε`. -/
theorem exists_mem_lowDegree_approxRationalDegreeOn {ε : ℝ} (hε : 0 ≤ ε)
    (D : Set (BitString n)) (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (approxRationalDegreeOn ε D f),
      ∃ q ∈ lowDegree ℝ (Fin n) (approxRationalDegreeOn ε D f),
        ∀ x ∈ D, q x ≠ 0 ∧ |p x / q x - bitVal ℝ (f x)| ≤ ε := by
  refine Nat.sInf_mem (s := {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d,
    ∃ q ∈ lowDegree ℝ (Fin n) d,
      ∀ x ∈ D, q x ≠ 0 ∧ |p x / q x - bitVal ℝ (f x)| ≤ ε}) ?_
  refine ⟨n, fun x => bitVal ℝ (f x), ?_, 1, one_mem_lowDegree n, fun x _ => ?_⟩
  · simpa [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x : BitString n =>
      bitVal ℝ (f x))
  · simp [hε]

/-- Exact rational degree attainment on `D`. -/
theorem exists_mem_lowDegree_rationalDegreeOn (D : Set (BitString n))
    (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (rationalDegreeOn D f),
      ∃ q ∈ lowDegree ℝ (Fin n) (rationalDegreeOn D f),
        ∀ x ∈ D, q x ≠ 0 ∧ p x / q x = bitVal ℝ (f x) := by
  obtain ⟨p, hp, q, hq, h⟩ := exists_mem_lowDegree_approxRationalDegreeOn le_rfl D f
  refine ⟨p, hp, q, hq, fun x hx => ?_⟩
  obtain ⟨hqx, habs⟩ := h x hx
  exact ⟨hqx, sub_eq_zero.mp (abs_nonpos_iff.mp habs)⟩

/-- Witnessing `rationalDegreeOn D f ≤ d`. -/
theorem rationalDegreeOn_le_of_mem {D : Set (BitString n)} {f : BooleanFunction n}
    {p q : BitString n → ℝ} {d : ℕ}
    (hp : p ∈ lowDegree ℝ (Fin n) d) (hq : q ∈ lowDegree ℝ (Fin n) d)
    (h : ∀ x ∈ D, q x ≠ 0 ∧ p x / q x = bitVal ℝ (f x)) :
    rationalDegreeOn D f ≤ d :=
  approxRationalDegreeOn_le_of_mem hp hq fun x hx => ⟨(h x hx).1, by simp [(h x hx).2]⟩

/-- `approxRationalDegreeOn ε D f ≤ approxDegreeOn ε D f` for `0 ≤ ε`. -/
theorem approxRationalDegreeOn_le_approxDegreeOn {ε : ℝ} (hε : 0 ≤ ε)
    (D : Set (BitString n)) (f : BooleanFunction n) :
    approxRationalDegreeOn ε D f ≤ approxDegreeOn ε D f := by
  obtain ⟨p, hp, hD, -⟩ := exists_mem_lowDegree_approxDegreeOn hε D f
  exact approxRationalDegreeOn_le_of_mem hp (one_mem_lowDegree _) fun x hx =>
    ⟨one_ne_zero, by simpa using hD x hx⟩

/-- `approxRationalDegreeOn ε D f ≤ degree f` for `0 ≤ ε`. -/
theorem approxRationalDegreeOn_le_degree {ε : ℝ} (hε : 0 ≤ ε)
    (D : Set (BitString n)) (f : BooleanFunction n) :
    approxRationalDegreeOn ε D f ≤ degree f :=
  approxRationalDegreeOn_le_of_mem (mem_lowDegree_totalDegree _) (one_mem_lowDegree _)
    fun _ _ => ⟨one_ne_zero, by simpa⟩

/-- `rationalDegree f ≤ degree f`. -/
theorem rationalDegree_le_degree (f : BooleanFunction n) :
    rationalDegree f ≤ degree f :=
  approxRationalDegreeOn_le_degree le_rfl Set.univ f

/-- `rationalDegreeOn D f ≤ n`. -/
theorem rationalDegreeOn_le_card (D : Set (BitString n)) (f : BooleanFunction n) :
    rationalDegreeOn D f ≤ n :=
  (approxRationalDegreeOn_le_degree le_rfl D f).trans (degree_le_card f)

/-- Domain monotonicity of `approxRationalDegreeOn`. -/
theorem approxRationalDegreeOn_mono_domain {ε : ℝ} (hε : 0 ≤ ε)
    {D₁ D₂ : Set (BitString n)} (hsub : D₁ ⊆ D₂) (f : BooleanFunction n) :
    approxRationalDegreeOn ε D₁ f ≤ approxRationalDegreeOn ε D₂ f := by
  obtain ⟨p, hp, q, hq, h⟩ := exists_mem_lowDegree_approxRationalDegreeOn hε D₂ f
  exact approxRationalDegreeOn_le_of_mem hp hq fun x hx => h x (hsub hx)

/-- Antitonicity of `approxRationalDegreeOn` in `ε`. -/
theorem approxRationalDegreeOn_antitone {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂)
    (D : Set (BitString n)) (f : BooleanFunction n) :
    approxRationalDegreeOn ε₂ D f ≤ approxRationalDegreeOn ε₁ D f := by
  obtain ⟨p, hp, q, hq, hD⟩ := exists_mem_lowDegree_approxRationalDegreeOn hε₁ D f
  exact approxRationalDegreeOn_le_of_mem hp hq fun x hx =>
    ⟨(hD x hx).1, (hD x hx).2.trans h⟩

/-- Replacing `f` by a function agreeing with `f` on `D` preserves `approxRationalDegreeOn`. -/
theorem approxRationalDegreeOn_congr {ε : ℝ} {D : Set (BitString n)}
    {f g : BooleanFunction n} (hfg : ∀ x ∈ D, f x = g x) :
    approxRationalDegreeOn ε D f = approxRationalDegreeOn ε D g := by
  refine congrArg sInf (Set.ext fun d => ?_)
  constructor <;> rintro ⟨p, hp, q, hq, h⟩ <;> refine ⟨p, hp, q, hq, fun x hx => ?_⟩
  · simpa [hfg x hx] using h x hx
  · simpa [hfg x hx] using h x hx

/-! ### Equivalence with the `±1` value convention -/

/-- The `ε`-approximate rational degree of `f` on `D` in the `±1` (`signVal`) value convention. -/
noncomputable def signApproxRationalDegreeOn (ε : ℝ) (D : Set (BitString n))
    (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∃ q ∈ lowDegree ℝ (Fin n) d,
    ∀ x ∈ D, q x ≠ 0 ∧ |p x / q x - signVal (f x)| ≤ ε}

/-- Attainment of `signApproxRationalDegreeOn ε D f` for `0 ≤ ε`. -/
theorem exists_mem_lowDegree_signApproxRationalDegreeOn {ε : ℝ} (hε : 0 ≤ ε)
    (D : Set (BitString n)) (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (signApproxRationalDegreeOn ε D f),
      ∃ q ∈ lowDegree ℝ (Fin n) (signApproxRationalDegreeOn ε D f),
        ∀ x ∈ D, q x ≠ 0 ∧ |p x / q x - signVal (f x)| ≤ ε := by
  refine Nat.sInf_mem (s := {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d,
    ∃ q ∈ lowDegree ℝ (Fin n) d,
      ∀ x ∈ D, q x ≠ 0 ∧ |p x / q x - signVal (f x)| ≤ ε}) ?_
  refine ⟨n, fun x => signVal (f x), ?_, 1, one_mem_lowDegree n, fun x _ => ⟨one_ne_zero, by simpa⟩⟩
  simpa [Fintype.card_fin] using
    mem_lowDegree_self (R := ℝ) (fun x : BitString n => signVal (f x))

/-- Converting between `{0, 1}` and `±1` values scales the rational approximation error by `2`
via `(q - 2 p) / q = 1 - 2 (p / q)`. -/
theorem signApproxRationalDegreeOn_two_mul_eq (ε : ℝ) (D : Set (BitString n))
    (f : BooleanFunction n) :
    signApproxRationalDegreeOn (2 * ε) D f = approxRationalDegreeOn ε D f := by
  refine congrArg sInf (Set.ext fun d => ⟨?_, ?_⟩)
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨(2⁻¹ : ℝ) • (q - p), Submodule.smul_mem _ _ (Submodule.sub_mem _ hq hp), q, hq,
      fun x hx => ?_⟩
    obtain ⟨hqx, habs⟩ := h x hx
    refine ⟨hqx, ?_⟩
    have hval : ((2⁻¹ : ℝ) • (q - p)) x / q x - bitVal ℝ (f x) =
        -(p x / q x - signVal (f x)) / 2 := by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, signVal_eq_one_sub_two_mul_bitVal]
      field_simp [hqx]
      ring
    rw [hval, abs_div, abs_neg, abs_two]
    linarith
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨q - (2 : ℝ) • p, Submodule.sub_mem _ hq (Submodule.smul_mem _ _ hp), q, hq,
      fun x hx => ?_⟩
    obtain ⟨hqx, habs⟩ := h x hx
    refine ⟨hqx, ?_⟩
    have hval : (q - (2 : ℝ) • p) x / q x - signVal (f x) =
        -2 * (p x / q x - bitVal ℝ (f x)) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, signVal_eq_one_sub_two_mul_bitVal]
      field_simp [hqx]
      ring
    rw [hval, abs_mul, abs_neg, abs_two]
    linarith

/-- For exact representation (`ε = 0`), the `±1` and `{0, 1}` rational degrees coincide. -/
theorem signApproxRationalDegreeOn_zero_eq (D : Set (BitString n)) (f : BooleanFunction n) :
    signApproxRationalDegreeOn 0 D f = rationalDegreeOn D f := by
  simpa using signApproxRationalDegreeOn_two_mul_eq 0 D f

/-! ### Nondeterministic degree and `rdeg(f) = max(ndeg(f), ndeg(¬f))` -/

/-- The nondeterministic degree `ndeg(f)` of a partial Boolean function `f` on `D ⊆ {0, 1}ⁿ`:
the minimum degree of a real polynomial `p` such that for every `x ∈ D`,
`p(x) = 0 ↔ f(x) = false` (equivalently, `p(x) ≠ 0 ↔ f(x) = true`). -/
noncomputable def nondetDegreeOn (D : Set (BitString n)) (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x ∈ D, p x = 0 ↔ f x = false}

/-- The nondeterministic degree `ndeg(f)` of a total Boolean function. -/
noncomputable abbrev nondetDegree (f : BooleanFunction n) : ℕ :=
  nondetDegreeOn Set.univ f

/-- Witnessing `nondetDegreeOn D f ≤ d`. -/
theorem nondetDegreeOn_le_of_mem {D : Set (BitString n)} {f : BooleanFunction n}
    {p : BitString n → ℝ} {d : ℕ} (hp : p ∈ lowDegree ℝ (Fin n) d)
    (h : ∀ x ∈ D, p x = 0 ↔ f x = false) :
    nondetDegreeOn D f ≤ d :=
  Nat.sInf_le ⟨p, hp, h⟩

/-- Attainment of `nondetDegreeOn D f`. -/
theorem exists_mem_lowDegree_nondetDegreeOn (D : Set (BitString n)) (f : BooleanFunction n) :
    ∃ p ∈ lowDegree ℝ (Fin n) (nondetDegreeOn D f),
      ∀ x ∈ D, p x = 0 ↔ f x = false := by
  refine Nat.sInf_mem
    (s := {d : ℕ | ∃ p ∈ lowDegree ℝ (Fin n) d, ∀ x ∈ D, p x = 0 ↔ f x = false}) ?_
  refine ⟨n, fun x => bitVal ℝ (f x), ?_, fun x _ => ?_⟩
  · simpa [Fintype.card_fin] using mem_lowDegree_self (R := ℝ) (fun x : BitString n =>
      bitVal ℝ (f x))
  · cases hfx : f x <;> simp [hfx, bitVal]

/-- `nondetDegreeOn D f ≤ degree f`. -/
theorem nondetDegreeOn_le_degree (D : Set (BitString n)) (f : BooleanFunction n) :
    nondetDegreeOn D f ≤ degree f :=
  nondetDegreeOn_le_of_mem (mem_lowDegree_totalDegree _) fun x _ => by
    cases f x <;> simp [bitVal]

/-- `nondetDegreeOn D f ≤ n`. -/
theorem nondetDegreeOn_le_card (D : Set (BitString n)) (f : BooleanFunction n) :
    nondetDegreeOn D f ≤ n :=
  (nondetDegreeOn_le_degree D f).trans (degree_le_card f)

/-- Domain monotonicity of `nondetDegreeOn`. -/
theorem nondetDegreeOn_mono_domain {D₁ D₂ : Set (BitString n)} (hsub : D₁ ⊆ D₂)
    (f : BooleanFunction n) :
    nondetDegreeOn D₁ f ≤ nondetDegreeOn D₂ f := by
  obtain ⟨p, hp, h⟩ := exists_mem_lowDegree_nondetDegreeOn D₂ f
  exact nondetDegreeOn_le_of_mem hp fun x hx => h x (hsub hx)

/-- Congruence of `nondetDegreeOn` for functions agreeing on `D`. -/
theorem nondetDegreeOn_congr {D : Set (BitString n)} {f g : BooleanFunction n}
    (hfg : ∀ x ∈ D, f x = g x) :
    nondetDegreeOn D f = nondetDegreeOn D g := by
  refine congrArg sInf (Set.ext fun d => ?_)
  constructor <;> rintro ⟨p, hp, h⟩ <;> refine ⟨p, hp, fun x hx => ?_⟩
  · simpa [hfg x hx] using h x hx
  · simpa [hfg x hx] using h x hx

/-- **Characterization of exact rational degree**:
`rdeg_D(f) = max(ndeg_D(f), ndeg_D(¬f))`.
-/
theorem rationalDegreeOn_eq_max_nondetDegreeOn (D : Set (BitString n))
    (f : BooleanFunction n) :
    rationalDegreeOn D f = max (nondetDegreeOn D f) (nondetDegreeOn D fun x => !f x) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · set d := max (nondetDegreeOn D f) (nondetDegreeOn D fun x => !f x)
    obtain ⟨p₁, hp₁, h₁⟩ := exists_mem_lowDegree_nondetDegreeOn D f
    obtain ⟨p₀, hp₀, h₀⟩ := exists_mem_lowDegree_nondetDegreeOn D (fun x => !f x)
    have hp₁' : p₁ ∈ lowDegree ℝ (Fin n) d := lowDegree_mono (le_max_left _ _) hp₁
    have hp₀' : p₀ ∈ lowDegree ℝ (Fin n) d := lowDegree_mono (le_max_right _ _) hp₀
    refine rationalDegreeOn_le_of_mem hp₁' (Submodule.add_mem _ hp₁' hp₀') fun x hx => ?_
    cases hfx : f x with
    | false =>
      have hp1z : p₁ x = 0 := (h₁ x hx).mpr hfx
      have hp0nz : p₀ x ≠ 0 := mt (h₀ x hx).mp (by simp [hfx])
      refine ⟨by simp [hp1z, hp0nz], by simp [hp1z, bitVal]⟩
    | true =>
      have hp0z : p₀ x = 0 := (h₀ x hx).mpr (by simp [hfx])
      have hp1nz : p₁ x ≠ 0 := mt (h₁ x hx).mp (by simp [hfx])
      refine ⟨by simp [hp0z, hp1nz], ?_⟩
      simp [hp0z, bitVal, div_self hp1nz]
  · obtain ⟨p, hp, q, hq, h⟩ := exists_mem_lowDegree_rationalDegreeOn D f
    refine nondetDegreeOn_le_of_mem hp fun x hx => ?_
    obtain ⟨hqx, hdiv⟩ := h x hx
    rw [← div_eq_zero_iff.trans (or_iff_left hqx), hdiv]
    cases f x <;> simp [bitVal]
  · obtain ⟨p, hp, q, hq, h⟩ := exists_mem_lowDegree_rationalDegreeOn D f
    refine nondetDegreeOn_le_of_mem (Submodule.sub_mem _ hq hp) fun x hx => ?_
    obtain ⟨hqx, hdiv⟩ := h x hx
    have hsub : (q - p) x = 0 ↔ p x / q x = 1 := by
      simp only [Pi.sub_apply, sub_eq_zero, div_eq_one_iff_eq hqx, eq_comm]
    rw [hsub, hdiv]
    cases f x <;> simp [bitVal]

/-- For total Boolean functions, `rdeg(f) = max(ndeg(f), ndeg(¬f))`. -/
theorem rationalDegree_eq_max_nondetDegree (f : BooleanFunction n) :
    rationalDegree f = max (nondetDegree f) (nondetDegree fun x => !f x) :=
  rationalDegreeOn_eq_max_nondetDegreeOn Set.univ f

/-- Negating the output preserves approximate rational degree. -/
theorem approxRationalDegreeOn_not (ε : ℝ) (D : Set (BitString n)) (f : BooleanFunction n) :
    approxRationalDegreeOn ε D (fun x => !f x) = approxRationalDegreeOn ε D f := by
  refine congrArg sInf (Set.ext fun d => ⟨?_, ?_⟩)
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨q - p, Submodule.sub_mem _ hq hp, q, hq, fun x hx => ?_⟩
    obtain ⟨hqx, habs⟩ := h x hx
    refine ⟨hqx, ?_⟩
    have heq : (q - p) x / q x - bitVal ℝ (f x) = -(p x / q x - bitVal ℝ (!f x)) := by
      simp only [Pi.sub_apply, bitVal_not]
      field_simp [hqx]
      ring
    rwa [heq, abs_neg]
  · rintro ⟨p, hp, q, hq, h⟩
    refine ⟨q - p, Submodule.sub_mem _ hq hp, q, hq, fun x hx => ?_⟩
    obtain ⟨hqx, habs⟩ := h x hx
    refine ⟨hqx, ?_⟩
    have heq : (q - p) x / q x - bitVal ℝ (!f x) = -(p x / q x - bitVal ℝ (f x)) := by
      simp only [Pi.sub_apply, bitVal_not]
      field_simp [hqx]
      ring
    rwa [heq, abs_neg]

/-- Negating the output preserves exact rational degree. -/
theorem rationalDegree_not (f : BooleanFunction n) :
    rationalDegree (fun x => !f x) = rationalDegree f :=
  approxRationalDegreeOn_not 0 Set.univ f

/-- A constant Boolean function has nondeterministic degree `0`. -/
theorem nondetDegreeOn_const (D : Set (BitString n)) (b : Bool) :
    nondetDegreeOn D (fun _ => b) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  cases b with
  | false =>
    exact nondetDegreeOn_le_of_mem (const_mem_lowDegree 0 0) fun _ _ => by simp
  | true =>
    exact nondetDegreeOn_le_of_mem (const_mem_lowDegree 0 1) fun _ _ => by simp

/-- A constant Boolean function has rational degree `0`. -/
theorem rationalDegreeOn_const (D : Set (BitString n)) (b : Bool) :
    rationalDegreeOn D (fun _ => b) = 0 := by
  rw [rationalDegreeOn_eq_max_nondetDegreeOn, nondetDegreeOn_const, nondetDegreeOn_const,
    max_self]

/-- `ndeg(f) = 0` iff `f` is constant on `D` (for nonempty `D`, and in particular on `Set.univ`). -/
theorem nondetDegree_eq_zero_iff (f : BooleanFunction n) :
    nondetDegree f = 0 ↔ ∀ x y, f x = f y := by
  constructor
  · intro h0 x y
    obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_nondetDegreeOn Set.univ f
    change p ∈ lowDegree ℝ (Fin n) (nondetDegree f) at hp
    rw [h0] at hp
    have hconst : ∀ z, p z = p x := by
      have hspan : lowDegree ℝ (Fin n) 0 = Submodule.span ℝ {(1 : BitString n → ℝ)} := by
        rw [lowDegree]
        congr 1
        ext g
        simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.le_zero, Finset.card_eq_zero,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨S, rfl, rfl⟩; simp
        · rintro rfl; exact ⟨∅, rfl, by simp⟩
      rw [hspan, Submodule.mem_span_singleton] at hp
      obtain ⟨c, rfl⟩ := hp
      intro z; simp
    have hx := hpf x (Set.mem_univ x)
    have hy := hpf y (Set.mem_univ y)
    rw [hconst y] at hy
    cases hfx : f x <;> cases hfy : f y <;> simp_all
  · intro hconst
    rcases isEmpty_or_nonempty (BitString n) with hne | ⟨⟨x₀⟩⟩
    · exact Nat.eq_zero_of_le_zero (nondetDegreeOn_le_of_mem (const_mem_lowDegree 0 0)
        fun x _ => isEmptyElim x)
    · have : f = fun _ => f x₀ := funext fun x => hconst x x₀
      rw [this]
      exact nondetDegreeOn_const Set.univ (f x₀)

/-- `rdeg(f) = 0` iff `f` is constant. -/
theorem rationalDegree_eq_zero_iff (f : BooleanFunction n) :
    rationalDegree f = 0 ↔ ∀ x y, f x = f y := by
  rw [rationalDegree_eq_max_nondetDegree, Nat.max_eq_zero_iff, nondetDegree_eq_zero_iff,
    nondetDegree_eq_zero_iff]
  constructor
  · exact And.left
  · intro h; exact ⟨h, fun x y => by rw [h x y]⟩

/-! ### Certificate complexity upper bound (`rdeg(f) ≤ C(f)`) -/

/-- The indicator polynomial of a partial assignment agreeing with `y` on `S`:
`∏ i ∈ S, (if y i then xᵢ else 1 - xᵢ)`. -/
private def certIndicator (y : BitString n) (S : Finset (Fin n)) (x : BitString n) : ℝ :=
  ∏ i ∈ S, if y i then bitVal ℝ (x i) else 1 - bitVal ℝ (x i)

private theorem certIndicator_mem_lowDegree (y : BitString n) (S : Finset (Fin n)) :
    certIndicator y S ∈ lowDegree ℝ (Fin n) #S := by
  have h : certIndicator y S =
      ∏ i ∈ S, fun x : BitString n => if y i then bitVal ℝ (x i) else 1 - bitVal ℝ (x i) :=
    funext fun x => by simp [certIndicator, Finset.prod_apply]
  rw [h]
  simpa using prod_mem_lowDegree (R := ℝ) (ι := Fin n) (a := 1) S
    (f := fun i x => if y i then bitVal ℝ (x i) else 1 - bitVal ℝ (x i)) fun i _ => by
      split_ifs
      · exact bitVal_mem_lowDegree i
      · exact one_sub_mem_lowDegree (bitVal_mem_lowDegree i)

private theorem certIndicator_nonneg (y : BitString n) (S : Finset (Fin n)) (x : BitString n) :
    0 ≤ certIndicator y S x :=
  Finset.prod_nonneg fun i _ => by cases y i <;> cases x i <;> simp [bitVal]

private theorem certIndicator_self (y : BitString n) (S : Finset (Fin n)) :
    certIndicator y S y = 1 :=
  Finset.prod_eq_one fun i _ => by cases y i <;> simp [bitVal]

private theorem certIndicator_eq_zero_of_ne {y x : BitString n} {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ S) (hne : x i ≠ y i) :
    certIndicator y S x = 0 :=
  Finset.prod_eq_zero hi (by cases hy : y i <;> cases hx : x i <;> simp_all [bitVal])

/-- **Nondeterministic degree is at most 1-certificate complexity**: `ndeg(f) ≤ C₁(f)`. -/
theorem nondetDegree_le_certificateComplexityFor_true (f : BooleanFunction n) :
    nondetDegree f ≤ certificateComplexityFor f true := by
  classical
  let cert : BitString n → Finset (Fin n) := fun y =>
    (exists_isCertificate_card_eq f y).choose
  have hcert_is : ∀ y, IsCertificate f y (cert y) := fun y =>
    (exists_isCertificate_card_eq f y).choose_spec.1
  have hcert_card : ∀ y, #(cert y) = certificateComplexityAt f y := fun y =>
    (exists_isCertificate_card_eq f y).choose_spec.2
  let T : Finset (BitString n) := univ.filter fun y => f y = true
  let p : BitString n → ℝ := ∑ y ∈ T, certIndicator y (cert y)
  have hp_mem : p ∈ lowDegree ℝ (Fin n) (certificateComplexityFor f true) := by
    refine sum_mem_lowDegree T fun y hy => ?_
    have hfy : f y = true := (mem_filter.mp hy).2
    have hle : #(cert y) ≤ certificateComplexityFor f true :=
      (hcert_card y).le.trans (certificateComplexityAt_le_certificateComplexityFor hfy)
    exact lowDegree_mono hle (certIndicator_mem_lowDegree y (cert y))
  refine nondetDegreeOn_le_of_mem hp_mem fun x _ => ?_
  have hp_eval : p x = ∑ y ∈ T, certIndicator y (cert y) x := by
    simp [p, Finset.sum_apply]
  rw [hp_eval, Finset.sum_eq_zero_iff_of_nonneg fun y _ => certIndicator_nonneg y (cert y) x]
  constructor
  · intro hzero
    by_contra hx
    have hxt : f x = true := Bool.eq_true_of_not_eq_false hx
    have hmem : x ∈ T := mem_filter.mpr ⟨mem_univ x, hxt⟩
    have h1 := hzero x hmem
    rw [certIndicator_self] at h1
    exact one_ne_zero h1
  · intro hxf y hy
    have hyt : f y = true := (mem_filter.mp hy).2
    by_contra hnz
    have hagree : ∀ i ∈ cert y, x i = y i := by
      intro i hi
      by_contra hne
      exact hnz (certIndicator_eq_zero_of_ne hi hne)
    have hfx_eq := hcert_is y x hagree
    rw [hxf, hyt] at hfx_eq
    exact Bool.false_ne_true hfx_eq

/-- **De Wolf's upper bound**: exact rational degree is at most certificate complexity,
`rdeg(f) ≤ C(f)`. -/
theorem rationalDegree_le_certificateComplexity (f : BooleanFunction n) :
    rationalDegree f ≤ certificateComplexity f := by
  rw [rationalDegree_eq_max_nondetDegree]
  refine max_le ?_ ?_
  · exact (nondetDegree_le_certificateComplexityFor_true f).trans
      (certificateComplexityFor_le_certificateComplexity f true)
  · have h := nondetDegree_le_certificateComplexityFor_true (fun x => !f x)
    rw [certificateComplexityFor_not] at h
    exact h.trans (certificateComplexityFor_le_certificateComplexity f false)

/-! ### Restriction monotonicity and input-negation invariance -/

/-- Composing with a map `φ : BitString m → BitString n` whose output bits have degree at most `1`
(such as restrictions, input bit negations, or coordinate permutations) does not increase
`approxRationalDegreeOn`. -/
theorem approxRationalDegreeOn_comp_le {ε : ℝ} (hε : 0 ≤ ε)
    {φ : BitString m → BitString n}
    (hφ : ∀ i, (fun y => bitVal ℝ (φ y i)) ∈ lowDegree ℝ (Fin m) 1)
    {D : Set (BitString n)} {E : Set (BitString m)} (hED : ∀ y ∈ E, φ y ∈ D)
    (f : BooleanFunction n) :
    approxRationalDegreeOn ε E (f ∘ φ) ≤ approxRationalDegreeOn ε D f := by
  obtain ⟨p, hp, q, hq, h⟩ := exists_mem_lowDegree_approxRationalDegreeOn hε D f
  exact approxRationalDegreeOn_le_of_mem (comp_mem_lowDegree hφ hp) (comp_mem_lowDegree hφ hq)
    fun y hy => h (φ y) (hED y hy)

/-- Composing with a degree-1 bit map does not increase `nondetDegreeOn`. -/
theorem nondetDegreeOn_comp_le {φ : BitString m → BitString n}
    (hφ : ∀ i, (fun y => bitVal ℝ (φ y i)) ∈ lowDegree ℝ (Fin m) 1)
    {D : Set (BitString n)} {E : Set (BitString m)} (hED : ∀ y ∈ E, φ y ∈ D)
    (f : BooleanFunction n) :
    nondetDegreeOn E (f ∘ φ) ≤ nondetDegreeOn D f := by
  obtain ⟨p, hp, h⟩ := exists_mem_lowDegree_nondetDegreeOn D f
  exact nondetDegreeOn_le_of_mem (comp_mem_lowDegree hφ hp) fun y hy => h (φ y) (hED y hy)

/-- Composing with a degree-1 bit map does not increase `degree`. -/
theorem degree_comp_le {φ : BitString m → BitString n}
    (hφ : ∀ i, (fun y => bitVal ℝ (φ y i)) ∈ lowDegree ℝ (Fin m) 1)
    (f : BooleanFunction n) :
    degree (f ∘ φ) ≤ degree f :=
  degree_le_iff_mem_lowDegree.mpr (comp_mem_lowDegree hφ (mem_lowDegree_totalDegree _))

/-- Flipping the bits of `x` specified by a mask `a : BitString n`:
`(flipBits a x) i = x i ^^ a i`. -/
def flipBits (a x : BitString n) : BitString n :=
  fun i => xor (x i) (a i)

/-- Coordinate evaluation of `flipBits`. -/
theorem flipBits_apply (a x : BitString n) (i : Fin n) :
    flipBits a x i = xor (x i) (a i) := by rfl

/-- `flipBits a` is an involution. -/
theorem flipBits_involutive (a : BitString n) : Function.Involutive (flipBits a) := by
  intro x
  funext i
  simp only [flipBits]
  cases x i <;> cases a i <;> rfl

/-- Each output bit of `flipBits a` has degree at most `1`. -/
theorem bitVal_flipBits_mem_lowDegree (a : BitString n) (i : Fin n) :
    (fun x => bitVal ℝ (flipBits a x i)) ∈ lowDegree ℝ (Fin n) 1 := by
  cases hai : a i with
  | false =>
    convert bitVal_mem_lowDegree (R := ℝ) i using 1
    funext x; simp [flipBits, hai]
  | true =>
    convert one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) i) using 1
    funext x; simp [flipBits, hai, bitVal_not]

/-- Input-negation invariance for nondeterministic degree:
negating any subset of input coordinates preserves `ndeg(f)`. -/
theorem nondetDegree_comp_flipBits (a : BitString n) (f : BooleanFunction n) :
    nondetDegree (f ∘ flipBits a) = nondetDegree f := by
  refine le_antisymm ?_ ?_
  · exact nondetDegreeOn_comp_le (bitVal_flipBits_mem_lowDegree a) (fun _ _ => trivial) f
  · have h := nondetDegreeOn_comp_le (bitVal_flipBits_mem_lowDegree a)
      (D := Set.univ) (E := Set.univ) (fun _ _ => trivial) (f ∘ flipBits a)
    have hcomp : (f ∘ flipBits a) ∘ flipBits a = f := by
      funext x; exact congrArg f (flipBits_involutive a x)
    rwa [hcomp] at h

/-- Input-negation invariance for approximate rational degree:
negating any subset of input coordinates preserves `rdeg_ε(f)`. -/
theorem approxRationalDegree_comp_flipBits {ε : ℝ} (hε : 0 ≤ ε) (a : BitString n)
    (f : BooleanFunction n) :
    approxRationalDegree ε (f ∘ flipBits a) = approxRationalDegree ε f := by
  refine le_antisymm ?_ ?_
  · exact approxRationalDegreeOn_comp_le hε (bitVal_flipBits_mem_lowDegree a)
      (fun _ _ => trivial) f
  · have h := approxRationalDegreeOn_comp_le hε (bitVal_flipBits_mem_lowDegree a)
      (D := Set.univ) (E := Set.univ) (fun _ _ => trivial) (f ∘ flipBits a)
    have hcomp : (f ∘ flipBits a) ∘ flipBits a = f := by
      funext x; exact congrArg f (flipBits_involutive a x)
    rwa [hcomp] at h

/-- Input-negation invariance for exact rational degree:
negating any subset of input coordinates preserves `rdeg(f)`. -/
theorem rationalDegree_comp_flipBits (a : BitString n) (f : BooleanFunction n) :
    rationalDegree (f ∘ flipBits a) = rationalDegree f :=
  approxRationalDegree_comp_flipBits le_rfl a f

/-- Input-negation invariance for `degree`. -/
theorem degree_comp_flipBits (a : BitString n) (f : BooleanFunction n) :
    degree (f ∘ flipBits a) = degree f := by
  refine le_antisymm (degree_comp_le (bitVal_flipBits_mem_lowDegree a) f) ?_
  have h := degree_comp_le (bitVal_flipBits_mem_lowDegree a) (f ∘ flipBits a)
  have hcomp : (f ∘ flipBits a) ∘ flipBits a = f := by
    funext x; exact congrArg f (flipBits_involutive a x)
  rwa [hcomp] at h

/-- Coordinate-reindexing invariance for `nondetDegree`. -/
theorem nondetDegree_comp_equiv (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    nondetDegree (fun y : BitString m => f (y ∘ e.symm)) = nondetDegree f := by
  have hφ₁ : ∀ i, (fun y : BitString m => bitVal ℝ ((y ∘ e.symm) i)) ∈ lowDegree ℝ (Fin m) 1 :=
    fun i => bitVal_mem_lowDegree (e.symm i)
  have hφ₂ : ∀ j, (fun x : BitString n => bitVal ℝ ((x ∘ e) j)) ∈ lowDegree ℝ (Fin n) 1 :=
    fun j => bitVal_mem_lowDegree (e j)
  refine le_antisymm ?_ ?_
  · exact nondetDegreeOn_comp_le hφ₁ (fun _ _ => trivial) f
  · have h := nondetDegreeOn_comp_le hφ₂ (D := Set.univ) (E := Set.univ) (fun _ _ => trivial)
      (fun y : BitString m => f (y ∘ e.symm))
    convert h using 2
    funext x
    simp [Function.comp_def]

/-- Coordinate-reindexing invariance for `rationalDegree`. -/
theorem rationalDegree_comp_equiv (e : Fin m ≃ Fin n) (f : BooleanFunction n) :
    rationalDegree (fun y : BitString m => f (y ∘ e.symm)) = rationalDegree f := by
  rw [rationalDegree_eq_max_nondetDegree, rationalDegree_eq_max_nondetDegree,
    nondetDegree_comp_equiv e f, nondetDegree_comp_equiv e (fun x => !f x)]

/-! ### Avoidance Lemma -/

/-- Avoidance lemma: over an infinite field `𝕜`, given a finite family of
functions `f : ι → X → 𝕜` and a finite set `D : Finset X` such that at every `x ∈ D` at least
one `f i x` is nonzero, there exist scalars `c : ι → 𝕜` whose linear combination
`∑ i, c i * f i x` is nonzero at every `x ∈ D`. -/
theorem exists_linearCombination_ne_zero {𝕜 : Type*} [Field 𝕜] [Infinite 𝕜]
    {ι X : Type*} [Fintype ι] (D : Finset X) (f : ι → X → 𝕜)
    (h : ∀ x ∈ D, ∃ i, f i x ≠ 0) :
    ∃ c : ι → 𝕜, ∀ x ∈ D, ∑ i, c i * f i x ≠ 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x₀ D hx₀ ih =>
    obtain ⟨c, hc⟩ := ih fun x hx => h x (mem_insert_of_mem hx)
    obtain ⟨i₀, hi₀⟩ := h x₀ (mem_insert_self x₀ D)
    let bad : Finset 𝕜 :=
      insert (-(∑ i, c i * f i x₀) / f i₀ x₀)
        (D.image fun x => -(∑ i, c i * f i x) / f i₀ x)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
    refine ⟨fun i => c i + (if i = i₀ then t else 0), fun x hx => ?_⟩
    have hsum : ∑ i, (c i + if i = i₀ then t else 0) * f i x =
        (∑ i, c i * f i x) + t * f i₀ x := by
      simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    rw [hsum]
    rcases mem_insert.mp hx with hx_eq | hxD
    · rw [hx_eq]
      intro hzero
      apply ht
      have h1 : t * f i₀ x₀ = -(∑ i, c i * f i x₀) := eq_neg_of_add_eq_zero_right hzero
      have hteq : t = -(∑ i, c i * f i x₀) / f i₀ x₀ := (eq_div_iff hi₀).mpr h1
      rw [hteq]
      exact mem_insert_self _ _
    · intro hzero
      have hcx : ∑ i, c i * f i x ≠ 0 := hc x hxD
      have hfx : f i₀ x ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hzero
        exact hcx hzero
      apply ht
      have h1 : t * f i₀ x = -(∑ i, c i * f i x) := eq_neg_of_add_eq_zero_right hzero
      have hteq : t = -(∑ i, c i * f i x) / f i₀ x := (eq_div_iff hfx).mpr h1
      rw [hteq]
      exact mem_insert_of_mem (mem_image.mpr ⟨x, hxD, rfl⟩)

/-! ### Disjoint binary conjunction and disjunction (`f ∧ g`, `f ∨ g`) -/

/-- Left prefix of a bitstring of length `m + n`. -/
def leftBits {m n : ℕ} (x : BitString (m + n)) : BitString m :=
  fun i => x (Fin.castAdd n i)

/-- Right suffix of a bitstring of length `m + n`. -/
def rightBits {m n : ℕ} (x : BitString (m + n)) : BitString n :=
  fun j => x (Fin.natAdd m j)

/-- Concatenate `y : BitString m` and `z : BitString n` into `BitString (m + n)`. -/
def appendBits {m n : ℕ} (y : BitString m) (z : BitString n) : BitString (m + n) :=
  Fin.append y z

/-- Coordinate evaluation of `leftBits`. -/
theorem leftBits_apply {m n : ℕ} (x : BitString (m + n)) (i : Fin m) :
    leftBits x i = x (Fin.castAdd n i) := by rfl

/-- Coordinate evaluation of `rightBits`. -/
theorem rightBits_apply {m n : ℕ} (x : BitString (m + n)) (j : Fin n) :
    rightBits x j = x (Fin.natAdd m j) := by rfl

/-- Left-block coordinate evaluation of `appendBits`. -/
theorem appendBits_castAdd {m n : ℕ} (y : BitString m) (z : BitString n) (i : Fin m) :
    appendBits y z (Fin.castAdd n i) = y i :=
  Fin.append_left y z i

/-- Right-block coordinate evaluation of `appendBits`. -/
theorem appendBits_natAdd {m n : ℕ} (y : BitString m) (z : BitString n) (j : Fin n) :
    appendBits y z (Fin.natAdd m j) = z j :=
  Fin.append_right y z j

/-- Left projection of `appendBits` recovers the first string. -/
@[simp] theorem leftBits_appendBits {m n : ℕ} (y : BitString m) (z : BitString n) :
    leftBits (appendBits y z) = y := by
  funext i; exact Fin.append_left y z i

/-- Right projection of `appendBits` recovers the second string. -/
@[simp] theorem rightBits_appendBits {m n : ℕ} (y : BitString m) (z : BitString n) :
    rightBits (appendBits y z) = z := by
  funext j; exact Fin.append_right y z j

/-- Disjoint conjunction `f ∧ g` on `m + n` variables. -/
def andDisj {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) : BooleanFunction (m + n) :=
  fun x => f (leftBits x) && g (rightBits x)

/-- Disjoint disjunction `f ∨ g` on `m + n` variables. -/
def orDisj {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) : BooleanFunction (m + n) :=
  fun x => f (leftBits x) || g (rightBits x)

/-- De Morgan's law: `!(f ∧ g) = (!f) ∨ (!g)`. -/
theorem not_andDisj {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    (fun x => !andDisj f g x) = orDisj (fun y => !f y) (fun z => !g z) := by
  funext x; simp [andDisj, orDisj]

/-- De Morgan's law: `!(f ∨ g) = (!f) ∧ (!g)`. -/
theorem not_orDisj {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    (fun x => !orDisj f g x) = andDisj (fun y => !f y) (fun z => !g z) := by
  funext x; simp [andDisj, orDisj]

/-- Every polynomial `p ∈ lowDegree ℝ (Fin (m + n)) D` decomposes in the monomial basis of the
left `m` bits as `p(appendBits y z) = ∑ S, monomial ℝ S y * q S z`, where `q S` has degree at
most `D - #S` (and vanishes for `#S > D`). -/
private theorem exists_append_decomposition {m n D : ℕ}
    {p : BitString (m + n) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (m + n)) D) :
    ∃ q : Finset (Fin m) → BitString n → ℝ,
      (∀ S, #S ≤ D → q S ∈ lowDegree ℝ (Fin n) (D - #S)) ∧
      (∀ S, D < #S → q S = 0) ∧
      ∀ y z, p (appendBits y z) = ∑ S : Finset (Fin m), monomial ℝ S y * q S z := by
  classical
  induction hp using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨U, hU, rfl⟩ := hh
    have hUD : #U ≤ D := hU
    let S₀ : Finset (Fin m) := univ.filter fun i => Fin.castAdd n i ∈ U
    let T₀ : Finset (Fin n) := univ.filter fun j => Fin.natAdd m j ∈ U
    have hcard_eq : #S₀ + #T₀ = #U := by
      let eL : Fin m ↪ Fin (m + n) := ⟨Fin.castAdd n, Fin.castAdd_injective m n⟩
      let eR : Fin n ↪ Fin (m + n) := ⟨Fin.natAdd m, Fin.natAdd_injective n m⟩
      have hdisj : Disjoint (S₀.map eL) (T₀.map eR) := by
        rw [Finset.disjoint_left]
        intro idx h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨j, _, hEq⟩ := Finset.mem_map.mp h2
        have hval := congrArg Fin.val hEq
        simp only [eL, eR, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      have hunion : S₀.map eL ∪ T₀.map eR = U := by
        ext idx
        simp only [Finset.mem_union, Finset.mem_map, S₀, T₀, mem_filter, mem_univ, true_and,
          eL, eR, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
        · intro hidx
          refine Fin.addCases (fun i h => Or.inl ⟨i, h, rfl⟩)
            (fun j h => Or.inr ⟨j, h, rfl⟩) idx hidx
      rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    refine ⟨fun S => if S = S₀ then monomial ℝ T₀ else 0, ?_, ?_, ?_⟩
    · intro S hS
      dsimp only
      split_ifs with hEq
      · subst hEq; exact monomial_mem_lowDegree (by omega)
      · exact Submodule.zero_mem _
    · intro S hS
      dsimp only
      split_ifs with hEq
      · subst hEq; omega
      · rfl
    · intro y z
      rw [Finset.sum_eq_single S₀]
      · simp only [↓reduceIte, monomial_apply]
        have hiff : (∀ idx ∈ U, appendBits y z idx = true) ↔
            (∀ i ∈ S₀, y i = true) ∧ (∀ j ∈ T₀, z j = true) := by
          constructor
          · intro hall
            refine ⟨fun i hi => ?_, fun j hj => ?_⟩
            · simpa [appendBits] using hall _ (mem_filter.mp hi).2
            · simpa [appendBits] using hall _ (mem_filter.mp hj).2
          · rintro ⟨hy, hz⟩ idx hidx
            revert hidx
            refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) idx
            · simpa [appendBits] using hy i (mem_filter.mpr ⟨mem_univ _, hi⟩)
            · simpa [appendBits] using hz j (mem_filter.mpr ⟨mem_univ _, hj⟩)
        by_cases h1 : ∀ i ∈ S₀, y i = true <;> by_cases h2 : ∀ j ∈ T₀, z j = true
        · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, mul_one]
        · rw [ite_eq_right (fun h => h2 (hiff.mp h).2), ite_eq_right h2, mul_zero]
        · rw [ite_eq_right (fun h => h1 (hiff.mp h).1), ite_eq_right h1, zero_mul]
        · rw [ite_eq_right (fun h => h1 (hiff.mp h).1), ite_eq_right h1, zero_mul]
      · intro S _ hne; simp [hne]
      · intro h; exact absurd (mem_univ S₀) h
  | zero =>
    refine ⟨fun _ => 0, fun _ _ => Submodule.zero_mem _, fun _ _ => rfl, fun _ _ => by simp⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁_mem, hq₁_zero, hq₁_eq⟩ := ih₁
    obtain ⟨q₂, hq₂_mem, hq₂_zero, hq₂_eq⟩ := ih₂
    refine ⟨fun S => q₁ S + q₂ S,
      fun S hS => Submodule.add_mem _ (hq₁_mem S hS) (hq₂_mem S hS),
      fun S hS => by simp [hq₁_zero S hS, hq₂_zero S hS],
      fun y z => by simp [Pi.add_apply, hq₁_eq, hq₂_eq, mul_add, Finset.sum_add_distrib]⟩
  | smul c f₁ _ ih₁ =>
    obtain ⟨q₁, hq₁_mem, hq₁_zero, hq₁_eq⟩ := ih₁
    refine ⟨fun S => c • q₁ S,
      fun S hS => Submodule.smul_mem _ c (hq₁_mem S hS),
      fun S hS => by simp [hq₁_zero S hS],
      fun y z => by
        simp only [Pi.smul_apply, smul_eq_mul, hq₁_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring⟩

/-- ndeg_and`): for any two non-constant Boolean functions `f` and `g`
on disjoint inputs, `ndeg(f ∧ g) = ndeg(f) + ndeg(g)`. -/
theorem nondetDegree_andDisj {m n : ℕ} {f : BooleanFunction m} {g : BooleanFunction n}
    (hf_true : ∃ y, f y = true) (hg_true : ∃ z, g z = true) :
    nondetDegree (andDisj f g) = nondetDegree f + nondetDegree g := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨pf, hpf, hf_spec⟩ := exists_mem_lowDegree_nondetDegreeOn Set.univ f
    obtain ⟨pg, hpg, hg_spec⟩ := exists_mem_lowDegree_nondetDegreeOn Set.univ g
    have hpf' : (fun x : BitString (m + n) => pf (leftBits x)) ∈
        lowDegree ℝ (Fin (m + n)) (nondetDegree f) :=
      comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (Fin.castAdd n i)) hpf
    have hpg' : (fun x : BitString (m + n) => pg (rightBits x)) ∈
        lowDegree ℝ (Fin (m + n)) (nondetDegree g) :=
      comp_mem_lowDegree (fun j => bitVal_mem_lowDegree (Fin.natAdd m j)) hpg
    refine nondetDegreeOn_le_of_mem (mul_mem_lowDegree hpf' hpg') fun x _ => ?_
    simp only [Pi.mul_apply, mul_eq_zero, hf_spec _ (Set.mem_univ _), hg_spec _ (Set.mem_univ _),
      andDisj, Bool.and_eq_false_iff]
  · obtain ⟨y₀, hy₀⟩ := hf_true
    obtain ⟨z₀, hz₀⟩ := hg_true
    set d₁ := nondetDegree f
    obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_nondetDegreeOn Set.univ (andDisj f g)
    set D := nondetDegree (andDisj f g)
    obtain ⟨q, hq_mem, hq_zero, hq_eq⟩ := exists_append_decomposition hp
    -- First show `d₁ ≤ D` by restricting the right block to `z₀`
    have hd1_le : d₁ ≤ D := by
      let φ : BitString m → BitString (m + n) := fun y => appendBits y z₀
      have hφ : ∀ idx, (fun y => bitVal ℝ (φ y idx)) ∈ lowDegree ℝ (Fin m) 1 := by
        intro idx
        refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
        · convert bitVal_mem_lowDegree (R := ℝ) i using 1
          funext y; simp [φ, appendBits]
        · convert const_mem_lowDegree (R := ℝ) (ι := Fin m) 1 (bitVal ℝ (z₀ j)) using 1
          funext y; simp [φ, appendBits]
      have hcomp : andDisj f g ∘ φ = f := by
        funext y; simp [φ, andDisj, hz₀]
      have hle := nondetDegreeOn_comp_le hφ (D := Set.univ) (E := Set.univ)
        (fun _ _ => trivial) (andDisj f g)
      rwa [hcomp] at hle
    have hq_false : ∀ z, g z = false → ∀ S, q S z = 0 := by
      intro z hz
      have hlin : ∑ S : Finset (Fin m), q S z • monomial ℝ S = 0 := by
        funext y
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have h0 : p (appendBits y z) = 0 :=
          (hpf _ (Set.mem_univ _)).mpr (by simp [andDisj, hz])
        rw [← h0, hq_eq]
        exact Finset.sum_congr rfl fun S _ => mul_comm _ _
      exact Fintype.linearIndependent_iff.mp
        (linearIndependent_monomial (K := ℝ) (ι := Fin m)) (fun S => q S z) hlin
    let bigS : Finset (Finset (Fin m)) := univ.filter fun S => d₁ ≤ #S
    let Ztrue : Finset (BitString n) := univ.filter fun z => g z = true
    have hnz : ∀ z ∈ Ztrue, ∃ S : bigS, q S.1 z ≠ 0 := by
      intro z hz
      have hzt : g z = true := (mem_filter.mp hz).2
      by_contra hall
      push Not at hall
      have hd1_pos : 0 < d₁ := by
        by_contra h0
        have hp0 : p (appendBits y₀ z) = 0 := by
          rw [hq_eq]
          refine Finset.sum_eq_zero fun S _ => ?_
          have hSm : S ∈ bigS := mem_filter.mpr ⟨mem_univ S, by omega⟩
          rw [hall ⟨S, hSm⟩, mul_zero]
        have hcf := (hpf _ (Set.mem_univ _)).mp hp0
        simp [andDisj, hy₀, hzt] at hcf
      have hpz_mem : (fun y => p (appendBits y z)) ∈ lowDegree ℝ (Fin m) (d₁ - 1) := by
        have hfun : (fun y => p (appendBits y z)) =
            ∑ S ∈ univ.filter (fun S : Finset (Fin m) => #S < d₁),
              q S z • monomial ℝ S := by
          funext y
          rw [hq_eq, Finset.sum_apply,
            ← Finset.sum_subset (Finset.filter_subset (fun S : Finset (Fin m) => #S < d₁) univ)]
          · exact Finset.sum_congr rfl fun S _ => by simp [mul_comm]
          · intro S _ hSnot
            have hge : d₁ ≤ #S := by
              simp only [mem_filter, mem_univ, true_and, not_lt] at hSnot
              exact hSnot
            simp [hall ⟨S, mem_filter.mpr ⟨mem_univ S, hge⟩⟩]
        rw [hfun]
        refine sum_mem_lowDegree _ fun S hS => Submodule.smul_mem _ _ ?_
        have hlt : #S < d₁ := (mem_filter.mp hS).2
        exact monomial_mem_lowDegree (by omega)
      have hpz_ndeg : d₁ ≤ d₁ - 1 := by
        refine nondetDegreeOn_le_of_mem hpz_mem fun y _ => ?_
        rw [hpf _ (Set.mem_univ _)]
        simp [andDisj, hzt]
      omega
    obtain ⟨c, hc⟩ := exists_linearCombination_ne_zero Ztrue (fun (S : bigS) => q S.1) hnz
    let Q : BitString n → ℝ := ∑ S : bigS, c S • q S.1
    have hQ_mem : Q ∈ lowDegree ℝ (Fin n) (D - d₁) := by
      refine sum_mem_lowDegree univ fun S _ => Submodule.smul_mem _ _ ?_
      have hge : d₁ ≤ #S.1 := (mem_filter.mp S.2).2
      have hDeq : D = nondetDegreeOn Set.univ (andDisj f g) := rfl
      by_cases hle : #S.1 ≤ D
      · exact lowDegree_mono (by omega) (hq_mem S.1 (hDeq ▸ hle))
      · rw [hq_zero S.1 (by omega)]
        exact Submodule.zero_mem _
    have hQ_ndeg : nondetDegree g ≤ D - d₁ := by
      refine nondetDegreeOn_le_of_mem hQ_mem fun z _ => ?_
      simp only [Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      cases hgz : g z with
      | false => simp [hq_false z hgz]
      | true =>
        simp only [Bool.true_eq_false, iff_false]
        exact hc z (mem_filter.mpr ⟨mem_univ z, hgz⟩)
    omega

/-- ndeg_or`): for any two Boolean functions `f` and `g` on disjoint
inputs (each achieving `false`), `ndeg(f ∨ g) = max(ndeg(f), ndeg(g))`. -/
theorem nondetDegree_orDisj {m n : ℕ} {f : BooleanFunction m} {g : BooleanFunction n}
    (hf_false : ∃ y, f y = false) (hg_false : ∃ z, g z = false) :
    nondetDegree (orDisj f g) = max (nondetDegree f) (nondetDegree g) := by
  classical
  refine le_antisymm ?_ (max_le ?_ ?_)
  · obtain ⟨pf, hpf, hf_spec⟩ := exists_mem_lowDegree_nondetDegreeOn Set.univ f
    obtain ⟨pg, hpg, hg_spec⟩ := exists_mem_lowDegree_nondetDegreeOn Set.univ g
    let Xtrue : Finset (BitString (m + n)) := univ.filter fun x => orDisj f g x = true
    let fam : Fin 2 → BitString (m + n) → ℝ := fun j x =>
      if j = 0 then pf (leftBits x) else pg (rightBits x)
    have hnz : ∀ x ∈ Xtrue, ∃ j : Fin 2, fam j x ≠ 0 := by
      intro x hx
      have hxt : orDisj f g x = true := (mem_filter.mp hx).2
      rcases Bool.or_eq_true_iff.mp hxt with h1 | h2
      · exact ⟨0, by simpa [fam] using mt (hf_spec _ (Set.mem_univ _)).mp (by simp [h1])⟩
      · exact ⟨1, by simpa [fam] using mt (hg_spec _ (Set.mem_univ _)).mp (by simp [h2])⟩
    obtain ⟨c, hc⟩ := exists_linearCombination_ne_zero Xtrue fam hnz
    let P : BitString (m + n) → ℝ := ∑ j : Fin 2, c j • fam j
    have hP_mem : P ∈ lowDegree ℝ (Fin (m + n)) (max (nondetDegree f) (nondetDegree g)) := by
      refine sum_mem_lowDegree univ fun j _ => Submodule.smul_mem _ _ ?_
      fin_cases j
      · exact lowDegree_mono (le_max_left _ _)
          (comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (Fin.castAdd n i)) hpf)
      · exact lowDegree_mono (le_max_right _ _)
          (comp_mem_lowDegree (fun i => bitVal_mem_lowDegree (Fin.natAdd m i)) hpg)
    refine nondetDegreeOn_le_of_mem hP_mem fun x _ => ?_
    simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    cases hfx : orDisj f g x with
    | false =>
      have ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hfx
      have h0 : ∑ j : Fin 2, c j * fam j x = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        fin_cases j
        · simp [fam, (hf_spec _ (Set.mem_univ _)).mpr h1]
        · simp [fam, (hg_spec _ (Set.mem_univ _)).mpr h2]
      simp [h0]
    | true =>
      simp only [Bool.true_eq_false, iff_false]
      exact hc x (mem_filter.mpr ⟨mem_univ x, hfx⟩)
  · obtain ⟨z₀, hz₀⟩ := hg_false
    let φ : BitString m → BitString (m + n) := fun y => appendBits y z₀
    have hφ : ∀ idx, (fun y => bitVal ℝ (φ y idx)) ∈ lowDegree ℝ (Fin m) 1 := by
      intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · convert bitVal_mem_lowDegree (R := ℝ) i using 1; funext y; simp [φ, appendBits]
      · convert const_mem_lowDegree (R := ℝ) (ι := Fin m) 1 (bitVal ℝ (z₀ j)) using 1
        funext y; simp [φ, appendBits]
    have hcomp : orDisj f g ∘ φ = f := by funext y; simp [φ, orDisj, hz₀]
    have hle := nondetDegreeOn_comp_le hφ (D := Set.univ) (E := Set.univ)
      (fun _ _ => trivial) (orDisj f g)
    rwa [hcomp] at hle
  · obtain ⟨y₀, hy₀⟩ := hf_false
    let φ : BitString n → BitString (m + n) := fun z => appendBits y₀ z
    have hφ : ∀ idx, (fun z => bitVal ℝ (φ z idx)) ∈ lowDegree ℝ (Fin n) 1 := by
      intro idx
      refine Fin.addCases (fun i => ?_) (fun j => ?_) idx
      · convert const_mem_lowDegree (R := ℝ) (ι := Fin n) 1 (bitVal ℝ (y₀ i)) using 1
        funext z; simp [φ, appendBits]
      · convert bitVal_mem_lowDegree (R := ℝ) j using 1; funext z; simp [φ, appendBits]
    have hcomp : orDisj f g ∘ φ = g := by funext z; simp [φ, orDisj, hy₀]
    have hle := nondetDegreeOn_comp_le hφ (D := Set.univ) (E := Set.univ)
      (fun _ _ => trivial) (orDisj f g)
    rwa [hcomp] at hle

/-- rdeg_and_composition`, part 1): for non-constant `f` and `g` on
disjoint inputs, `rdeg(f ∧ g) = max(ndeg(f) + ndeg(g), max(ndeg(¬f), ndeg(¬g)))`. -/
theorem rationalDegree_andDisj {m n : ℕ} {f : BooleanFunction m} {g : BooleanFunction n}
    (hf_true : ∃ y, f y = true) (hg_true : ∃ z, g z = true) :
    rationalDegree (andDisj f g) =
      max (nondetDegree f + nondetDegree g)
        (max (nondetDegree fun y => !f y) (nondetDegree fun z => !g z)) := by
  rw [rationalDegree_eq_max_nondetDegree, nondetDegree_andDisj hf_true hg_true, not_andDisj,
    nondetDegree_orDisj (by obtain ⟨y, hy⟩ := hf_true; exact ⟨y, by simp [hy]⟩)
      (by obtain ⟨z, hz⟩ := hg_true; exact ⟨z, by simp [hz]⟩)]

/-- rdeg_and_composition`, part 2): for non-constant `f` and `g` on
disjoint inputs, `rdeg(f ∨ g) = max(ndeg(¬f) + ndeg(¬g), max(ndeg(f), ndeg(g)))`. -/
theorem rationalDegree_orDisj {m n : ℕ} {f : BooleanFunction m} {g : BooleanFunction n}
    (hf_false : ∃ y, f y = false) (hg_false : ∃ z, g z = false) :
    rationalDegree (orDisj f g) =
      max (nondetDegree (fun y => !f y) + nondetDegree (fun z => !g z))
        (max (nondetDegree f) (nondetDegree g)) := by
  rw [rationalDegree_eq_max_nondetDegree, nondetDegree_orDisj hf_false hg_false, not_orDisj,
    nondetDegree_andDisj (by obtain ⟨y, hy⟩ := hf_false; exact ⟨y, by simp [hy]⟩)
      (by obtain ⟨z, hz⟩ := hg_false; exact ⟨z, by simp [hz]⟩), max_comm]

/-! ### Iterated block composition (`AND_n ∘ g`, `OR_n ∘ g`) -/

/-- Reindex a bitstring of length `n * m` into `n` blocks of length `m`. -/
def splitBlocks {n m : ℕ} (x : BitString (n * m)) (j : Fin n) : BitString m :=
  fun k => x (finProdFinEquiv (j, k))

/-- Concatenate `n` blocks of length `m` into a bitstring of length `n * m`. -/
def joinBlocks {n m : ℕ} (xs : Fin n → BitString m) : BitString (n * m) :=
  fun idx => xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Coordinate evaluation of `splitBlocks`. -/
theorem splitBlocks_apply {n m : ℕ} (x : BitString (n * m)) (j : Fin n) (k : Fin m) :
    splitBlocks x j k = x (finProdFinEquiv (j, k)) := by rfl

/-- Splitting after joining recovers the block family. -/
@[simp] theorem splitBlocks_joinBlocks {n m : ℕ} (xs : Fin n → BitString m) :
    splitBlocks (joinBlocks xs) = xs := by
  funext j k
  simp [splitBlocks, joinBlocks]

/-- Joining after splitting recovers the original bitstring. -/
@[simp] theorem joinBlocks_splitBlocks {n m : ℕ} (x : BitString (n * m)) :
    joinBlocks (splitBlocks x) = x := by
  funext idx
  simp only [splitBlocks, joinBlocks]
  exact congrArg x (finProdFinEquiv.apply_symm_apply idx)

/-- The composed function `AND_n ∘ g` on `n * m` bits: true iff `g` is true on all `n` blocks. -/
def andComp (n : ℕ) {m : ℕ} (g : BooleanFunction m) : BooleanFunction (n * m) :=
  fun x => threshold n n (fun j => g (splitBlocks x j))

/-- The composed function `OR_n ∘ g` on `n * m` bits: true iff `g` is true on at least one
of the `n` blocks. -/
def orComp (n : ℕ) {m : ℕ} (g : BooleanFunction m) : BooleanFunction (n * m) :=
  fun x => threshold n 1 (fun j => g (splitBlocks x j))

/-- Characterization of inputs where `AND_n ∘ g` evaluates to `true`. -/
theorem andComp_eq_true_iff {n m : ℕ} (g : BooleanFunction m) (x : BitString (n * m)) :
    andComp n g x = true ↔ ∀ j : Fin n, g (splitBlocks x j) = true := by
  simp [andComp, threshold_self]

/-- Characterization of inputs where `AND_n ∘ g` evaluates to `false`. -/
theorem andComp_eq_false_iff {n m : ℕ} (g : BooleanFunction m) (x : BitString (n * m)) :
    andComp n g x = false ↔ ∃ j : Fin n, g (splitBlocks x j) = false := by
  rw [← Bool.not_eq_true, andComp_eq_true_iff]
  push Not
  simp [Bool.not_eq_true]

/-- Characterization of inputs where `OR_n ∘ g` evaluates to `true`. -/
theorem orComp_eq_true_iff {n m : ℕ} (g : BooleanFunction m) (x : BitString (n * m)) :
    orComp n g x = true ↔ ∃ j : Fin n, g (splitBlocks x j) = true := by
  simp [orComp, threshold_one_right]

/-- Characterization of inputs where `OR_n ∘ g` evaluates to `false`. -/
theorem orComp_eq_false_iff {n m : ℕ} (g : BooleanFunction m) (x : BitString (n * m)) :
    orComp n g x = false ↔ ∀ j : Fin n, g (splitBlocks x j) = false := by
  rw [← Bool.not_eq_true, orComp_eq_true_iff]
  push Not
  simp [Bool.not_eq_true]

/-- De Morgan's law for `andComp` and `orComp`: `!(AND_n ∘ g) = OR_n ∘ (!g)`. -/
theorem not_andComp (n : ℕ) {m : ℕ} (g : BooleanFunction m) :
    (fun x => !andComp n g x) = orComp n (fun y => !g y) := by
  funext x
  rw [Bool.eq_iff_iff, Bool.not_eq_true', andComp_eq_false_iff, orComp_eq_true_iff]
  simp

/-- Each block projection `x ↦ splitBlocks x j` has degree-1 coordinates. -/
theorem bitVal_splitBlocks_mem_lowDegree {n m : ℕ} (j : Fin n) (k : Fin m) :
    (fun x : BitString (n * m) => bitVal ℝ (splitBlocks x j k)) ∈ lowDegree ℝ (Fin (n * m)) 1 :=
  bitVal_mem_lowDegree (finProdFinEquiv (j, k))

/-- Equivalence between `Fin ((n + 1) * m)` and `Fin (m + n * m)` peeling off the last block. -/
private def peelBlockEquiv (n m : ℕ) : Fin ((n + 1) * m) ≃ Fin (m + n * m) :=
  { toFun := fun idx =>
      Fin.lastCases (Fin.castAdd (n * m) (finProdFinEquiv.symm idx).2)
        (fun j' => Fin.natAdd m (finProdFinEquiv (j', (finProdFinEquiv.symm idx).2)))
        (finProdFinEquiv.symm idx).1
    invFun := fun idx =>
      Fin.addCases (fun k => finProdFinEquiv (Fin.last n, k))
        (fun idx' => finProdFinEquiv ((finProdFinEquiv.symm idx').1.castSucc,
          (finProdFinEquiv.symm idx').2)) idx
    left_inv := fun idx => by
      obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
      simp only [Equiv.symm_apply_apply]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp
      · simp only [Fin.lastCases_castSucc, Fin.addCases_right, Equiv.symm_apply_apply]
    right_inv := fun idx => by
      refine Fin.addCases (fun k => ?_) (fun idx' => ?_) idx
      · simp
      · obtain ⟨⟨j', k⟩, rfl⟩ := finProdFinEquiv.surjective idx'
        simp only [Fin.addCases_right, Equiv.symm_apply_apply, Fin.lastCases_castSucc] }

/-- **Iterated AND-composition** (): for every `n, m : ℕ` and
`g : BooleanFunction m`, `ndeg(AND_n ∘ g) = n · ndeg(g)`. -/
theorem nondetDegree_andComp (n : ℕ) {m : ℕ} (g : BooleanFunction m) :
    nondetDegree (andComp n g) = n * nondetDegree g := by
  by_cases htrue : ∃ y : BitString m, g y = true
  · obtain ⟨y₀, hy₀⟩ := htrue
    induction n with
    | zero =>
      have hconst : ∀ x y : BitString (0 * m), andComp 0 g x = andComp 0 g y := fun _ _ => by
        simp [andComp, threshold_self]
      rw [(nondetDegree_eq_zero_iff _).mpr hconst, zero_mul]
    | succ n ih =>
      have hleft (x : BitString ((n + 1) * m)) :
          leftBits (x ∘ (peelBlockEquiv n m).symm) = splitBlocks x (Fin.last n) := by
        funext k
        simp [leftBits, peelBlockEquiv, splitBlocks]
      have hright (x : BitString ((n + 1) * m)) (j' : Fin n) :
          splitBlocks (rightBits (x ∘ (peelBlockEquiv n m).symm)) j' =
            splitBlocks x j'.castSucc := by
        funext k
        simp only [splitBlocks, rightBits, Function.comp_apply, peelBlockEquiv,
          Equiv.coe_fn_symm_mk, Fin.addCases_right, Equiv.symm_apply_apply]
      have heq : andComp (n + 1) g =
          fun x => andDisj g (andComp n g) (x ∘ (peelBlockEquiv n m).symm) := by
        funext x
        rw [Bool.eq_iff_iff, andComp_eq_true_iff]
        simp only [andDisj, Bool.and_eq_true, andComp_eq_true_iff, hleft, hright]
        constructor
        · intro hall
          exact ⟨hall (Fin.last n), fun j' => hall j'.castSucc⟩
        · rintro ⟨hl, hr⟩ j
          exact Fin.lastCases hl hr j
      rw [heq, nondetDegree_comp_equiv (peelBlockEquiv n m),
        nondetDegree_andDisj ⟨y₀, hy₀⟩
          ⟨joinBlocks fun _ => y₀, (andComp_eq_true_iff g _).mpr fun _ => by simp [hy₀]⟩,
        ih]
      ring
  · push Not at htrue
    have hg0 : g = fun _ => false := funext fun y => Bool.eq_false_iff.mpr (htrue y)
    have hnd0 : nondetDegree g = 0 := by rw [hg0]; exact nondetDegreeOn_const Set.univ false
    rw [hnd0, mul_zero]
    rw [nondetDegree_eq_zero_iff]
    intro x y
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [andComp, threshold_self]
    · have hf (z : BitString (n * m)) : andComp n g z = false :=
        (andComp_eq_false_iff g z).mpr ⟨⟨0, hn⟩, by rw [hg0]⟩
      rw [hf x, hf y]

/-- **Iterated OR-composition** (): for every `n ≥ 1` and `g : BooleanFunction m`,
`ndeg(OR_n ∘ g) = ndeg(g)`. -/
theorem nondetDegree_orComp {n m : ℕ} (hn : 1 ≤ n) (g : BooleanFunction m) :
    nondetDegree (orComp n g) = nondetDegree g := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hpg⟩ := exists_mem_lowDegree_nondetDegreeOn Set.univ g
    let Xtrue : Finset (BitString (n * m)) := univ.filter fun x => orComp n g x = true
    have hnz : ∀ x ∈ Xtrue, ∃ j : Fin n, p (splitBlocks x j) ≠ 0 := by
      intro x hx
      have hxt : orComp n g x = true := (mem_filter.mp hx).2
      obtain ⟨j, hj⟩ := (orComp_eq_true_iff g x).mp hxt
      exact ⟨j, mt (hpg _ (Set.mem_univ _)).mp (by simp [hj])⟩
    obtain ⟨c, hc⟩ := exists_linearCombination_ne_zero Xtrue
      (fun (j : Fin n) (x : BitString (n * m)) => p (splitBlocks x j)) hnz
    let P : BitString (n * m) → ℝ := ∑ j : Fin n, c j • fun x => p (splitBlocks x j)
    have hP_mem : P ∈ lowDegree ℝ (Fin (n * m)) (nondetDegree g) :=
      sum_mem_lowDegree univ fun j _ => Submodule.smul_mem _ _
        (comp_mem_lowDegree (bitVal_splitBlocks_mem_lowDegree j) hp)
    refine nondetDegreeOn_le_of_mem hP_mem fun x _ => ?_
    simp only [P, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    cases hfx : orComp n g x with
    | false =>
      have hall := (orComp_eq_false_iff g x).mp hfx
      simp only [iff_true]
      exact Finset.sum_eq_zero fun j _ => by
        rw [(hpg _ (Set.mem_univ _)).mpr (hall j), mul_zero]
    | true =>
      simp only [Bool.true_eq_false, iff_false]
      exact hc x (mem_filter.mpr ⟨mem_univ x, hfx⟩)
  · by_cases hfalse : ∃ y : BitString m, g y = false
    · obtain ⟨y₀, hy₀⟩ := hfalse
      let j₀ : Fin n := ⟨0, hn⟩
      let φ : BitString m → BitString (n * m) := fun y =>
        joinBlocks fun j => if j = j₀ then y else y₀
      have hφ : ∀ idx, (fun y => bitVal ℝ (φ y idx)) ∈ lowDegree ℝ (Fin m) 1 := by
        intro idx
        obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
        by_cases hj : j = j₀
        · convert bitVal_mem_lowDegree (R := ℝ) k using 1
          funext y; simp [φ, joinBlocks, hj]
        · convert const_mem_lowDegree (R := ℝ) (ι := Fin m) 1 (bitVal ℝ (y₀ k)) using 1
          funext y; simp [φ, joinBlocks, hj]
      have hcomp : orComp n g ∘ φ = g := by
        funext y
        rw [Bool.eq_iff_iff, Function.comp_apply, orComp_eq_true_iff]
        constructor
        · rintro ⟨j, hj⟩
          simp only [φ, splitBlocks_joinBlocks] at hj
          split_ifs at hj with hEq
          · exact hj
          · rw [hy₀] at hj; exact absurd hj Bool.false_ne_true
        · intro hy
          exact ⟨j₀, by simp [φ, splitBlocks_joinBlocks, hy]⟩
      have hle := nondetDegreeOn_comp_le hφ (D := Set.univ) (E := Set.univ)
        (fun _ _ => trivial) (orComp n g)
      rwa [hcomp] at hle
    · push Not at hfalse
      have hg1 : g = fun _ => true := funext fun y => Bool.eq_true_of_not_eq_false (hfalse y)
      have hnd0 : nondetDegree g = 0 := by rw [hg1]; exact nondetDegreeOn_const Set.univ true
      rw [hnd0]
      exact Nat.zero_le _

/-- **Iterated rational degree under AND-composition** (): for every
`n ≥ 1` and `g : BooleanFunction m`, `rdeg(AND_n ∘ g) = max(n · ndeg(g), ndeg(¬g))`. -/
theorem rationalDegree_andComp {n m : ℕ} (hn : 1 ≤ n) (g : BooleanFunction m) :
    rationalDegree (andComp n g) = max (n * nondetDegree g) (nondetDegree fun y => !g y) := by
  rw [rationalDegree_eq_max_nondetDegree, nondetDegree_andComp, not_andComp,
    nondetDegree_orComp hn]


end CslibFrontier.Computability.QueryComplexity
