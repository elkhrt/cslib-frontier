module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier Analysis on Finite $\mathbb{F}_2$-Vector Spaces and Arithmetic Regularity

Fourier analysis on finite vector spaces over $\mathbb{F}_2$ via dual linear functionals,
including additive characters, orthogonality, Fourier inversion, Plancherel and Parseval
identities, conditional expectation over subspaces, Fourier uniformity on cosets, and the
arithmetic regularity lemma over $\mathbb{F}_2^n$ with an explicit tower-type codimension bound.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.tower2`,
  `CslibFrontier.Foundations.BooleanAnalysis.towerW`: exponential tower function $W(t)$ of
  base $2$.
* `CslibFrontier.Foundations.BooleanAnalysis.f2Char`,
  `CslibFrontier.Foundations.BooleanAnalysis.f2FourierCoeff`: additive characters and Fourier
  coefficients on finite $\mathbb{F}_2$-vector spaces.
* `CslibFrontier.Foundations.BooleanAnalysis.f2CondAvg`: conditional expectation over cosets of
  a subspace.
* `CslibFrontier.Foundations.BooleanAnalysis.IsF2FourierUniform`: $\varepsilon$-Fourier
  uniformity on a finite $\mathbb{F}_2$-vector space.
* `CslibFrontier.Foundations.BooleanAnalysis.cosetRestrict`,
  `CslibFrontier.Foundations.BooleanAnalysis.cosetDensity`: coset restrictions and densities for
  Boolean functions on $\mathbb{F}_2^n$.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.sum_f2FourierCoeff_mul_char`: Fourier inversion on
  finite $\mathbb{F}_2$-vector spaces.
* `CslibFrontier.Foundations.BooleanAnalysis.expect_mul_eq_sum_f2FourierCoeff_mul`,
  `CslibFrontier.Foundations.BooleanAnalysis.expect_sq_eq_sum_f2FourierCoeff_sq`: Plancherel and
  Parseval identities.
* `CslibFrontier.Foundations.BooleanAnalysis.expect_sq_f2CondAvg`: Parseval identity for
  subspace conditional expectation.
* `CslibFrontier.Foundations.BooleanAnalysis.f2_arithmetic_regularity`: arithmetic regularity
  lemma over $\mathbb{F}_2^n$: for every $f : \mathbb{F}_2^n \to \mathrm{Bool}$ and
  $\varepsilon > 0$, there is a subspace $H \le \mathbb{F}_2^n$ of codimension at most
  $W(\varepsilon^{-3})$ such that at least a $1 - \varepsilon$ fraction of cosets $g + H$ are
  $\varepsilon$-Fourier-uniform.
* `CslibFrontier.Foundations.BooleanAnalysis.expect_comp_of_surjective_f2LinearMap`: surjective
  $\mathbb{F}_2$-linear maps preserve uniform expectations.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Function
open scoped BigOperators

/-! ### 1. Exponential Tower Function -/

/-- A tower of twos of natural-number height: `tower2 0 = 1` and
`tower2 (t + 1) = 2 ^ tower2 t`. -/
def tower2 : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 ^ tower2 t

@[simp]
theorem tower2_zero : tower2 0 = 1 := by
  unfold tower2; rfl

@[simp]
theorem tower2_succ (t : ℕ) : tower2 (t + 1) = 2 ^ tower2 t := by
  rw [tower2]

/-- Every value of `tower2` is positive. -/
theorem tower2_pos (t : ℕ) : 0 < tower2 t := by
  induction t with
  | zero => decide
  | succ t ih => simp only [tower2_succ]; positivity

/-- `tower2` is strictly increasing. -/
theorem tower2_strictMono : StrictMono tower2 :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_two_pow_self

/-- `tower2` is monotone. -/
theorem tower2_mono : Monotone tower2 := tower2_strictMono.monotone

/-- Recurrence inequality for the regularity tower:
`(tower2 t - 1) + 2 ^ (tower2 t - 1) ≤ tower2 (t + 1) - 1`. -/
theorem tower2_step_bound (t : ℕ) :
    (tower2 t - 1) + 2 ^ (tower2 t - 1) ≤ tower2 (t + 1) - 1 := by
  have hm : 1 ≤ tower2 t := tower2_pos t
  have h1 : tower2 t ≤ 2 ^ (tower2 t - 1) := by
    have haux : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (m - 1) := by
      intro m hmp
      induction m with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => simp
        | succ r =>
          have ihr := ih (by omega)
          have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
          simp only [Nat.add_sub_cancel] at ihr ⊢
          omega
    exact haux (tower2 t) hm
  have h2 : 2 ^ tower2 t = 2 * 2 ^ (tower2 t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ, mul_comm]
  rw [tower2_succ, h2]
  omega

/-- Tower of twos of height `⌈t⌉₊`. -/
noncomputable def towerW (t : ℝ) : ℕ := tower2 ⌈t⌉₊

/-- Unfolding equality for `towerW`. -/
theorem towerW_eq (t : ℝ) : towerW t = tower2 ⌈t⌉₊ := by
  rw [towerW]

/-- `towerW` is positive everywhere. -/
theorem towerW_pos (t : ℝ) : 0 < towerW t := tower2_pos _

/-- `towerW` is monotone in `t`. -/
theorem towerW_mono {s t : ℝ} (h : s ≤ t) : towerW s ≤ towerW t :=
  tower2_mono (Nat.ceil_mono h)

/-! ### 2. Fourier Analysis on Finite $\mathbb{F}_2$-Vector Spaces -/

/-- Convert a `Bool` to `{0, 1} ⊆ ℝ`. -/
def boolToReal (b : Bool) : ℝ := if b then 1 else 0

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by
  simp [boolToReal]

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by
  simp [boolToReal]

theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by cases b <;> norm_num

theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by cases b <;> norm_num

theorem abs_boolToReal_le_one (b : Bool) : |boolToReal b| ≤ 1 := by cases b <;> norm_num

@[simp]
theorem boolToReal_sq (b : Bool) : boolToReal b ^ 2 = boolToReal b := by cases b <;> norm_num

section FiniteF2Space

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Additive character $\chi_\alpha(x) = (-1)^{\alpha(x)}$ associated to a linear functional
$\alpha \in V^*$ over $\mathbb{F}_2$. -/
def f2Char (α : Module.Dual (ZMod 2) V) (x : V) : ℝ :=
  if α x = 0 then 1 else -1

@[simp]
theorem f2Char_zero_left (x : V) : f2Char (0 : Module.Dual (ZMod 2) V) x = 1 := by
  simp [f2Char]

@[simp]
theorem f2Char_zero_right (α : Module.Dual (ZMod 2) V) : f2Char α (0 : V) = 1 := by
  simp [f2Char]

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- Characters are multiplicative in the vector argument. -/
theorem f2Char_add_right (α : Module.Dual (ZMod 2) V) (x y : V) :
    f2Char α (x + y) = f2Char α x * f2Char α y := by
  simp only [f2Char, map_add]
  rcases zmod2_eq_zero_or_one (α x) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (α y) with h2 | h2 <;>
    simp [h1, h2]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h11]

/-- Characters are multiplicative in the functional argument. -/
theorem f2Char_add_left (α β : Module.Dual (ZMod 2) V) (x : V) :
    f2Char (α + β) x = f2Char α x * f2Char β x := by
  simp only [f2Char, LinearMap.add_apply]
  rcases zmod2_eq_zero_or_one (α x) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (β x) with h2 | h2 <;>
    simp [h1, h2]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp [h11]

private theorem linearIndependent_unit {x : V} (hx : x ≠ 0) :
    LinearIndependent (ZMod 2) (fun _ : Unit ↦ x) := by
  rw [linearIndependent_iff']
  intro s g hg _ hi
  have hs : s = {()} := by
    ext u; cases u; simp [hi]
  subst hs
  simp only [Finset.sum_singleton] at hg
  rcases zmod2_eq_zero_or_one (g ()) with h0 | h1
  · exact h0
  · rw [h1, one_smul] at hg
    exact (hx hg).elim

@[simp]
theorem f2Char_mul_self (α : Module.Dual (ZMod 2) V) (x : V) :
    f2Char α x * f2Char α x = 1 := by
  simp only [f2Char]; split_ifs <;> norm_num

@[simp]
theorem abs_f2Char (α : Module.Dual (ZMod 2) V) (x : V) : |f2Char α x| = 1 := by
  simp only [f2Char]; split_ifs <;> norm_num

private theorem zmod2_add_self (x : V) : x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    change (0 : ZMod 2) • x = 0
    exact zero_smul _ _
  rwa [two_smul] at h

private theorem zmod2_neg_eq (x : V) : -x = x :=
  neg_eq_of_add_eq_zero_left (zmod2_add_self x)

/-- Cardinality of a finite $\mathbb{F}_2$-vector space equals `2 ^ finrank`. -/
theorem card_eq_two_pow_finrank [Fintype V] :
    Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  simpa [ZMod.card] using h

private theorem card_dual_eq_card [Fintype V] [Fintype (Module.Dual (ZMod 2) V)] :
    Fintype.card (Module.Dual (ZMod 2) V) = Fintype.card V := by
  rw [card_eq_two_pow_finrank, card_eq_two_pow_finrank, Subspace.dual_finrank_eq]

/-- Orthogonality of additive characters over $\mathbb{F}_2$. -/
theorem expect_f2Char [Fintype V] [DecidableEq (Module.Dual (ZMod 2) V)]
    (α : Module.Dual (ZMod 2) V) :
    𝔼 x : V, f2Char α x = if α = 0 then 1 else 0 := by
  split_ifs with hα
  · subst hα; simp [f2Char]
  · have hex : ∃ x₀ : V, α x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hα (LinearMap.ext h)
    obtain ⟨x₀, hx₀⟩ := hex
    have hneg : f2Char α x₀ = -1 := by simp [f2Char, hx₀]
    have hshift : 𝔼 x : V, f2Char α x = 𝔼 x : V, f2Char α (x + x₀) := by
      symm; exact Fintype.expect_equiv (Equiv.addRight x₀) _ _ fun _ ↦ rfl
    have hmul : 𝔼 x : V, f2Char α (x + x₀) = -(𝔼 x : V, f2Char α x) := by
      have h1 : 𝔼 x : V, f2Char α (x + x₀) = 𝔼 x : V, (-1 : ℝ) * f2Char α x := by
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        rw [f2Char_add_right, hneg, mul_comm]
      rw [h1, ← Finset.mul_expect]; ring
    linarith

/-- Orthonormality of additive characters over $\mathbb{F}_2$. -/
theorem expect_f2Char_mul_char [Fintype V] [DecidableEq (Module.Dual (ZMod 2) V)]
    (α β : Module.Dual (ZMod 2) V) :
    𝔼 x : V, f2Char α x * f2Char β x = if α = β then 1 else 0 := by
  simp_rw [← f2Char_add_left, expect_f2Char]
  have hiff : α + β = 0 ↔ α = β := by
    constructor
    · intro h
      have h1 := congrArg (· + β) h
      simp only [zero_add, add_assoc, zmod2_add_self, add_zero] at h1
      exact h1
    · rintro rfl; exact zmod2_add_self α
  simp [hiff]

/-- Dual orthogonality of characters over $\mathbb{F}_2$. -/
theorem sum_f2Char_dual [DecidableEq V] [Fintype V] [Fintype (Module.Dual (ZMod 2) V)] (x : V) :
    ∑ α : Module.Dual (ZMod 2) V, f2Char α x = if x = 0 then (Fintype.card V : ℝ) else 0 := by
  split_ifs with hx
  · subst hx
    simp only [f2Char_zero_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast card_dual_eq_card (V := V)
  · have hli : LinearIndependent (ZMod 2) (fun _ : Unit ↦ x) := linearIndependent_unit hx
    let bas := Module.Basis.span hli
    let φ0 : Submodule.span (ZMod 2) (Set.range (fun _ : Unit ↦ x)) →ₗ[ZMod 2] ZMod 2 :=
      bas.constr (ZMod 2) (fun _ ↦ 1)
    obtain ⟨α₀, hα₀⟩ := LinearMap.exists_extend (f := φ0)
    have hval : α₀ x = 1 := by
      have hxu : (bas () : V) = x := Module.Basis.coe_span_apply hli ()
      have h1 := DFunLike.congr_fun hα₀ (bas ())
      rw [← hxu]; simpa [φ0] using h1
    have hneg : f2Char α₀ x = -1 := by simp [f2Char, hval]
    have hshift : ∑ α : Module.Dual (ZMod 2) V, f2Char α x =
        ∑ α : Module.Dual (ZMod 2) V, f2Char (α + α₀) x := by
      symm; exact Fintype.sum_equiv (Equiv.addRight α₀) _ _ fun _ ↦ rfl
    have hmul : ∑ α : Module.Dual (ZMod 2) V, f2Char (α + α₀) x =
        -(∑ α : Module.Dual (ZMod 2) V, f2Char α x) := by
      simp_rw [f2Char_add_left, hneg, mul_neg_one, Finset.sum_neg_distrib]
    linarith

/-- Fourier coefficient $\widehat{f}(\alpha) = \mathbb{E}_{x \in V} f(x)\chi_\alpha(x)$. -/
noncomputable def f2FourierCoeff [Fintype V] (f : V → ℝ) (α : Module.Dual (ZMod 2) V) : ℝ :=
  𝔼 x : V, f x * f2Char α x

/-- Explicit expectation formula for `f2FourierCoeff`. -/
theorem f2FourierCoeff_eq_expect [Fintype V] (f : V → ℝ) (α : Module.Dual (ZMod 2) V) :
    f2FourierCoeff f α = 𝔼 x : V, f x * f2Char α x := by
  rw [f2FourierCoeff]

@[simp]
theorem f2FourierCoeff_zero [Fintype V] (f : V → ℝ) : f2FourierCoeff f 0 = 𝔼 x : V, f x := by
  simp [f2FourierCoeff]

theorem abs_f2FourierCoeff_le_expect_abs [Fintype V] (f : V → ℝ)
    (α : Module.Dual (ZMod 2) V) : |f2FourierCoeff f α| ≤ 𝔼 x : V, |f x| := by
  unfold f2FourierCoeff
  calc |𝔼 x : V, f x * f2Char α x|
      ≤ 𝔼 x : V, |f x * f2Char α x| := Finset.abs_expect_le _ _
    _ = 𝔼 x : V, |f x| := by simp only [abs_mul, abs_f2Char, mul_one]

theorem abs_f2FourierCoeff_le_one [Fintype V] {f : V → ℝ} (hf : ∀ x, |f x| ≤ 1)
    (α : Module.Dual (ZMod 2) V) : |f2FourierCoeff f α| ≤ 1 := by
  calc |f2FourierCoeff f α| ≤ 𝔼 x : V, |f x| := abs_f2FourierCoeff_le_expect_abs f α
    _ ≤ 𝔼 _ : V, (1 : ℝ) := Finset.expect_le_expect fun x _ ↦ hf x
    _ = 1 := by simp

theorem f2FourierCoeff_const [Fintype V] [DecidableEq (Module.Dual (ZMod 2) V)]
    (c : ℝ) (α : Module.Dual (ZMod 2) V) :
    f2FourierCoeff (fun _ ↦ c) α = if α = 0 then c else 0 := by
  unfold f2FourierCoeff
  rw [← Finset.mul_expect, expect_f2Char]
  split_ifs <;> ring

theorem f2FourierCoeff_sub [Fintype V] (f g : V → ℝ) (α : Module.Dual (ZMod 2) V) :
    f2FourierCoeff (fun x ↦ f x - g x) α = f2FourierCoeff f α - f2FourierCoeff g α := by
  simp only [f2FourierCoeff, sub_mul, Finset.expect_sub_distrib]

theorem f2FourierCoeff_comp_add [Fintype V] (f : V → ℝ) (a : V) (α : Module.Dual (ZMod 2) V) :
    f2FourierCoeff (fun x ↦ f (x + a)) α = f2Char α a * f2FourierCoeff f α := by
  unfold f2FourierCoeff
  calc 𝔼 x : V, f (x + a) * f2Char α x
      = 𝔼 y : V, f y * f2Char α (y + a) := by
        refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x ↦ ?_
        simp only [Equiv.coe_addRight, add_assoc, zmod2_add_self, add_zero]
    _ = 𝔼 y : V, f2Char α a * (f y * f2Char α y) := by
        refine Finset.expect_congr rfl fun y _ ↦ ?_
        rw [f2Char_add_right]; ring
    _ = f2Char α a * 𝔼 y : V, f y * f2Char α y := by rw [← Finset.mul_expect]

/-- Fourier inversion on finite $\mathbb{F}_2$-vector spaces. -/
theorem sum_f2FourierCoeff_mul_char [Fintype V] [Fintype (Module.Dual (ZMod 2) V)]
    (f : V → ℝ) (x : V) :
    ∑ α : Module.Dual (ZMod 2) V, f2FourierCoeff f α * f2Char α x = f x := by
  classical
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [f2FourierCoeff, Fintype.expect_eq_sum_div_card]
  calc ∑ α : Module.Dual (ZMod 2) V, ((∑ y : V, f y * f2Char α y) / Fintype.card V) * f2Char α x
      = (∑ α : Module.Dual (ZMod 2) V, ∑ y : V, f y * f2Char α (y + x)) / Fintype.card V := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [f2Char_add_right]; ring
    _ = (∑ y : V, f y * ∑ α : Module.Dual (ZMod 2) V, f2Char α (y + x)) / Fintype.card V := by
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ y : V, f y * if y = x then (Fintype.card V : ℝ) else 0) / Fintype.card V := by
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [sum_f2Char_dual]
        have hiff : y + x = 0 ↔ y = x := by
          constructor
          · intro h
            have h1 := congrArg (· + x) h
            simp only [zero_add, add_assoc, zmod2_add_self, add_zero] at h1
            exact h1
          · rintro rfl; exact zmod2_add_self y
        simp [hiff]
    _ = f x := by
        simp [mul_div_cancel_right₀ _ hcard_ne]

/-- Plancherel identity on finite $\mathbb{F}_2$-vector spaces. -/
theorem expect_mul_eq_sum_f2FourierCoeff_mul [Fintype V] [Fintype (Module.Dual (ZMod 2) V)]
    (f g : V → ℝ) :
    𝔼 x : V, f x * g x =
      ∑ α : Module.Dual (ZMod 2) V, f2FourierCoeff f α * f2FourierCoeff g α := by
  calc 𝔼 x : V, f x * g x
      = 𝔼 x : V, (∑ α : Module.Dual (ZMod 2) V, f2FourierCoeff f α * f2Char α x) * g x := by
        refine Finset.expect_congr rfl fun x _ ↦ by rw [sum_f2FourierCoeff_mul_char]
    _ = 𝔼 x : V, ∑ α : Module.Dual (ZMod 2) V, f2FourierCoeff f α * (g x * f2Char α x) := by
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ α : Module.Dual (ZMod 2) V, 𝔼 x : V, f2FourierCoeff f α * (g x * f2Char α x) :=
        Finset.expect_sum_comm _ _ _
    _ = ∑ α : Module.Dual (ZMod 2) V, f2FourierCoeff f α * f2FourierCoeff g α := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← Finset.mul_expect]; rfl

/-- Parseval identity on finite $\mathbb{F}_2$-vector spaces. -/
theorem expect_sq_eq_sum_f2FourierCoeff_sq [Fintype V] [Fintype (Module.Dual (ZMod 2) V)]
    (f : V → ℝ) :
    𝔼 x : V, f x ^ 2 = ∑ α : Module.Dual (ZMod 2) V, f2FourierCoeff f α ^ 2 := by
  simpa [sq] using expect_mul_eq_sum_f2FourierCoeff_mul f f

/-- Conditional average of `f : V → ℝ` over cosets of a subspace `W ≤ V`. -/
noncomputable def f2CondAvg (f : V → ℝ) (W : Submodule (ZMod 2) V)
    [Fintype W] (x : V) : ℝ :=
  𝔼 w : W, f (x + w.1)

/-- Fourier coefficients of the subspace conditional expectation. -/
theorem f2FourierCoeff_f2CondAvg [Fintype V] (f : V → ℝ) (W : Submodule (ZMod 2) V)
    [Fintype W] [DecidableEq (Module.Dual (ZMod 2) W)] (α : Module.Dual (ZMod 2) V) :
    f2FourierCoeff (f2CondAvg f W) α =
      if α.comp W.subtype = 0 then f2FourierCoeff f α else 0 := by
  calc f2FourierCoeff (f2CondAvg f W) α
      = 𝔼 x : V, (𝔼 w : W, f (x + w.1)) * f2Char α x := rfl
    _ = 𝔼 x : V, 𝔼 w : W, f (x + w.1) * f2Char α x := by
        refine Finset.expect_congr rfl fun x _ ↦ Finset.expect_mul _ _ _
    _ = 𝔼 w : W, 𝔼 x : V, f (x + w.1) * f2Char α x := Finset.expect_comm _ _ _
    _ = 𝔼 w : W, f2Char α w.1 * f2FourierCoeff f α := by
        refine Finset.expect_congr rfl fun w _ ↦ f2FourierCoeff_comp_add f w.1 α
    _ = (𝔼 w : W, f2Char (α.comp W.subtype) w) * f2FourierCoeff f α := by
        rw [← Finset.expect_mul]; rfl
    _ = if α.comp W.subtype = 0 then f2FourierCoeff f α else 0 := by
        rw [expect_f2Char]; split_ifs <;> ring

/-- Parseval identity for subspace conditional expectation. -/
theorem expect_sq_f2CondAvg [Fintype V] [Fintype (Module.Dual (ZMod 2) V)]
    (f : V → ℝ) (W : Submodule (ZMod 2) V) [Fintype W] [DecidableEq (Module.Dual (ZMod 2) W)] :
    𝔼 x : V, f2CondAvg f W x ^ 2 =
      ∑ α : Module.Dual (ZMod 2) V,
        if α.comp W.subtype = 0 then f2FourierCoeff f α ^ 2 else 0 := by
  rw [expect_sq_eq_sum_f2FourierCoeff_sq]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [f2FourierCoeff_f2CondAvg]
  split_ifs <;> simp

/-- `f : V → ℝ` is `ε`-Fourier-uniform if every nonzero Fourier coefficient has absolute value
at most `ε`. -/
def IsF2FourierUniform [Fintype V] (f : V → ℝ) (ε : ℝ) : Prop :=
  ∀ α : Module.Dual (ZMod 2) V, α ≠ 0 → |f2FourierCoeff f α| ≤ ε

/-- Characterization of `IsF2FourierUniform`. -/
theorem isF2FourierUniform_iff [Fintype V] {f : V → ℝ} {ε : ℝ} :
    IsF2FourierUniform f ε ↔ ∀ α : Module.Dual (ZMod 2) V, α ≠ 0 → |f2FourierCoeff f α| ≤ ε :=
  Iff.rfl

/-- Translating `f` preserves `ε`-Fourier-uniformity. -/
theorem isF2FourierUniform_comp_add_iff [Fintype V] (f : V → ℝ) (a : V) (ε : ℝ) :
    IsF2FourierUniform (fun x ↦ f (x + a)) ε ↔ IsF2FourierUniform f ε := by
  constructor <;> intro h α hα
  · have := h α hα
    rwa [f2FourierCoeff_comp_add, abs_mul, abs_f2Char, one_mul] at this
  · rw [f2FourierCoeff_comp_add, abs_mul, abs_f2Char, one_mul]
    exact h α hα

/-- Complementing a function preserves `ε`-Fourier-uniformity. -/
theorem isF2FourierUniform_one_sub_iff [Fintype V] (f : V → ℝ) (ε : ℝ) :
    IsF2FourierUniform (fun x ↦ 1 - f x) ε ↔ IsF2FourierUniform f ε := by
  classical
  constructor <;> intro h α hα
  · have h1 := h α hα
    simp only [f2FourierCoeff_sub, f2FourierCoeff_const, hα, ↓reduceIte, zero_sub, abs_neg] at h1
    exact h1
  · simp only [f2FourierCoeff_sub, f2FourierCoeff_const, hα, ↓reduceIte, zero_sub, abs_neg]
    exact h α hα

end FiniteF2Space

/-! ### 3. Coset Restrictions and Arithmetic Regularity over $\mathbb{F}_2^n$ -/

/-- Restriction of `f : (Fin n → ZMod 2) → Bool` to the affine coset `g + H`. -/
def cosetRestrict {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (g : Fin n → ZMod 2) : H → Bool :=
  fun h ↦ f (g + h.1)

@[simp]
theorem cosetRestrict_apply {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) (g : Fin n → ZMod 2) (h : H) :
    cosetRestrict f H g h = f (g + h.1) := by
  simp [cosetRestrict]

/-- Density of `σ : Bool` on the coset `g + H`. -/
noncomputable def cosetDensity {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype H] (g : Fin n → ZMod 2) (σ : Bool) : ℝ :=
  𝔼 h : H, if cosetRestrict f H g h = σ then (1 : ℝ) else 0

theorem cosetDensity_eq_expect {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype H] (g : Fin n → ZMod 2) (σ : Bool) :
    cosetDensity f H g σ = 𝔼 h : H, if cosetRestrict f H g h = σ then (1 : ℝ) else 0 := by
  rw [cosetDensity]

theorem isF2FourierUniform_cosetRestrict_add_mem {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype H] {g h₀ : Fin n → ZMod 2}
    (hh₀ : h₀ ∈ H) (ε : ℝ) :
    IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H (g + h₀) h)) ε ↔
      IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε := by
  have heq : (fun h : H ↦ boolToReal (cosetRestrict f H (g + h₀) h)) =
      fun h : H ↦ boolToReal (cosetRestrict f H g (h + ⟨h₀, hh₀⟩)) := by
    funext h
    simp [cosetRestrict, add_assoc, add_comm h.1 h₀]
  rw [heq]
  exact isF2FourierUniform_comp_add_iff (fun h : H ↦ boolToReal (cosetRestrict f H g h))
    ⟨h₀, hh₀⟩ ε

private noncomputable def subspaceEnergy {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype H] : ℝ :=
  𝔼 g : Fin n → ZMod 2, (𝔼 h : H, boolToReal (f (g + h.1))) ^ 2

private theorem subspaceEnergy_nonneg {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype H] :
    0 ≤ subspaceEnergy f H := by
  unfold subspaceEnergy
  exact Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

private theorem subspaceEnergy_le_one {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype H] :
    subspaceEnergy f H ≤ 1 := by
  unfold subspaceEnergy
  calc 𝔼 g : Fin n → ZMod 2, (𝔼 h : H, boolToReal (f (g + h.1))) ^ 2
      ≤ 𝔼 _ : Fin n → ZMod 2, (1 : ℝ) := by
        refine Finset.expect_le_expect fun g _ ↦ ?_
        have h0 : 0 ≤ 𝔼 h : H, boolToReal (f (g + h.1)) :=
          Finset.expect_nonneg fun _ _ ↦ boolToReal_nonneg _
        have h1 : 𝔼 h : H, boolToReal (f (g + h.1)) ≤ 1 := by
          calc 𝔼 h : H, boolToReal (f (g + h.1))
              ≤ 𝔼 _ : H, (1 : ℝ) := Finset.expect_le_expect fun _ _ ↦ boolToReal_le_one _
            _ = 1 := by simp
        nlinarith
    _ = 1 := by simp

private theorem finrank_quotient_iInf_ker_le {H : Type*} [AddCommGroup H] [Module (ZMod 2) H]
    [Module.Finite (ZMod 2) H] {ι : Type*} (s : Finset ι) (φ : ι → Module.Dual (ZMod 2) H) :
    Module.finrank (ZMod 2) (H ⧸ (⨅ i ∈ s, LinearMap.ker (φ i))) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty]
    have htop : (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (φ i)) = ⊤ := by simp
    rw [htop]
    have h := Submodule.finrank_quotient (R := ZMod 2) (⊤ : Submodule (ZMod 2) H)
    rw [finrank_top, Nat.sub_self] at h
    exact h.le
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.iInf_insert]
    set K := ⨅ i ∈ s, LinearMap.ker (φ i)
    set L := LinearMap.ker (φ a)
    let ψ : H →ₗ[ZMod 2] (H ⧸ L) × (H ⧸ K) := L.mkQ.prod K.mkQ
    have hker : LinearMap.ker ψ = L ⊓ K := by
      ext x; simp [ψ]
    have hquot : Module.finrank (ZMod 2) (H ⧸ (L ⊓ K)) ≤
        Module.finrank (ZMod 2) (H ⧸ L) + Module.finrank (ZMod 2) (H ⧸ K) := by
      have hinj : Function.Injective (Submodule.liftQ (L ⊓ K) ψ (by rw [hker])) := by
        rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
      calc Module.finrank (ZMod 2) (H ⧸ (L ⊓ K))
          ≤ Module.finrank (ZMod 2) ((H ⧸ L) × (H ⧸ K)) :=
            LinearMap.finrank_le_finrank_of_injective hinj
        _ = Module.finrank (ZMod 2) (H ⧸ L) + Module.finrank (ZMod 2) (H ⧸ K) :=
            Module.finrank_prod
    have hL : Module.finrank (ZMod 2) (H ⧸ L) ≤ 1 := by
      have h1 : Module.finrank (ZMod 2) (H ⧸ LinearMap.ker (φ a)) =
          Module.finrank (ZMod 2) (LinearMap.range (φ a)) :=
        LinearEquiv.finrank_eq (φ a).quotKerEquivRange
      rw [h1]
      calc Module.finrank (ZMod 2) (LinearMap.range (φ a))
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le _
        _ = 1 := Module.finrank_self (ZMod 2)
    omega

private theorem arithmetic_regularity_step {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    (H : Submodule (ZMod 2) (Fin n → ZMod 2)) {ε : ℝ} (hε : 0 < ε)
    (hbad : let _ : Fintype H := Fintype.ofFinite H
      let _ : DecidablePred (fun g ↦
        IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε) :=
        Classical.decPred _
      (𝔼 g : Fin n → ZMod 2,
        if IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε
        then (1 : ℝ) else 0) < 1 - ε) :
    ∃ H' : Submodule (ZMod 2) (Fin n → ZMod 2),
      H' ≤ H ∧
      n - Module.finrank (ZMod 2) H' ≤
        (n - Module.finrank (ZMod 2) H) + 2 ^ (n - Module.finrank (ZMod 2) H) ∧
      let _ : Fintype H := Fintype.ofFinite H
      let _ : Fintype H' := Fintype.ofFinite H'
      subspaceEnergy f H + ε ^ 3 < subspaceEnergy f H' := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Finite (Module.Dual (ZMod 2) H) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (Module.Dual (ZMod 2) H) := Fintype.ofFinite _
  let _ : Fintype ((Fin n → ZMod 2) ⧸ H) := Fintype.ofFinite _
  let isUnif : (Fin n → ZMod 2) → Prop :=
    fun g ↦ IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε
  let isBadQ : ((Fin n → ZMod 2) ⧸ H) → Prop := fun q ↦ ¬ isUnif q.out
  let badQ : Finset ((Fin n → ZMod 2) ⧸ H) := Finset.univ.filter isBadQ
  have hpick : ∀ q : (Fin n → ZMod 2) ⧸ H,
      ∃ β : Module.Dual (ZMod 2) H,
        isBadQ q → β ≠ 0 ∧
          ε < |f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H q.out h)) β| := by
    intro q
    by_cases hq : isBadQ q
    · have hnot : ¬ ∀ α : Module.Dual (ZMod 2) H, α ≠ 0 →
          |f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H q.out h)) α| ≤ ε := hq
      push Not at hnot
      obtain ⟨β, hβne, hβgt⟩ := hnot
      exact ⟨β, fun _ ↦ ⟨hβne, hβgt⟩⟩
    · exact ⟨0, fun h ↦ (hq h).elim⟩
  choose β hβ using hpick
  let K : Submodule (ZMod 2) H := ⨅ q ∈ badQ, LinearMap.ker (β q)
  let H' : Submodule (ZMod 2) (Fin n → ZMod 2) := K.map H.subtype
  have hH'le : H' ≤ H := by
    rintro x ⟨h, -, rfl⟩; exact h.2
  have hcodimH : Module.finrank (ZMod 2) ((Fin n → ZMod 2) ⧸ H) =
      n - Module.finrank (ZMod 2) H := by
    rw [Submodule.finrank_quotient, Module.finrank_fin_fun]
  have hcardQ : Fintype.card ((Fin n → ZMod 2) ⧸ H) = 2 ^ (n - Module.finrank (ZMod 2) H) := by
    rw [card_eq_two_pow_finrank, hcodimH]
  have hcodimK : Module.finrank (ZMod 2) (H ⧸ K) ≤ 2 ^ (n - Module.finrank (ZMod 2) H) := by
    calc Module.finrank (ZMod 2) (H ⧸ K)
        ≤ badQ.card := finrank_quotient_iInf_ker_le badQ β
      _ ≤ Fintype.card ((Fin n → ZMod 2) ⧸ H) := Finset.card_le_univ badQ
      _ = 2 ^ (n - Module.finrank (ZMod 2) H) := hcardQ
  have hrankH' : Module.finrank (ZMod 2) H' = Module.finrank (ZMod 2) K :=
    Submodule.finrank_map_subtype_eq H K
  have hrankK : Module.finrank (ZMod 2) K + Module.finrank (ZMod 2) (H ⧸ K) =
      Module.finrank (ZMod 2) H := by
    have := Submodule.finrank_quotient_add_finrank K
    omega
  have hrankH_le : Module.finrank (ZMod 2) H ≤ n := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le H
  have hcodimH' : n - Module.finrank (ZMod 2) H' ≤
      (n - Module.finrank (ZMod 2) H) + 2 ^ (n - Module.finrank (ZMod 2) H) := by
    omega
  let _ : Fintype H' := Fintype.ofFinite H'
  let _ : Fintype K := Fintype.ofFinite K
  let eKH' : K ≃ H' :=
    { toFun := fun k ↦ ⟨k.1.1, ⟨k.1, k.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hH'le y.2⟩, by
        rcases y.2 with ⟨h, hk, heq⟩
        have : h = ⟨y.1, hH'le y.2⟩ := Subtype.ext heq
        exact this ▸ hk⟩
      left_inv := fun k ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun y ↦ Subtype.ext rfl }
  have hcond_eq : ∀ g : Fin n → ZMod 2,
      𝔼 h : H, (𝔼 y : H', boolToReal (f (g + h.1 + y.1))) ^ 2 =
        ∑ α : Module.Dual (ZMod 2) H,
          if α.comp K.subtype = 0 then
            f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) α ^ 2
          else 0 := by
    intro g
    have h1 : ∀ h : H, 𝔼 y : H', boolToReal (f (g + h.1 + y.1)) =
        f2CondAvg (fun u : H ↦ boolToReal (cosetRestrict f H g u)) K h := by
      intro h
      unfold f2CondAvg cosetRestrict
      symm
      refine Fintype.expect_equiv eKH' _ _ fun k ↦ ?_
      simp [eKH', add_assoc]
    simp_rw [h1]
    exact expect_sq_f2CondAvg (fun u : H ↦ boolToReal (cosetRestrict f H g u)) K
  have henergyH' : subspaceEnergy f H' =
      𝔼 g : Fin n → ZMod 2, 𝔼 h : H, (𝔼 y : H', boolToReal (f (g + h.1 + y.1))) ^ 2 := by
    rw [Finset.expect_comm]
    symm
    have hinv : ∀ h : H,
        𝔼 g : Fin n → ZMod 2, (𝔼 y : H', boolToReal (f (g + h.1 + y.1))) ^ 2 =
          subspaceEnergy f H' := by
      intro h
      unfold subspaceEnergy
      exact Fintype.expect_equiv (Equiv.addRight h.1) _ _ fun _ ↦ rfl
    simp [hinv]
  have hpointwise : ∀ g : Fin n → ZMod 2,
      (𝔼 h : H, boolToReal (f (g + h.1))) ^ 2 + (if ¬ isUnif g then ε ^ 2 else 0) ≤
        𝔼 h : H, (𝔼 y : H', boolToReal (f (g + h.1 + y.1))) ^ 2 := by
    intro g
    rw [hcond_eq g]
    have h0term : f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) 0 ^ 2 =
        (𝔼 h : H, boolToReal (f (g + h.1))) ^ 2 := by
      simp [f2FourierCoeff_zero, cosetRestrict]
    by_cases hunif : isUnif g
    · simp only [hunif, not_true_eq_false, ↓reduceIte, add_zero]
      rw [← h0term]
      have hmem : (0 : Module.Dual (ZMod 2) H) ∈ Finset.univ := Finset.mem_univ _
      let term : Module.Dual (ZMod 2) H → ℝ := fun α ↦
        if α.comp K.subtype = 0 then
          f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) α ^ 2 else 0
      calc f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) 0 ^ 2
          = term 0 := by simp [term]
        _ ≤ ∑ α : Module.Dual (ZMod 2) H, term α := by
            refine Finset.single_le_sum (f := term) (fun α _ ↦ ?_) hmem
            dsimp only [term]
            split_ifs <;> positivity
    · simp only [hunif, not_false_eq_true, ↓reduceIte]
      let q : (Fin n → ZMod 2) ⧸ H := Submodule.Quotient.mk g
      have hdiff : g + q.out ∈ H := by
        have hsub : g - q.out ∈ H := by
          rw [← Submodule.Quotient.eq]
          exact (Quotient.out_eq q).symm
        rwa [sub_eq_add_neg, zmod2_neg_eq] at hsub
      have hqbad : isBadQ q := by
        intro hqu
        apply hunif
        have hg_eq : g = q.out + (g + q.out) := by
          rw [add_comm q.out (g + q.out), add_assoc, zmod2_add_self, add_zero]
        rw [hg_eq]
        exact (isF2FourierUniform_cosetRestrict_add_mem f H hdiff ε).mpr hqu
      obtain ⟨hβne, hβgt⟩ := hβ q hqbad
      have hβK : (β q).comp K.subtype = 0 := by
        ext ⟨h, hh⟩
        have hmem_bad : q ∈ badQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqbad⟩
        have hhker : h ∈ LinearMap.ker (β q) := by
          have := (Submodule.mem_iInf _).mp hh q
          exact (Submodule.mem_iInf _).mp this hmem_bad
        exact LinearMap.mem_ker.mp hhker
      have hβabs_eq : |f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) (β q)| =
          |f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H q.out h)) (β q)| := by
        have hg_eq : g = q.out + (g + q.out) := by
          rw [add_comm q.out (g + q.out), add_assoc, zmod2_add_self, add_zero]
        have hfun : (fun h : H ↦ boolToReal (cosetRestrict f H g h)) =
            fun h : H ↦ boolToReal (cosetRestrict f H q.out (h + ⟨g + q.out, hdiff⟩)) := by
          funext h
          conv_lhs => rw [hg_eq]
          simp [cosetRestrict, add_assoc, add_comm h.1 (g + q.out)]
        rw [hfun, f2FourierCoeff_comp_add (fun h : H ↦ boolToReal (cosetRestrict f H q.out h))
          ⟨g + q.out, hdiff⟩ (β q), abs_mul, abs_f2Char, one_mul]
      have hβsq : ε ^ 2 ≤
          f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) (β q) ^ 2 := by
        have h0 : 0 ≤ ε := hε.le
        calc ε ^ 2
            ≤ |f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H q.out h)) (β q)| ^ 2 := by
              nlinarith [abs_nonneg
                (f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H q.out h)) (β q))]
          _ = |f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) (β q)| ^ 2 := by
              rw [hβabs_eq]
          _ = f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) (β q) ^ 2 :=
              sq_abs _
      let term : Module.Dual (ZMod 2) H → ℝ := fun α ↦
        if α.comp K.subtype = 0 then
          f2FourierCoeff (fun h : H ↦ boolToReal (cosetRestrict f H g h)) α ^ 2 else 0
      have hpair : ({(0 : Module.Dual (ZMod 2) H), β q} : Finset _) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := term) hpair (fun α _ _ ↦ by
        dsimp only [term]; split_ifs <;> positivity)
      rw [Finset.sum_pair hβne.symm] at hsum_ge
      simp only [term, LinearMap.zero_comp, ↓reduceIte, hβK, h0term] at hsum_ge
      linarith
  have hbad_frac : ε < 𝔼 g : Fin n → ZMod 2, if ¬ isUnif g then (1 : ℝ) else 0 := by
    have hsum1 : (𝔼 g : Fin n → ZMod 2, if isUnif g then (1 : ℝ) else 0) +
        (𝔼 g : Fin n → ZMod 2, if ¬ isUnif g then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.expect_add_distrib]
      have h1 : ∀ g, (if isUnif g then (1 : ℝ) else 0) + (if ¬ isUnif g then 1 else 0) = 1 := by
        intro g; by_cases h : isUnif g <;> simp [h]
      rw [Finset.expect_congr rfl fun g _ ↦ h1 g]
      simp
    linarith [hbad, hsum1]
  have hgain : subspaceEnergy f H + ε ^ 3 < subspaceEnergy f H' := by
    have h1 : subspaceEnergy f H +
        (𝔼 g : Fin n → ZMod 2, if ¬ isUnif g then ε ^ 2 else 0) ≤ subspaceEnergy f H' := by
      rw [henergyH', subspaceEnergy, ← Finset.expect_add_distrib]
      exact Finset.expect_le_expect fun g _ ↦ hpointwise g
    have h2 : (𝔼 g : Fin n → ZMod 2, if ¬ isUnif g then ε ^ 2 else 0) =
        ε ^ 2 * (𝔼 g : Fin n → ZMod 2, if ¬ isUnif g then (1 : ℝ) else 0) := by
      rw [Finset.mul_expect]
      refine Finset.expect_congr rfl fun g _ ↦ ?_
      split_ifs <;> ring
    have h3 : ε ^ 3 < ε ^ 2 * (𝔼 g : Fin n → ZMod 2, if ¬ isUnif g then (1 : ℝ) else 0) := by
      have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
      calc ε ^ 3 = ε ^ 2 * ε := by ring
        _ < ε ^ 2 * (𝔼 g : Fin n → ZMod 2, if ¬ isUnif g then (1 : ℝ) else 0) :=
          mul_lt_mul_of_pos_left hbad_frac hsq
    linarith
  exact ⟨H', hH'le, hcodimH', hgain⟩

/-- Arithmetic regularity lemma over $\mathbb{F}_2^n$: for every Boolean function
$f : \mathbb{F}_2^n \to \mathrm{Bool}$ and $\varepsilon > 0$, there exists a subspace
$H \le \mathbb{F}_2^n$ of codimension at most $W(\varepsilon^{-3})$ such that at least a
$1 - \varepsilon$ fraction of cosets $g + H$ are $\varepsilon$-Fourier-uniform. -/
theorem f2_arithmetic_regularity {n : ℕ} (f : (Fin n → ZMod 2) → Bool)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Submodule (ZMod 2) (Fin n → ZMod 2),
      n - Module.finrank (ZMod 2) H ≤ towerW (ε ^ (-3 : ℤ)) ∧
      let _ : Fintype H := Fintype.ofFinite H
      let _ : DecidablePred (fun g ↦
        IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε) :=
        Classical.decPred _
      1 - ε ≤ 𝔼 g : Fin n → ZMod 2,
        if IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε
        then (1 : ℝ) else 0 := by
  classical
  suffices hstep : ∀ t : ℕ,
      (∃ H : Submodule (ZMod 2) (Fin n → ZMod 2),
        n - Module.finrank (ZMod 2) H ≤ tower2 t - 1 ∧
        let _ : Fintype H := Fintype.ofFinite H
        1 - ε ≤ 𝔼 g : Fin n → ZMod 2,
          if IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε
          then (1 : ℝ) else 0) ∨
      (∃ H : Submodule (ZMod 2) (Fin n → ZMod 2),
        n - Module.finrank (ZMod 2) H ≤ tower2 t - 1 ∧
        let _ : Fintype H := Fintype.ofFinite H
        (t : ℝ) * ε ^ 3 ≤ subspaceEnergy f H) by
    let T := ⌈ε ^ (-3 : ℤ)⌉₊
    rcases hstep T with ⟨H, hcodim, hunif⟩ | ⟨H, hcodim, henergy⟩
    · exact ⟨H, by rw [towerW_eq]; exact hcodim.trans (Nat.sub_le _ _), hunif⟩
    · let _ : Fintype H := Fintype.ofFinite H
      by_cases hgood : 1 - ε ≤ 𝔼 g : Fin n → ZMod 2,
          if IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε
          then (1 : ℝ) else 0
      · exact ⟨H, by rw [towerW_eq]; exact hcodim.trans (Nat.sub_le _ _), hgood⟩
      · push Not at hgood
        obtain ⟨H', _, _, hinc⟩ := arithmetic_regularity_step f H hε hgood
        let _ : Fintype H' := Fintype.ofFinite H'
        have hle1 : subspaceEnergy f H' ≤ 1 := subspaceEnergy_le_one f H'
        have hT : ε ^ (-3 : ℤ) ≤ (T : ℝ) := Nat.le_ceil _
        have hTmul : 1 ≤ (T : ℝ) * ε ^ 3 := by
          have hε3 : 0 < ε ^ 3 := pow_pos hε 3
          have hinv : ε ^ (-3 : ℤ) * ε ^ 3 = 1 := by
            have hpow : ε ^ (-3 : ℤ) = (ε ^ 3)⁻¹ := by
              rw [zpow_neg]; norm_cast
            rw [hpow, inv_mul_cancel₀ hε3.ne']
          calc (1 : ℝ) = ε ^ (-3 : ℤ) * ε ^ 3 := hinv.symm
            _ ≤ (T : ℝ) * ε ^ 3 := mul_le_mul_of_nonneg_right hT hε3.le
        have hε3pos : 0 < ε ^ 3 := pow_pos hε 3
        linarith
  intro t
  induction t with
  | zero =>
    right
    refine ⟨⊤, ?_, ?_⟩
    · rw [finrank_top, Module.finrank_fin_fun]; simp
    · let _ : Fintype (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) := Fintype.ofFinite _
      simpa using subspaceEnergy_nonneg f ⊤
  | succ t ih =>
    rcases ih with ⟨H, hcodim, hunif⟩ | ⟨H, hcodim, henergy⟩
    · left
      have hmono : tower2 t - 1 ≤ tower2 (t + 1) - 1 :=
        Nat.sub_le_sub_right (tower2_mono (Nat.le_succ t)) 1
      exact ⟨H, hcodim.trans hmono, hunif⟩
    · let _ : Fintype H := Fintype.ofFinite H
      by_cases hgood : 1 - ε ≤ 𝔼 g : Fin n → ZMod 2,
          if IsF2FourierUniform (fun h : H ↦ boolToReal (cosetRestrict f H g h)) ε
          then (1 : ℝ) else 0
      · left
        have hmono : tower2 t - 1 ≤ tower2 (t + 1) - 1 :=
          Nat.sub_le_sub_right (tower2_mono (Nat.le_succ t)) 1
        exact ⟨H, hcodim.trans hmono, hgood⟩
      · right
        push Not at hgood
        obtain ⟨H', _, hcodim', hinc⟩ := arithmetic_regularity_step f H hε hgood
        refine ⟨H', ?_, ?_⟩
        · have hpow : 2 ^ (n - Module.finrank (ZMod 2) H) ≤ 2 ^ (tower2 t - 1) :=
            Nat.pow_le_pow_right (by decide) hcodim
          have hstep_b := tower2_step_bound t
          omega
        · let _ : Fintype H' := Fintype.ofFinite H'
          push_cast
          linarith

/-- Surjective linear maps between finite $\mathbb{F}_2$-vector spaces preserve uniform
expectations. -/
theorem expect_comp_of_surjective_f2LinearMap {A B : Type*}
    [AddCommGroup A] [Module (ZMod 2) A] [Fintype A]
    [AddCommGroup B] [Module (ZMod 2) B] [Fintype B]
    (π : A →ₗ[ZMod 2] B) (hπ : Function.Surjective π) (g : B → ℝ) :
    𝔼 a : A, g (π a) = 𝔼 b : B, g b := by
  classical
  let _ : Fintype (LinearMap.ker π) := Fintype.ofFinite _
  have hfib : ∀ b : B, (Finset.univ.filter fun a : A ↦ π a = b).card =
      Fintype.card (LinearMap.ker π) := by
    intro b
    obtain ⟨a₀, ha₀⟩ := hπ b
    refine Finset.card_bij
      (fun a ha ↦ (⟨a + a₀, by
        simp [LinearMap.mem_ker, (Finset.mem_filter.mp ha).2, ha₀, zmod2_add_self]⟩ :
        LinearMap.ker π))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro a₁ _ a₂ _ heq
      have h1 : a₁ + a₀ = a₂ + a₀ := congrArg Subtype.val heq
      exact add_right_cancel h1
    · rintro ⟨u, hu⟩ _
      refine ⟨u + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
      · simp [LinearMap.mem_ker.mp hu, ha₀]
      · simp [add_assoc, zmod2_add_self]
  have hcardA : Fintype.card A = Fintype.card (LinearMap.ker π) * Fintype.card B := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hsum
    rw [hsum]
    calc ∑ b : B, (Finset.univ.filter fun a : A ↦ π a = b).card
        = ∑ _ : B, Fintype.card (LinearMap.ker π) := Finset.sum_congr rfl fun b _ ↦ hfib b
      _ = Fintype.card (LinearMap.ker π) * Fintype.card B := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsum_eq : ∑ a : A, g (π a) = (Fintype.card (LinearMap.ker π) : ℝ) * ∑ b : B, g b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    calc ∑ a ∈ Finset.univ.filter (fun a : A ↦ π a = b), g (π a)
        = ∑ _ ∈ Finset.univ.filter (fun a : A ↦ π a = b), g b :=
          Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      _ = (Fintype.card (LinearMap.ker π) : ℝ) * g b := by
          rw [Finset.sum_const, hfib b, nsmul_eq_mul]
  have hker_ne : (Fintype.card (LinearMap.ker π) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := LinearMap.ker π)
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hsum_eq, hcardA,
    Nat.cast_mul, mul_div_mul_left _ _ hker_ne]

end CslibFrontier.Foundations.BooleanAnalysis
