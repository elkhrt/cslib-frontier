/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Mathlib.Computability.Language

/-!
# Linear Term Functions over Kleene Algebras and General Semirings

Formalizes closed normal forms for unary linear term functions (contexts with a single occurrence
of the hole variable `x`) over two fundamental algebraic structures:

* **Kleene algebras** (`[KleeneAlgebra K]`, instantiated in particular by `Language α`): proves the
  nested-star identity
  `(α * β∗ * γ + δ)∗ = δ∗ * α * (β + γ * δ∗ * α)∗ * γ * δ∗ + δ∗`
  (`kleene_star_nested`), and establishes closure of the two-family normal form
  `x ↦ a * x * b + c` (`evalRegLinear1`) and `x ↦ p * (a * x * b + c)∗ * q + d` (`evalRegLinear2`)
  under all elementary context generators and function composition.
* **General semirings without `0`, `1`, or commutativity**
  (`[AddSemigroup R] [Semigroup R] [LeftDistribClass R] [RightDistribClass R]`): formalizes the
  16-form optional-parameter representation `x ↦ c₁? + (a? * x * b?) + c₂?` (`evalSemiringLinear`)
  and proves exact closure under all elementary generators and composition
  (`evalSemiringLinear_comp`).

## Main definitions

* `evalRegLinear1`, `evalRegLinear2`: normal-form linear term functions over a `KleeneAlgebra`.
* `optMulL`, `optMulR`, `optAddL`, `optAddR`, `optMul`, `optAdd`, `optScaleL`, `optScaleR`,
  `evalSemiringLinear`: 16-form linear term functions over a general semiring without `0`, `1`,
  or commutativity.

## Main results

* `kleene_star_nested`: nested Kleene star elimination identity in any `KleeneAlgebra`.
* `evalRegLinear1_comp_linear1`, `evalRegLinear1_comp_linear2`,
  `evalRegLinear2_comp_linear1`, `evalRegLinear2_comp_linear2`: composition closure of Kleene
  algebra linear term functions.
* `evalSemiringLinear_comp`: composition closure of 16-form linear term functions over arbitrary
  semirings without `0`, `1`, or commutativity.
-/

public section

namespace CslibFrontier.Computability.Circuit.Algebraic

open scoped _root_.Computability

/-! ### Kleene algebra nested-star identity and linear term functions -/

/-- Nested Kleene star elimination identity in any `KleeneAlgebra`:
`(α * β∗ * γ + δ)∗ = δ∗ * α * (β + γ * δ∗ * α)∗ * γ * δ∗ + δ∗`. -/
theorem kleene_star_nested {K : Type*} [KleeneAlgebra K] (α β γ δ : K) :
    (α * β∗ * γ + δ)∗ = δ∗ * α * (β + γ * δ∗ * α)∗ * γ * δ∗ + δ∗ := by
  let L := (α * β∗ * γ + δ)∗
  let M := (β + γ * δ∗ * α)∗
  have hδ_le_L : δ∗ ≤ L := kstar_mono (by rw [add_eq_sup]; exact le_sup_right)
  have habg_le_L : α * β∗ * γ ≤ L := le_trans (by rw [add_eq_sup]; exact le_sup_left) le_kstar
  have hL_mul_L : L * L ≤ L := le_of_eq (kstar_mul_kstar _)
  have hβ_le_M : β∗ ≤ M := kstar_mono (by rw [add_eq_sup]; exact le_sup_left)
  have hgda_le_M : γ * δ∗ * α ≤ M := le_trans (by rw [add_eq_sup]; exact le_sup_right) le_kstar
  have hM_mul_M : M * M ≤ M := le_of_eq (kstar_mul_kstar _)
  have h1_le_δs : (1 : K) ≤ δ∗ := one_le_kstar
  have h1_le_βs : (1 : K) ≤ β∗ := one_le_kstar
  have hle_left : ∀ x y : K, x ≤ x + y := fun x y => by rw [add_eq_sup]; exact le_sup_left
  have hle_right : ∀ x y : K, y ≤ x + y := fun x y => by rw [add_eq_sup]; exact le_sup_right
  apply le_antisymm
  · refine kstar_le_of_mul_le_right (le_trans h1_le_δs (hle_right _ _)) ?_
    rw [add_mul]
    refine add_le ?_ ?_
    · rw [mul_add]
      refine add_le ?_ ?_
      · have h1 : α * β∗ * γ * (δ∗ * α * M * γ * δ∗) =
            (1 * α) * (β∗ * (γ * δ∗ * α) * M) * γ * δ∗ := by simp only [one_mul, mul_assoc]
        have h2 : (1 * α) * (β∗ * (γ * δ∗ * α) * M) * γ * δ∗ ≤
            (δ∗ * α) * (M * M * M) * γ * δ∗ := by gcongr
        have h3 : M * M * M ≤ M := (by gcongr : M * M * M ≤ M * M).trans hM_mul_M
        have h4 : (δ∗ * α) * (M * M * M) * γ * δ∗ ≤ δ∗ * α * M * γ * δ∗ := by gcongr
        exact le_trans (h1 ▸ h2.trans h4) (hle_left _ _)
      · have h1 : α * β∗ * γ * δ∗ = (1 * α) * β∗ * γ * δ∗ := by simp only [one_mul]
        have h2 : (1 * α) * β∗ * γ * δ∗ ≤ (δ∗ * α) * M * γ * δ∗ := by gcongr
        exact le_trans (h1 ▸ h2) (hle_left _ _)
    · rw [mul_add]
      refine add_le ?_ ?_
      · have h1 : δ * (δ∗ * α * M * γ * δ∗) = (δ * δ∗) * α * M * γ * δ∗ := by
          simp only [mul_assoc]
        have h2 : (δ * δ∗) * α * M * γ * δ∗ ≤ δ∗ * α * M * γ * δ∗ := by
          have := mul_kstar_le_kstar (a := δ); gcongr
        exact le_trans (h1 ▸ h2) (hle_left _ _)
      · exact le_trans mul_kstar_le_kstar (hle_right _ _)
  · refine add_le ?_ hδ_le_L
    have hcore : δ∗ * α * M ≤ L * α * β∗ := by
      refine mul_kstar_le ?_ ?_
      · have h1 : δ∗ * α = δ∗ * α * 1 := (mul_one _).symm
        exact h1 ▸ by gcongr
      · rw [mul_add]
        refine add_le ?_ ?_
        · have h1 : L * α * β∗ * β = L * α * (β∗ * β) := by simp only [mul_assoc]
          have h2 : β∗ * β ≤ β∗ := kstar_mul_le_kstar
          exact h1 ▸ by gcongr
        · have h1 : L * α * β∗ * (γ * δ∗ * α) = (L * (α * β∗ * γ) * δ∗) * α * 1 := by
            simp only [mul_one, mul_assoc]
          have h2 : L * (α * β∗ * γ) * δ∗ ≤ L := by
            have h2a : L * (α * β∗ * γ) * δ∗ ≤ L * L * L := by gcongr
            exact h2a.trans ((by gcongr : L * L * L ≤ L * L).trans hL_mul_L)
          exact h1 ▸ by gcongr
    have hstep : δ∗ * α * M * γ * δ∗ ≤ (L * (α * β∗ * γ)) * δ∗ := by
      have h1 : (L * α * β∗) * γ * δ∗ = (L * (α * β∗ * γ)) * δ∗ := by simp only [mul_assoc]
      exact h1 ▸ by gcongr
    have hfin : (L * (α * β∗ * γ)) * δ∗ ≤ L := by
      have h1 : (L * (α * β∗ * γ)) * δ∗ ≤ (L * L) * L := by gcongr
      exact h1.trans ((by gcongr : L * L * L ≤ L * L).trans hL_mul_L)
    exact hstep.trans hfin

/-- Star-free linear term function `x ↦ a * x * b + c` over a Kleene algebra `K`. -/
@[expose] def evalRegLinear1 {K : Type*} [KleeneAlgebra K] (a b c : K) : K → K :=
  fun x => a * x * b + c

/-- Starred linear term function `x ↦ p * (a * x * b + c)∗ * q + d` over a Kleene algebra `K`. -/
@[expose] def evalRegLinear2 {K : Type*} [KleeneAlgebra K] (a b c p q d : K) : K → K :=
  fun x => p * (a * x * b + c)∗ * q + d

/-- Elementary Kleene-star context `x ↦ x∗` in `evalRegLinear2` form. -/
theorem evalRegLinear2_star_ctx {K : Type*} [KleeneAlgebra K] (x : K) :
    evalRegLinear2 (1 : K) 1 0 1 1 0 x = x∗ := by
  simp [evalRegLinear2]

/-- Right-union context `x ↦ x + y` in `evalRegLinear1` form. -/
theorem evalRegLinear1_add_left {K : Type*} [KleeneAlgebra K] (y x : K) :
    evalRegLinear1 (1 : K) 1 y x = x + y := by
  simp [evalRegLinear1]

/-- Left-union context `x ↦ y + x` in `evalRegLinear1` form. -/
theorem evalRegLinear1_add_right {K : Type*} [KleeneAlgebra K] (y x : K) :
    evalRegLinear1 (1 : K) 1 y x = y + x := by
  simp [evalRegLinear1, sup_comm]

/-- Right-multiplication context `x ↦ x * y` in `evalRegLinear1` form. -/
theorem evalRegLinear1_mul_left {K : Type*} [KleeneAlgebra K] (y x : K) :
    evalRegLinear1 (1 : K) y 0 x = x * y := by
  simp [evalRegLinear1]

/-- Left-multiplication context `x ↦ y * x` in `evalRegLinear1` form. -/
theorem evalRegLinear1_mul_right {K : Type*} [KleeneAlgebra K] (y x : K) :
    evalRegLinear1 y (1 : K) 0 x = y * x := by
  simp [evalRegLinear1]

/-- Composition of two star-free Kleene linear term functions stays star-free. -/
theorem evalRegLinear1_comp_linear1 {K : Type*} [KleeneAlgebra K]
    (a₂ b₂ c₂ a₁ b₁ c₁ x : K) :
    evalRegLinear1 a₂ b₂ c₂ (evalRegLinear1 a₁ b₁ c₁ x) =
      evalRegLinear1 (a₂ * a₁) (b₁ * b₂) ((a₂ * c₁) * b₂ + c₂) x := by
  simp only [evalRegLinear1, mul_add, add_mul, mul_assoc, add_assoc]

/-- Composition of a star-free and a starred Kleene linear term function is starred. -/
theorem evalRegLinear1_comp_linear2 {K : Type*} [KleeneAlgebra K]
    (a₂ b₂ c₂ a₁ b₁ c₁ p₁ q₁ d₁ x : K) :
    evalRegLinear1 a₂ b₂ c₂ (evalRegLinear2 a₁ b₁ c₁ p₁ q₁ d₁ x) =
      evalRegLinear2 a₁ b₁ c₁ (a₂ * p₁) (q₁ * b₂) ((a₂ * d₁) * b₂ + c₂) x := by
  simp only [evalRegLinear1, evalRegLinear2, mul_add, add_mul, mul_assoc, add_assoc]

/-- Composition of a starred and a star-free Kleene linear term function is starred. -/
theorem evalRegLinear2_comp_linear1 {K : Type*} [KleeneAlgebra K]
    (a₂ b₂ c₂ p₂ q₂ d₂ a₁ b₁ c₁ x : K) :
    evalRegLinear2 a₂ b₂ c₂ p₂ q₂ d₂ (evalRegLinear1 a₁ b₁ c₁ x) =
      evalRegLinear2 (a₂ * a₁) (b₁ * b₂) ((a₂ * c₁) * b₂ + c₂) p₂ q₂ d₂ x := by
  simp only [evalRegLinear1, evalRegLinear2, mul_add, add_mul, mul_assoc, add_assoc]

/-- Composition of two starred Kleene linear term functions remains in `evalRegLinear2` form via
`kleene_star_nested`. -/
theorem evalRegLinear2_comp_linear2 {K : Type*} [KleeneAlgebra K]
    (a₂ b₂ c₂ p₂ q₂ d₂ a₁ b₁ c₁ p₁ q₁ d₁ x : K) :
    evalRegLinear2 a₂ b₂ c₂ p₂ q₂ d₂ (evalRegLinear2 a₁ b₁ c₁ p₁ q₁ d₁ x) =
      let p' := a₂ * p₁
      let q' := q₁ * b₂
      let d' := (a₂ * d₁) * b₂ + c₂
      let s := d'∗
      let t := s * p'
      evalRegLinear2 a₁ b₁ (c₁ + q' * t) (p₂ * t) ((q' * s) * q₂) ((p₂ * s) * q₂ + d₂) x := by
  simp only [evalRegLinear2]
  have hinner : a₂ * (p₁ * (a₁ * x * b₁ + c₁)∗ * q₁ + d₁) * b₂ + c₂ =
      (a₂ * p₁) * (a₁ * x * b₁ + c₁)∗ * (q₁ * b₂) + ((a₂ * d₁) * b₂ + c₂) := by
    simp only [mul_add, add_mul, mul_assoc, add_assoc]
  rw [hinner, kleene_star_nested]
  simp only [mul_add, add_mul, mul_assoc, add_assoc]

/-! ### 16-form linear term functions over general semirings without `0`, `1`, or commutativity -/

/-- Left-multiplication by an optional semiring element. -/
@[expose] def optMulL {R : Type*} [Mul R] (a : Option R) (x : R) : R :=
  match a with
  | none => x
  | some a' => a' * x

/-- Right-multiplication by an optional semiring element. -/
@[expose] def optMulR {R : Type*} [Mul R] (x : R) (b : Option R) : R :=
  match b with
  | none => x
  | some b' => x * b'

/-- Left-addition of an optional semiring element. -/
@[expose] def optAddL {R : Type*} [Add R] (c : Option R) (x : R) : R :=
  match c with
  | none => x
  | some c' => c' + x

/-- Right-addition of an optional semiring element. -/
@[expose] def optAddR {R : Type*} [Add R] (x : R) (c : Option R) : R :=
  match c with
  | none => x
  | some c' => x + c'

/-- Monoid multiplication on `Option R` adjoining a formal unit `none`. -/
@[expose] def optMul {R : Type*} [Mul R] (u v : Option R) : Option R :=
  match u, v with
  | none, x => x
  | x, none => x
  | some u', some v' => some (u' * v')

/-- Monoid addition on `Option R` adjoining a formal zero `none`. -/
@[expose] def optAdd {R : Type*} [Add R] (u v : Option R) : Option R :=
  match u, v with
  | none, x => x
  | x, none => x
  | some u', some v' => some (u' + v')

/-- Left-scale an optional element by an optional multiplier. -/
@[expose] def optScaleL {R : Type*} [Mul R] (a v : Option R) : Option R :=
  v.map (optMulL a)

/-- Right-scale an optional element by an optional multiplier. -/
@[expose] def optScaleR {R : Type*} [Mul R] (v b : Option R) : Option R :=
  v.map (fun y => optMulR y b)

/-- Evaluate a 16-form linear term function `x ↦ c₁? + (a? * x * b?) + c₂?` over an arbitrary
semiring without `0`, `1`, or commutativity of `+` or `*`. -/
@[expose] def evalSemiringLinear {R : Type*} [AddSemigroup R] [Semigroup R]
    (a b c₁ c₂ : Option R) (x : R) : R :=
  optAddR (optAddL c₁ (optMulR (optMulL a x) b)) c₂

theorem optMul_isSome {R : Type*} [Mul R] (u v : Option R) :
    (optMul u v).isSome = (u.isSome || v.isSome) := by
  cases u <;> cases v <;> rfl

theorem optAdd_isSome {R : Type*} [Add R] (u v : Option R) :
    (optAdd u v).isSome = (u.isSome || v.isSome) := by
  cases u <;> cases v <;> rfl

theorem optScaleL_isSome {R : Type*} [Mul R] (a v : Option R) :
    (optScaleL a v).isSome = v.isSome := by
  cases v <;> rfl

theorem optScaleR_isSome {R : Type*} [Mul R] (v b : Option R) :
    (optScaleR v b).isSome = v.isSome := by
  cases v <;> rfl

private theorem optMulL_optMulL {R : Type*} [Semigroup R] (a₂ a₁ : Option R) (x : R) :
    optMulL a₂ (optMulL a₁ x) = optMulL (optMul a₂ a₁) x := by
  cases a₂ <;> cases a₁ <;> simp [optMulL, optMul, mul_assoc]

private theorem optMulR_optMulR {R : Type*} [Semigroup R] (x : R) (b₁ b₂ : Option R) :
    optMulR (optMulR x b₁) b₂ = optMulR x (optMul b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> simp [optMulR, optMul, mul_assoc]

private theorem optMulL_optMulR_comm {R : Type*} [Semigroup R] (a : Option R) (x : R)
    (b : Option R) :
    optMulL a (optMulR x b) = optMulR (optMulL a x) b := by
  cases a <;> cases b <;> simp [optMulL, optMulR, mul_assoc]

private theorem optMulL_optAddL {R : Type*} [Mul R] [Add R] [LeftDistribClass R]
    (a c : Option R) (x : R) :
    optMulL a (optAddL c x) = optAddL (optScaleL a c) (optMulL a x) := by
  cases a <;> cases c <;> simp [optMulL, optAddL, optScaleL, left_distrib]

private theorem optMulL_optAddR {R : Type*} [Mul R] [Add R] [LeftDistribClass R]
    (a : Option R) (x : R) (c : Option R) :
    optMulL a (optAddR x c) = optAddR (optMulL a x) (optScaleL a c) := by
  cases a <;> cases c <;> simp [optMulL, optAddR, optScaleL, left_distrib]

private theorem optMulR_optAddL {R : Type*} [Mul R] [Add R] [RightDistribClass R]
    (c : Option R) (x : R) (b : Option R) :
    optMulR (optAddL c x) b = optAddL (optScaleR c b) (optMulR x b) := by
  cases b <;> cases c <;> simp [optMulR, optAddL, optScaleR, right_distrib]

private theorem optMulR_optAddR {R : Type*} [Mul R] [Add R] [RightDistribClass R]
    (x : R) (c b : Option R) :
    optMulR (optAddR x c) b = optAddR (optMulR x b) (optScaleR c b) := by
  cases b <;> cases c <;> simp [optMulR, optAddR, optScaleR, right_distrib]

private theorem optAddL_optAddL {R : Type*} [AddSemigroup R] (u v : Option R) (x : R) :
    optAddL u (optAddL v x) = optAddL (optAdd u v) x := by
  cases u <;> cases v <;> simp [optAddL, optAdd, add_assoc]

private theorem optAddR_optAddR {R : Type*} [AddSemigroup R] (x : R) (u v : Option R) :
    optAddR (optAddR x u) v = optAddR x (optAdd u v) := by
  cases u <;> cases v <;> simp [optAddR, optAdd, add_assoc]

private theorem optAddL_optAddR_comm {R : Type*} [AddSemigroup R] (u : Option R) (x : R)
    (v : Option R) :
    optAddL u (optAddR x v) = optAddR (optAddL u x) v := by
  cases u <;> cases v <;> simp [optAddL, optAddR, add_assoc]

/-- Right-addition context `x ↦ x + y` in 16-form representation. -/
theorem evalSemiringLinear_add_left {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLinear none none none (some y) x = x + y := rfl

/-- Left-addition context `x ↦ y + x` in 16-form representation. -/
theorem evalSemiringLinear_add_right {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLinear none none (some y) none x = y + x := rfl

/-- Right-multiplication context `x ↦ x * y` in 16-form representation. -/
theorem evalSemiringLinear_mul_left {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLinear none (some y) none none x = x * y := rfl

/-- Left-multiplication context `x ↦ y * x` in 16-form representation. -/
theorem evalSemiringLinear_mul_right {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLinear (some y) none none none x = y * x := rfl

/-- Exact composition closure of 16-form linear term functions over any semiring `(R, +, *)`
without assuming `0`, `1`, or commutativity of `+` or `*`. -/
theorem evalSemiringLinear_comp {R : Type*} [AddSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R]
    (a₂ b₂ c₁₂ c₂₂ a₁ b₁ c₁₁ c₂₁ : Option R) (x : R) :
    evalSemiringLinear a₂ b₂ c₁₂ c₂₂ (evalSemiringLinear a₁ b₁ c₁₁ c₂₁ x) =
      evalSemiringLinear
        (optMul a₂ a₁)
        (optMul b₁ b₂)
        (optAdd c₁₂ (optScaleR (optScaleL a₂ c₁₁) b₂))
        (optAdd (optScaleR (optScaleL a₂ c₂₁) b₂) c₂₂) x := by
  unfold evalSemiringLinear
  rw [optMulL_optAddR, optMulL_optAddL, optMulL_optMulR_comm, optMulL_optMulL]
  rw [optMulR_optAddR, optMulR_optAddL, optMulR_optMulR]
  rw [optAddL_optAddR_comm, optAddL_optAddL, optAddR_optAddR]

end CslibFrontier.Computability.Circuit.Algebraic
