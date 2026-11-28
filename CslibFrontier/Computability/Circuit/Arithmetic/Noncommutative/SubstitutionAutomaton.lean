module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Nondeterministic substitution automata and Kronecker matrix composition

This module defines finite nondeterministic substitution automata (`SubstitutionNFA`) over a free
algebra `FreeAlgebra K X` and formalizes iterated Kronecker composition of linear matrix
substitutions (`LinearMatrixSub`, `kroneckerCompose`, `SubChain`,
`SubChain.composing_substitution_matrices`).

## Main definitions

* `SubstitutionNFA`: a finite substitution automaton with state space `Q`, alphabet `X`, transition
  matrices `mat : X → Matrix Q Q A`, start state `start`, and accepting set `accept`.
* `LinearMatrixSub`: a family of matrices `M_x = ∑ z, coeff x z · z` linear in a target alphabet.
* `kroneckerCompose`: one-step Kronecker composition `C_x = ∑ z, coeff x z ⊗ M₂ z`.
* `SubChain`: a composable chain of `k` linear matrix substitutions of dimensions `d_1, ..., d_k`.

## Main results

* `eval_kroneckerCompose_apply`: exact two-step Kronecker composition identity at every entry.
* `eval_kroneckerCompose_sum`: multi-entry accepting-state Kronecker composition identity.
* `SubChain.composing_substitution_matrices`: collapsing a `k`-step chain into a single matrix
  substitution of dimension `∏ i, d_i` via iterated Kronecker products.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative

open FreeAlgebra

/-- A finite nondeterministic substitution automaton with state space `Q`, input alphabet `X`, and
transition entries in a `K`-algebra `A`. -/
structure SubstitutionNFA (Q X A : Type*) where
  /-- Transition matrix for each input variable `x ∈ X`. -/
  mat : X → Matrix Q Q A
  /-- Designated initial state. -/
  start : Q
  /-- Finite set of accepting states. -/
  accept : Finset Q

namespace SubstitutionNFA

variable {K Q X A : Type*} [CommSemiring K] [Fintype Q] [DecidableEq Q] [Semiring A] [Algebra K A]

/-- Evaluation of a substitution automaton on a non-commutative word `w : FreeMonoid X`. -/
def evalWord (𝒜 : SubstitutionNFA Q X A) (w : FreeMonoid X) : Matrix Q Q A :=
  FreeMonoid.lift 𝒜.mat w

/-- Evaluation of a substitution automaton on a non-commutative polynomial `f : FreeAlgebra K X`. -/
noncomputable def evalPoly (𝒜 : SubstitutionNFA Q X A) :
    FreeAlgebra K X →ₐ[K] Matrix Q Q A :=
  FreeAlgebra.lift K 𝒜.mat

/-- Output of a substitution automaton on `f`: sum of `(start, t)` entries over `t ∈ accept`. -/
noncomputable def output (𝒜 : SubstitutionNFA Q X A) (f : FreeAlgebra K X) : A :=
  ∑ t ∈ 𝒜.accept, 𝒜.evalPoly f 𝒜.start t

/-- Evaluating a single variable `ι K x` yields `𝒜.mat x`. -/
@[simp] theorem evalPoly_ι (𝒜 : SubstitutionNFA Q X A) (x : X) :
    𝒜.evalPoly (FreeAlgebra.ι K x) = 𝒜.mat x :=
  FreeAlgebra.lift_ι_apply 𝒜.mat x

/-- `evalWord` on the empty word is the identity matrix. -/
@[simp] theorem evalWord_one (𝒜 : SubstitutionNFA Q X A) : 𝒜.evalWord 1 = 1 := by
  rw [evalWord, map_one]

/-- `evalWord` on a single letter `of x` is the transition matrix `𝒜.mat x`. -/
@[simp] theorem evalWord_of (𝒜 : SubstitutionNFA Q X A) (x : X) :
    𝒜.evalWord (FreeMonoid.of x) = 𝒜.mat x := by
  rw [evalWord, FreeMonoid.lift_eval_of]

/-- `evalWord` is multiplicative on word concatenation. -/
theorem evalWord_mul (𝒜 : SubstitutionNFA Q X A) (u v : FreeMonoid X) :
    𝒜.evalWord (u * v) = 𝒜.evalWord u * 𝒜.evalWord v := by
  simp only [evalWord, map_mul]

/-- Evaluating a monomial `FreeMonoid.lift (ι K) w` equals `𝒜.evalWord w`. -/
theorem evalPoly_monomial (𝒜 : SubstitutionNFA Q X A) (w : FreeMonoid X) :
    𝒜.evalPoly (FreeMonoid.lift (FreeAlgebra.ι K) w) = 𝒜.evalWord w := by
  have h : ∀ l : List X,
      𝒜.evalPoly (FreeMonoid.lift (FreeAlgebra.ι K) (FreeMonoid.ofList l)) =
        𝒜.evalWord (FreeMonoid.ofList l) := by
    intro l
    induction l with
    | nil => simp [evalWord]
    | cons x xs ih =>
      rw [FreeMonoid.ofList_cons, map_mul, map_mul, evalWord, map_mul]
      simp only [FreeMonoid.lift_eval_of, evalPoly_ι]
      rw [← evalWord, ih]
  rw [← FreeMonoid.ofList_toList w]
  exact h w.toList

/-- Evaluating the zero polynomial always produces output `0`. -/
@[simp] theorem output_zero (𝒜 : SubstitutionNFA Q X A) : 𝒜.output (0 : FreeAlgebra K X) = 0 := by
  simp [output]

/-- `output` is additive in `f`. -/
theorem output_add (𝒜 : SubstitutionNFA Q X A) (f g : FreeAlgebra K X) :
    𝒜.output (f + g) = 𝒜.output f + 𝒜.output g := by
  simp [output, Finset.sum_add_distrib]

/-- `output` is `K`-homogeneous in `f`. -/
theorem output_smul (𝒜 : SubstitutionNFA Q X A) (c : K) (f : FreeAlgebra K X) :
    𝒜.output (c • f) = c • 𝒜.output f := by
  simp [output, Finset.smul_sum]

end SubstitutionNFA

/-- A linear matrix substitution from alphabet `X` into `Q × Q` matrices over `FreeAlgebra K Z`,
represented by its scalar coefficient matrices `coeff x z : Matrix Q Q K`. -/
structure LinearMatrixSub (K : Type*) [CommSemiring K] (Q X Z : Type*) [Fintype Z] where
  /-- Scalar matrix multiplying the variable `z ∈ Z` in the image of `x ∈ X`. -/
  coeff : X → Z → Matrix Q Q K

namespace LinearMatrixSub

variable {K Q X Z : Type*} [CommSemiring K] [Fintype Z]

/-- The matrix `∑ z, L.coeff x z · ι K z` over `FreeAlgebra K Z`. -/
noncomputable def toMatrix (L : LinearMatrixSub K Q X Z) (x : X) :
    Matrix Q Q (FreeAlgebra K Z) :=
  Matrix.of fun p q => ∑ z : Z, L.coeff x z p q • FreeAlgebra.ι K z

/-- Evaluating `f : FreeAlgebra K X` at the linear substitution matrices `L.toMatrix`. -/
noncomputable def eval [Fintype Q] [DecidableEq Q] (L : LinearMatrixSub K Q X Z) :
    FreeAlgebra K X →ₐ[K] Matrix Q Q (FreeAlgebra K Z) :=
  FreeAlgebra.lift K L.toMatrix

/-- Entry `(p, q)` of `L.toMatrix x` is `∑ z, L.coeff x z p q • ι K z`. -/
@[simp] theorem toMatrix_apply (L : LinearMatrixSub K Q X Z) (x : X) (p q : Q) :
    L.toMatrix x p q = ∑ z : Z, L.coeff x z p q • FreeAlgebra.ι K z := by
  rw [toMatrix]
  rfl

/-- Evaluating a single variable `ι K x` under `L.eval` gives `L.toMatrix x`. -/
@[simp] theorem eval_ι [Fintype Q] [DecidableEq Q] (L : LinearMatrixSub K Q X Z) (x : X) :
    L.eval (FreeAlgebra.ι K x) = L.toMatrix x :=
  FreeAlgebra.lift_ι_apply L.toMatrix x

end LinearMatrixSub

/-- Compose a linear matrix substitution `L : LinearMatrixSub K Q₁ X Z` with a matrix substitution
`M₂ : Z → Matrix Q₂ Q₂ A` into a single `Q₁ × Q₂` matrix substitution via
`∑ z, L.coeff x z ⊗ M₂ z`. -/
def kroneckerCompose {K Q₁ Q₂ X Z A : Type*} [CommSemiring K] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A) (x : X) :
    Matrix (Q₁ × Q₂) (Q₁ × Q₂) A :=
  ∑ z : Z, Matrix.kroneckerMap (· • ·) (L.coeff x z) (M₂ z)

/-- Entrywise formula for `kroneckerCompose`. -/
theorem kroneckerCompose_apply {K Q₁ Q₂ X Z A : Type*} [CommSemiring K] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A) (x : X)
    (p₁ q₁ : Q₁) (p₂ q₂ : Q₂) :
    kroneckerCompose L M₂ x (p₁, p₂) (q₁, q₂) =
      ∑ z : Z, L.coeff x z p₁ q₁ • M₂ z p₂ q₂ := by
  simp [kroneckerCompose, Matrix.sum_apply, Matrix.kroneckerMap_apply]

/-- The block-matrix `K`-algebra homomorphism induced by applying `φ : B →ₐ[K] Matrix Q₂ Q₂ A`
entrywise to `Matrix Q₁ Q₁ B`. -/
private def blockEvalAlgHom {K Q₁ Q₂ B A : Type*} [CommSemiring K]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    [Semiring B] [Algebra K B] [Semiring A] [Algebra K A]
    (φ : B →ₐ[K] Matrix Q₂ Q₂ A) :
    Matrix Q₁ Q₁ B →ₐ[K] Matrix (Q₁ × Q₂) (Q₁ × Q₂) A where
  toFun M := Matrix.of fun p q => φ (M p.1 q.1) p.2 q.2
  map_one' := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    by_cases h1 : p₁ = q₁
    · subst h1
      simp [Matrix.one_apply]
    · simp [Matrix.one_apply, h1]
  map_mul' M N := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Matrix.sum_apply]
    rw [Fintype.sum_prod_type]
  map_zero' := by ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩; simp
  map_add' M N := by ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩; simp
  commutes' c := by
    ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    by_cases h1 : p₁ = q₁
    · subst h1
      by_cases h2 : p₂ = q₂
      · subst h2
        simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
      · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h2]
    · simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, h1]

/-- Two-step Kronecker matrix composition identity: evaluating `f` on `kroneckerCompose L M₂` at
entry `((p₁, p₂), (q₁, q₂))` equals sequentially evaluating `f` on `L`, taking entry `(p₁, q₁)`,
evaluating on `M₂`, and taking entry `(p₂, q₂)`. -/
theorem eval_kroneckerCompose_apply {K Q₁ Q₂ X Z A : Type*} [CommSemiring K]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A)
    (f : FreeAlgebra K X) (p₁ q₁ : Q₁) (p₂ q₂ : Q₂) :
    FreeAlgebra.lift K (kroneckerCompose L M₂) f (p₁, p₂) (q₁, q₂) =
      FreeAlgebra.lift K M₂ (L.eval f p₁ q₁) p₂ q₂ := by
  let ψ := blockEvalAlgHom (Q₁ := Q₁) (FreeAlgebra.lift K M₂)
  have hhom : FreeAlgebra.lift K (kroneckerCompose L M₂) = ψ.comp L.eval := by
    apply FreeAlgebra.hom_ext
    funext x
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply,
      LinearMatrixSub.eval_ι, kroneckerCompose_apply, ψ, blockEvalAlgHom, AlgHom.coe_mk,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply,
      LinearMatrixSub.toMatrix_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply]
  have hval := congrArg (fun M => M (p₁, p₂) (q₁, q₂)) (congrArg (fun h => h f) hhom)
  simpa [ψ, blockEvalAlgHom] using hval

/-- Multi-entry two-step matrix composition identity: summing over product accepting states
`F₁ × F₂` of `kroneckerCompose L M₂` equals sequentially taking the `F₁`-sum output of `L`
followed by the `F₂`-sum output of `M₂`. -/
theorem eval_kroneckerCompose_sum {K Q₁ Q₂ X Z A : Type*} [CommSemiring K]
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] [Fintype Z]
    [Semiring A] [Algebra K A]
    (L : LinearMatrixSub K Q₁ X Z) (M₂ : Z → Matrix Q₂ Q₂ A)
    (f : FreeAlgebra K X) (p₁ : Q₁) (p₂ : Q₂) (F₁ : Finset Q₁) (F₂ : Finset Q₂) :
    ∑ q ∈ F₁ ×ˢ F₂, FreeAlgebra.lift K (kroneckerCompose L M₂) f (p₁, p₂) q =
      ∑ q₂ ∈ F₂, FreeAlgebra.lift K M₂ (∑ q₁ ∈ F₁, L.eval f p₁ q₁) p₂ q₂ := by
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [map_sum]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  exact eval_kroneckerCompose_apply L M₂ f p₁ q₁ p₂ q₂

/-- Composing two linear matrix substitutions yields a linear matrix substitution on `Q₁ × Q₂`. -/
def LinearMatrixSub.comp {K Q₁ Q₂ X Z W : Type*} [CommSemiring K]
    [Fintype Z] [Fintype W]
    (L₁ : LinearMatrixSub K Q₁ X Z) (L₂ : LinearMatrixSub K Q₂ Z W) :
    LinearMatrixSub K (Q₁ × Q₂) X W where
  coeff x w := ∑ z : Z, Matrix.kronecker (L₁.coeff x z) (L₂.coeff z w)

/-- The matrix of `L₁.comp L₂` agrees with `kroneckerCompose L₁ L₂.toMatrix`. -/
theorem LinearMatrixSub.toMatrix_comp {K Q₁ Q₂ X Z W : Type*} [CommSemiring K]
    [Fintype Z] [Fintype W]
    (L₁ : LinearMatrixSub K Q₁ X Z) (L₂ : LinearMatrixSub K Q₂ Z W) (x : X) :
    (L₁.comp L₂).toMatrix x = kroneckerCompose L₁ L₂.toMatrix x := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [toMatrix_apply, LinearMatrixSub.comp, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, kroneckerCompose_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

/-- Reindexing the state space of a linear matrix substitution along an equivalence `e : Q ≃ Q'`. -/
def LinearMatrixSub.reindex {K Q Q' X Z : Type*} [CommSemiring K] [Fintype Z]
    (e : Q ≃ Q') (L : LinearMatrixSub K Q X Z) : LinearMatrixSub K Q' X Z where
  coeff x z := Matrix.reindex e e (L.coeff x z)

/-- The `K`-algebra homomorphism induced by reindexing rows and columns along `e : Q ≃ Q'`. -/
private def reindexMatrixAlgHom {K Q Q' A : Type*} [CommSemiring K]
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    [Semiring A] [Algebra K A] (e : Q ≃ Q') :
    Matrix Q Q A →ₐ[K] Matrix Q' Q' A where
  toFun M := Matrix.reindex e e M
  map_one' := by ext p q; simp [Matrix.one_apply]
  map_mul' M N := by
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ fun r => by simp
  map_zero' := by ext p q; simp
  map_add' M N := by ext p q; simp
  commutes' c := by
    ext p q
    by_cases h : p = q
    · subst h; simp [Algebra.algebraMap_eq_smul_one]
    · simp [Algebra.algebraMap_eq_smul_one, h]

/-- Evaluating a reindexed linear matrix substitution commutes with `Matrix.reindex`. -/
theorem LinearMatrixSub.eval_reindex {K Q Q' X Z : Type*} [CommSemiring K]
    [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q'] [Fintype Z]
    (e : Q ≃ Q') (L : LinearMatrixSub K Q X Z) (f : FreeAlgebra K X) (p q : Q') :
    (L.reindex e).eval f p q = L.eval f (e.symm p) (e.symm q) := by
  let ψ := reindexMatrixAlgHom (K := K) (A := FreeAlgebra K Z) e
  have hhom : (L.reindex e).eval = ψ.comp L.eval := by
    apply FreeAlgebra.hom_ext
    funext x
    ext a b
    simp [LinearMatrixSub.reindex, ψ, reindexMatrixAlgHom]
  have hval := congrArg (fun M => M p q) (congrArg (fun h => h f) hhom)
  simpa [ψ, reindexMatrixAlgHom] using hval

/-- A composable chain of `k` linear matrix substitutions of positive dimensions `d_1, ..., d_k`. -/
inductive SubChain (K : Type*) [CommSemiring K] : ℕ → ℕ → ℕ → Type _ where
  /-- Single substitution step (`k = 1`) of positive dimension `d`. -/
  | single {n₀ n₁ d : ℕ} (hd : 0 < d) (L : LinearMatrixSub K (Fin d) (Fin n₀) (Fin n₁)) :
      SubChain K 1 n₀ n₁
  /-- Append one more substitution step of positive dimension `d` to a `k`-step chain. -/
  | snoc {k n₀ n₁ n₂ d : ℕ} (hd : 0 < d)
      (init : SubChain K k n₀ n₁)
      (last : LinearMatrixSub K (Fin d) (Fin n₁) (Fin n₂)) :
      SubChain K (k + 1) n₀ n₂

namespace SubChain

variable {K : Type*} [CommSemiring K]

/-- Product of the matrix dimensions in the chain. -/
def prodDim : {k n₀ n₁ : ℕ} → SubChain K k n₀ n₁ → ℕ
  | _, _, _, .single (d := d) _ _ => d
  | _, _, _, .snoc (d := d) _ init _ => init.prodDim * d

/-- The product dimension of a chain is strictly positive. -/
theorem prodDim_pos : {k n₀ n₁ : ℕ} → (ch : SubChain K k n₀ n₁) → 0 < ch.prodDim
  | _, _, _, .single hd _ => hd
  | _, _, _, .snoc hd init _ => Nat.mul_pos init.prodDim_pos hd

/-- Sequential evaluation along the chain, taking the `(0, d_i - 1)` entry at each step. -/
noncomputable def seqEval : {k n₀ n₁ : ℕ} → (ch : SubChain K k n₀ n₁) →
    FreeAlgebra K (Fin n₀) → FreeAlgebra K (Fin n₁)
  | _, _, _, .single hd L, f =>
      L.eval f ⟨0, hd⟩ ⟨_ - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  | _, _, _, .snoc hd init last, f =>
      last.eval (init.seqEval f) ⟨0, hd⟩ ⟨_ - 1, Nat.sub_lt hd Nat.zero_lt_one⟩

private def prodFinEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) :=
  finProdFinEquiv

private theorem prodFinEquiv_symm_zero {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (prodFinEquiv a b).symm ⟨0, Nat.mul_pos ha hb⟩ = (⟨0, ha⟩, ⟨0, hb⟩) := by
  apply (prodFinEquiv a b).injective
  ext
  simp [prodFinEquiv, finProdFinEquiv]

private theorem prodFinEquiv_symm_last {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (prodFinEquiv a b).symm ⟨a * b - 1, Nat.sub_lt (Nat.mul_pos ha hb) Nat.zero_lt_one⟩ =
      (⟨a - 1, Nat.sub_lt ha Nat.zero_lt_one⟩, ⟨b - 1, Nat.sub_lt hb Nat.zero_lt_one⟩) := by
  apply (prodFinEquiv a b).injective
  ext
  simp only [Equiv.apply_symm_apply, prodFinEquiv, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hab : 1 ≤ a * b := Nat.mul_pos ha hb
  calc a * b - 1
      = (a - 1 + 1) * b - 1 := by rw [ha1]
    _ = (a - 1) * b + b - 1 := by rw [Nat.add_mul, one_mul]
    _ = (a - 1) * b + (b - 1) := by omega
    _ = b - 1 + b * (a - 1) := by rw [Nat.mul_comm, Nat.add_comm]

/-- Collapsed single linear matrix substitution of dimension `ch.prodDim` obtained by iterated
Kronecker products. -/
def collapse : {k n₀ n₁ : ℕ} → (ch : SubChain K k n₀ n₁) →
    LinearMatrixSub K (Fin ch.prodDim) (Fin n₀) (Fin n₁)
  | _, _, _, .single _ L => L
  | _, _, _, .snoc _ init last =>
      (init.collapse.comp last).reindex (prodFinEquiv init.prodDim _)

/-- Collapsing a `k`-step chain of linear matrix substitutions via iterated Kronecker products
matches the sequential `(0, d_i - 1)`-entry evaluation. -/
theorem composing_substitution_matrices {k n₀ n₁ : ℕ} (ch : SubChain K k n₀ n₁)
    (f : FreeAlgebra K (Fin n₀)) :
    ch.seqEval f =
      ch.collapse.eval f ⟨0, ch.prodDim_pos⟩
        ⟨ch.prodDim - 1, Nat.sub_lt ch.prodDim_pos Nat.zero_lt_one⟩ := by
  induction ch with
  | single hd L => rfl
  | snoc hd init last ih =>
    rename_i d
    have hre := LinearMatrixSub.eval_reindex (prodFinEquiv init.prodDim d)
      (init.collapse.comp last) f
      ⟨0, Nat.mul_pos init.prodDim_pos hd⟩
      ⟨init.prodDim * d - 1, Nat.sub_lt (Nat.mul_pos init.prodDim_pos hd) Nat.zero_lt_one⟩
    have hcomp : (init.collapse.comp last).eval =
        FreeAlgebra.lift K (kroneckerCompose init.collapse last.toMatrix) := by
      apply FreeAlgebra.hom_ext
      funext x
      simp [LinearMatrixSub.toMatrix_comp]
    calc (SubChain.snoc hd init last).seqEval f
        = last.eval (init.seqEval f) ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := rfl
      _ = last.eval (init.collapse.eval f ⟨0, init.prodDim_pos⟩
            ⟨init.prodDim - 1, Nat.sub_lt init.prodDim_pos Nat.zero_lt_one⟩)
            ⟨0, hd⟩ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by rw [ih]
      _ = FreeAlgebra.lift K (kroneckerCompose init.collapse last.toMatrix) f
            (⟨0, init.prodDim_pos⟩, ⟨0, hd⟩)
            (⟨init.prodDim - 1, Nat.sub_lt init.prodDim_pos Nat.zero_lt_one⟩,
              ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩) :=
          (eval_kroneckerCompose_apply init.collapse last.toMatrix f _ _ _ _).symm
      _ = (init.collapse.comp last).eval f
            ((prodFinEquiv init.prodDim d).symm ⟨0, Nat.mul_pos init.prodDim_pos hd⟩)
            ((prodFinEquiv init.prodDim d).symm
              ⟨init.prodDim * d - 1,
                Nat.sub_lt (Nat.mul_pos init.prodDim_pos hd) Nat.zero_lt_one⟩) := by
          rw [← hcomp, prodFinEquiv_symm_zero init.prodDim_pos hd,
            prodFinEquiv_symm_last init.prodDim_pos hd]
      _ = (SubChain.snoc hd init last).collapse.eval f
            ⟨0, (SubChain.snoc hd init last).prodDim_pos⟩
            ⟨(SubChain.snoc hd init last).prodDim - 1,
              Nat.sub_lt (SubChain.snoc hd init last).prodDim_pos Nat.zero_lt_one⟩ := hre.symm

end SubChain

end CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative
