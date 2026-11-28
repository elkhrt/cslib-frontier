module

public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Computability.PCP.TwoProverGame.Commuting
import CslibFrontier.Computability.PCP.TwoProverGame.Naimark
import CslibFrontier.Foundations.Quantum.Algebra.CStar
import CslibFrontier.Foundations.Quantum.Algebra.Consistency
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Oracularization of Two-Prover Nonlocal Games

This module defines the bipartite and seven-edge oracularizations of an arbitrary two-prover
nonlocal game `G` over finite question and answer spaces, establishes their projection-game
properties, and proves unconditional finite-dimensional quantum soundness of seven-edge
oracularization under standard Lean axioms.

Given a two-prover game `G : TwoProverGame X Y A B`, the oracularized game `oracularize G`
augments the question alphabet with oracle pairs `(x, y)` alongside isolated player questions `x`
and `y`, samples one of seven directed role edges uniformly at random together with `(x, y)` from
`G.questions`, and verifies validity of oracle answers together with player consistency.

## Main definitions

* `CslibFrontier.Computability.PCP.TwoProverGame.IsProjectionGame` and
  `CslibFrontier.Computability.PCP.TwoProverGame.IsEdgeProjectionGame`: projection-game and
  edgewise-projection-game predicates for two-prover nonlocal games.
* `CslibFrontier.Computability.PCP.TwoProverGame.OracleQuestion`,
  `CslibFrontier.Computability.PCP.TwoProverGame.OracleAnswer`, and
  `CslibFrontier.Computability.PCP.TwoProverGame.OracleEdge`: question, answer, and role-edge
  alphabets for seven-edge oracularization.
* `CslibFrontier.Computability.PCP.TwoProverGame.oracularize` and
  `CslibFrontier.Computability.PCP.TwoProverGame.bipartiteOracularize`: seven-edge and bipartite
  oracularizations of a two-prover nonlocal game.

## Main results

* `CslibFrontier.Computability.PCP.TwoProverGame.isProjectionGame_bipartiteOracularize`:
  bipartite oracularization always produces a projection game.
* `CslibFrontier.Computability.PCP.TwoProverGame.isEdgeProjectionGame_oracularize`:
  seven-edge oracularization always produces an edgewise projection game.
* `CslibFrontier.Computability.PCP.TwoProverGame.oracularize_soundness`: any finite-dimensional
  quantum strategy winning `oracularize G` with probability at least `1 - ε` induces a
  finite-dimensional quantum strategy winning `G` with probability at least
  `1 - 7 * ε - 4 * √(7 * ε)`.
-/

public section

namespace CslibFrontier.Computability.PCP.TwoProverGame

open Cslib.PCP Cslib.Quantum Cslib.Probability Matrix
open scoped Kronecker ENNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator
  Cslib.Probability.PMF

section ProjectionGames

variable {X Y A B : Type*}

/-- A two-prover nonlocal game is a **projection game** if for every question pair `(x, y)`,
every answer `b` from the second player determines at most one accepted answer `a` for the first
player. -/
@[expose] def IsProjectionGame (G : TwoProverGame X Y A B) : Prop :=
  ∀ x y b a₁ a₂, G.accepts x y a₁ b → G.accepts x y a₂ b → a₁ = a₂

/-- A two-prover nonlocal game is an **edgewise projection game** if on every question pair
`(x, y)` in the support of the question distribution, at least one player's answer uniquely
determines the other player's accepted answer. -/
@[expose] def IsEdgeProjectionGame (G : TwoProverGame X Y A B) : Prop :=
  ∀ x y, (x, y) ∈ G.questions.support →
    (∀ b a₁ a₂, G.accepts x y a₁ b → G.accepts x y a₂ b → a₁ = a₂) ∨
    (∀ a b₁ b₂, G.accepts x y a b₁ → G.accepts x y a b₂ → b₁ = b₂)

/-- Every projection game is an edgewise projection game. -/
theorem isEdgeProjectionGame_of_isProjectionGame {G : TwoProverGame X Y A B}
    (hG : IsProjectionGame G) : IsEdgeProjectionGame G :=
  fun x y _ ↦ Or.inl (hG x y)

end ProjectionGames

section OracularizationDefs

/-- Questions in the seven-edge oracularized game: either an oracle pair `(x, y)`, an isolated
first-player question `x`, or an isolated second-player question `y`. -/
inductive OracleQuestion (X Y : Type*)
  | oracle (x : X) (y : Y)
  | left (x : X)
  | right (y : Y)
  deriving DecidableEq

/-- Answers in the seven-edge oracularized game: either an oracle answer pair `(a, b)`, a
first-player answer `a`, or a second-player answer `b`. -/
inductive OracleAnswer (A B : Type*)
  | oracle (a : A) (b : B)
  | left (a : A)
  | right (b : B)
  deriving DecidableEq

/-- Equivalence `OracleQuestion X Y ≃ (X × Y) ⊕ (X ⊕ Y)`. -/
def oracleQuestionEquiv (X Y : Type*) : OracleQuestion X Y ≃ (X × Y) ⊕ (X ⊕ Y) where
  toFun
    | .oracle x y => .inl (x, y)
    | .left x => .inr (.inl x)
    | .right y => .inr (.inr y)
  invFun
    | .inl (x, y) => .oracle x y
    | .inr (.inl x) => .left x
    | .inr (.inr y) => .right y
  left_inv q := by cases q <;> rfl
  right_inv q := by rcases q with ⟨x, y⟩ | x | y <;> rfl

/-- Equivalence `OracleAnswer A B ≃ (A × B) ⊕ (A ⊕ B)`. -/
def oracleAnswerEquiv (A B : Type*) : OracleAnswer A B ≃ (A × B) ⊕ (A ⊕ B) where
  toFun
    | .oracle a b => .inl (a, b)
    | .left a => .inr (.inl a)
    | .right b => .inr (.inr b)
  invFun
    | .inl (a, b) => .oracle a b
    | .inr (.inl a) => .left a
    | .inr (.inr b) => .right b
  left_inv q := by cases q <;> rfl
  right_inv q := by rcases q with ⟨a, b⟩ | a | b <;> rfl

noncomputable instance {X Y : Type*} [Fintype X] [Fintype Y] : Fintype (OracleQuestion X Y) :=
  Fintype.ofEquiv _ (oracleQuestionEquiv X Y).symm

noncomputable instance {A B : Type*} [Fintype A] [Fintype B] : Fintype (OracleAnswer A B) :=
  Fintype.ofEquiv _ (oracleAnswerEquiv A B).symm

/-- The seven directed role pairs (oracle/isolated edges and self-loops) of seven-edge
oracularization. -/
inductive OracleEdge
  | oo | oa | ob | ao | bo | aa | bb
  deriving DecidableEq

/-- Equivalence `OracleEdge ≃ Fin 7`. -/
def oracleEdgeEquiv : OracleEdge ≃ Fin 7 where
  toFun
    | .oo => 0 | .oa => 1 | .ob => 2 | .ao => 3 | .bo => 4 | .aa => 5 | .bb => 6
  invFun
    | ⟨0, _⟩ => .oo | ⟨1, _⟩ => .oa | ⟨2, _⟩ => .ob | ⟨3, _⟩ => .ao
    | ⟨4, _⟩ => .bo | ⟨5, _⟩ => .aa | ⟨6, _⟩ => .bb
  left_inv e := by cases e <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype OracleEdge := Fintype.ofEquiv (Fin 7) oracleEdgeEquiv.symm

instance : Nonempty OracleEdge := ⟨.oo⟩

/-- Map a role edge and a base question pair `(x, y)` to a pair of oracularized questions. -/
@[expose] def OracleEdge.toQuestions {X Y : Type*} (e : OracleEdge) (x : X) (y : Y) :
    OracleQuestion X Y × OracleQuestion X Y :=
  match e with
  | .oo => (.oracle x y, .oracle x y)
  | .oa => (.oracle x y, .left x)
  | .ob => (.oracle x y, .right y)
  | .ao => (.left x, .oracle x y)
  | .bo => (.right y, .oracle x y)
  | .aa => (.left x, .left x)
  | .bb => (.right y, .right y)

@[simp] theorem OracleEdge.toQuestions_oo {X Y : Type*} (x : X) (y : Y) :
    OracleEdge.oo.toQuestions x y = (.oracle x y, .oracle x y) := rfl

@[simp] theorem OracleEdge.toQuestions_oa {X Y : Type*} (x : X) (y : Y) :
    OracleEdge.oa.toQuestions x y = (.oracle x y, .left x) := rfl

@[simp] theorem OracleEdge.toQuestions_ob {X Y : Type*} (x : X) (y : Y) :
    OracleEdge.ob.toQuestions x y = (.oracle x y, .right y) := rfl

@[simp] theorem OracleEdge.toQuestions_ao {X Y : Type*} (x : X) (y : Y) :
    OracleEdge.ao.toQuestions x y = (.left x, .oracle x y) := rfl

@[simp] theorem OracleEdge.toQuestions_bo {X Y : Type*} (x : X) (y : Y) :
    OracleEdge.bo.toQuestions x y = (.right y, .oracle x y) := rfl

@[simp] theorem OracleEdge.toQuestions_aa {X Y : Type*} (x : X) (y : Y) :
    OracleEdge.aa.toQuestions x y = (.left x, .left x) := rfl

@[simp] theorem OracleEdge.toQuestions_bb {X Y : Type*} (x : X) (y : Y) :
    OracleEdge.bb.toQuestions x y = (.right y, .right y) := rfl

/-- Acceptance predicate of the seven-edge oracularized game. -/
@[expose] def oracularizeAccepts {X Y A B : Type*} (G : TwoProverGame X Y A B) :
    OracleQuestion X Y → OracleQuestion X Y → OracleAnswer A B → OracleAnswer A B → Prop
  | .oracle x y, .oracle x' y', .oracle a b, .oracle a' b' =>
      x = x' ∧ y = y' ∧ G.accepts x y a b ∧ a = a' ∧ b = b'
  | .oracle x y, .left x', .oracle a b, .left a' =>
      x = x' ∧ G.accepts x y a b ∧ a = a'
  | .oracle x y, .right y', .oracle a b, .right b' =>
      y = y' ∧ G.accepts x y a b ∧ b = b'
  | .left x', .oracle x y, .left a', .oracle a b =>
      x = x' ∧ G.accepts x y a b ∧ a = a'
  | .right y', .oracle x y, .right b', .oracle a b =>
      y = y' ∧ G.accepts x y a b ∧ b = b'
  | .left x, .left x', .left a, .left a' => x = x' ∧ a = a'
  | .right y, .right y', .right b, .right b' => y = y' ∧ b = b'
  | _, _, _, _ => False

/-- The seven-edge oracularized nonlocal game: sample a uniform edge `e : OracleEdge` and a base
question pair `(x, y) ~ G.questions`, assign roles via `e.toQuestions x y`, and verify acceptance
and consistency via `oracularizeAccepts G`. -/
@[expose] noncomputable def oracularize {X Y A B : Type*} (G : TwoProverGame X Y A B) :
    TwoProverGame (OracleQuestion X Y) (OracleQuestion X Y)
      (OracleAnswer A B) (OracleAnswer A B) where
  questions := (PMF.uniformOfFintype OracleEdge).bind fun e ↦
    G.questions.map fun xy ↦ e.toQuestions xy.1 xy.2
  accepts := oracularizeAccepts G

/-- Support characterization for the question distribution of `oracularize G`. -/
theorem mem_support_oracularize_questions_iff {X Y A B : Type*} (G : TwoProverGame X Y A B)
    (q₁ q₂ : OracleQuestion X Y) :
    (q₁, q₂) ∈ (oracularize G).questions.support ↔
      ∃ e : OracleEdge, ∃ x y, (x, y) ∈ G.questions.support ∧ e.toQuestions x y = (q₁, q₂) := by
  simp only [oracularize, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨e, _, ⟨⟨x, y⟩, hxy, heq⟩⟩
    exact ⟨e, x, y, hxy, heq⟩
  · rintro ⟨e, x, y, hxy, heq⟩
    exact ⟨e, Cslib.Probability.PMF.mem_support_uniformOfFintype _, ⟨(x, y), hxy, heq⟩⟩

/-- Real-valued probability mass formula for `(oracularize G).questions`. -/
theorem oracularize_questions_toReal {X Y A B : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (G : TwoProverGame X Y A B) (q₁ q₂ : OracleQuestion X Y) :
    ((oracularize G).questions (q₁, q₂)).toReal =
      (1 / 7 : ℝ) * ∑ e : OracleEdge, ∑ x : X, ∑ y : Y,
        if e.toQuestions x y = (q₁, q₂) then (G.questions (x, y)).toReal else 0 := by
  have hcard7 : (Fintype.card OracleEdge : ℝ≥0∞) = 7 := by
    rw [Fintype.card_congr oracleEdgeEquiv, Fintype.card_fin]; norm_num
  simp only [oracularize, PMF.bind_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    PMF.map_apply, hcard7]
  rw [tsum_fintype, ENNReal.toReal_sum (fun e _ ↦ ENNReal.mul_ne_top (by simp) (by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun p _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  congr 1
  rw [tsum_fintype, Fintype.sum_prod_type,
    ENNReal.toReal_sum (fun x _ ↦ ENNReal.sum_ne_top.mpr fun y _ ↦ by
      split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_sum (fun y _ ↦ by split_ifs <;> simp [PMF.apply_ne_top])]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : (q₁, q₂) = e.toQuestions x y
  · rw [h]; simp
  · have h' : e.toQuestions x y ≠ (q₁, q₂) := Ne.symm h
    simp only [h, h', ↓reduceIte, ENNReal.toReal_zero]

/-- Bipartite oracularization of `G`: the first player receives an isolated question `x : X` or
`y : Y` and the second player receives the full oracle pair `(x, y) : X × Y`. -/
@[expose] noncomputable def bipartiteOracularize {X Y A B : Type*} (G : TwoProverGame X Y A B) :
    TwoProverGame (X ⊕ Y) (X × Y) (A ⊕ B) (A × B) where
  questions := (PMF.uniformOfFintype Bool).bind fun side ↦
    G.questions.map fun xy ↦ (if side then .inr xy.2 else .inl xy.1, xy)
  accepts q₁ q₂ a₁ a₂ :=
    G.accepts q₂.1 q₂.2 a₂.1 a₂.2 ∧
    match q₁, a₁ with
    | .inl x, .inl a => x = q₂.1 ∧ a = a₂.1
    | .inr y, .inr b => y = q₂.2 ∧ b = a₂.2
    | _, _ => False

/-- Bipartite oracularization always yields a projection game: the oracle player's answer pair
`(a, b)` uniquely determines the isolated player's accepted answer. -/
theorem isProjectionGame_bipartiteOracularize {X Y A B : Type*} (G : TwoProverGame X Y A B) :
    IsProjectionGame (bipartiteOracularize G) := by
  intro q₁ q₂ a₂ a₁ a₁' h1 h2
  rcases h1 with ⟨_, h1'⟩
  rcases h2 with ⟨_, h2'⟩
  cases q₁ with
  | inl x =>
    cases a₁ with
    | inl a =>
      cases a₁' with
      | inl a' => exact congrArg Sum.inl (h1'.2.trans h2'.2.symm)
      | inr _ => exact False.elim h2'
    | inr _ => exact False.elim h1'
  | inr y =>
    cases a₁ with
    | inl _ => exact False.elim h1'
    | inr b =>
      cases a₁' with
      | inl _ => exact False.elim h2'
      | inr b' => exact congrArg Sum.inr (h1'.2.trans h2'.2.symm)

/-- Seven-edge oracularization always yields an edgewise projection game: on every question pair,
either the first player's answer determines the second player's accepted answer or vice versa. -/
theorem isEdgeProjectionGame_oracularize {X Y A B : Type*} (G : TwoProverGame X Y A B) :
    IsEdgeProjectionGame (oracularize G) := by
  intro q₁ q₂ _
  cases q₁ with
  | oracle x y =>
    right
    intro a₁ b₁ b₂ h1 h2
    cases a₁ with
    | oracle a b =>
      cases q₂ with
      | oracle x' y' =>
        cases b₁ <;> cases b₂ <;> simp only [oracularize, oracularizeAccepts] at h1 h2
        rw [← h1.2.2.2.1, ← h1.2.2.2.2, ← h2.2.2.2.1, ← h2.2.2.2.2]
      | left x' =>
        cases b₁ <;> cases b₂ <;> simp only [oracularize, oracularizeAccepts] at h1 h2
        rw [← h1.2.2, ← h2.2.2]
      | right y' =>
        cases b₁ <;> cases b₂ <;> simp only [oracularize, oracularizeAccepts] at h1 h2
        rw [← h1.2.2, ← h2.2.2]
    | left _ => cases q₂ <;> cases b₁ <;> simp [oracularize, oracularizeAccepts] at h1
    | right _ => cases q₂ <;> cases b₁ <;> simp [oracularize, oracularizeAccepts] at h1
  | left x =>
    left
    intro b a₁ a₂ h1 h2
    cases q₂ with
    | oracle x' y' =>
      cases b with
      | oracle a b' =>
        cases a₁ <;> cases a₂ <;> simp only [oracularize, oracularizeAccepts] at h1 h2
        rw [← h1.2.2, ← h2.2.2]
      | left _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
      | right _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
    | left x' =>
      cases b with
      | left a' =>
        cases a₁ <;> cases a₂ <;> simp only [oracularize, oracularizeAccepts] at h1 h2
        rw [h1.2, h2.2]
      | oracle _ _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
      | right _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
    | right y' => cases a₁ <;> cases b <;> simp [oracularize, oracularizeAccepts] at h1
  | right y =>
    left
    intro b a₁ a₂ h1 h2
    cases q₂ with
    | oracle x' y' =>
      cases b with
      | oracle a' b' =>
        cases a₁ <;> cases a₂ <;> simp only [oracularize, oracularizeAccepts] at h1 h2
        rw [← h1.2.2, ← h2.2.2]
      | left _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
      | right _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
    | right y' =>
      cases b with
      | right b' =>
        cases a₁ <;> cases a₂ <;> simp only [oracularize, oracularizeAccepts] at h1 h2
        rw [h1.2, h2.2]
      | oracle _ _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
      | left _ => cases a₁ <;> simp [oracularize, oracularizeAccepts] at h1
    | left x' => cases a₁ <;> cases b <;> simp [oracularize, oracularizeAccepts] at h1

end OracularizationDefs

section OracularizationSoundness

variable {X Y A B ι κ : Type*} [Fintype A] [Fintype B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private noncomputable def reindexStrategy {ι' κ' : Type*}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (S : QuantumStrategy X Y A B ι κ) (eι : ι ≃ ι') (eκ : κ ≃ κ') :
    QuantumStrategy X Y A B ι' κ' where
  state := WithLp.toLp 2 (S.state.ofLp ∘ (Equiv.prodCongr eι eκ).symm)
  norm_state := by
    have hsq : ‖(WithLp.toLp 2 (S.state.ofLp ∘ (Equiv.prodCongr eι eκ).symm) :
        EuclideanSpace ℂ (ι' × κ'))‖ ^ 2 = ‖S.state‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (Equiv.prodCongr eι eκ).symm fun p ↦ ‖S.state.ofLp p‖ ^ 2
    rw [S.norm_state, one_pow] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 (S.state.ofLp ∘ (Equiv.prodCongr eι eκ).symm) :
      EuclideanSpace ℂ (ι' × κ'))]
  alice x := (S.alice x).reindex eι
  bob y := (S.bob y).reindex eκ

private lemma quantumWinProb_reindexStrategy {ι' κ' : Type*}
    [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
    (G : TwoProverGame X Y A B) (S : QuantumStrategy X Y A B ι κ)
    (eι : ι ≃ ι') (eκ : κ ≃ κ') :
    G.quantumWinProb (reindexStrategy S eι eκ) = G.quantumWinProb S := by
  simp only [TwoProverGame.quantumWinProb]
  congr 1
  funext x y
  ext ⟨a, b⟩
  rw [QuantumStrategy.answers_apply, QuantumStrategy.answers_apply]
  congr 2
  have hsub :
      (((S.alice x).reindex eι).effect a ⊗ₖ ((S.bob y).reindex eκ).effect b) =
      (((S.alice x).effect a ⊗ₖ (S.bob y).effect b).submatrix
        (Equiv.prodCongr eι eκ).symm (Equiv.prodCongr eι eκ).symm) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    rfl
  change star (S.state.ofLp ∘ (Equiv.prodCongr eι eκ).symm) ⬝ᵥ
      ((((S.alice x).reindex eι).effect a ⊗ₖ ((S.bob y).reindex eκ).effect b) *ᵥ
        (S.state.ofLp ∘ (Equiv.prodCongr eι eκ).symm)) = _
  rw [hsub, Cslib.Quantum.star_dotProduct_submatrix_mulVec]

private lemma abs_sum_re_mul_sub_le_two_sqrt {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] [SelfAdjointDecompose 𝒜]
    (φ : AlgState 𝒜) (P : B → 𝒜) (R S : Measurement B 𝒜)
    (hP_sa : ∀ b, IsSelfAdjoint (P b)) (hP_proj : ∀ b, P b * P b = P b)
    (hPR : ∀ b, Commute (P b) (R.effect b)) (hPS : ∀ b, Commute (P b) (S.effect b))
    (hR : R.IsProjective) (hS : S.IsProjective) :
    |(∑ b, (φ (P b * R.effect b)).re) - ∑ b, (φ (P b * S.effect b)).re| ≤
      2 * Real.sqrt (∑ b, φ.norm (R.effect b - S.effect b) ^ 2) := by
  have hident : ∀ b,
      P b * (R.effect b - S.effect b) =
        star (P b * R.effect b) * (R.effect b - S.effect b) +
        star (R.effect b - S.effect b) * (P b * S.effect b) := by
    intro b
    have hR_sa : IsSelfAdjoint (R.effect b) := (R.nonneg b).isSelfAdjoint
    have hS_sa : IsSelfAdjoint (S.effect b) := (S.nonneg b).isSelfAdjoint
    have hstar1 : star (P b * R.effect b) = P b * R.effect b := by
      rw [star_mul, hR_sa.star_eq, (hP_sa b).star_eq, (hPR b).eq]
    have hstar2 : star (R.effect b - S.effect b) = R.effect b - S.effect b := by
      rw [star_sub, hR_sa.star_eq, hS_sa.star_eq]
    rw [hstar1, hstar2]
    have h1 : P b * R.effect b * (R.effect b - S.effect b) =
        P b * R.effect b - P b * (R.effect b * S.effect b) := by
      rw [mul_sub, mul_assoc, hR b, mul_assoc]
    have h2 : (R.effect b - S.effect b) * (P b * S.effect b) =
        P b * (R.effect b * S.effect b) - P b * S.effect b := by
      rw [sub_mul, ← mul_assoc, ← (hPR b).eq, mul_assoc, ← mul_assoc (S.effect b),
        ← (hPS b).eq, mul_assoc, hS b]
    rw [h1, h2, sub_add_sub_cancel, mul_sub]
  have hsum_eq :
      (∑ b, (φ (P b * R.effect b)).re) - ∑ b, (φ (P b * S.effect b)).re =
        (∑ b, (φ (star (P b * R.effect b) * (R.effect b - S.effect b))).re) +
        (∑ b, (φ (star (R.effect b - S.effect b) * (P b * S.effect b))).re) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Complex.sub_re, ← map_sub, ← mul_sub, hident b, map_add, Complex.add_re]
  have hnorm_PR : ∑ b, φ.norm (P b * R.effect b) ^ 2 ≤ 1 := by
    calc
      ∑ b, φ.norm (P b * R.effect b) ^ 2
          ≤ ∑ b, (φ (R.effect b)).re := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hR_sa : IsSelfAdjoint (R.effect b) := (R.nonneg b).isSelfAdjoint
        have hle : star (P b * R.effect b) * (P b * R.effect b) ≤ R.effect b := by
          have heq : star (P b * R.effect b) * (P b * R.effect b) =
              R.effect b * P b * R.effect b := by
            rw [star_mul, hR_sa.star_eq, (hP_sa b).star_eq, mul_assoc, ← mul_assoc (P b),
              hP_proj b, ← mul_assoc]
          have hdiff : R.effect b - R.effect b * P b * R.effect b =
              star ((1 - P b) * R.effect b) * ((1 - P b) * R.effect b) := by
            have hidem : (1 - P b) * (1 - P b) = 1 - P b := by
              calc
                (1 - P b) * (1 - P b) = 1 - P b - (P b - P b * P b) := by noncomm_ring
                _ = 1 - P b := by rw [hP_proj b]; abel
            calc
              R.effect b - R.effect b * P b * R.effect b
                  = R.effect b * (1 - P b) * R.effect b := by
                    symm; rw [mul_sub, mul_one, sub_mul, hR b]
              _ = R.effect b * ((1 - P b) * (1 - P b)) * R.effect b := by rw [hidem]
              _ = (R.effect b * (1 - P b)) * ((1 - P b) * R.effect b) := by simp only [mul_assoc]
              _ = star ((1 - P b) * R.effect b) * ((1 - P b) * R.effect b) := by
                    rw [star_mul, hR_sa.star_eq, star_sub, star_one, (hP_sa b).star_eq]
          rw [heq]
          exact sub_nonneg.mp (hdiff ▸ star_mul_self_nonneg _)
        exact φ.norm_sq_le_of_star_mul_le hle
      _ = (φ (∑ b, R.effect b)).re := by rw [map_sum, Complex.re_sum]
      _ = 1 := by rw [R.sum_effect, φ.map_one, Complex.one_re]
  have hnorm_PS : ∑ b, φ.norm (P b * S.effect b) ^ 2 ≤ 1 := by
    calc
      ∑ b, φ.norm (P b * S.effect b) ^ 2
          ≤ ∑ b, (φ (S.effect b)).re := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hS_sa : IsSelfAdjoint (S.effect b) := (S.nonneg b).isSelfAdjoint
        have hle : star (P b * S.effect b) * (P b * S.effect b) ≤ S.effect b := by
          have heq : star (P b * S.effect b) * (P b * S.effect b) =
              S.effect b * P b * S.effect b := by
            rw [star_mul, hS_sa.star_eq, (hP_sa b).star_eq, mul_assoc, ← mul_assoc (P b),
              hP_proj b, ← mul_assoc]
          have hdiff : S.effect b - S.effect b * P b * S.effect b =
              star ((1 - P b) * S.effect b) * ((1 - P b) * S.effect b) := by
            have hidem : (1 - P b) * (1 - P b) = 1 - P b := by
              calc
                (1 - P b) * (1 - P b) = 1 - P b - (P b - P b * P b) := by noncomm_ring
                _ = 1 - P b := by rw [hP_proj b]; abel
            calc
              S.effect b - S.effect b * P b * S.effect b
                  = S.effect b * (1 - P b) * S.effect b := by
                    symm; rw [mul_sub, mul_one, sub_mul, hS b]
              _ = S.effect b * ((1 - P b) * (1 - P b)) * S.effect b := by rw [hidem]
              _ = (S.effect b * (1 - P b)) * ((1 - P b) * S.effect b) := by simp only [mul_assoc]
              _ = star ((1 - P b) * S.effect b) * ((1 - P b) * S.effect b) := by
                    rw [star_mul, hS_sa.star_eq, star_sub, star_one, (hP_sa b).star_eq]
          rw [heq]
          exact sub_nonneg.mp (hdiff ▸ star_mul_self_nonneg _)
        exact φ.norm_sq_le_of_star_mul_le hle
      _ = (φ (∑ b, S.effect b)).re := by rw [map_sum, Complex.re_sum]
      _ = 1 := by rw [S.sum_effect, φ.map_one, Complex.one_re]
  rw [hsum_eq]
  have hb1 := φ.abs_sum_re_star_mul_le_of_normalized
    (fun b ↦ P b * R.effect b) (fun b ↦ R.effect b - S.effect b) hnorm_PR
  have hb2 := φ.abs_sum_re_star_mul_le_of_normalized_right
    (fun b ↦ R.effect b - S.effect b) (fun b ↦ P b * S.effect b) hnorm_PS
  linarith [abs_add_le
    (∑ b, (φ (star (P b * R.effect b) * (R.effect b - S.effect b))).re)
    (∑ b, (φ (star (R.effect b - S.effect b) * (P b * S.effect b))).re)]

private lemma sum_mul_sqrt_le_sqrt_sum {α : Type*} [Fintype α] (w f : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, w i * Real.sqrt (f i) ≤ Real.sqrt (∑ i, w i * f i) := by
  have hnn : 0 ≤ ∑ i, w i * Real.sqrt (f i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (Real.sqrt_nonneg _)
  have hsq : (∑ i, w i * Real.sqrt (f i)) ^ 2 ≤ ∑ i, w i * f i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * Real.sqrt (f i))
    have hL : ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (f i)) =
        ∑ i, w i * Real.sqrt (f i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
    have hR1 : ∑ i, Real.sqrt (w i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw _), hsum]
    have hR2 : ∑ i, (Real.sqrt (w i) * Real.sqrt (f i)) ^ 2 = ∑ i, w i * f i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (hw i), Real.sq_sqrt (hf i)]
    rw [hL, hR1, hR2, one_mul] at hcs
    exact hcs
  exact (Real.le_sqrt hnn (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hf i))).mpr hsq

private lemma sum_kronecker_orac {α ι κ : Type*} (s : Finset α)
    (f : α → Matrix ι ι ℂ) (M : Matrix κ κ ℂ) :
    (∑ a ∈ s, f a) ⊗ₖ M = ∑ a ∈ s, f a ⊗ₖ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.add_kronecker, ih, Finset.sum_insert ha]

private lemma kronecker_sum_orac {α ι κ : Type*} (M : Matrix ι ι ℂ) (s : Finset α)
    (f : α → Matrix κ κ ℂ) :
    M ⊗ₖ (∑ a ∈ s, f a) = ∑ a ∈ s, M ⊗ₖ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Matrix.kronecker_add, ih, Finset.sum_insert ha]

private lemma sum_oracularize_questions_mul {X Y A B : Type*} [Fintype X] [Fintype Y]
    (G : TwoProverGame X Y A B) (f : OracleQuestion X Y → OracleQuestion X Y → ℝ) :
    ∑ q₁, ∑ q₂, ((oracularize G).questions (q₁, q₂)).toReal * f q₁ q₂ =
      (1 / 7 : ℝ) * ∑ e : OracleEdge, ∑ x : X, ∑ y : Y,
        (G.questions (x, y)).toReal * f (e.toQuestions x y).1 (e.toQuestions x y).2 := by
  classical
  have hq_apply := oracularize_questions_toReal G
  have hpull :
      ∑ q₁, ∑ q₂, ((oracularize G).questions (q₁, q₂)).toReal * f q₁ q₂ =
      (1 / 7 : ℝ) * ∑ q₁, ∑ q₂,
        (∑ e : OracleEdge, ∑ x, ∑ y,
          if e.toQuestions x y = (q₁, q₂) then (G.questions (x, y)).toReal else 0) * f q₁ q₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [hq_apply q₁ q₂, mul_assoc]
  rw [hpull]
  congr 1
  have h1 :
      ∑ q₁ : OracleQuestion X Y, ∑ q₂ : OracleQuestion X Y,
          (∑ e : OracleEdge, ∑ x : X, ∑ y : Y,
            if e.toQuestions x y = (q₁, q₂) then (G.questions (x, y)).toReal else 0) * f q₁ q₂ =
      ∑ q : OracleQuestion X Y × OracleQuestion X Y, ∑ e : OracleEdge, ∑ x : X, ∑ y : Y,
        if e.toQuestions x y = q then
          (G.questions (x, y)).toReal * f (e.toQuestions x y).1 (e.toQuestions x y).2
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with h
    · rw [congrArg Prod.fst h, congrArg Prod.snd h]
    · ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ by simp

private lemma oracularize_quantumWinProb_eq_avg
    [Fintype X] [Fintype Y]
    (G : TwoProverGame X Y A B)
    [∀ q₁ q₂ a₁ a₂, Decidable ((oracularize G).accepts q₁ q₂ a₁ a₂)]
    (T : QuantumStrategy (OracleQuestion X Y) (OracleQuestion X Y)
      (OracleAnswer A B) (OracleAnswer A B) ι κ) :
    (oracularize G).quantumWinProb T =
      (1 / 7 : ℝ) * ∑ e : OracleEdge, ∑ x : X, ∑ y : Y,
        (G.questions (x, y)).toReal *
          ∑ ans₁, ∑ ans₂,
            if (oracularize G).accepts (e.toQuestions x y).1 (e.toQuestions x y).2 ans₁ ans₂
            then T.prob (e.toQuestions x y).1 (e.toQuestions x y).2 ans₁ ans₂ else 0 := by
  rw [TwoProverGame.quantumWinProb_eq_sum]
  simp_rw [← QuantumStrategy.prob_eq]
  rw [sum_oracularize_questions_mul G]

/-- **Unconditional quantum soundness of seven-edge oracularization**: if `oracularize G` admits
a finite-dimensional quantum strategy `S` with winning probability at least `1 - ε`, then `G`
admits a finite-dimensional quantum strategy with winning probability at least
`1 - 7 * ε - 4 * √(7 * ε)`. -/
theorem oracularize_soundness [Finite X] [Finite Y] [Nonempty A] [Nonempty B]
    (G : TwoProverGame X Y A B)
    (S : QuantumStrategy (OracleQuestion X Y) (OracleQuestion X Y)
      (OracleAnswer A B) (OracleAnswer A B) ι κ)
    {ε : ℝ} (hwin : 1 - ε ≤ (oracularize G).quantumWinProb S) :
    ∃ (ι' κ' : Type) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ') (_ : DecidableEq κ')
      (S' : QuantumStrategy X Y A B ι' κ'),
      1 - 7 * ε - 4 * Real.sqrt (7 * ε) ≤ G.quantumWinProb S' := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  let a₀ : A := Classical.arbitrary A
  let b₀ : B := Classical.arbitrary B
  let T := S.dilate (.left a₀) (.right b₀)
  have hT_win : 1 - ε ≤ (oracularize G).quantumWinProb T := by
    rwa [TwoProverGame.quantumWinProb_dilate]
  have hT_projA : ∀ q, (T.alice q).toMeasurement.IsProjective := S.isProjective_alice_dilate _ _
  have hT_projB : ∀ q, (T.bob q).toMeasurement.IsProjective := S.isProjective_bob_dilate _ _
  let decA : OracleAnswer A B → A
    | .left a => a
    | .oracle a _ => a
    | .right _ => a₀
  let decB : OracleAnswer A B → B
    | .right b => b
    | .oracle _ b => b
    | .left _ => b₀
  let S' : QuantumStrategy X Y A B (ι × OracleAnswer A B) (κ × OracleAnswer A B) :=
    { state := T.state
      norm_state := T.norm_state
      alice := fun x ↦ (T.alice (.left x)).map decA
      bob := fun y ↦ (T.bob (.right y)).map decB }
  let eι := Fintype.equivFin (ι × OracleAnswer A B)
  let eκ := Fintype.equivFin (κ × OracleAnswer A B)
  refine ⟨Fin (Fintype.card (ι × OracleAnswer A B)), Fin (Fintype.card (κ × OracleAnswer A B)),
    inferInstance, inferInstance, inferInstance, inferInstance, reindexStrategy S' eι eκ, ?_⟩
  rw [quantumWinProb_reindexStrategy]
  let φ := T.toCommuting.state
  let rej (e : OracleEdge) (x : X) (y : Y) : ℝ :=
    1 - ∑ ans₁, ∑ ans₂,
      if (oracularize G).accepts (e.toQuestions x y).1 (e.toQuestions x y).2 ans₁ ans₂
      then T.prob (e.toQuestions x y).1 (e.toQuestions x y).2 ans₁ ans₂ else 0
  have hrej_nonneg : ∀ e x y, 0 ≤ rej e x y := by
    intro e x y
    dsimp only [rej]
    have hle :
        ∑ ans₁, ∑ ans₂,
          (if (oracularize G).accepts (e.toQuestions x y).1 (e.toQuestions x y).2 ans₁ ans₂
          then T.prob (e.toQuestions x y).1 (e.toQuestions x y).2 ans₁ ans₂ else 0) ≤
        ∑ ans₁, ∑ ans₂, T.prob (e.toQuestions x y).1 (e.toQuestions x y).2 ans₁ ans₂ :=
      Finset.sum_le_sum fun ans₁ _ ↦ Finset.sum_le_sum fun ans₂ _ ↦ by
        split_ifs
        · exact le_rfl
        · exact T.prob_nonneg _ _ _ _
    rw [T.sum_prob] at hle
    linarith
  have hwin_eq :
      (oracularize G).quantumWinProb T =
        (1 / 7 : ℝ) * ∑ e : OracleEdge, ∑ x : X, ∑ y : Y,
          (G.questions (x, y)).toReal * (1 - rej e x y) := by
    rw [oracularize_quantumWinProb_eq_avg G T]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun y _ ↦ by dsimp only [rej]; ring
  have hsum_q : ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal = 1 := by
    rw [← Fintype.sum_prod_type']
    exact Cslib.Probability.PMF.sum_toReal G.questions
  have havg_rej :
      ∑ e : OracleEdge, ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * rej e x y ≤ 7 * ε := by
    have h1 :
        ∑ e : OracleEdge, ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * (1 - rej e x y) =
        7 - ∑ e : OracleEdge, ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * rej e x y := by
      have h7 : ∑ e : OracleEdge, ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal = 7 := by
        simp_rw [hsum_q, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        rw [Fintype.card_congr oracleEdgeEquiv, Fintype.card_fin]
        norm_num
      rw [← h7, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hwin_eq, h1] at hT_win
    linarith
  have hE_nonneg : ∀ e : OracleEdge,
      0 ≤ ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * rej e x y := fun e ↦
    Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hrej_nonneg e x y)
  have hsum_three :
      (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .ao x y) +
      (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .oo x y) +
      (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .ob x y) ≤ 7 * ε := by
    have hsub : ({OracleEdge.ao, OracleEdge.oo, OracleEdge.ob} : Finset OracleEdge) ⊆
        Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ ↦ hE_nonneg e)
    have h3 : ∑ e ∈ ({OracleEdge.ao, OracleEdge.oo, OracleEdge.ob} : Finset OracleEdge),
        ∑ x, ∑ y, (G.questions (x, y)).toReal * rej e x y =
        (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .ao x y) +
        (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .oo x y) +
        (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .ob x y) := by
      simp [add_assoc]
    linarith
  have hxy_bound : ∀ x y,
      1 - rej .ao x y - 4 * Real.sqrt (rej .oo x y + rej .ob x y) ≤
        ∑ a, ∑ b, if G.accepts x y a b then S'.prob x y a b else 0 := by
    intro x y
    let L := QuantumStrategy.leftMeasurement (κ := κ × OracleAnswer A B) (S'.alice x)
    let R := QuantumStrategy.rightMeasurement (ι := ι × OracleAnswer A B) (S'.bob y)
    let OA := QuantumStrategy.leftMeasurement (κ := κ × OracleAnswer A B)
      ((T.alice (.oracle x y)).map decB)
    let OB := QuantumStrategy.rightMeasurement (ι := ι × OracleAnswer A B)
      ((T.bob (.oracle x y)).map decB)
    have hL_proj : L.IsProjective :=
      QuantumStrategy.leftMeasurement_isProjective _ (by
        intro a
        change ((T.alice (.left x)).map decA).effect a *
          ((T.alice (.left x)).map decA).effect a = ((T.alice (.left x)).map decA).effect a
        have h := (hT_projA (.left x)).map decA a
        simpa [POVM.map_effect, Measurement.map_effect] using h)
    have hR_proj : R.IsProjective :=
      QuantumStrategy.rightMeasurement_isProjective _ (by
        intro b
        change ((T.bob (.right y)).map decB).effect b *
          ((T.bob (.right y)).map decB).effect b = ((T.bob (.right y)).map decB).effect b
        have h := (hT_projB (.right y)).map decB b
        simpa [POVM.map_effect, Measurement.map_effect] using h)
    have hOB_proj : OB.IsProjective :=
      QuantumStrategy.rightMeasurement_isProjective _ (by
        intro b
        change ((T.bob (.oracle x y)).map decB).effect b *
          ((T.bob (.oracle x y)).map decB).effect b = ((T.bob (.oracle x y)).map decB).effect b
        have h := (hT_projB (.oracle x y)).map decB b
        simpa [POVM.map_effect, Measurement.map_effect] using h)
    let P (b : B) : Matrix ((ι × OracleAnswer A B) × (κ × OracleAnswer A B))
        ((ι × OracleAnswer A B) × (κ × OracleAnswer A B)) ℂ :=
      ∑ a with G.accepts x y a b, L.effect a
    have hstep1 : 1 - rej .ao x y ≤ ∑ b, (φ (P b * OB.effect b)).re := by
      have hLHS :
          1 - rej .ao x y =
          ∑ ans₁, ∑ ans₂,
            if (oracularize G).accepts (.left x) (.oracle x y) ans₁ ans₂
            then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0 := by
        dsimp only [rej]
        rw [OracleEdge.toQuestions_ao]
        exact sub_sub_cancel _ _
      have hRHS :
          ∑ b, (φ (P b * OB.effect b)).re =
          ∑ ans₁, ∑ ans₂,
            if G.accepts x y (decA ans₁) (decB ans₂)
            then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0 := by
        have h1 : ∀ a b, (φ (L.effect a * OB.effect b)).re =
            ∑ ans₁ with decA ans₁ = a, ∑ ans₂ with decB ans₂ = b,
              T.prob (.left x) (.oracle x y) ans₁ ans₂ := by
          intro a b
          have hL_eff : L.effect a = ∑ ans₁ with decA ans₁ = a,
              (T.toCommuting.alice (.left x)).effect ans₁ := by
            change ((T.alice (.left x)).map decA).effect a ⊗ₖ (1 : Matrix _ _ ℂ) = _
            rw [POVM.map_effect, sum_kronecker_orac]
            rfl
          have hOB_eff : OB.effect b = ∑ ans₂ with decB ans₂ = b,
              (T.toCommuting.bob (.oracle x y)).effect ans₂ := by
            change (1 : Matrix _ _ ℂ) ⊗ₖ ((T.bob (.oracle x y)).map decB).effect b = _
            rw [POVM.map_effect, kronecker_sum_orac]
            rfl
          rw [hL_eff, hOB_eff, Finset.sum_mul]
          simp_rw [Finset.mul_sum, map_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun ans₁ _ ↦ Finset.sum_congr rfl fun ans₂ _ ↦ ?_
          exact T.prob_toCommuting (.left x) (.oracle x y) ans₁ ans₂
        calc
          ∑ b, (φ (P b * OB.effect b)).re
              = ∑ b, ∑ a with G.accepts x y a b, (φ (L.effect a * OB.effect b)).re := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                simp only [P, Finset.sum_mul, map_sum, Complex.re_sum]
          _ = ∑ b, ∑ a with G.accepts x y a b,
                ∑ ans₁ with decA ans₁ = a, ∑ ans₂ with decB ans₂ = b,
                  T.prob (.left x) (.oracle x y) ans₁ ans₂ := by
                simp_rw [h1]
          _ = ∑ ans₁, ∑ ans₂,
                if G.accepts x y (decA ans₁) (decB ans₂)
                then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0 := by
                simp_rw [Finset.sum_filter]
                rw [Finset.sum_comm]
                calc
                  ∑ a, ∑ b, (if G.accepts x y a b then
                      ∑ ans₁, (if decA ans₁ = a then
                        ∑ ans₂, (if decB ans₂ = b then T.prob (.left x) (.oracle x y) ans₁ ans₂
                          else 0) else 0) else 0)
                      = ∑ a, ∑ b, ∑ ans₁, ∑ ans₂,
                          if G.accepts x y a b ∧ decA ans₁ = a ∧ decB ans₂ = b
                          then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0 := by
                        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                        by_cases hab : G.accepts x y a b
                        · simp only [hab, ↓reduceIte, true_and]
                          refine Finset.sum_congr rfl fun ans₁ _ ↦ ?_
                          by_cases h1 : decA ans₁ = a <;> simp [h1]
                        · simp [hab]
                  _ = ∑ ans₁, ∑ ans₂, ∑ a, ∑ b,
                        if G.accepts x y a b ∧ decA ans₁ = a ∧ decB ans₂ = b
                        then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0 := by
                        trans ∑ ans₁, ∑ a, ∑ b, ∑ ans₂,
                            if G.accepts x y a b ∧ decA ans₁ = a ∧ decB ans₂ = b
                            then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0
                        · trans ∑ a, ∑ ans₁, ∑ b, ∑ ans₂,
                              if G.accepts x y a b ∧ decA ans₁ = a ∧ decB ans₂ = b
                              then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0
                          · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
                          · exact Finset.sum_comm
                        · refine Finset.sum_congr rfl fun ans₁ _ ↦ ?_
                          trans ∑ a, ∑ ans₂, ∑ b,
                              if G.accepts x y a b ∧ decA ans₁ = a ∧ decB ans₂ = b
                              then T.prob (.left x) (.oracle x y) ans₁ ans₂ else 0
                          · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
                          · exact Finset.sum_comm
                  _ = _ := by
                        refine Finset.sum_congr rfl fun ans₁ _ ↦
                          Finset.sum_congr rfl fun ans₂ _ ↦ ?_
                        rw [Finset.sum_eq_single (decA ans₁)]
                        · rw [Finset.sum_eq_single (decB ans₂)]
                          · simp
                          · intro b _ hb; simp [hb.symm]
                          · intro h; exact absurd (Finset.mem_univ _) h
                        · intro a _ ha
                          exact Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]
                        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hLHS, hRHS]
      refine Finset.sum_le_sum fun ans₁ _ ↦ Finset.sum_le_sum fun ans₂ _ ↦ ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        cases ans₁ <;> cases ans₂ <;> simp only [oracularize, oracularizeAccepts] at h1
        exact h2 (by simpa [decA, decB, h1.2.2] using h1.2.1)
      · exact T.prob_nonneg _ _ _ _
      · exact le_rfl
    have hagree_oo : 1 - rej .oo x y ≤ Measurement.agreement φ OA OB := by
      have h1 : Measurement.agreement φ OA OB =
          ∑ ans₁, ∑ ans₂, if decB ans₁ = decB ans₂
            then T.prob (.oracle x y) (.oracle x y) ans₁ ans₂ else 0 := by
        rw [Measurement.agreement]
        have heq : ∀ b, (φ (OA.effect b * OB.effect b)).re =
            ∑ ans₁ with decB ans₁ = b, ∑ ans₂ with decB ans₂ = b,
              T.prob (.oracle x y) (.oracle x y) ans₁ ans₂ := by
          intro b
          have hOA_eff : OA.effect b = ∑ ans₁ with decB ans₁ = b,
              (T.toCommuting.alice (.oracle x y)).effect ans₁ := by
            change ((T.alice (.oracle x y)).map decB).effect b ⊗ₖ (1 : Matrix _ _ ℂ) = _
            rw [POVM.map_effect, sum_kronecker_orac]; rfl
          have hOB_eff : OB.effect b = ∑ ans₂ with decB ans₂ = b,
              (T.toCommuting.bob (.oracle x y)).effect ans₂ := by
            change (1 : Matrix _ _ ℂ) ⊗ₖ ((T.bob (.oracle x y)).map decB).effect b = _
            rw [POVM.map_effect, kronecker_sum_orac]; rfl
          rw [hOA_eff, hOB_eff, Finset.sum_mul]
          simp_rw [Finset.mul_sum, map_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun ans₁ _ ↦ Finset.sum_congr rfl fun ans₂ _ ↦
            T.prob_toCommuting (.oracle x y) (.oracle x y) ans₁ ans₂
        simp_rw [heq, Finset.sum_filter]
        calc
          ∑ b, ∑ ans₁, (if decB ans₁ = b then
              ∑ ans₂, (if decB ans₂ = b then T.prob (.oracle x y) (.oracle x y) ans₁ ans₂ else 0)
              else 0)
              = ∑ ans₁, ∑ ans₂, ∑ b,
                  if decB ans₁ = b ∧ decB ans₂ = b
                  then T.prob (.oracle x y) (.oracle x y) ans₁ ans₂ else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ans₁ _ ↦ ?_
                have hinner : ∀ b, (if decB ans₁ = b then
                    ∑ ans₂, (if decB ans₂ = b then T.prob (.oracle x y) (.oracle x y) ans₁ ans₂
                      else 0) else 0) =
                    ∑ ans₂, (if decB ans₁ = b ∧ decB ans₂ = b
                      then T.prob (.oracle x y) (.oracle x y) ans₁ ans₂ else 0) := by
                  intro b; by_cases h : decB ans₁ = b <;> simp [h]
                simp_rw [hinner]
                exact Finset.sum_comm
          _ = ∑ ans₁, ∑ ans₂, if decB ans₁ = decB ans₂
                then T.prob (.oracle x y) (.oracle x y) ans₁ ans₂ else 0 := by
                refine Finset.sum_congr rfl fun ans₁ _ ↦ Finset.sum_congr rfl fun ans₂ _ ↦ ?_
                rw [Finset.sum_eq_single (decB ans₁)]
                · simp [eq_comm]
                · intro b _ hb; simp [hb.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      dsimp only [rej]
      rw [OracleEdge.toQuestions_oo, sub_sub_cancel]
      refine Finset.sum_le_sum fun ans₁ _ ↦ Finset.sum_le_sum fun ans₂ _ ↦ ?_
      by_cases hacc : (oracularize G).accepts (.oracle x y) (.oracle x y) ans₁ ans₂
      · have hdec : decB ans₁ = decB ans₂ := by
          cases ans₁ <;> cases ans₂ <;> simp only [oracularize, oracularizeAccepts] at hacc
          simp [decB, hacc.2.2.2.2]
        simp [hacc, hdec]
      · simp only [hacc, ↓reduceIte]
        split_ifs
        · exact T.prob_nonneg _ _ _ _
        · exact le_rfl
    have hagree_ob : 1 - rej .ob x y ≤ Measurement.agreement φ OA R := by
      have h1 : Measurement.agreement φ OA R =
          ∑ ans₁, ∑ ans₂, if decB ans₁ = decB ans₂
            then T.prob (.oracle x y) (.right y) ans₁ ans₂ else 0 := by
        rw [Measurement.agreement]
        have heq : ∀ b, (φ (OA.effect b * R.effect b)).re =
            ∑ ans₁ with decB ans₁ = b, ∑ ans₂ with decB ans₂ = b,
              T.prob (.oracle x y) (.right y) ans₁ ans₂ := by
          intro b
          have hOA_eff : OA.effect b = ∑ ans₁ with decB ans₁ = b,
              (T.toCommuting.alice (.oracle x y)).effect ans₁ := by
            change ((T.alice (.oracle x y)).map decB).effect b ⊗ₖ (1 : Matrix _ _ ℂ) = _
            rw [POVM.map_effect, sum_kronecker_orac]; rfl
          have hR_eff : R.effect b = ∑ ans₂ with decB ans₂ = b,
              (T.toCommuting.bob (.right y)).effect ans₂ := by
            change (1 : Matrix _ _ ℂ) ⊗ₖ ((T.bob (.right y)).map decB).effect b = _
            rw [POVM.map_effect, kronecker_sum_orac]; rfl
          rw [hOA_eff, hR_eff, Finset.sum_mul]
          simp_rw [Finset.mul_sum, map_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun ans₁ _ ↦ Finset.sum_congr rfl fun ans₂ _ ↦
            T.prob_toCommuting (.oracle x y) (.right y) ans₁ ans₂
        simp_rw [heq, Finset.sum_filter]
        calc
          ∑ b, ∑ ans₁, (if decB ans₁ = b then
              ∑ ans₂, (if decB ans₂ = b then T.prob (.oracle x y) (.right y) ans₁ ans₂ else 0)
              else 0)
              = ∑ ans₁, ∑ ans₂, ∑ b,
                  if decB ans₁ = b ∧ decB ans₂ = b
                  then T.prob (.oracle x y) (.right y) ans₁ ans₂ else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ans₁ _ ↦ ?_
                have hinner : ∀ b, (if decB ans₁ = b then
                    ∑ ans₂, (if decB ans₂ = b then T.prob (.oracle x y) (.right y) ans₁ ans₂
                      else 0) else 0) =
                    ∑ ans₂, (if decB ans₁ = b ∧ decB ans₂ = b
                      then T.prob (.oracle x y) (.right y) ans₁ ans₂ else 0) := by
                  intro b; by_cases h : decB ans₁ = b <;> simp [h]
                simp_rw [hinner]
                exact Finset.sum_comm
          _ = ∑ ans₁, ∑ ans₂, if decB ans₁ = decB ans₂
                then T.prob (.oracle x y) (.right y) ans₁ ans₂ else 0 := by
                refine Finset.sum_congr rfl fun ans₁ _ ↦ Finset.sum_congr rfl fun ans₂ _ ↦ ?_
                rw [Finset.sum_eq_single (decB ans₁)]
                · simp [eq_comm]
                · intro b _ hb; simp [hb.symm]
                · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      dsimp only [rej]
      rw [OracleEdge.toQuestions_ob, sub_sub_cancel]
      refine Finset.sum_le_sum fun ans₁ _ ↦ Finset.sum_le_sum fun ans₂ _ ↦ ?_
      by_cases hacc : (oracularize G).accepts (.oracle x y) (.right y) ans₁ ans₂
      · have hdec : decB ans₁ = decB ans₂ := by
          cases ans₁ <;> cases ans₂ <;> simp only [oracularize, oracularizeAccepts] at hacc
          simp [decB, hacc.2.2]
        simp [hacc, hdec]
      · simp only [hacc, ↓reduceIte]
        split_ifs
        · exact T.prob_nonneg _ _ _ _
        · exact le_rfl
    have hnorm_oo := Measurement.sum_norm_sub_sq_le_of_agreement φ OA OB
      (fun b ↦ QuantumStrategy.commute_liftedEffects _ _ b b) hagree_oo
    have hnorm_ob := Measurement.sum_norm_sub_sq_le_of_agreement φ OA R
      (fun b ↦ QuantumStrategy.commute_liftedEffects _ _ b b) hagree_ob
    have hnorm_tri : ∑ b, φ.norm (OB.effect b - R.effect b) ^ 2 ≤
        4 * (rej .oo x y + rej .ob x y) := by
      have htri := Measurement.sum_norm_sub_sq_triangle φ OB OA R
      have hsym : ∑ b, φ.norm (OB.effect b - OA.effect b) ^ 2 =
          ∑ b, φ.norm (OA.effect b - OB.effect b) ^ 2 :=
        Finset.sum_congr rfl fun b _ ↦ by rw [φ.norm_sub_comm]
      rw [hsym] at htri
      linarith
    have hP_sa : ∀ b, IsSelfAdjoint (P b) := fun b ↦ by
      rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (L.nonneg a).isSelfAdjoint.star_eq
    have hP_proj : ∀ b, P b * P b = P b := by
      intro b
      simp only [P, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [Finset.sum_eq_single a]
      · exact hL_proj a
      · intro a' _ hne; exact hL_proj.mul_eq_zero hne
      · intro hnot; exact absurd ha hnot
    have hPR : ∀ b, Commute (P b) (OB.effect b) := fun b ↦
      Commute.sum_left _ _ _ fun a _ ↦ QuantumStrategy.commute_liftedEffects _ _ a b
    have hPS : ∀ b, Commute (P b) (R.effect b) := fun b ↦
      Commute.sum_left _ _ _ fun a _ ↦ QuantumStrategy.commute_liftedEffects _ _ a b
    have hpert := abs_sum_re_mul_sub_le_two_sqrt φ P OB R hP_sa hP_proj hPR hPS hOB_proj hR_proj
    have hsqrt_le :
        2 * Real.sqrt (∑ b, φ.norm (OB.effect b - R.effect b) ^ 2) ≤
        4 * Real.sqrt (rej .oo x y + rej .ob x y) := by
      have h1 : Real.sqrt (∑ b, φ.norm (OB.effect b - R.effect b) ^ 2) ≤
          Real.sqrt (4 * (rej .oo x y + rej .ob x y)) := Real.sqrt_le_sqrt hnorm_tri
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h4 : Real.sqrt (4 * (rej .oo x y + rej .ob x y)) =
          2 * Real.sqrt (rej .oo x y + rej .ob x y) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
      linarith
    have hS'_eq :
        ∑ b, (φ (P b * R.effect b)).re =
        ∑ a, ∑ b, if G.accepts x y a b then S'.prob x y a b else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [P, Finset.sum_mul, map_sum, Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs
      · exact S'.prob_toCommuting x y a b
      · simp
    rw [← hS'_eq]
    have habs := (abs_le.mp hpert).2
    linarith
  rw [TwoProverGame.quantumWinProb_eq_sum]
  have hcs :
      ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * Real.sqrt (rej .oo x y + rej .ob x y) ≤
      Real.sqrt (7 * ε) := by
    have h1 := sum_mul_sqrt_le_sqrt_sum (α := X × Y)
      (fun p ↦ (G.questions p).toReal)
      (fun p ↦ rej .oo p.1 p.2 + rej .ob p.1 p.2)
      (fun _ ↦ ENNReal.toReal_nonneg)
      (by rwa [Fintype.sum_prod_type])
      (fun p ↦ add_nonneg (hrej_nonneg .oo p.1 p.2) (hrej_nonneg .ob p.1 p.2))
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
    refine h1.trans (Real.sqrt_le_sqrt ?_)
    have h2 :
        ∑ x : X, ∑ y : Y, (G.questions (x, y)).toReal * (rej .oo x y + rej .ob x y) =
        (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .oo x y) +
        (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .ob x y) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [h2]
    linarith [hE_nonneg .ao]
  have havg :
      ∑ x, ∑ y, (G.questions (x, y)).toReal *
        (1 - rej .ao x y - 4 * Real.sqrt (rej .oo x y + rej .ob x y)) ≤
      ∑ x, ∑ y, (G.questions (x, y)).toReal *
        ∑ a, ∑ b, if G.accepts x y a b then S'.prob x y a b else 0 :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      mul_le_mul_of_nonneg_left (hxy_bound x y) ENNReal.toReal_nonneg
  have hexpand :
      ∑ x, ∑ y, (G.questions (x, y)).toReal *
        (1 - rej .ao x y - 4 * Real.sqrt (rej .oo x y + rej .ob x y)) =
      1 - (∑ x, ∑ y, (G.questions (x, y)).toReal * rej .ao x y) -
      4 * (∑ x, ∑ y, (G.questions (x, y)).toReal * Real.sqrt (rej .oo x y + rej .ob x y)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ (4 : ℝ),
      mul_assoc, ← Finset.mul_sum]
    rw [hsum_q]
  have hao_le : ∑ x, ∑ y, (G.questions (x, y)).toReal * rej .ao x y ≤ 7 * ε := by
    linarith [hE_nonneg .oo, hE_nonneg .ob]
  simp_rw [← QuantumStrategy.prob_eq]
  linarith

end OracularizationSoundness

end CslibFrontier.Computability.PCP.TwoProverGame
