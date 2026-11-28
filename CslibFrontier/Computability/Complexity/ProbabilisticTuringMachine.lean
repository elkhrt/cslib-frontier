module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Turing Machines and Space-Bounded Complexity Classes

This module formalizes two-way read-only-input probabilistic Turing machines (PTMs) with a single
read-write work tape, together with bounded-error recognition, promise separation, and the
complexity classes `BPSPACE` and `BPTISP`.

## Main definitions

* `CslibFrontier.Computability.TapeSym`: input tape alphabet augmented with left and right
  endmarkers.
* `CslibFrontier.Computability.HeadDir`: head movement direction (`left`, `stay`, `right`).
* `CslibFrontier.Computability.PTM`: a probabilistic Turing machine with a finite state set, input
  alphabet, work alphabet, and branching factor in `{1, 2}`.
* `CslibFrontier.Computability.PTMCfg`: space-bounded machine configuration.
* `CslibFrontier.Computability.PTM.acceptProb`: acceptance probability on an input word.
* `CslibFrontier.Computability.PTM.expectedTime`: expected running time in `ℝ≥0∞`.
* `CslibFrontier.Computability.PTM.RunsWithinSpace`,
  `CslibFrontier.Computability.PTM.SeparatesWithError`,
  `CslibFrontier.Computability.PTM.RecognizesWithError`: space, separation, and recognition
  predicates.
* `CslibFrontier.Computability.BPSPACE`, `CslibFrontier.Computability.BPTISP`: bounded-error
  probabilistic
  space and simultaneous time-space complexity classes.

## Main results

* `CslibFrontier.Computability.PTM.stepProb_nonneg`,
  `CslibFrontier.Computability.PTM.sum_stepProb_eq_one`:
  the single-step transition kernel on space-`s` configurations is row-stochastic.
* `CslibFrontier.Computability.PTM.acceptProbAt_mono`,
  `CslibFrontier.Computability.PTM.acceptProbAt_le_one`:
  finite-horizon acceptance probabilities are monotone in time and bounded by `1`.
* `CslibFrontier.Computability.PTM.acceptProb_eq_acceptProbOn`: the acceptance probability is
  independent of the chosen work-tape space bound `s`.
* `CslibFrontier.Computability.recognizes_iff_separates_compl`: recognizing `L` is equivalent to
  separating `L` from `Lᶜ`.
-/

public section

namespace CslibFrontier.Computability

open scoped BigOperators ENNReal

/-- An input tape symbol: either the left endmarker `▷`, a symbol from `Γ`, or the right
endmarker `◁`. -/
inductive TapeSym (Γ : Type*) : Type _
  | leftEnd : TapeSym Γ
  | sym : Γ → TapeSym Γ
  | rightEnd : TapeSym Γ
  deriving DecidableEq

/-- Equivalence between `TapeSym Γ` and `Unit ⊕ Γ ⊕ Unit` for `Fintype` construction. -/
def TapeSym.equivSum (Γ : Type*) : TapeSym Γ ≃ (Unit ⊕ Γ ⊕ Unit) where
  toFun
    | .leftEnd => Sum.inl ()
    | .sym a => Sum.inr (Sum.inl a)
    | .rightEnd => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl () => .leftEnd
    | Sum.inr (Sum.inl a) => .sym a
    | Sum.inr (Sum.inr ()) => .rightEnd
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (a | ⟨⟩) <;> rfl

instance instFintypeTapeSym {Γ : Type*} [Fintype Γ] : Fintype (TapeSym Γ) :=
  Fintype.ofEquiv _ (TapeSym.equivSum Γ).symm

/-- Read the symbol at position `i` of the endmarked input tape `▷ w ◁`. -/
@[expose] def inputTapeAt {Γ : Type*} (w : List Γ) (i : Fin (w.length + 2)) : TapeSym Γ :=
  if h0 : i.val = 0 then
    .leftEnd
  else if h1 : i.val ≤ w.length then
    .sym (w.get ⟨i.val - 1, by omega⟩)
  else
    .rightEnd

@[simp]
theorem inputTapeAt_zero {Γ : Type*} (w : List Γ) :
    inputTapeAt w ⟨0, by omega⟩ = .leftEnd := by
  simp [inputTapeAt]

@[simp]
theorem inputTapeAt_last {Γ : Type*} (w : List Γ) :
    inputTapeAt w ⟨w.length + 1, by omega⟩ = .rightEnd := by
  simp [inputTapeAt]

theorem inputTapeAt_succ {Γ : Type*} (w : List Γ) (j : Fin w.length) :
    inputTapeAt w ⟨j.val + 1, by omega⟩ = .sym (w.get j) := by
  have h1 : j.val + 1 ≤ w.length := by omega
  simp [inputTapeAt, h1]

/-- Head movement direction on a tape (`-1`, `0`, or `+1`). -/
inductive HeadDir : Type
  | left : HeadDir
  | stay : HeadDir
  | right : HeadDir
  deriving DecidableEq

/-- Equivalence between `HeadDir` and `Fin 3`. -/
def HeadDir.equivFin3 : HeadDir ≃ Fin 3 where
  toFun
    | .left => 0
    | .stay => 1
    | .right => 2
  invFun
    | ⟨0, _⟩ => .left
    | ⟨1, _⟩ => .stay
    | ⟨2, _⟩ => .right
  left_inv d := by cases d <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeHeadDir : Fintype HeadDir :=
  Fintype.ofEquiv _ HeadDir.equivFin3.symm

/-- Integer displacement corresponding to a head direction. -/
@[expose] def HeadDir.toInt : HeadDir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Move a bounded natural position by a `HeadDir`, returning `none` if out of `[0, bound)`. -/
@[expose] def HeadDir.moveFin? {bound : ℕ} (i : Fin bound) (d : HeadDir) : Option (Fin bound) :=
  match d with
  | .left => if h : 0 < i.val then some ⟨i.val - 1, by omega⟩ else none
  | .stay => some i
  | .right => if h : i.val + 1 < bound then some ⟨i.val + 1, h⟩ else none

/-- Move a bounded natural position by a `HeadDir`, clamping at boundaries. -/
@[expose] def HeadDir.moveFinClamp {bound : ℕ} (i : Fin bound) (d : HeadDir) : Fin bound :=
  (d.moveFin? i).getD i

theorem HeadDir.moveFin?_eq_some_iff {bound : ℕ} (i j : Fin bound) (d : HeadDir) :
    d.moveFin? i = some j ↔ (j.val : ℤ) = (i.val : ℤ) + d.toInt := by
  cases d <;> simp only [moveFin?, toInt]
  · split_ifs with h
    · constructor
      · rintro ⟨rfl⟩; simp; omega
      · intro heq; congr 1; ext; simp; omega
    · constructor
      · intro h'; cases h'
      · intro heq; omega
  · constructor
    · rintro ⟨rfl⟩; omega
    · intro heq; congr 1; ext; omega
  · split_ifs with h
    · constructor
      · rintro ⟨rfl⟩; simp
      · intro heq; congr 1; ext; simp; omega
    · constructor
      · intro h'; cases h'
      · intro heq; omega

/-- A two-way probabilistic Turing machine (PTM) with read-only endmarked input tape and a
single read-write work tape, where each non-halting transition chooses uniformly among 1 or 2
outcomes. -/
structure PTM (Q Γ K : Type*) where
  /-- Blank symbol of the work alphabet. -/
  blank : K
  /-- Transition function returning 1 or 2 next `(state, workSym, inputDir, workDir)` tuples. -/
  delta : Q → TapeSym Γ → K → Finset (Q × K × HeadDir × HeadDir)
  /-- Initial state. -/
  q0 : Q
  /-- Accepting halting state. -/
  qAcc : Q
  /-- Rejecting halting state. -/
  qRej : Q
  /-- Accepting and rejecting states are distinct. -/
  qAcc_ne_qRej : qAcc ≠ qRej
  /-- Every non-halting transition has cardinality 1 or 2. -/
  card_delta : ∀ q σ κ, q ≠ qAcc → q ≠ qRej →
    (delta q σ κ).card = 1 ∨ (delta q σ κ).card = 2
  /-- Input head never moves left off the left endmarker. -/
  leftEnd_safe : ∀ q κ t, t ∈ delta q .leftEnd κ → t.2.2.1 ≠ .left
  /-- Input head never moves right off the right endmarker. -/
  rightEnd_safe : ∀ q κ t, t ∈ delta q .rightEnd κ → t.2.2.1 ≠ .right

/-- Space-`s` configuration of a PTM on an input of length `n`. -/
@[ext]
structure PTMCfg (Q K : Type*) (n s : ℕ) where
  /-- Current control state. -/
  state : Q
  /-- Input head position in `[0, n + 1]`. -/
  inPos : Fin (n + 2)
  /-- Work head position in `[0, s)`. -/
  workPos : Fin s
  /-- Work tape contents on cells `[0, s)`. -/
  workTape : Fin s → K
  deriving DecidableEq

/-- Equivalence packaging `PTMCfg` fields for `Fintype`. -/
def PTMCfg.equivProd (Q K : Type*) (n s : ℕ) :
    PTMCfg Q K n s ≃ (Q × Fin (n + 2) × Fin s × (Fin s → K)) where
  toFun c := (c.state, c.inPos, c.workPos, c.workTape)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypePTMCfg {Q K : Type*} [Fintype Q] [Fintype K] {n s : ℕ} :
    Fintype (PTMCfg Q K n s) :=
  Fintype.ofEquiv _ (PTMCfg.equivProd Q K n s).symm

namespace PTM

variable {Q Γ K : Type*}

/-- Initial space-`s` configuration on input `w` (for `0 < s`). -/
@[expose] def initCfg (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) :
    PTMCfg Q K w.length s where
  state := M.q0
  inPos := ⟨0, by omega⟩
  workPos := ⟨0, hs⟩
  workTape := fun _ => M.blank

/-- Whether a configuration is halting (`qAcc` or `qRej`). -/
@[expose] def isHalting (M : PTM Q Γ K) {n s : ℕ} (c : PTMCfg Q K n s) : Prop :=
  c.state = M.qAcc ∨ c.state = M.qRej

/-- Apply a single transition tuple to a configuration, clamping the work head within `Fin s`. -/
@[expose] def applyTransition [DecidableEq K] {n s : ℕ} (c : PTMCfg Q K n s)
    (t : Q × K × HeadDir × HeadDir) : PTMCfg Q K n s where
  state := t.1
  inPos := t.2.2.1.moveFinClamp c.inPos
  workPos := t.2.2.2.moveFinClamp c.workPos
  workTape := Function.update c.workTape c.workPos t.2.1

/-- One-step transition probability from configuration `c` to `c'` on input `w` in space `s`. -/
@[expose] noncomputable def stepProb [DecidableEq Q] [DecidableEq K] (M : PTM Q Γ K) (w : List Γ)
    (s : ℕ) (c c' : PTMCfg Q K w.length s) : ℝ :=
  if c.state = M.qAcc ∨ c.state = M.qRej then
    if c' = c then 1 else 0
  else
    let outs := M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)
    ((outs.filter (fun t => applyTransition c t = c')).card : ℝ) / (outs.card : ℝ)

theorem stepProb_nonneg [DecidableEq Q] [DecidableEq K] (M : PTM Q Γ K) (w : List Γ)
    (s : ℕ) (c c' : PTMCfg Q K w.length s) :
    0 ≤ M.stepProb w s c c' := by
  unfold stepProb
  split_ifs
  · norm_num
  · norm_num
  · positivity

theorem sum_stepProb_eq_one [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (c : PTMCfg Q K w.length s) :
    ∑ c' : PTMCfg Q K w.length s, M.stepProb w s c c' = 1 := by
  unfold stepProb
  by_cases hh : c.state = M.qAcc ∨ c.state = M.qRej
  · simp [hh]
  · simp only [hh, ↓reduceIte]
    have hcard_pos : 0 < (M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)).card := by
      have h12 := M.card_delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)
        (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))
      omega
    rw [← Finset.sum_div]
    have hsum :
        (∑ c' : PTMCfg Q K w.length s,
          ((M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)).filter
            (fun t => applyTransition c t = c')).card) =
          (M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)).card := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter
        (s := M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos))
        (t := (Finset.univ : Finset (PTMCfg Q K w.length s)))
        (g := applyTransition c))
    have hsumR :
        (∑ c' : PTMCfg Q K w.length s,
          (((M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)).filter
            (fun t => applyTransition c t = c')).card : ℝ)) =
          ((M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos)).card : ℝ) := by
      exact_mod_cast hsum
    rw [hsumR, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos))]

/-- Distribution over space-`s` configurations after `t` steps starting from `initCfg`. -/
@[expose] noncomputable def distAt [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) :
    ℕ → PTMCfg Q K w.length s → ℝ
  | 0, c => if c = M.initCfg w s hs then 1 else 0
  | t + 1, c' => ∑ c : PTMCfg Q K w.length s, M.distAt w s hs t c * M.stepProb w s c c'

theorem distAt_nonneg [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ)
    (c : PTMCfg Q K w.length s) :
    0 ≤ M.distAt w s hs t c := by
  induction t generalizing c with
  | zero =>
    unfold distAt
    split_ifs <;> norm_num
  | succ t ih =>
    exact Finset.sum_nonneg fun c₀ _ => mul_nonneg (ih c₀) (M.stepProb_nonneg w s c₀ c)

theorem sum_distAt_eq_one [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) :
    ∑ c : PTMCfg Q K w.length s, M.distAt w s hs t c = 1 := by
  induction t with
  | zero =>
    simp [distAt]
  | succ t ih =>
    simp only [distAt]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, M.sum_stepProb_eq_one, mul_one]
    exact ih

/-- Probability of having accepted by step `t` on input `w` in space `s`. -/
@[expose] noncomputable def acceptProbAt [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) : ℝ :=
  ∑ c : PTMCfg Q K w.length s with c.state = M.qAcc, M.distAt w s hs t c

/-- Probability of not having halted by step `t` on input `w` in space `s`. -/
@[expose] noncomputable def nonHaltProbAt [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) : ℝ :=
  ∑ c : PTMCfg Q K w.length s with c.state ≠ M.qAcc ∧ c.state ≠ M.qRej, M.distAt w s hs t c

theorem acceptProbAt_nonneg [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) :
    0 ≤ M.acceptProbAt w s hs t :=
  Finset.sum_nonneg fun c _ => M.distAt_nonneg w s hs t c

theorem acceptProbAt_le_one [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) (t : ℕ) :
    M.acceptProbAt w s hs t ≤ 1 := by
  calc
    M.acceptProbAt w s hs t ≤ ∑ c : PTMCfg Q K w.length s, M.distAt w s hs t c :=
      Finset.sum_le_univ_sum_of_nonneg (fun c => M.distAt_nonneg w s hs t c)
    _ = 1 := M.sum_distAt_eq_one w s hs t

theorem acceptProbAt_mono [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) :
    Monotone (M.acceptProbAt w s hs) := by
  refine monotone_nat_of_le_succ fun t => ?_
  unfold acceptProbAt
  simp only [distAt]
  rw [Finset.sum_comm]
  have hle :
      ∀ c : PTMCfg Q K w.length s,
        (if c.state = M.qAcc then M.distAt w s hs t c else 0) ≤
          ∑ c' ∈ Finset.univ.filter (fun c' : PTMCfg Q K w.length s => c'.state = M.qAcc),
            M.distAt w s hs t c * M.stepProb w s c c' := by
    intro c
    by_cases hacc : c.state = M.qAcc
    · simp only [hacc, ↓reduceIte]
      have hmem : c ∈ Finset.univ.filter (fun c' : PTMCfg Q K w.length s => c'.state = M.qAcc) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, hacc⟩
      have hterm : M.distAt w s hs t c * M.stepProb w s c c = M.distAt w s hs t c := by
        simp [stepProb, hacc]
      calc
        M.distAt w s hs t c = M.distAt w s hs t c * M.stepProb w s c c := hterm.symm
        _ ≤ ∑ c' ∈ Finset.univ.filter (fun c' : PTMCfg Q K w.length s => c'.state = M.qAcc),
              M.distAt w s hs t c * M.stepProb w s c c' :=
          Finset.single_le_sum (fun c' _ =>
            mul_nonneg (M.distAt_nonneg w s hs t c) (M.stepProb_nonneg w s c c')) hmem
    · simp only [hacc, ↓reduceIte]
      exact Finset.sum_nonneg fun c' _ =>
        mul_nonneg (M.distAt_nonneg w s hs t c) (M.stepProb_nonneg w s c c')
  calc
    ∑ c ∈ Finset.univ.filter (fun c : PTMCfg Q K w.length s => c.state = M.qAcc),
        M.distAt w s hs t c
      = ∑ c : PTMCfg Q K w.length s,
          if c.state = M.qAcc then M.distAt w s hs t c else 0 := by
        rw [Finset.sum_filter]
    _ ≤ ∑ c : PTMCfg Q K w.length s,
          ∑ c' ∈ Finset.univ.filter (fun c' : PTMCfg Q K w.length s => c'.state = M.qAcc),
            M.distAt w s hs t c * M.stepProb w s c c' :=
        Finset.sum_le_sum fun c _ => hle c

/-- Reachability of a space-`s` configuration from `initCfg` along positive-probability steps. -/
def Reachable [DecidableEq Q] [DecidableEq K] (M : PTM Q Γ K) (w : List Γ) (s : ℕ)
    (hs : 0 < s) (c : PTMCfg Q K w.length s) : Prop :=
  Relation.ReflTransGen (fun a b => 0 < M.stepProb w s a b) (M.initCfg w s hs) c

/-- A PTM stays strictly within `s` work-tape cells on input `w` if no reachable non-halting
configuration ever attempts to move the work head out of `[0, s)`. -/
def RunsWithinCells [DecidableEq Q] [DecidableEq K] (M : PTM Q Γ K) (w : List Γ)
    (s : ℕ) (hs : 0 < s) : Prop :=
  ∀ c : PTMCfg Q K w.length s, M.Reachable w s hs c →
    c.state ≠ M.qAcc → c.state ≠ M.qRej →
      ∀ t ∈ M.delta c.state (inputTapeAt w c.inPos) (c.workTape c.workPos),
        (t.2.2.2.moveFin? c.workPos).isSome

/-- Embed a space-`s₁` configuration into space `s₂` (`s₁ ≤ s₂`) by padding with blanks. -/
def embedCfg (M : PTM Q Γ K) {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    (c : PTMCfg Q K n s₁) : PTMCfg Q K n s₂ where
  state := c.state
  inPos := c.inPos
  workPos := ⟨c.workPos.val, lt_of_lt_of_le c.workPos.isLt h⟩
  workTape := fun j => if hj : j.val < s₁ then c.workTape ⟨j.val, hj⟩ else M.blank

theorem embedCfg_injective (M : PTM Q Γ K) {n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    Function.Injective (M.embedCfg (n := n) h) := by
  intro c₁ c₂ heq
  have hst : c₁.state = c₂.state := by simpa [embedCfg] using congrArg PTMCfg.state heq
  have hin : c₁.inPos = c₂.inPos := by simpa [embedCfg] using congrArg PTMCfg.inPos heq
  have hwp : c₁.workPos = c₂.workPos := by
    ext
    exact congrArg (fun c => c.workPos.val) heq
  have hwt : c₁.workTape = c₂.workTape := by
    funext j
    have hfun := congrFun (congrArg PTMCfg.workTape heq) ⟨j.val, lt_of_lt_of_le j.isLt h⟩
    simpa [embedCfg, j.isLt] using hfun
  cases c₁; cases c₂
  simp_all

theorem embedCfg_initCfg (M : PTM Q Γ K) (w : List Γ) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (h : s₁ ≤ s₂) :
    M.embedCfg h (M.initCfg w s₁ hs₁) = M.initCfg w s₂ (lt_of_lt_of_le hs₁ h) := by
  ext
  · rfl
  · rfl
  · rfl
  · simp [embedCfg, initCfg]

private theorem applyTransition_embedCfg [DecidableEq K] (M : PTM Q Γ K) {n s₁ s₂ : ℕ}
    (h : s₁ ≤ s₂) (c : PTMCfg Q K n s₁) (t : Q × K × HeadDir × HeadDir)
    (ht : (t.2.2.2.moveFin? c.workPos).isSome) :
    applyTransition (M.embedCfg h c) t = M.embedCfg h (applyTransition c t) := by
  ext
  · rfl
  · rfl
  · simp only [applyTransition, embedCfg, HeadDir.moveFinClamp]
    cases hd : t.2.2.2 <;> simp only [hd, HeadDir.moveFin?] at ht ⊢
    · split_ifs with h0
      · rfl
      · simp [h0] at ht
    · rfl
    · by_cases h2 : c.workPos.val + 1 < s₁
      · have h1 : c.workPos.val + 1 < s₂ := lt_of_lt_of_le h2 h
        simp [h1, h2]
      · simp [h2] at ht
  · rename_i j
    simp only [applyTransition, embedCfg]
    by_cases hjeq : j.val = c.workPos.val
    · have hlt : j.val < s₁ := hjeq ▸ c.workPos.isLt
      have hj1 : j = ⟨c.workPos.val, lt_of_lt_of_le c.workPos.isLt h⟩ := Fin.ext hjeq
      have hj2 : (⟨j.val, hlt⟩ : Fin s₁) = c.workPos := Fin.ext hjeq
      simp [hj1]
    · have hj1 : j ≠ ⟨c.workPos.val, lt_of_lt_of_le c.workPos.isLt h⟩ :=
        fun he => hjeq (congrArg Fin.val he)
      simp only [Function.update_of_ne hj1]
      split_ifs with hlt
      · have hj2 : (⟨j.val, hlt⟩ : Fin s₁) ≠ c.workPos :=
          fun he => hjeq (congrArg Fin.val he)
        simp [Function.update_of_ne hj2]
      · rfl

private theorem distAt_embedCfg [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (h : s₁ ≤ s₂)
    (hrun : M.RunsWithinCells w s₁ hs₁) (t : ℕ) :
    (∀ c : PTMCfg Q K w.length s₁,
      M.distAt w s₂ (lt_of_lt_of_le hs₁ h) t (M.embedCfg h c) = M.distAt w s₁ hs₁ t c) ∧
    (∀ c' : PTMCfg Q K w.length s₂,
      M.distAt w s₂ (lt_of_lt_of_le hs₁ h) t c' > 0 →
        ∃ c : PTMCfg Q K w.length s₁, M.Reachable w s₁ hs₁ c ∧ M.embedCfg h c = c') := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h
  induction t with
  | zero =>
    constructor
    · intro c
      unfold distAt
      simp only [← M.embedCfg_initCfg w hs₁ h, (M.embedCfg_injective h).eq_iff]
    · intro c' hpos
      unfold distAt at hpos
      split_ifs at hpos with heq
      · exact ⟨M.initCfg w s₁ hs₁, Relation.ReflTransGen.refl,
          (M.embedCfg_initCfg w hs₁ h).trans heq.symm⟩
      · linarith
  | succ t ih =>
    obtain ⟨ih_eq, ih_supp⟩ := ih
    have hstep_eq : ∀ c₁ c₂ : PTMCfg Q K w.length s₁, M.Reachable w s₁ hs₁ c₁ →
        M.stepProb w s₂ (M.embedCfg h c₁) (M.embedCfg h c₂) = M.stepProb w s₁ c₁ c₂ := by
      intro c₁ c₂ hreach
      unfold stepProb
      have hst : (M.embedCfg h c₁).state = c₁.state := rfl
      rw [hst]
      by_cases hh : c₁.state = M.qAcc ∨ c₁.state = M.qRej
      · simp [hh, (M.embedCfg_injective h).eq_iff]
      · simp only [hh, ↓reduceIte]
        have hinp : (M.embedCfg h c₁).inPos = c₁.inPos := rfl
        have hwork : (M.embedCfg h c₁).workTape (M.embedCfg h c₁).workPos =
            c₁.workTape c₁.workPos := by
          simp [embedCfg, c₁.workPos.isLt]
        have hfilt :
            ((M.delta c₁.state (inputTapeAt w c₁.inPos) (c₁.workTape c₁.workPos)).filter
              (fun tr => applyTransition (M.embedCfg h c₁) tr = M.embedCfg h c₂)) =
            ((M.delta c₁.state (inputTapeAt w c₁.inPos) (c₁.workTape c₁.workPos)).filter
              (fun tr => applyTransition c₁ tr = c₂)) := by
          ext tr
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro htr
          have hsafe := hrun c₁ hreach (fun ha => hh (Or.inl ha))
            (fun hr => hh (Or.inr hr)) tr htr
          rw [M.applyTransition_embedCfg h c₁ tr hsafe, (M.embedCfg_injective h).eq_iff]
        rw [hinp, hwork, hfilt]
    have hstep_zero : ∀ c₁ : PTMCfg Q K w.length s₁, M.Reachable w s₁ hs₁ c₁ →
        ∀ c' : PTMCfg Q K w.length s₂,
          (∀ c₂, M.embedCfg h c₂ ≠ c') →
          M.stepProb w s₂ (M.embedCfg h c₁) c' = 0 := by
      intro c₁ hreach c' hnot
      unfold stepProb
      have hst : (M.embedCfg h c₁).state = c₁.state := rfl
      rw [hst]
      by_cases hh : c₁.state = M.qAcc ∨ c₁.state = M.qRej
      · simp only [hh, ↓reduceIte]
        have hne : c' ≠ M.embedCfg h c₁ := fun heq => hnot c₁ heq.symm
        simp [hne]
      · simp only [hh, ↓reduceIte]
        have hinp : (M.embedCfg h c₁).inPos = c₁.inPos := rfl
        have hwork : (M.embedCfg h c₁).workTape (M.embedCfg h c₁).workPos =
            c₁.workTape c₁.workPos := by
          simp [embedCfg, c₁.workPos.isLt]
        have hfilt :
            ((M.delta c₁.state (inputTapeAt w c₁.inPos) (c₁.workTape c₁.workPos)).filter
              (fun tr => applyTransition (M.embedCfg h c₁) tr = c')) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro tr htr heq
          have hsafe := hrun c₁ hreach (fun ha => hh (Or.inl ha))
            (fun hr => hh (Or.inr hr)) tr htr
          rw [M.applyTransition_embedCfg h c₁ tr hsafe] at heq
          exact hnot (applyTransition c₁ tr) heq
        rw [hinp, hwork, hfilt]
        simp
    constructor
    · intro c₂
      simp only [distAt]
      have hsplit := Finset.sum_image (f := fun x : PTMCfg Q K w.length s₂ =>
        M.distAt w s₂ hs₂ t x * M.stepProb w s₂ x (M.embedCfg h c₂))
        (g := M.embedCfg h) (s := Finset.univ)
        (fun a _ b _ hab => M.embedCfg_injective h hab)
      have hcompl :
          ∑ x ∈ Finset.univ, M.distAt w s₂ hs₂ t x * M.stepProb w s₂ x (M.embedCfg h c₂) =
            ∑ x ∈ Finset.univ.image (M.embedCfg h),
              M.distAt w s₂ hs₂ t x * M.stepProb w s₂ x (M.embedCfg h c₂) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        by_cases hd : M.distAt w s₂ hs₂ t x = 0
        · simp [hd]
        · have hpos : M.distAt w s₂ hs₂ t x > 0 :=
            lt_of_le_of_ne (M.distAt_nonneg w s₂ hs₂ t x) (Ne.symm hd)
          obtain ⟨c, -, rfl⟩ := ih_supp x hpos
          exact absurd (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩) hx
      rw [hcompl, hsplit]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [ih_eq c₁]
      by_cases hreach : M.Reachable w s₁ hs₁ c₁
      · rw [hstep_eq c₁ c₂ hreach]
      · have hd0 : M.distAt w s₁ hs₁ t c₁ = 0 := by
          by_contra hne
          have hpos : M.distAt w s₂ hs₂ t (M.embedCfg h c₁) > 0 := by
            rw [ih_eq c₁]
            exact lt_of_le_of_ne (M.distAt_nonneg w s₁ hs₁ t c₁) (Ne.symm hne)
          obtain ⟨c₀, hr₀, heq₀⟩ := ih_supp _ hpos
          exact hreach (M.embedCfg_injective h heq₀ ▸ hr₀)
        simp [hd0]
    · intro c' hpos
      simp only [distAt] at hpos
      have hex_pos : ∃ x ∈ (Finset.univ : Finset (PTMCfg Q K w.length s₂)),
          0 < M.distAt w s₂ hs₂ t x * M.stepProb w s₂ x c' := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ x : PTMCfg Q K w.length s₂,
            M.distAt w s₂ hs₂ t x * M.stepProb w s₂ x c' ≤ 0 :=
          Finset.sum_nonpos fun x hx => hall x hx
        linarith
      obtain ⟨x, -, hxpos⟩ := hex_pos
      have hdpos : M.distAt w s₂ hs₂ t x > 0 := by
        by_contra hle
        have hd0 : M.distAt w s₂ hs₂ t x = 0 :=
          le_antisymm (not_lt.mp hle) (M.distAt_nonneg w s₂ hs₂ t x)
        simp [hd0] at hxpos
      have hsppos : M.stepProb w s₂ x c' > 0 := by
        by_contra hle
        have hs0 : M.stepProb w s₂ x c' = 0 :=
          le_antisymm (not_lt.mp hle) (M.stepProb_nonneg w s₂ x c')
        simp [hs0] at hxpos
      obtain ⟨c₁, hr₁, rfl⟩ := ih_supp x hdpos
      by_cases hex : ∃ c₂, M.embedCfg h c₂ = c'
      · obtain ⟨c₂, rfl⟩ := hex
        refine ⟨c₂, Relation.ReflTransGen.tail hr₁ ?_, rfl⟩
        rwa [← hstep_eq c₁ c₂ hr₁]
      · push Not at hex
        rw [hstep_zero c₁ hr₁ c' hex] at hsppos
        linarith

/-- Space-`s` acceptance probability `sup_t acceptProbAt`. -/
@[expose] noncomputable def acceptProbOn [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) : ℝ :=
  ⨆ t : ℕ, M.acceptProbAt w s hs t

theorem acceptProbOn_nonneg [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) :
    0 ≤ M.acceptProbOn w s hs := by
  unfold acceptProbOn
  exact le_ciSup_of_le ⟨1, Set.forall_mem_range.mpr (M.acceptProbAt_le_one w s hs)⟩ 0
    (M.acceptProbAt_nonneg w s hs 0)

theorem acceptProbOn_le_one [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) :
    M.acceptProbOn w s hs ≤ 1 := by
  unfold acceptProbOn
  exact ciSup_le (M.acceptProbAt_le_one w s hs)

theorem acceptProbOn_eq_of_le [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (h : s₁ ≤ s₂)
    (hrun : M.RunsWithinCells w s₁ hs₁) :
    M.acceptProbOn w s₂ (lt_of_lt_of_le hs₁ h) = M.acceptProbOn w s₁ hs₁ := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ h
  unfold acceptProbOn
  congr 1
  funext t
  obtain ⟨hdist, hsupp⟩ := M.distAt_embedCfg w hs₁ h hrun t
  unfold acceptProbAt
  have himg :
      ∑ c ∈ Finset.univ.filter (fun c : PTMCfg Q K w.length s₂ => c.state = M.qAcc),
          M.distAt w s₂ hs₂ t c =
        ∑ c ∈ (Finset.univ.filter (fun c : PTMCfg Q K w.length s₁ => c.state = M.qAcc)).image
          (M.embedCfg h), M.distAt w s₂ hs₂ t c := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    · intro x hx hxnot
      by_contra hne
      have hpos : M.distAt w s₂ hs₂ t x > 0 :=
        lt_of_le_of_ne (M.distAt_nonneg w s₂ hs₂ t x) (Ne.symm hne)
      obtain ⟨c, -, rfl⟩ := hsupp x hpos
      have hc : c ∈ Finset.univ.filter (fun c : PTMCfg Q K w.length s₁ => c.state = M.qAcc) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      exact hxnot (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
  rw [himg, Finset.sum_image (fun a _ b _ hab => M.embedCfg_injective h hab)]
  exact Finset.sum_congr rfl fun c _ => hdist c

/-- Acceptance probability of a space-bounded PTM `M` on input `w`. -/
noncomputable def acceptProb [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) : ℝ := by
  classical
  exact if h : ∃ s : ℕ, ∃ hs : 0 < s, M.RunsWithinCells w s hs then
    M.acceptProbOn w h.choose h.choose_spec.1
  else 0

theorem acceptProb_eq_acceptProbOn [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) {s : ℕ} (hs : 0 < s) (hrun : M.RunsWithinCells w s hs) :
    M.acceptProb w = M.acceptProbOn w s hs := by
  classical
  have hex : ∃ s' : ℕ, ∃ hs' : 0 < s', M.RunsWithinCells w s' hs' := ⟨s, hs, hrun⟩
  simp only [acceptProb, hex, ↓reduceDIte]
  set s₀ := hex.choose
  have hs₀ : 0 < s₀ := hex.choose_spec.1
  have hrun₀ : M.RunsWithinCells w s₀ hs₀ := hex.choose_spec.2
  have h1 := M.acceptProbOn_eq_of_le w hs₀ (Nat.le_max_left s₀ s) hrun₀
  have h2 := M.acceptProbOn_eq_of_le w hs (Nat.le_max_right s₀ s) hrun
  exact h1.symm.trans h2

/-- Expected running time of a PTM on input `w` in space `s`, defined as
`∑' t, nonHaltProbAt t ∈ ℝ≥0∞`. -/
@[expose] noncomputable def expectedTimeOn [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (w : List Γ) (s : ℕ) (hs : 0 < s) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal (M.nonHaltProbAt w s hs t)

/-- A PTM runs within space `S` if on every input `w`, it stays within `s` work-tape cells for
some `0 < s` satisfying `(s : ℝ) ≤ S n` for all `n ≥ w.length`. -/
@[expose] def RunsWithinSpace [DecidableEq Q] [DecidableEq K] (M : PTM Q Γ K) (S : ℕ → ℝ) :
    Prop :=
  ∀ w : List Γ, ∃ (s : ℕ) (hs : 0 < s), M.RunsWithinCells w s hs ∧
    ∀ n : ℕ, w.length ≤ n → (s : ℝ) ≤ S n

/-- A PTM runs within expected time `T` if on every input `w` and `n ≥ w.length`, its expected
running time (at any valid space bound) is at most `T n`. -/
@[expose] def RunsWithinTime [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (T : ℕ → ℝ) : Prop :=
  ∀ (w : List Γ) (s : ℕ) (hs : 0 < s), M.RunsWithinCells w s hs →
    ∀ n : ℕ, w.length ≤ n → M.expectedTimeOn w s hs ≤ ENNReal.ofReal (T n)

/-- A PTM separates disjoint languages `A` and `B` with error bound `ε < 1 / 2`. -/
@[expose] def SeparatesWithError [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (A B : Set (List Γ)) (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ε < 1 / 2 ∧
    (∀ w ∈ A, 1 - ε ≤ M.acceptProb w) ∧
    (∀ w ∈ B, M.acceptProb w ≤ ε)

/-- A PTM recognizes a language `L` with error bound `ε < 1 / 2`. -/
@[expose] def RecognizesWithError [Fintype Q] [Fintype K] [DecidableEq Q] [DecidableEq K]
    (M : PTM Q Γ K) (L : Set (List Γ)) (ε : ℝ) : Prop :=
  M.SeparatesWithError L Lᶜ ε

end PTM

/-- `BPSPACE(S)` is the class of languages over `Γ` recognized with bounded error by some PTM
running within space `S`. -/
@[expose] def BPSPACE {Γ : Type*} (S : ℕ → ℝ) : Set (Set (List Γ)) :=
  {L | ∃ (Q K : Type) (_ : Fintype Q) (_ : Fintype K) (_ : DecidableEq Q) (_ : DecidableEq K)
    (M : PTM Q Γ K) (ε : ℝ), M.RunsWithinSpace S ∧ M.RecognizesWithError L ε}

/-- `BPSPACEClass(𝒮)` is the union of `BPSPACE(S)` over all space bounds `S ∈ 𝒮`. -/
@[expose] def BPSPACEClass {Γ : Type*} (𝒮 : Set (ℕ → ℝ)) : Set (Set (List Γ)) :=
  {L | ∃ S ∈ 𝒮, L ∈ BPSPACE S}

/-- `BPTISP(T, S)` is the class of languages over `Γ` recognized with bounded error by some PTM
running within expected time `T` and space `S`. -/
@[expose] def BPTISP {Γ : Type*} (T S : ℕ → ℝ) : Set (Set (List Γ)) :=
  {L | ∃ (Q K : Type) (_ : Fintype Q) (_ : Fintype K) (_ : DecidableEq Q) (_ : DecidableEq K)
    (M : PTM Q Γ K) (ε : ℝ), M.RunsWithinTime T ∧ M.RunsWithinSpace S ∧ M.RecognizesWithError L ε}

theorem recognizes_iff_separates_compl {Q Γ K : Type*} [Fintype Q] [Fintype K]
    [DecidableEq Q] [DecidableEq K] (M : PTM Q Γ K) (L : Set (List Γ)) (ε : ℝ) :
    M.RecognizesWithError L ε ↔ M.SeparatesWithError L Lᶜ ε :=
  Iff.rfl

theorem BPSPACE_mono {Γ : Type*} {S₁ S₂ : ℕ → ℝ} (h : ∀ n, S₁ n ≤ S₂ n) :
    (BPSPACE S₁ : Set (Set (List Γ))) ⊆ BPSPACE S₂ := by
  rintro L ⟨Q, K, _, _, _, _, M, ε, hS, hR⟩
  refine ⟨Q, K, inferInstance, inferInstance, inferInstance, inferInstance, M, ε, ?_, hR⟩
  intro w
  obtain ⟨s, hs, hrun, hle⟩ := hS w
  exact ⟨s, hs, hrun, fun n hn => (hle n hn).trans (h n)⟩

end CslibFrontier.Computability
