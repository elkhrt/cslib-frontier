module

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Pass Ordered Branching Programs and Block Circuits

This module defines general `q`-pass ordered branching programs (`MultiPassOrderedBP`),
fan-in-at-most-4 block circuits (`BlockWire`, `BlockCircuit`) of wire capacity `c` and depth `d`,
and proves that any `m`-output depth-`d` block circuit of wire capacity `c` can be simulated by an
`(m * 4^d)`-pass ordered branching program of width at most `2^(4 * c * (d + m))`
(`blockCircuit_stream_transfer`, `circuit_transfer_lemma`).

## Main definitions

- `MultiPassOrderedBP`: general `q`-pass ordered branching program over an arbitrary input
  alphabet and output type, with sequential composition and embedding combinators.
- `BlockWire`, `BlockCircuit`: fan-in-at-most-4 circuits over `c`-bit block wires of depth `d`.

## Main results

- `blockWire_stream_transfer`: streaming simulation of a single depth-`d` block wire in `4^d`
  passes and width `2^((3 * d + 1) * c)`.
- `blockCircuit_stream_transfer`: streaming simulation of an `m`-output depth-`d` block circuit
  in `m * 4^d` passes and width `2^(4 * c * (d + m))`.
- `circuit_transfer_lemma`: bit-stream transfer simulation from block circuits to multi-pass
  ordered branching programs.
-/

public section

namespace CslibFrontier.Computability.BranchingProgram

/-! ### General `q`-pass ordered branching programs -/

/-- A `q`-pass ordered branching program of length `L` over input alphabet `α`, state space `S`
(width `Fintype.card S`), and output type `β`. -/
@[ext]
structure MultiPassOrderedBP (q L : ℕ) (S α β : Type*) where
  /-- Initial state at layer `0` of pass `0`. -/
  start : S
  /-- Transition function at pass `p` and layer `i`. -/
  step : Fin q → Fin L → S → α → S
  /-- Output readout at the final layer `L` of pass `q - 1`. -/
  output : S → β

namespace MultiPassOrderedBP

variable {q L : ℕ} {S α β : Type*}

/-- Run pass `p` for `k ≤ L` steps starting from state `s`. -/
def runPassPrefix (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α)
    (p : Fin q) (s : S) : (k : ℕ) → k ≤ L → S
  | 0, _ => s
  | k + 1, hk =>
    B.step p ⟨k, hk⟩ (B.runPassPrefix inp p s k (Nat.le_of_succ_le hk)) (inp ⟨k, hk⟩)

@[simp]
theorem runPassPrefix_zero (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α)
    (p : Fin q) (s : S) (h0 : 0 ≤ L) :
    B.runPassPrefix inp p s 0 h0 = s := by
  rfl

@[simp]
theorem runPassPrefix_succ (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α)
    (p : Fin q) (s : S) (k : ℕ) (hk : k + 1 ≤ L) :
    B.runPassPrefix inp p s (k + 1) hk =
      B.step p ⟨k, hk⟩ (B.runPassPrefix inp p s k (Nat.le_of_succ_le hk)) (inp ⟨k, hk⟩) := by
  rfl

/-- State after completing pass `p` starting from `s`. -/
def runPass (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α) (p : Fin q) (s : S) : S :=
  B.runPassPrefix inp p s L le_rfl

theorem runPass_eq_runPassPrefix (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α)
    (p : Fin q) (s : S) :
    B.runPass inp p s = B.runPassPrefix inp p s L le_rfl := by
  rfl

/-- State after completing the first `k ≤ q` passes starting from `B.start`. -/
def runPasses (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α) : (k : ℕ) → k ≤ q → S
  | 0, _ => B.start
  | k + 1, hk => B.runPass inp ⟨k, hk⟩ (B.runPasses inp k (Nat.le_of_succ_le hk))

@[simp]
theorem runPasses_zero (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α) (h0 : 0 ≤ q) :
    B.runPasses inp 0 h0 = B.start := by
  rfl

@[simp]
theorem runPasses_succ (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α)
    (k : ℕ) (hk : k + 1 ≤ q) :
    B.runPasses inp (k + 1) hk =
      B.runPass inp ⟨k, hk⟩ (B.runPasses inp k (Nat.le_of_succ_le hk)) := by
  rfl

/-- Output of `B` on stream `inp`. -/
def eval (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α) : β :=
  B.output (B.runPasses inp q le_rfl)

theorem eval_eq (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α) :
    B.eval inp = B.output (B.runPasses inp q le_rfl) := by
  rfl

theorem runPassPrefix_eq_of_eq (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α)
    (p : Fin q) (s : S) {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ L) (hk₂ : k₂ ≤ L) :
    B.runPassPrefix inp p s k₁ hk₁ = B.runPassPrefix inp p s k₂ hk₂ := by
  subst h; rfl

theorem runPasses_eq_of_eq (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α)
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (hk₁ : k₁ ≤ q) (hk₂ : k₂ ≤ q) :
    B.runPasses inp k₁ hk₁ = B.runPasses inp k₂ hk₂ := by
  subst h; rfl

/-- Post-compose the output readout of a `MultiPassOrderedBP` with a function `f`. -/
def mapOutput {γ : Type*} (f : β → γ) (B : MultiPassOrderedBP q L S α β) :
    MultiPassOrderedBP q L S α γ where
  start := B.start
  step := B.step
  output s := f (B.output s)

theorem eval_mapOutput {γ : Type*} (f : β → γ) (B : MultiPassOrderedBP q L S α β)
    (inp : Fin L → α) :
    (B.mapOutput f).eval inp = f (B.eval inp) := by
  have hpref : ∀ (p : Fin q) (s : S) (k : ℕ) (hk : k ≤ L),
      (B.mapOutput f).runPassPrefix inp p s k hk = B.runPassPrefix inp p s k hk := by
    intro p s k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, runPassPrefix, ih (Nat.le_of_succ_le hk)]
      rfl
  have hpasses : ∀ (k : ℕ) (hk : k ≤ q),
      (B.mapOutput f).runPasses inp k hk = B.runPasses inp k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPasses, runPasses, ih (Nat.le_of_succ_le hk), runPass, runPass, hpref]
  rw [eval, eval, hpasses q le_rfl]
  rfl

/-- Cast the pass count of a `MultiPassOrderedBP` along an equality `q = q'`. -/
def castPasses {q' : ℕ} (hq : q = q') (B : MultiPassOrderedBP q L S α β) :
    MultiPassOrderedBP q' L S α β where
  start := B.start
  step p i s a := B.step (p.cast hq.symm) i s a
  output := B.output

theorem eval_castPasses {q' : ℕ} (hq : q = q') (B : MultiPassOrderedBP q L S α β)
    (inp : Fin L → α) :
    (B.castPasses hq).eval inp = B.eval inp := by
  subst hq
  have hpref : ∀ (p : Fin q) (s : S) (k : ℕ) (hk : k ≤ L),
      (B.castPasses rfl).runPassPrefix inp p s k hk = B.runPassPrefix inp p s k hk := by
    intro p s k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, runPassPrefix, ih (Nat.le_of_succ_le hk)]
      rfl
  have hpasses : ∀ (k : ℕ) (hk : k ≤ q),
      (B.castPasses rfl).runPasses inp k hk = B.runPasses inp k hk := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPasses, runPasses, ih (Nat.le_of_succ_le hk), runPass, runPass, hpref]
  rw [eval, eval, hpasses q le_rfl]
  rfl

/-- Transport a `MultiPassOrderedBP` along an embedding `e : S ↪ S'`. -/
noncomputable def embedStates {S' : Type*} [Nonempty S] (e : S ↪ S')
    (B : MultiPassOrderedBP q L S α β) : MultiPassOrderedBP q L S' α β := by
  classical
  let dec : S' → S := Function.invFun e
  exact
    { start := e B.start
      step := fun p i s' a => e (B.step p i (dec s') a)
      output := fun s' => B.output (dec s') }

theorem eval_embedStates {S' : Type*} [Nonempty S] (e : S ↪ S')
    (B : MultiPassOrderedBP q L S α β) (inp : Fin L → α) :
    (B.embedStates e).eval inp = B.eval inp := by
  classical
  have hdec : ∀ s : S, Function.invFun e (e s) = s := fun s =>
    Function.leftInverse_invFun e.injective s
  have hpref : ∀ (p : Fin q) (s : S) (k : ℕ) (hk : k ≤ L),
      (B.embedStates e).runPassPrefix inp p (e s) k hk = e (B.runPassPrefix inp p s k hk) := by
    intro p s k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, runPassPrefix, ih (Nat.le_of_succ_le hk)]
      simp only [embedStates, hdec]
  have hpasses : ∀ (k : ℕ) (hk : k ≤ q),
      (B.embedStates e).runPasses inp k hk = e (B.runPasses inp k hk) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPasses, runPasses, runPass, runPass, ih (Nat.le_of_succ_le hk)]
      exact hpref ⟨k, hk⟩ _ L le_rfl
  rw [eval, eval, hpasses q le_rfl]
  simp only [embedStates, hdec]

/-- Pad a `q`-pass program to `q' ≥ q` passes using idle no-op passes at the end. -/
def padPasses {q' : ℕ} (_hq : q ≤ q') (B : MultiPassOrderedBP q L S α β) :
    MultiPassOrderedBP q' L S α β where
  start := B.start
  step p i s a := if hp : p.val < q then B.step ⟨p.val, hp⟩ i s a else s
  output := B.output

theorem eval_padPasses {q' : ℕ} (hq : q ≤ q') (B : MultiPassOrderedBP q L S α β)
    (inp : Fin L → α) :
    (B.padPasses hq).eval inp = B.eval inp := by
  have hpref_lt : ∀ (p : Fin q') (hp : p.val < q) (s : S) (k : ℕ) (hk : k ≤ L),
      (B.padPasses hq).runPassPrefix inp p s k hk =
        B.runPassPrefix inp ⟨p.val, hp⟩ s k hk := by
    intro p hp s k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, runPassPrefix, ih (Nat.le_of_succ_le hk)]
      simp only [padPasses, hp, ↓reduceDIte]
  have hpref_ge : ∀ (p : Fin q') (hp : ¬ p.val < q) (s : S) (k : ℕ) (hk : k ≤ L),
      (B.padPasses hq).runPassPrefix inp p s k hk = s := by
    intro p hp s k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, ih (Nat.le_of_succ_le hk)]
      simp only [padPasses, hp, ↓reduceDIte]
  have hpasses : ∀ (k : ℕ) (hk : k ≤ q'),
      (B.padPasses hq).runPasses inp k hk =
        if h : k ≤ q then B.runPasses inp k h else B.runPasses inp q le_rfl := by
    intro k hk
    induction k with
    | zero => simp [runPasses, padPasses]
    | succ k ih =>
      simp only [runPasses, runPass, ih (Nat.le_of_succ_le hk)]
      by_cases hk1 : k + 1 ≤ q
      · have hk0 : k ≤ q := Nat.le_of_succ_le hk1
        have hlt : k < q := hk1
        simp only [hk1, hk0, ↓reduceDIte]
        exact hpref_lt ⟨k, hk⟩ hlt _ L le_rfl
      · simp only [hk1, ↓reduceDIte]
        have hnotlt : ¬ k < q := by omega
        by_cases hk0 : k ≤ q
        · have heq : k = q := by omega
          subst heq
          simp only [le_refl, ↓reduceDIte]
          exact hpref_ge ⟨k, hk⟩ hnotlt _ L le_rfl
        · simp only [hk0, ↓reduceDIte]
          exact hpref_ge ⟨k, hk⟩ hnotlt _ L le_rfl
  rw [eval, hpasses q' le_rfl]
  by_cases hq' : q' ≤ q
  · have heq : q' = q := le_antisymm hq' hq
    subst heq
    simp [eval, padPasses]
  · simp [hq', eval, padPasses]

/-- Sequential composition of two positive-pass programs on a nonempty stream (`L > 0`):
first run `B₁` (`q₁` passes, width `W₁`), store its output `y₁ : β₁`, then run `B₂`
(`q₂` passes, width `W₂`) while remembering `y₁`. Requires width `W ≥ max W₁ (|β₁| · W₂)`. -/
noncomputable def seqCompose {q₁ q₂ W₁ W₂ W : ℕ} {β₁ β₂ : Type*}
    [Fintype β₁] (_hL : 0 < L) (_hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
    (hW₁ : W₁ ≤ W) (hW₂ : Fintype.card β₁ * W₂ ≤ W)
    (B₁ : MultiPassOrderedBP q₁ L (Fin W₁) α β₁)
    (B₂ : MultiPassOrderedBP q₂ L (Fin W₂) α β₂) :
    MultiPassOrderedBP (q₁ + q₂) L (Fin W) α (β₁ × β₂) := by
  classical
  let e₂ : β₁ × Fin W₂ ≃ Fin (Fintype.card β₁ * W₂) :=
    (Fintype.equivFin (β₁ × Fin W₂)).trans (finCongr (by simp))
  let toW₁ : Fin W₁ → Fin W := fun s => ⟨s.val, lt_of_lt_of_le s.isLt hW₁⟩
  let toW₂ : β₁ × Fin W₂ → Fin W := fun p => ⟨(e₂ p).val, lt_of_lt_of_le (e₂ p).isLt hW₂⟩
  have hW₁_pos : 0 < W₁ := Nat.pos_of_ne_zero fun h => by have := B₁.start.isLt; omega
  have hW₂_pos : 0 < W₂ := Nat.pos_of_ne_zero fun h => by have := B₂.start.isLt; omega
  let fromW₁ : Fin W → Fin W₁ := fun s =>
    if h : s.val < W₁ then ⟨s.val, h⟩ else ⟨0, hW₁_pos⟩
  let fromW₂ : Fin W → β₁ × Fin W₂ := fun s =>
    if h : s.val < Fintype.card β₁ * W₂ then e₂.symm ⟨s.val, h⟩
    else (B₁.output B₁.start, ⟨0, hW₂_pos⟩)
  exact
    { start := toW₁ B₁.start
      step := fun p i s a =>
        if hp : p.val < q₁ then
          let s₁ := B₁.step ⟨p.val, hp⟩ i (fromW₁ s) a
          if p.val + 1 = q₁ ∧ i.val + 1 = L then
            toW₂ (B₁.output s₁, B₂.start)
          else
            toW₁ s₁
        else
          let p₂ : Fin q₂ := ⟨p.val - q₁, by omega⟩
          let pair := fromW₂ s
          toW₂ (pair.1, B₂.step p₂ i pair.2 a)
      output := fun s =>
        let pair := fromW₂ s
        (pair.1, B₂.output pair.2) }

theorem eval_seqCompose {q₁ q₂ W₁ W₂ W : ℕ} {β₁ β₂ : Type*}
    [Fintype β₁] (hL : 0 < L) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (hW₁ : W₁ ≤ W) (hW₂ : Fintype.card β₁ * W₂ ≤ W)
    (B₁ : MultiPassOrderedBP q₁ L (Fin W₁) α β₁)
    (B₂ : MultiPassOrderedBP q₂ L (Fin W₂) α β₂) (inp : Fin L → α) :
    (seqCompose hL hq₁ hq₂ hW₁ hW₂ B₁ B₂).eval inp = (B₁.eval inp, B₂.eval inp) := by
  classical
  let e₂ : β₁ × Fin W₂ ≃ Fin (Fintype.card β₁ * W₂) :=
    (Fintype.equivFin (β₁ × Fin W₂)).trans (finCongr (by simp))
  let toW₁ : Fin W₁ → Fin W := fun s => ⟨s.val, lt_of_lt_of_le s.isLt hW₁⟩
  let toW₂ : β₁ × Fin W₂ → Fin W := fun p => ⟨(e₂ p).val, lt_of_lt_of_le (e₂ p).isLt hW₂⟩
  set C := seqCompose hL hq₁ hq₂ hW₁ hW₂ B₁ B₂
  have hstep1 : ∀ (p : Fin (q₁ + q₂)) (hp : p.val < q₁) (i : Fin L) (s₁ : Fin W₁) (a : α),
      C.step p i (toW₁ s₁) a =
        if p.val + 1 = q₁ ∧ i.val + 1 = L then
          toW₂ (B₁.output (B₁.step ⟨p.val, hp⟩ i s₁ a), B₂.start)
        else
          toW₁ (B₁.step ⟨p.val, hp⟩ i s₁ a) := by
    intro p hp i s₁ a
    simp only [C, seqCompose, hp, ↓reduceDIte, toW₁, s₁.isLt, toW₂, e₂]
  have hstep2 : ∀ (p : Fin (q₁ + q₂)) (hp : ¬ p.val < q₁) (i : Fin L) (y₁ : β₁) (s₂ : Fin W₂)
      (a : α),
      C.step p i (toW₂ (y₁, s₂)) a =
        toW₂ (y₁, B₂.step ⟨p.val - q₁, by omega⟩ i s₂ a) := by
    intro p hp i y₁ s₂ a
    simp only [C, seqCompose, hp, ↓reduceDIte, toW₂, (e₂ (y₁, s₂)).isLt, Fin.eta,
      Equiv.symm_apply_apply, e₂]
  have hpref1_lt : ∀ (p : Fin (q₁ + q₂)) (hp : p.val + 1 < q₁) (s₁ : Fin W₁) (k : ℕ)
      (hk : k ≤ L),
      C.runPassPrefix inp p (toW₁ s₁) k hk =
        toW₁ (B₁.runPassPrefix inp ⟨p.val, by omega⟩ s₁ k hk) := by
    intro p hp s₁ k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, ih (Nat.le_of_succ_le hk), hstep1 p (by omega)]
      have hne : ¬ (p.val + 1 = q₁ ∧ k + 1 = L) := by omega
      simp only [hne, ↓reduceIte, runPassPrefix]
  have hpref1_last : ∀ (p : Fin (q₁ + q₂)) (hp : p.val + 1 = q₁) (s₁ : Fin W₁) (k : ℕ)
      (hk : k < L),
      C.runPassPrefix inp p (toW₁ s₁) k (le_of_lt hk) =
        toW₁ (B₁.runPassPrefix inp ⟨p.val, by omega⟩ s₁ k (le_of_lt hk)) := by
    intro p hp s₁ k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, ih (Nat.lt_of_succ_lt hk), hstep1 p (by omega)]
      have hne : ¬ (p.val + 1 = q₁ ∧ k + 1 = L) := by omega
      simp only [hne, ↓reduceIte, runPassPrefix]
  have hpass1_last : ∀ (p : Fin (q₁ + q₂)) (hp : p.val + 1 = q₁) (s₁ : Fin W₁),
      C.runPass inp p (toW₁ s₁) =
        toW₂ (B₁.output (B₁.runPass inp ⟨p.val, by omega⟩ s₁), B₂.start) := by
    intro p hp s₁
    have hLeq : L = (L - 1) + 1 := by omega
    rw [runPass, runPassPrefix_eq_of_eq C inp p (toW₁ s₁) hLeq le_rfl (by omega), runPassPrefix]
    rw [hpref1_last p hp s₁ (L - 1) (by omega), hstep1 p (by omega)]
    have hcond : p.val + 1 = q₁ ∧ (L - 1) + 1 = L := ⟨hp, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
    congr 2
    rw [runPass, runPassPrefix_eq_of_eq B₁ inp ⟨p.val, by omega⟩ s₁ hLeq le_rfl (by omega)]
    rfl
  have hpref2 : ∀ (p : Fin (q₁ + q₂)) (hp : ¬ p.val < q₁) (y₁ : β₁) (s₂ : Fin W₂) (k : ℕ)
      (hk : k ≤ L),
      C.runPassPrefix inp p (toW₂ (y₁, s₂)) k hk =
        toW₂ (y₁, B₂.runPassPrefix inp ⟨p.val - q₁, by omega⟩ s₂ k hk) := by
    intro p hp y₁ s₂ k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPassPrefix, ih (Nat.le_of_succ_le hk), hstep2 p hp]
      rfl
  have hpasses1 : ∀ (k : ℕ) (hk : k < q₁),
      C.runPasses inp k (by omega) = toW₁ (B₁.runPasses inp k (le_of_lt hk)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [runPasses, ih (Nat.lt_of_succ_lt hk), runPass]
      exact hpref1_lt ⟨k, by omega⟩ hk _ L le_rfl
  have hpasses_q1 : C.runPasses inp q₁ (Nat.le_add_right q₁ q₂) =
      toW₂ (B₁.eval inp, B₂.start) := by
    have hqeq : q₁ = (q₁ - 1) + 1 := by omega
    rw [runPasses_eq_of_eq C inp hqeq _ (by omega), runPasses, hpasses1 (q₁ - 1) (by omega),
      hpass1_last ⟨q₁ - 1, by omega⟩ (by dsimp only; omega)]
    congr 2
    rw [eval, runPasses_eq_of_eq B₁ inp hqeq le_rfl (by omega)]
    rfl
  have hpasses2 : ∀ (m : ℕ) (hm : m ≤ q₂),
      C.runPasses inp (q₁ + m) (Nat.add_le_add_left hm q₁) =
        toW₂ (B₁.eval inp, B₂.runPasses inp m hm) := by
    intro m hm
    induction m with
    | zero => simpa [runPasses] using hpasses_q1
    | succ m ih =>
      rw [runPasses_eq_of_eq C inp (show q₁ + (m + 1) = (q₁ + m) + 1 by omega) _ (by omega),
        runPasses, ih (Nat.le_of_succ_le hm), runPass]
      have hnot : ¬ (q₁ + m < q₁) := by omega
      rw [hpref2 ⟨q₁ + m, by omega⟩ hnot]
      have hsub : q₁ + m - q₁ = m := by omega
      simp only [hsub, runPasses, runPass]
  rw [eval, hpasses2 q₂ le_rfl]
  simp only [C, seqCompose, toW₂, (e₂ (B₁.eval inp, B₂.runPasses inp q₂ le_rfl)).isLt,
    ↓reduceDIte, Fin.eta, e₂, Equiv.symm_apply_apply]
  rfl

end MultiPassOrderedBP

/-! ### Block circuits and The transfer lemma  -/

/-- A single-output block circuit wire of capacity `c` (each wire carries `Fin c → Bool`),
over `n` input blocks, of depth at most `d`, with gate fan-in at most `4`
. -/
inductive BlockWire (n c : ℕ) : ℕ → Type
  | input (d : ℕ) (idx : Fin n) : BlockWire n c d
  | gate {d : ℕ} (k : Fin 5) (children : Fin k.val → BlockWire n c d)
      (fn : (Fin k.val → Fin c → Bool) → (Fin c → Bool)) : BlockWire n c (d + 1)

/-- Evaluate a single-output `BlockWire` on `n` input blocks of `c` bits each. -/
def BlockWire.eval {n c : ℕ} : {d : ℕ} → BlockWire n c d →
    (Fin n → Fin c → Bool) → (Fin c → Bool)
  | _, .input _ idx, inp => inp idx
  | _, .gate _ children fn, inp => fn (fun j => (children j).eval inp)

@[simp]
theorem BlockWire.eval_input {n c d : ℕ} (idx : Fin n) (inp : Fin n → Fin c → Bool) :
    (BlockWire.input d idx).eval inp = inp idx := by
  rfl

@[simp]
theorem BlockWire.eval_gate {n c d : ℕ} (k : Fin 5) (children : Fin k.val → BlockWire n c d)
    (fn : (Fin k.val → Fin c → Bool) → (Fin c → Bool)) (inp : Fin n → Fin c → Bool) :
    (BlockWire.gate k children fn).eval inp = fn (fun j => (children j).eval inp) := by
  rfl

/-- A multi-output block circuit
`C : ({0,1}^c)^n → ({0,1}^c)^m` with wire capacity `c`, depth `d`, and gate fan-in at most `4`. -/
@[ext]
structure BlockCircuit (n m c d : ℕ) where
  /-- The `m` output wires of depth at most `d`. -/
  outputs : Fin m → BlockWire n c d

/-- Evaluate a `BlockCircuit` on `n` input blocks of `c` bits each. -/
def BlockCircuit.eval {n m c d : ℕ} (C : BlockCircuit n m c d)
    (inp : Fin n → Fin c → Bool) : Fin m → Fin c → Bool :=
  fun j => (C.outputs j).eval inp

theorem BlockCircuit.eval_apply {n m c d : ℕ} (C : BlockCircuit n m c d)
    (inp : Fin n → Fin c → Bool) (j : Fin m) :
    C.eval inp j = (C.outputs j).eval inp := by
  rfl

/-- Helper: simulate a single `BlockWire` of depth `d` on a nonempty stream `inp : Fin L → α`
given 1-pass width-`2^c` extractors for each input block. Uses `4^d` passes and width
`2^((3 * d + 1) * c)`. -/
theorem blockWire_stream_transfer {n c L : ℕ} {α : Type*} (hL : 0 < L)
    (extract : Fin n → MultiPassOrderedBP 1 L (Fin (2 ^ c)) α (Fin c → Bool))
    (d : ℕ) (w : BlockWire n c d) :
    ∃ B : MultiPassOrderedBP (4 ^ d) L (Fin (2 ^ ((3 * d + 1) * c))) α (Fin c → Bool),
      ∀ inp : Fin L → α, B.eval inp = w.eval (fun idx => (extract idx).eval inp) := by
  classical
  induction d with
  | zero =>
    cases w with
    | input _ idx =>
      refine ⟨(extract idx).embedStates (Fin.castLEOrderEmb (by simp)).toEmbedding, fun inp => ?_⟩
      rw [MultiPassOrderedBP.eval_embedStates]
      rfl
  | succ d ih =>
    cases w with
    | input _ idx =>
      have hq : 1 ≤ 4 ^ (d + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hW : 2 ^ c ≤ 2 ^ ((3 * (d + 1) + 1) * c) :=
        Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      let B0 := (extract idx).padPasses hq
      refine ⟨B0.embedStates (Fin.castLEOrderEmb hW).toEmbedding, fun inp => ?_⟩
      rw [MultiPassOrderedBP.eval_embedStates, MultiPassOrderedBP.eval_padPasses]
      rfl
    | gate k children fn =>
      have hpos4 : 0 < 4 ^ d := Nat.pow_pos (by norm_num)
      have hseq : ∀ (r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k.val),
          ∃ B : MultiPassOrderedBP (r * 4 ^ d) L (Fin (2 ^ ((3 * d + r) * c))) α
            (Fin r → Fin c → Bool),
            ∀ inp : Fin L → α, B.eval inp = fun j : Fin r =>
              (children ⟨j.val, lt_of_lt_of_le j.isLt hrk⟩).eval
                (fun idx => (extract idx).eval inp) := by
        intro r hr hrk
        induction r with
        | zero => omega
        | succ r ihr =>
          by_cases hr0 : r = 0
          · subst hr0
            obtain ⟨B0, hB0⟩ := ih (children ⟨0, hrk⟩)
            refine ⟨(B0.castPasses (one_mul _).symm).mapOutput (fun v _ => v), fun inp => ?_⟩
            rw [MultiPassOrderedBP.eval_mapOutput, MultiPassOrderedBP.eval_castPasses, hB0]
            funext j
            have hj : j = 0 := Fin.ext (by omega)
            subst hj
            rfl
          · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
            obtain ⟨Bprev, hBprev⟩ := ihr hr1 (Nat.le_of_succ_le hrk)
            obtain ⟨Bnext, hBnext⟩ := ih (children ⟨r, hrk⟩)
            have hW1 : 2 ^ ((3 * d + r) * c) ≤ 2 ^ ((3 * d + (r + 1)) * c) :=
              Nat.pow_le_pow_right (by norm_num) (by nlinarith)
            have hW2 : Fintype.card (Fin r → Fin c → Bool) * 2 ^ ((3 * d + 1) * c) ≤
                2 ^ ((3 * d + (r + 1)) * c) := by
              have hcard_r : Fintype.card (Fin r → Fin c → Bool) = 2 ^ (r * c) := by
                simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul,
                  mul_comm]
              rw [hcard_r, ← pow_add]
              exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
            let Bcomb := MultiPassOrderedBP.seqCompose hL (Nat.mul_pos hr1 hpos4) hpos4 hW1 hW2
              Bprev Bnext
            refine ⟨(Bcomb.castPasses (by ring)).mapOutput (fun pair j =>
                if hj : j.val < r then pair.1 ⟨j.val, hj⟩ else pair.2), fun inp => ?_⟩
            rw [MultiPassOrderedBP.eval_mapOutput, MultiPassOrderedBP.eval_castPasses,
              MultiPassOrderedBP.eval_seqCompose, hBprev, hBnext]
            funext j
            by_cases hj : j.val < r
            · simp [hj]
            · have hjeq : j.val = r := by omega
              simp only [hj, ↓reduceDIte]
              simp only [hjeq]
      by_cases hk0 : k.val = 0
      · have hWpos : 0 < 2 ^ ((3 * (d + 1) + 1) * c) := Nat.pow_pos (by norm_num)
        refine ⟨{ start := ⟨0, hWpos⟩
                  step := fun _ _ s _ => s
                  output := fun _ => fn (fun j => absurd j.isLt (by omega)) }, fun inp => ?_⟩
        simp only [MultiPassOrderedBP.eval, BlockWire.eval]
        congr 1
        funext j
        exact absurd j.isLt (by omega)
      · have hk1 : 1 ≤ k.val := Nat.pos_of_ne_zero hk0
        have hk4 : k.val ≤ 4 := by omega
        obtain ⟨Bk, hBk⟩ := hseq k.val hk1 le_rfl
        have hqle : k.val * 4 ^ d ≤ 4 ^ (d + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hk4
        have hWle : 2 ^ ((3 * d + k.val) * c) ≤ 2 ^ ((3 * (d + 1) + 1) * c) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        let Bpad := (Bk.padPasses hqle).embedStates (Fin.castLEOrderEmb hWle).toEmbedding
        refine ⟨Bpad.mapOutput fn, fun inp => ?_⟩
        rw [MultiPassOrderedBP.eval_mapOutput, MultiPassOrderedBP.eval_embedStates,
          MultiPassOrderedBP.eval_padPasses, hBk]
        rfl

/-- Simulate a multi-output `BlockCircuit` on a nonempty stream `inp : Fin L → α` using
`m * 4^d` passes and width `2^((3 * d + m) * c) ≤ 2^(4 * c * (d + m))`. -/
theorem blockCircuit_stream_transfer {n m c d L : ℕ} {α : Type*} (hL : 0 < L)
    (extract : Fin n → MultiPassOrderedBP 1 L (Fin (2 ^ c)) α (Fin c → Bool))
    (C : BlockCircuit n m c d) :
    ∃ B : MultiPassOrderedBP (m * 4 ^ d) L (Fin (2 ^ (4 * c * (d + m)))) α
      (Fin m → Fin c → Bool),
      ∀ inp : Fin L → α, B.eval inp = C.eval (fun idx => (extract idx).eval inp) := by
  classical
  have hpos4 : 0 < 4 ^ d := Nat.pow_pos (by norm_num)
  have haux : ∀ (r : ℕ) (hr : r ≤ m),
      ∃ B : MultiPassOrderedBP (r * 4 ^ d) L (Fin (2 ^ ((3 * d + r) * c))) α
        (Fin r → Fin c → Bool),
        ∀ inp : Fin L → α, B.eval inp = fun j : Fin r =>
          (C.outputs ⟨j.val, lt_of_lt_of_le j.isLt hr⟩).eval
            (fun idx => (extract idx).eval inp) := by
    intro r hr
    induction r with
    | zero =>
      refine ⟨{ start := ⟨0, Nat.pow_pos (by norm_num)⟩
                step := fun _ _ s _ => s
                output := fun _ j => Fin.elim0 j }, fun inp => ?_⟩
      funext j
      exact Fin.elim0 j
    | succ r ihr =>
      by_cases hr0 : r = 0
      · subst hr0
        obtain ⟨B0, hB0⟩ := blockWire_stream_transfer hL extract d (C.outputs ⟨0, hr⟩)
        refine ⟨(B0.castPasses (one_mul _).symm).mapOutput (fun v _ => v), fun inp => ?_⟩
        rw [MultiPassOrderedBP.eval_mapOutput, MultiPassOrderedBP.eval_castPasses, hB0]
        funext j
        have hj : j = 0 := Fin.ext (by omega)
        subst hj
        rfl
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        obtain ⟨Bprev, hBprev⟩ := ihr (Nat.le_of_succ_le hr)
        obtain ⟨Bnext, hBnext⟩ := blockWire_stream_transfer hL extract d (C.outputs ⟨r, hr⟩)
        have hW1 : 2 ^ ((3 * d + r) * c) ≤ 2 ^ ((3 * d + (r + 1)) * c) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        have hW2 : Fintype.card (Fin r → Fin c → Bool) * 2 ^ ((3 * d + 1) * c) ≤
            2 ^ ((3 * d + (r + 1)) * c) := by
          have hcard_r : Fintype.card (Fin r → Fin c → Bool) = 2 ^ (r * c) := by
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]
          rw [hcard_r, ← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
        let Bcomb := MultiPassOrderedBP.seqCompose hL (Nat.mul_pos hr1 hpos4) hpos4 hW1 hW2
          Bprev Bnext
        refine ⟨(Bcomb.castPasses (by ring)).mapOutput (fun pair j =>
            if hj : j.val < r then pair.1 ⟨j.val, hj⟩ else pair.2), fun inp => ?_⟩
        rw [MultiPassOrderedBP.eval_mapOutput, MultiPassOrderedBP.eval_castPasses,
          MultiPassOrderedBP.eval_seqCompose, hBprev, hBnext]
        funext j
        by_cases hj : j.val < r
        · simp [hj]
        · have hjeq : j.val = r := by omega
          simp only [hj, ↓reduceDIte]
          simp only [hjeq]
  obtain ⟨Bm, hBm⟩ := haux m le_rfl
  have hWle : 2 ^ ((3 * d + m) * c) ≤ 2 ^ (4 * c * (d + m)) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine ⟨Bm.embedStates (Fin.castLEOrderEmb hWle).toEmbedding, fun inp => ?_⟩
  rw [MultiPassOrderedBP.eval_embedStates, hBm]
  rfl

/-- **The transfer lemma **: Let `C` be a block circuit
with capacity `c` and depth `d` computing `f : {0,1}^{n · c} → {0,1}^{m · c}`. Then there exists
an `(m · 4^d)`-pass ordered branching program `B` of width at most `2^(4 c (d + m))` computing
the same function `f`. -/
theorem circuit_transfer_lemma {n m c d : ℕ} (C : BlockCircuit n m c d) :
    ∃ B : MultiPassOrderedBP (m * 4 ^ d) (n * c) (Fin (2 ^ (4 * c * (d + m)))) Bool
      (Fin (m * c) → Bool),
      ∀ inp : Fin (n * c) → Bool,
        B.eval inp = fun k =>
          C.eval (fun idx bit => inp ⟨idx.val * c + bit.val, by
            have := idx.isLt; have := bit.isLt; nlinarith⟩)
            ⟨k.val / c, Nat.div_lt_of_lt_mul (by linarith [k.isLt, mul_comm m c])⟩
            ⟨k.val % c, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hc0 => by
              subst hc0; exact absurd k.isLt (by simp))⟩ := by
  classical
  by_cases hnc : n * c = 0
  · refine ⟨{ start := ⟨0, Nat.pow_pos (by norm_num)⟩
              step := fun _ _ s _ => s
              output := fun _ k =>
                C.eval (fun idx bit => False.elim (by
                  have := idx.isLt; have := bit.isLt; nlinarith))
                  ⟨k.val / c, Nat.div_lt_of_lt_mul (by linarith [k.isLt, mul_comm m c])⟩
                  ⟨k.val % c, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hc0 => by
                    subst hc0; exact absurd k.isLt (by simp))⟩ }, fun inp => ?_⟩
    funext k
    dsimp only [MultiPassOrderedBP.eval]
    congr 1
    funext idx bit
    exact False.elim (by have := idx.isLt; have := bit.isLt; nlinarith)
  · have hL : 0 < n * c := Nat.pos_of_ne_zero hnc
    have hc : 0 < c := Nat.pos_of_ne_zero fun hc0 => hnc (by simp [hc0])
    let eBlock : (Fin c → Bool) ≃ Fin (2 ^ c) :=
      (Fintype.equivFin (Fin c → Bool)).trans (finCongr (by simp))
    let extract : Fin n → MultiPassOrderedBP 1 (n * c) (Fin (2 ^ c)) Bool (Fin c → Bool) :=
      fun idx =>
        { start := eBlock (fun _ => false)
          step := fun _ pos s b =>
            if h : idx.val * c ≤ pos.val ∧ pos.val < idx.val * c + c then
              eBlock (Function.update (eBlock.symm s) ⟨pos.val - idx.val * c, by omega⟩ b)
            else
              s
          output := fun s => eBlock.symm s }
    have hextract : ∀ (idx : Fin n) (inp : Fin (n * c) → Bool),
        (extract idx).eval inp = fun bit : Fin c =>
          inp ⟨idx.val * c + bit.val, by have := idx.isLt; have := bit.isLt; nlinarith⟩ := by
      intro idx inp
      have hinv : ∀ (k : ℕ) (hk : k ≤ n * c),
          ∀ bit : Fin c,
            eBlock.symm ((extract idx).runPassPrefix inp ⟨0, Nat.zero_lt_one⟩
              (extract idx).start k hk) bit =
            if h : idx.val * c + bit.val < k then
              inp ⟨idx.val * c + bit.val, lt_of_lt_of_le h hk⟩
            else false := by
        intro k hk
        induction k with
        | zero =>
          intro bit
          simp [MultiPassOrderedBP.runPassPrefix, extract]
        | succ k ih =>
          intro bit
          rw [MultiPassOrderedBP.runPassPrefix]
          by_cases hrange : idx.val * c ≤ k ∧ k < idx.val * c + c
          · simp only [extract, hrange, and_self, ↓reduceDIte, Equiv.symm_apply_apply]
            by_cases heq : bit.val = k - idx.val * c
            · have hfin : bit = ⟨k - idx.val * c, by omega⟩ := Fin.ext heq
              rw [hfin, Function.update_self]
              have hlt : idx.val * c + (k - idx.val * c) < k + 1 := by omega
              simp only [hlt, ↓reduceDIte]
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · have hne : bit ≠ ⟨k - idx.val * c, by omega⟩ := fun h =>
                heq (congrArg Fin.val h)
              rw [Function.update_of_ne hne, ih (Nat.le_of_succ_le hk) bit]
              have hiff : idx.val * c + bit.val < k ↔ idx.val * c + bit.val < k + 1 := by omega
              by_cases hlt : idx.val * c + bit.val < k
              · simp [hlt, hiff.mp hlt]
              · simp [hlt, mt hiff.mpr hlt]
          · simp only [extract, hrange, ↓reduceDIte]
            rw [ih (Nat.le_of_succ_le hk) bit]
            have hiff : idx.val * c + bit.val < k ↔ idx.val * c + bit.val < k + 1 := by
              have := bit.isLt; omega
            by_cases hlt : idx.val * c + bit.val < k
            · simp [hlt, hiff.mp hlt]
            · simp [hlt, mt hiff.mpr hlt]
      funext bit
      have hlt : idx.val * c + bit.val < n * c := by
        have := idx.isLt; have := bit.isLt; nlinarith
      simpa [MultiPassOrderedBP.eval, MultiPassOrderedBP.runPasses, MultiPassOrderedBP.runPass,
        extract, hlt] using hinv (n * c) le_rfl bit
    obtain ⟨B0, hB0⟩ := blockCircuit_stream_transfer hL extract C
    let unpack : (Fin m → Fin c → Bool) → (Fin (m * c) → Bool) := fun out k =>
      out ⟨k.val / c, Nat.div_lt_of_lt_mul (by linarith [k.isLt, mul_comm m c])⟩
        ⟨k.val % c, Nat.mod_lt _ hc⟩
    refine ⟨B0.mapOutput unpack, fun inp => ?_⟩
    rw [MultiPassOrderedBP.eval_mapOutput, hB0]
    funext k
    simp only [unpack, hextract]

end CslibFrontier.Computability.BranchingProgram
