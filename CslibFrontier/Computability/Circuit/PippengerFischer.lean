module

public import CslibFrontier.Computability.Circuit.Boolean.MachineSimulation
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Circuit.ObliviousStack

/-!
# Pippenger–Fischer $O(T \log T)$ Circuit Simulation of Multi-Tape Turing Machines

Simulates any deterministic multi-tape Turing machine running for `T` steps on inputs of length `n`
by a Boolean circuit over the De Morgan basis of size `O(n + (T + 1) * (log (T + 2) + 1))`.

Each tape (the read-only clamped input tape and each bi-infinite work tape) is maintained by two
hierarchical oblivious stacks of depth `L = Nat.clog 2 (T + 2)` from
`CslibFrontier.Computability.Circuit.ObliviousStack`. Rebalancing level `j` synthesizes `O(2 ^ j)`
gates and executes `⌊T / 2 ^ j⌋` times, yielding a total gate budget of `O(n + (T + 1) * (Nat.log 2
(T + 2) + 1))` under standard Lean axioms.

## Main definitions

* `CslibFrontier.Circuits.Boolean.SIZEO`: big-`O` circuit size class (eventually at most `c * s n +
  c` gates).
* `CslibFrontier.Circuits.Boolean.ioSIZE`: infinitely-often exact circuit size class.
* `CslibFrontier.Circuits.Boolean.ioSIZEO`: infinitely-often big-`O` circuit size class.

## Main results

* `CslibFrontier.Circuits.Boolean.pippengerFischer_complexity_slice_acceptedWithin_le`: any
  multi-tape Turing machine simulated for `T n` steps on length-`n` inputs has slice circuit
  complexity `O(n + (T n + 1) * (Nat.log 2 (T n + 2) + 1))`.
* `CslibFrontier.Circuits.Boolean.exists_complexity_slice_le_mul_log_of_computableInTime`: Boolean
  functions computable in time `t n` have circuits of size
  `O(n + (t n + 1) * (Nat.log 2 (t n + 2) + 1))`.
* `CslibFrontier.Circuits.Boolean.DTIME_subset_SIZEO_mul_log`: `DTIME[t]` is contained in
  `SIZEO[n + (t n + 1) * (Nat.log 2 (t n + 2) + 1)]`.
-/

public section

namespace CslibFrontier.Circuits.Boolean

open Cslib Filter Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Circuits.Boolean.MachineSimulation

/-! ### Big-O and infinitely-often circuit size classes -/

/-- Big-`O` circuit size class: languages whose `n`-th slice has circuit complexity at most
`c * s n + c` for some constant `c` and all sufficiently large `n`. -/
def SIZEO (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c}

/-- Unfolding membership in `SIZEO s`. -/
theorem mem_SIZEO_iff {s : ℕ → ℕ} {L : Language Bool} : L ∈ SIZEO s ↔
    ∃ c : ℕ, ∀ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c := Iff.rfl

/-- Infinitely-often exact circuit size class: languages whose `n`-th slice has circuit complexity
at most `s n` for infinitely many `n`. -/
def ioSIZE (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ s n}

/-- Unfolding membership in `ioSIZE s`. -/
theorem mem_ioSIZE_iff {s : ℕ → ℕ} {L : Language Bool} : L ∈ ioSIZE s ↔
    ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ s n := Iff.rfl

/-- Infinitely-often big-`O` circuit size class: languages whose `n`-th slice has circuit complexity
at most `c * s n + c` for some constant `c` and infinitely many `n`. -/
def ioSIZEO (s : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ c : ℕ, ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c}

/-- Unfolding membership in `ioSIZEO s`. -/
theorem mem_ioSIZEO_iff {s : ℕ → ℕ} {L : Language Bool} : L ∈ ioSIZEO s ↔
    ∃ c : ℕ, ∃ᶠ n in atTop, complexity interpretation (single (L.slice n)) ≤ c * s n + c := Iff.rfl

private lemma mul_add_bound {a b c C : ℕ} (h : a ≤ C * b + C) :
    c * a + c ≤ (c * C + c) * b + (c * C + c) := by
  have h1 : c * a ≤ c * (C * b + C) := Nat.mul_le_mul_left c h
  have : c * (C * b + C) = c * C * b + c * C := by ring
  nlinarith

/-- `SIZEO` is monotone in the size bound up to linear factors. -/
theorem SIZEO_mono_of_le_mul_add {s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ᶠ n in atTop, s₁ n ≤ C * s₂ n + C) : SIZEO s₁ ⊆ SIZEO s₂ := by
  rintro L ⟨c, hc⟩
  exact ⟨c * C + c, by filter_upwards [hc, h] with n hcn hsn; exact hcn.trans (mul_add_bound hsn)⟩

/-- `SIZEO` is monotone. -/
theorem SIZEO_mono {s₁ s₂ : ℕ → ℕ} (h : ∀ᶠ n in atTop, s₁ n ≤ s₂ n) : SIZEO s₁ ⊆ SIZEO s₂ :=
  SIZEO_mono_of_le_mul_add (C := 1) (h.mono fun _ hn => by omega)

/-- Pointwise monotonicity of `SIZEO`. -/
@[gcongr] theorem SIZEO_mono_le {s₁ s₂ : ℕ → ℕ} (h : s₁ ≤ s₂) : SIZEO s₁ ⊆ SIZEO s₂ :=
  SIZEO_mono (Eventually.of_forall h)

/-- Pointwise monotonicity of `ioSIZE`. -/
@[gcongr] theorem ioSIZE_mono_le {s₁ s₂ : ℕ → ℕ} (h : s₁ ≤ s₂) : ioSIZE s₁ ⊆ ioSIZE s₂ :=
  fun _ hL => hL.mono fun n hn => hn.trans (h n)

/-- `ioSIZEO` is monotone up to linear factors. -/
theorem ioSIZEO_mono_of_le_mul_add {s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ᶠ n in atTop, s₁ n ≤ C * s₂ n + C) : ioSIZEO s₁ ⊆ ioSIZEO s₂ :=
  fun _ ⟨c, hc⟩ => ⟨c * C + c, (hc.and_eventually h).mono fun _ ⟨hcn, hsn⟩ =>
    hcn.trans (mul_add_bound hsn)⟩

/-- Pointwise monotonicity of `ioSIZEO`. -/
@[gcongr] theorem ioSIZEO_mono_le {s₁ s₂ : ℕ → ℕ} (h : s₁ ≤ s₂) : ioSIZEO s₁ ⊆ ioSIZEO s₂ :=
  ioSIZEO_mono_of_le_mul_add (C := 1) (Eventually.of_forall fun n => by
    have hn : s₁ n ≤ s₂ n := h n; omega)

/-- Exact `SIZE` is contained in `SIZEO`. -/
theorem SIZE_subset_SIZEO (s : ℕ → ℕ) : SIZE s ⊆ SIZEO s :=
  fun _ hL => ⟨1, Eventually.of_forall fun n => by have := hL n; omega⟩

/-- Exact `SIZE` is contained in `ioSIZE`. -/
theorem SIZE_subset_ioSIZE (s : ℕ → ℕ) : SIZE s ⊆ ioSIZE s :=
  fun _ hL => (Eventually.of_forall hL).frequently

/-- `SIZEO` is contained in `ioSIZEO`. -/
theorem SIZEO_subset_ioSIZEO (s : ℕ → ℕ) : SIZEO s ⊆ ioSIZEO s :=
  fun _ ⟨c, hc⟩ => ⟨c, hc.frequently⟩

/-- `ioSIZE` is contained in `ioSIZEO`. -/
theorem ioSIZE_subset_ioSIZEO (s : ℕ → ℕ) : ioSIZE s ⊆ ioSIZEO s :=
  fun _ hL => ⟨1, hL.mono fun _ hn => by omega⟩

/-! ### Small-fan-in Boolean synthesis helpers -/

section SynthHelpers

variable {n : ℕ} {s : Set (BooleanFunction n)}

private theorem synth_eq_const_of_bits {k : ℕ} {f : Fin k → BooleanFunction n}
    (hf : ∀ i, f i ∈ s) (v : Fin k → Bool) :
    Synthesis interpretation s {fun x => decide ((fun i => f i x) = v)} (2 * k + 1) := by
  let c : List (BooleanFunction n × Bool) := (List.finRange k).map fun i => (f i, v i)
  have hc : ∀ l ∈ c, l.1 ∈ s := by
    intro l hl
    rcases List.mem_map.1 hl with ⟨i, _, rfl⟩
    exact hf i
  have hlen : c.length = k := by simp [c]
  have h := (Synthesis.all_literal hc).mono .rfl .rfl (by rw [hlen])
  refine Synthesis.congr_iff h fun x => ?_
  simp only [c, List.all_map, List.all_eq_true, List.mem_finRange, forall_true_left,
    Function.comp_apply, decide_eq_true_eq, funext_iff]

/-- Any Boolean function depending on `k` available Boolean functions can be synthesized in
at most `2 ^ k * (2 * k + 2) + 1` gates. -/
private theorem synth_of_available {k : ℕ} (f : Fin k → BooleanFunction n)
    (hf : ∀ i, f i ∈ s) (φ : (Fin k → Bool) → Bool) :
    Synthesis interpretation s {fun x => φ (fun i => f i x)} (2 ^ k * (2 * k + 2) + 1) := by
  classical
  let acc := Finset.univ.filter fun v : Fin k → Bool => φ v = true
  have hcard : acc.card ≤ 2 ^ k := by
    simpa [Fintype.card_fun] using Finset.card_le_univ acc
  have h := Synthesis.exists_mem acc (fun v x => decide ((fun i => f i x) = v))
    (fun _ => 2 * k + 1) (fun v _ => synth_eq_const_of_bits hf v)
  refine (Synthesis.congr_iff h fun x => ?_).mono .rfl .rfl ?_
  · simp [acc]
  · rw [Finset.sum_const, smul_eq_mul, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hcard) 1

private theorem synth_pair {f₁ f₂ : BooleanFunction n} {c₁ c₂ : ℕ}
    (h₁ : Synthesis interpretation s {f₁} c₁) (h₂ : Synthesis interpretation s {f₂} c₂) :
    Synthesis interpretation s {f₁, f₂} (c₁ + c₂) := by
  simpa [Set.union_singleton, Set.pair_comm] using h₁.union h₂

end SynthHelpers

/-! ### Oblivious machine state and Boolean wire synthesis -/

section Simulation

variable {k : ℕ} {State : Type}
variable (tm : MultiTapeTM k Bool State)

private structure SimState (k : ℕ) (State : Type) (L : ℕ) where
  state : Option State
  out : OutView
  inTape : ObliviousTape L
  workTapes : Fin k → ObliviousTape L

private def SimState.init {n : ℕ} (L : ℕ) (x : BitString n) : SimState k State L where
  state := some tm.q₀
  out := .empty
  inTape := ObliviousTape.init L (inputCell x 1)
    (fun i => inputCell x (1 - (i + 1 : ℤ)))
    (fun i => inputCell x (1 + (i + 1 : ℤ)))
  workTapes _ := ObliviousTape.init L cellBlank (fun _ => cellBlank) (fun _ => cellBlank)

private noncomputable def SimState.step {L : ℕ} (t : ℕ) (st : SimState k State L) :
    SimState k State L :=
  match st.state with
  | none =>
    ⟨none, st.out, st.inTape.stepInput t .zero,
      fun i => (st.workTapes i).stepWork t none .zero⟩
  | some q =>
    let act := tm.tr q (inputOptOfCell st.inTape.cur)
      (fun i => optOfWorkCell (st.workTapes i).cur)
    ⟨act.state, st.out.push act.output,
      st.inTape.stepInput t act.inputTape,
      fun i => (st.workTapes i).stepWork t ((act.workTapes i).1.map workCellOfOpt)
        (act.workTapes i).2⟩

private noncomputable def simAt {n : ℕ} (L : ℕ) (x : BitString n) : ℕ → SimState k State L
  | 0 => SimState.init tm L x
  | t + 1 => SimState.step tm t (simAt L x t)

private lemma moveInputPos_cast {m n : ℕ} (h : m = n) (pos : Fin (m + 2)) (d : SignType) :
    moveInputPos (pos.cast (congrArg (· + 2) h)) d =
      (moveInputPos pos d).cast (congrArg (· + 2) h) := by
  subst h; rfl

private def SimRel {n L : ℕ} (t radius : ℕ) (x : BitString n)
    (cfg : Cfg k Bool State (List.ofFn x)) (st : SimState k State L) : Prop :=
  st.state = cfg.state ∧
    st.out = OutView.ofList cfg.output ∧
    InputTapeRel t radius x (cfg.inputPos.cast (congrArg (· + 2) List.length_ofFn)) st.inTape ∧
    ∀ i : Fin k, WorkTapeRel t radius (cfg.workTapes i) (cfg.workTapePos i) (st.workTapes i)

private lemma simRel_step {n L t radius : ℕ} (ht : t + 1 < 2 ^ L) {x : BitString n}
    {cfg : Cfg k Bool State (List.ofFn x)} {st : SimState k State L}
    (hrel : SimRel t (radius + 1) x cfg st) :
    SimRel (t + 1) radius x (tm.step cfg) (SimState.step tm t st) := by
  rcases hrel with ⟨hstate, hout, hin, hwork⟩
  cases hq : cfg.state with
  | none =>
    have hstep : tm.step cfg = cfg := MultiTapeTM.step_of_halt hq
    rw [hstep]
    have hst : st.state = none := hstate.trans hq
    simp only [SimState.step, hst]
    refine ⟨hq.symm, hout, ?_, ?_⟩
    · have hin' := inputTapeRel_step ht hin .zero
      have hz : moveInputPos (cfg.inputPos.cast (congrArg (· + 2) List.length_ofFn)) .zero =
          cfg.inputPos.cast (congrArg (· + 2) List.length_ofFn) := moveInputPos_zero _
      rwa [hz] at hin'
    · intro i
      have hw' := workTapeRel_step ht (hwork i) none .zero
      have hz : cfg.workTapePos i + (SignType.zero : SignType) = cfg.workTapePos i := by
        simp [SignType.cast]
      simpa [hz] using hw'
  | some q =>
    have hstep : tm.step cfg = (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).apply cfg :=
      MultiTapeTM.step_of_state hq
    rw [hstep]
    have hst : st.state = some q := hstate.trans hq
    have hinSym : inputOptOfCell st.inTape.cur = cfg.inputSymbol := by
      rw [hin.cur_eq, inputOptOfCell_inputCell]
      have hlen : (List.ofFn x).length = n := List.length_ofFn
      by_cases h0 : cfg.inputPos.val = 0
      · have h0' : cfg.inputPos.cast (congrArg (· + 2) List.length_ofFn) = 0 := Fin.ext h0
        rw [dite_eq_left h0', inputSymbol_eq_none_of_boundary (Or.inl h0)]
      · have h0' : cfg.inputPos.cast (congrArg (· + 2) List.length_ofFn) ≠ 0 :=
          fun heq => h0 (congrArg Fin.val heq)
        by_cases h1 : cfg.inputPos.val = n + 1
        · have h1' : cfg.inputPos.cast (congrArg (· + 2) List.length_ofFn) = ⟨n + 1, by omega⟩ :=
            Fin.ext h1
          rw [dite_eq_right h0', dite_eq_left h1',
            inputSymbol_eq_none_of_boundary (Or.inr (by omega))]
        · have h1' : cfg.inputPos.cast (congrArg (· + 2) List.length_ofFn) ≠ ⟨n + 1, by omega⟩ :=
            fun heq => h1 (congrArg Fin.val heq)
          have hlt : cfg.inputPos.val < n + 2 := by have := cfg.inputPos.isLt; omega
          have hp : cfg.inputPos.val - 1 < (List.ofFn x).length := by omega
          rw [dite_eq_right h0', dite_eq_right h1',
            inputSymbolInner (cfg.inputPos.val - 1) (by omega) hp]
          simp
    have hworkSym : (fun i => optOfWorkCell (st.workTapes i).cur) = cfg.workTapeSymbols := by
      funext i
      rw [(hwork i).cur_eq, optOfWorkCell_workCellOfOpt]
      rfl
    simp only [SimState.step, hst, hinSym, hworkSym]
    refine ⟨rfl, ?_, ?_, fun i => ?_⟩
    · simp [Action.apply_output, OutView.ofList_append_toList, hout]
    · have hin' := inputTapeRel_step ht hin
        (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape
      rwa [moveInputPos_cast List.length_ofFn] at hin'
    · rw [Action.apply_workTapes, Action.apply_workTapePos]
      have hw := workTapeRel_step ht (hwork i)
        ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1
        ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).2
      cases htr : ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1 <;>
        simpa [htr] using hw

private lemma simRel_simAt {n L T : ℕ} (hLT : T < 2 ^ L)
    (hRad : T ≤ 2 * (2 ^ (L + 1) - 1)) (x : BitString n) :
    ∀ t ≤ T, SimRel t (T - t) x (cfgAt tm t x) (simAt tm L x t)
  | 0, _ => by
    have h1 : (cfgAt tm 0 x).inputPos.cast (congrArg (· + 2) List.length_ofFn) =
        (1 : Fin (n + 2)) := by
      apply Fin.ext
      change (1 : Fin ((List.ofFn x).length + 2)).val = (1 : Fin (n + 2)).val
      simp
    refine ⟨rfl, rfl, ?_, fun _ => workTapeRel_init T hRad⟩
    rw [h1]
    exact inputTapeRel_init T hRad x
  | t + 1, ht => by
    have ih := simRel_simAt hLT hRad x t (by omega)
    have hsub : T - t = (T - (t + 1)) + 1 := by omega
    rw [hsub] at ih
    rw [cfgAt_succ, simAt]
    exact simRel_step tm (by omega) ih

variable [Fintype State] [DecidableEq State]

/-! ### Wire sets and synthesis of `HierStack`, `ObliviousTape`, and `SimState` -/

private def levelBufBits {n j : ℕ} (b : BitString n → LevelBuf j) : Set (BooleanFunction n) :=
  (Set.range fun c : Fin 6 => fun x => decide ((b x).cnt = c)) ∪
  (Set.range fun p : Fin 5 × Fin (2 ^ j) × Bool =>
    fun x => if p.2.2 then ((b x).slot p.1 p.2.1).2 else ((b x).slot p.1 p.2.1).1)

private lemma cntBit_mem_levelBufBits {n j : ℕ} {b : BitString n → LevelBuf j} (c : Fin 6) :
    (fun x => decide ((b x).cnt = c)) ∈ levelBufBits b :=
  Or.inl ⟨c, rfl⟩

private lemma slotBit1_mem_levelBufBits {n j : ℕ} {b : BitString n → LevelBuf j}
    (r : Fin 5) (i : Fin (2 ^ j)) :
    (fun x => ((b x).slot r i).1) ∈ levelBufBits b :=
  Or.inr ⟨(r, i, false), rfl⟩

private lemma slotBit2_mem_levelBufBits {n j : ℕ} {b : BitString n → LevelBuf j}
    (r : Fin 5) (i : Fin (2 ^ j)) :
    (fun x => ((b x).slot r i).2) ∈ levelBufBits b :=
  Or.inr ⟨(r, i, true), rfl⟩

private def stackBits {n L : ℕ} (s : BitString n → HierStack L) : Set (BooleanFunction n) :=
  ⋃ j : Fin (L + 1), levelBufBits (fun x => (s x).level j)

private def tapeBits {n L : ℕ} (tp : BitString n → ObliviousTape L) : Set (BooleanFunction n) :=
  {fun x => (tp x).cur.1, fun x => (tp x).cur.2} ∪
    stackBits (fun x => (tp x).left) ∪ stackBits (fun x => (tp x).right)

private def simStateBits {n L : ℕ} (st : BitString n → SimState k State L) :
    Set (BooleanFunction n) :=
  (Set.range fun q : Option State => fun x => decide ((st x).state = q)) ∪
  (Set.range fun o : OutView => fun x => decide ((st x).out = o)) ∪
  tapeBits (fun x => (st x).inTape) ∪
  (⋃ i : Fin k, tapeBits (fun x => (st x).workTapes i))

private def binOf3 (v : Fin 3 → Bool) : Fin 6 :=
  ⟨min 5 ((v 0).toNat + 2 * (v 1).toNat + 4 * (v 2).toNat), by omega⟩

private def cntBinBit0 {n j : ℕ} (b : BitString n → LevelBuf j) : BooleanFunction n :=
  fun x => decide ((b x).cnt = 1) || decide ((b x).cnt = 3) || decide ((b x).cnt = 5)

private def cntBinBit1 {n j : ℕ} (b : BitString n → LevelBuf j) : BooleanFunction n :=
  fun x => decide ((b x).cnt = 2) || decide ((b x).cnt = 3)

private def cntBinBit2 {n j : ℕ} (b : BitString n → LevelBuf j) : BooleanFunction n :=
  fun x => decide ((b x).cnt = 4) || decide ((b x).cnt = 5)

private lemma binOf3_cntBinBits {n j : ℕ} (b : BitString n → LevelBuf j) (x : BitString n) :
    binOf3 ![cntBinBit0 b x, cntBinBit1 b x, cntBinBit2 b x] = (b x).cnt := by
  apply Fin.ext
  have hlt := (b x).cnt.isLt
  have hdec : (cntBinBit0 b x).toNat + 2 * (cntBinBit1 b x).toNat +
      4 * (cntBinBit2 b x).toNat = (b x).cnt.val := by
    dsimp [cntBinBit0, cntBinBit1, cntBinBit2]
    generalize (b x).cnt = c
    fin_cases c <;> decide
  simp only [binOf3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

private theorem synth_cntBinBits {n j : ℕ} {s : Set (BooleanFunction n)}
    {b : BitString n → LevelBuf j} (hb : levelBufBits b ⊆ s) :
    Synthesis interpretation s {cntBinBit0 b, cntBinBit1 b, cntBinBit2 b} 4 := by
  have h0 : Synthesis interpretation s {cntBinBit0 b} 2 :=
    ((Synthesis.of_mem (hb (cntBit_mem_levelBufBits 1))).or
      (Synthesis.of_mem (hb (cntBit_mem_levelBufBits 3)))).or
      (Synthesis.of_mem (hb (cntBit_mem_levelBufBits 5)))
  have h1 : Synthesis interpretation s {cntBinBit1 b} 1 :=
    (Synthesis.of_mem (hb (cntBit_mem_levelBufBits 2))).or
      (Synthesis.of_mem (hb (cntBit_mem_levelBufBits 3)))
  have h2 : Synthesis interpretation s {cntBinBit2 b} 1 :=
    (Synthesis.of_mem (hb (cntBit_mem_levelBufBits 4))).or
      (Synthesis.of_mem (hb (cntBit_mem_levelBufBits 5)))
  refine ((h0.union h1).union h2).mono .rfl ?_ (by omega)
  intro f hf
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl <;> simp

private def rebalanceCost (j : ℕ) : ℕ :=
  12 * 1000 + 5 * 2 ^ j * 2 * 3000 + 5 * 2 ^ (j + 1) * 2 * 5000

private lemma rebalanceCost_le (j : ℕ) : rebalanceCost j ≤ 150000 * 2 ^ j := by
  unfold rebalanceCost
  rw [Nat.pow_succ]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  omega

private theorem synth_rebalancePair {n j : ℕ} {s : Set (BooleanFunction n)}
    {b₀ : BitString n → LevelBuf j} {b₁ : BitString n → LevelBuf (j + 1)}
    (hb₀ : levelBufBits b₀ ⊆ s) (hb₁ : levelBufBits b₁ ⊆ s) :
    Synthesis interpretation s
      (levelBufBits (fun x => (rebalancePair (b₀ x) (b₁ x)).1) ∪
       levelBufBits (fun x => (rebalancePair (b₀ x) (b₁ x)).2))
      (rebalanceCost j) := by
  let cBits : Set (BooleanFunction n) :=
    {cntBinBit0 b₀, cntBinBit1 b₀, cntBinBit2 b₀} ∪
    {cntBinBit0 b₁, cntBinBit1 b₁, cntBinBit2 b₁}
  have hcBits : Synthesis interpretation s cBits 8 :=
    (synth_cntBinBits hb₀).union (synth_cntBinBits hb₁)
  let s' := s ∪ cBits
  have hc00 : cntBinBit0 b₀ ∈ s' := Or.inr (Or.inl (by simp))
  have hc01 : cntBinBit1 b₀ ∈ s' := Or.inr (Or.inl (by simp))
  have hc02 : cntBinBit2 b₀ ∈ s' := Or.inr (Or.inl (by simp))
  have hc10 : cntBinBit0 b₁ ∈ s' := Or.inr (Or.inr (by simp))
  have hc11 : cntBinBit1 b₁ ∈ s' := Or.inr (Or.inr (by simp))
  have hc12 : cntBinBit2 b₁ ∈ s' := Or.inr (Or.inr (by simp))
  have hcnt0 : Synthesis interpretation s'
      (Set.range fun c : Fin 6 => fun x => decide ((rebalancePair (b₀ x) (b₁ x)).1.cnt = c))
      (6 * 900) := by
    have h := Synthesis.family (I := interpretation) (s := s')
      (fun c : Fin 6 => fun x => decide ((rebalancePair (b₀ x) (b₁ x)).1.cnt = c))
      (fun _ => 900) fun c => by
        let g : Fin 3 → BooleanFunction n := ![cntBinBit0 b₀, cntBinBit1 b₀, cntBinBit2 b₀]
        let φ : (Fin 3 → Bool) → Bool := fun v =>
          let c0 := binOf3 v
          let c0' : Fin 6 :=
            if h1 : c0.val ≤ 1 then ⟨c0.val + 2, by omega⟩
            else if h2 : 4 ≤ c0.val then ⟨c0.val - 2, by omega⟩
            else c0
          decide (c0' = c)
        have hsyn := (synth_of_available g (fun i => by fin_cases i <;> assumption) φ).mono
          .rfl .rfl (by decide : 2 ^ 3 * (2 * 3 + 2) + 1 ≤ 900)
        refine Synthesis.congr_iff hsyn fun x => ?_
        have h0 : binOf3 (fun i => g i x) = (b₀ x).cnt := by
          convert binOf3_cntBinBits b₀ x using 2; funext i; fin_cases i <;> rfl
        simp only [φ, h0]
        by_cases h1 : (b₀ x).cnt.val ≤ 1
        · rw [dite_eq_left h1, rebalancePair_fst_cnt_of_le_one _ h1]
        · by_cases h2 : 4 ≤ (b₀ x).cnt.val
          · rw [dite_eq_right h1, dite_eq_left h2, rebalancePair_fst_cnt_of_ge_four _ h2]
          · rw [dite_eq_right h1, dite_eq_right h2, rebalancePair_fst_cnt_of_mid _ h1 h2]
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hcnt1 : Synthesis interpretation s'
      (Set.range fun c : Fin 6 => fun x => decide ((rebalancePair (b₀ x) (b₁ x)).2.cnt = c))
      (6 * 900) := by
    have h := Synthesis.family (I := interpretation) (s := s')
      (fun c : Fin 6 => fun x => decide ((rebalancePair (b₀ x) (b₁ x)).2.cnt = c))
      (fun _ => 900) fun c => by
        let g : Fin 6 → BooleanFunction n :=
          ![cntBinBit0 b₀, cntBinBit1 b₀, cntBinBit2 b₀,
            cntBinBit0 b₁, cntBinBit1 b₁, cntBinBit2 b₁]
        let φ : (Fin 6 → Bool) → Bool := fun v =>
          let c0 := binOf3 ![v 0, v 1, v 2]
          let c1 := binOf3 ![v 3, v 4, v 5]
          let c1' : Fin 6 :=
            if h1 : c0.val ≤ 1 then ⟨c1.val - 1, by omega⟩
            else if h2 : 4 ≤ c0.val then ⟨min 5 (c1.val + 1), by omega⟩
            else c1
          decide (c1' = c)
        have hsyn := (synth_of_available g (fun i => by fin_cases i <;> assumption) φ).mono
          .rfl .rfl (by decide : 2 ^ 6 * (2 * 6 + 2) + 1 ≤ 900)
        refine Synthesis.congr_iff hsyn fun x => ?_
        have h0 : binOf3 ![g 0 x, g 1 x, g 2 x] = (b₀ x).cnt := binOf3_cntBinBits b₀ x
        have h1 : binOf3 ![g 3 x, g 4 x, g 5 x] = (b₁ x).cnt := binOf3_cntBinBits b₁ x
        simp only [φ, h0, h1]
        by_cases hlo : (b₀ x).cnt.val ≤ 1
        · rw [dite_eq_left hlo, rebalancePair_snd_cnt_of_le_one _ hlo]
        · by_cases hhi : 4 ≤ (b₀ x).cnt.val
          · rw [dite_eq_right hlo, dite_eq_left hhi, rebalancePair_snd_cnt_of_ge_four _ hhi]
          · rw [dite_eq_right hlo, dite_eq_right hhi, rebalancePair_snd_cnt_of_mid _ hlo hhi]
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hslot0 : Synthesis interpretation s'
      (Set.range fun p : Fin 5 × Fin (2 ^ j) × Bool => fun x =>
        if p.2.2 then ((rebalancePair (b₀ x) (b₁ x)).1.slot p.1 p.2.1).2
        else ((rebalancePair (b₀ x) (b₁ x)).1.slot p.1 p.2.1).1)
      (5 * 2 ^ j * 2 * 3000) := by
    have h := Synthesis.family (I := interpretation) (s := s')
      (fun p : Fin 5 × Fin (2 ^ j) × Bool => fun x =>
        if p.2.2 then ((rebalancePair (b₀ x) (b₁ x)).1.slot p.1 p.2.1).2
        else ((rebalancePair (b₀ x) (b₁ x)).1.slot p.1 p.2.1).1)
      (fun _ => 3000) fun ⟨r, i, bit⟩ => by
        let iLo : Fin (2 ^ (j + 1)) :=
          ⟨i.val, by have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'; have := i.isLt; omega⟩
        let iHi : Fin (2 ^ (j + 1)) :=
          ⟨2 ^ j + i.val, by
            have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'; have := i.isLt; omega⟩
        let selBit (c : Cell) : Bool := if bit then c.2 else c.1
        let g : Fin 6 → BooleanFunction n :=
          ![cntBinBit0 b₀, cntBinBit1 b₀, cntBinBit2 b₀,
            fun x => selBit ((b₀ x).slot r i),
            fun x => selBit ((b₁ x).slot 0 iLo),
            fun x => selBit ((b₁ x).slot 0 iHi)]
        have hg : ∀ t : Fin 6, g t ∈ s' := by
          intro t
          fin_cases t
          · exact hc00
          · exact hc01
          · exact hc02
          · exact Or.inl (hb₀ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits r i; exact slotBit2_mem_levelBufBits r i]))
          · exact Or.inl (hb₁ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits 0 iLo; exact slotBit2_mem_levelBufBits 0 iLo]))
          · exact Or.inl (hb₁ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits 0 iHi; exact slotBit2_mem_levelBufBits 0 iHi]))
        let φ : (Fin 6 → Bool) → Bool := fun v =>
          let c0 := binOf3 ![v 0, v 1, v 2]
          if c0.val ≤ 1 then
            if r.val < c0.val then v 3
            else if r.val = c0.val then v 4
            else if r.val = c0.val + 1 then v 5
            else false
          else v 3
        have hsyn := (synth_of_available g hg φ).mono .rfl .rfl
          (by decide : 2 ^ 6 * (2 * 6 + 2) + 1 ≤ 3000)
        refine Synthesis.congr_iff hsyn fun x => ?_
        simp only [φ, g, Matrix.cons_val, binOf3_cntBinBits]
        by_cases hlo : (b₀ x).cnt.val ≤ 1
        · rw [rebalancePair_fst_slot_of_le_one _ hlo]
          simp only [hlo, ↓reduceIte, splitChunkLo_val, splitChunkHi_val, selBit, iLo, iHi]
          split_ifs <;> cases bit <;> simp
        · rw [rebalancePair_fst_slot_of_not_le_one _ hlo]
          simp only [hlo, ↓reduceIte, selBit]
    refine h.mono .rfl .rfl ?_
    simp [Finset.sum_const, smul_eq_mul, Fintype.card_prod]
    ring_nf
    omega
  have hslot1 : Synthesis interpretation s'
      (Set.range fun p : Fin 5 × Fin (2 ^ (j + 1)) × Bool => fun x =>
        if p.2.2 then ((rebalancePair (b₀ x) (b₁ x)).2.slot p.1 p.2.1).2
        else ((rebalancePair (b₀ x) (b₁ x)).2.slot p.1 p.2.1).1)
      (5 * 2 ^ (j + 1) * 2 * 5000) := by
    have h := Synthesis.family (I := interpretation) (s := s')
      (fun p : Fin 5 × Fin (2 ^ (j + 1)) × Bool => fun x =>
        if p.2.2 then ((rebalancePair (b₀ x) (b₁ x)).2.slot p.1 p.2.1).2
        else ((rebalancePair (b₀ x) (b₁ x)).2.slot p.1 p.2.1).1)
      (fun _ => 5000) fun ⟨r, i, bit⟩ => by
        let selBit (c : Cell) : Bool := if bit then c.2 else c.1
        let rPrev : Fin 5 := ⟨r.val - 1, by omega⟩
        let rNext : Fin 5 := if h : r.val + 1 < 5 then ⟨r.val + 1, h⟩ else 0
        let iHalf : Fin (2 ^ j) :=
          if h : i.val < 2 ^ j then ⟨i.val, h⟩
          else ⟨i.val - 2 ^ j, by
            have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := Nat.pow_succ'; have := i.isLt; omega⟩
        let rPush4 : Fin 5 := if i.val < 2 ^ j then ⟨2, by omega⟩ else ⟨3, by omega⟩
        let rPush5 : Fin 5 := if i.val < 2 ^ j then ⟨3, by omega⟩ else ⟨4, by omega⟩
        let g : Fin 8 → BooleanFunction n :=
          ![cntBinBit0 b₀, cntBinBit1 b₀, cntBinBit2 b₀,
            fun x => selBit ((b₁ x).slot r i),
            fun x => selBit ((b₁ x).slot rNext i),
            fun x => selBit ((b₁ x).slot rPrev i),
            fun x => selBit ((b₀ x).slot rPush4 iHalf),
            fun x => selBit ((b₀ x).slot rPush5 iHalf)]
        have hg : ∀ t : Fin 8, g t ∈ s' := by
          intro t
          fin_cases t
          · exact hc00
          · exact hc01
          · exact hc02
          · exact Or.inl (hb₁ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits r i; exact slotBit2_mem_levelBufBits r i]))
          · exact Or.inl (hb₁ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits rNext i; exact slotBit2_mem_levelBufBits rNext i]))
          · exact Or.inl (hb₁ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits rPrev i; exact slotBit2_mem_levelBufBits rPrev i]))
          · exact Or.inl (hb₀ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits rPush4 iHalf;
               exact slotBit2_mem_levelBufBits rPush4 iHalf]))
          · exact Or.inl (hb₀ (by cases bit <;>
              [exact slotBit1_mem_levelBufBits rPush5 iHalf;
               exact slotBit2_mem_levelBufBits rPush5 iHalf]))
        let φ : (Fin 8 → Bool) → Bool := fun v =>
          let c0 := binOf3 ![v 0, v 1, v 2]
          if c0.val ≤ 1 then
            if r.val + 1 < 5 then v 4 else false
          else if 4 ≤ c0.val then
            if r.val = 0 then
              if c0.val = 4 then v 6 else v 7
            else v 5
          else v 3
        have hsyn := (synth_of_available g hg φ).mono .rfl .rfl
          (by decide : 2 ^ 8 * (2 * 8 + 2) + 1 ≤ 5000)
        refine Synthesis.congr_iff hsyn fun x => ?_
        simp only [φ, g, Matrix.cons_val, binOf3_cntBinBits]
        by_cases hlo : (b₀ x).cnt.val ≤ 1
        · rw [rebalancePair_snd_slot_of_le_one _ hlo]
          simp only [hlo, ↓reduceIte]
          by_cases hr5 : r.val + 1 < 5
          · simp only [hr5, ↓reduceDIte, ↓reduceIte, rNext, selBit]
          · simp only [hr5, ↓reduceDIte, ↓reduceIte]; cases bit <;> simp
        · by_cases hhi : 4 ≤ (b₀ x).cnt.val
          · rw [rebalancePair_snd_slot_of_ge_four _ hhi]
            simp only [hlo, hhi, ↓reduceIte]
            by_cases hr0 : r.val = 0
            · simp only [hr0, ↓reduceIte]
              have hc45 : (b₀ x).cnt.val = 4 ∨ (b₀ x).cnt.val = 5 := by
                have := (b₀ x).cnt.isLt; omega
              rcases hc45 with hc4 | hc5
              · simp only [hc4, ↓reduceIte, rPush4, iHalf, selBit]
                by_cases hi : i.val < 2 ^ j
                · rw [mergeChunks_of_lt _ _ _ hi]; simp only [hi, ↓reduceDIte, ↓reduceIte]
                · rw [mergeChunks_of_ge _ _ _ hi]; simp only [hi, ↓reduceDIte, ↓reduceIte]
              · simp only [hc5, show (5 : ℕ) ≠ 4 by omega, ↓reduceIte, rPush5, iHalf, selBit]
                by_cases hi : i.val < 2 ^ j
                · rw [mergeChunks_of_lt _ _ _ hi]; simp only [hi, ↓reduceDIte, ↓reduceIte]
                · rw [mergeChunks_of_ge _ _ _ hi]; simp only [hi, ↓reduceDIte, ↓reduceIte]
            · simp only [hr0, ↓reduceIte, rPrev, selBit]
          · rw [rebalancePair_snd_slot_of_mid _ hlo hhi]
            simp only [hlo, hhi, ↓reduceIte, selBit]
    refine h.mono .rfl .rfl ?_
    simp [Finset.sum_const, smul_eq_mul, Fintype.card_prod]
    ring_nf
    omega
  have hall := (hcnt0.union hcnt1).union (hslot0.union hslot1)
  refine (hcBits.trans hall).mono .rfl ?_ ?_
  · rintro f ((hf | hf) | (hf | hf))
    · exact Or.inl (Or.inl hf)
    · exact Or.inr (Or.inl hf)
    · exact Or.inl (Or.inr hf)
    · exact Or.inr (Or.inr hf)
  · unfold rebalanceCost
    omega

private lemma levelBufBits_cast {n m k : ℕ} (h : m = k) (b : BitString n → LevelBuf m) :
    levelBufBits (fun x => (h ▸ b x : LevelBuf k)) = levelBufBits b := by
  subst h; rfl

private theorem synth_rebalanceAt {n L j : ℕ} (hj : j < L) {s : Set (BooleanFunction n)}
    {st : BitString n → HierStack L} (hst : stackBits st ⊆ s) :
    Synthesis interpretation s (stackBits (fun x => (st x).rebalanceAt j hj))
      (rebalanceCost j) := by
  have hb0 : levelBufBits (fun x => (st x).level ⟨j, by omega⟩) ⊆ s :=
    (Set.subset_iUnion (fun i : Fin (L + 1) => levelBufBits (fun x => (st x).level i))
      ⟨j, by omega⟩).trans hst
  have hb1 : levelBufBits (fun x => (st x).level ⟨j + 1, by omega⟩) ⊆ s :=
    (Set.subset_iUnion (fun i : Fin (L + 1) => levelBufBits (fun x => (st x).level i))
      ⟨j + 1, by omega⟩).trans hst
  have hreb := synth_rebalancePair hb0 hb1
  refine (hreb.union (Synthesis.of_subset hst)).mono .rfl ?_ (by omega)
  refine Set.iUnion_subset fun i => ?_
  by_cases hi0 : i.val = j
  · have hEq : (fun x => ((st x).rebalanceAt j hj).level i) =
        fun x => hi0.symm ▸ (rebalancePair ((st x).level ⟨j, by omega⟩)
          ((st x).level ⟨j + 1, by omega⟩)).1 :=
      funext fun x => HierStack.rebalanceAt_level_eq j hj (st x) hi0
    rw [hEq, levelBufBits_cast hi0.symm]
    exact Set.subset_union_left.trans Set.subset_union_left
  · by_cases hi1 : i.val = j + 1
    · have hEq : (fun x => ((st x).rebalanceAt j hj).level i) =
          fun x => hi1.symm ▸ (rebalancePair ((st x).level ⟨j, by omega⟩)
            ((st x).level ⟨j + 1, by omega⟩)).2 :=
        funext fun x => HierStack.rebalanceAt_level_succ j hj (st x) hi1
      rw [hEq, levelBufBits_cast hi1.symm]
      exact Set.subset_union_right.trans Set.subset_union_left
    · have hEq : (fun x => ((st x).rebalanceAt j hj).level i) = fun x => (st x).level i :=
        funext fun x => HierStack.rebalanceAt_level_ne j hj (st x) hi0 hi1
      rw [hEq]
      exact (Set.subset_iUnion (fun i : Fin (L + 1) => levelBufBits (fun x => (st x).level i)) i)
        |>.trans Set.subset_union_right

private def rebalancePrefixCost (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rebalancePrefixCost t k + if 2 ^ k ∣ t then rebalanceCost k else 0

private theorem synth_rebalancePrefix {n L : ℕ} (t : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ L) {s : Set (BooleanFunction n)} {st : BitString n → HierStack L},
      stackBits st ⊆ s →
      Synthesis interpretation s (stackBits (fun x => (st x).rebalancePrefix t k hk))
        (rebalancePrefixCost t k)
  | 0, _, _, _, hst => Synthesis.of_subset hst
  | k + 1, hk, s, st, hst => by
    have ih := synth_rebalancePrefix t k (by omega) hst
    simp only [HierStack.rebalancePrefix_succ, rebalancePrefixCost]
    split_ifs with hdvd
    · exact ih.trans (synth_rebalanceAt (by omega) Set.subset_union_right)
    · simpa using ih

private def rebalanceStepCost (L t : ℕ) : ℕ := rebalancePrefixCost t L

private theorem synth_rebalanceStep {n L : ℕ} (t : ℕ) {s : Set (BooleanFunction n)}
    {st : BitString n → HierStack L} (hst : stackBits st ⊆ s) :
    Synthesis interpretation s (stackBits (fun x => (st x).rebalanceStep t))
      (rebalanceStepCost L t) :=
  synth_rebalancePrefix t L le_rfl hst

private lemma sum_rebalanceStepCost_le (L T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, rebalanceStepCost L t ≤ 150000 * L * T := by
  have hprefix : ∀ k t, rebalancePrefixCost t k =
      ∑ j ∈ Finset.range k, if 2 ^ j ∣ t then rebalanceCost j else 0 := by
    intro k t
    induction k with
    | zero => simp [rebalancePrefixCost]
    | succ k ih => simp [rebalancePrefixCost, Finset.sum_range_succ, ih]
  calc ∑ t ∈ Finset.Icc 1 T, rebalanceStepCost L t
      = ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.range L,
          if 2 ^ j ∣ t then rebalanceCost j else 0 := by
        refine Finset.sum_congr rfl fun t _ => hprefix L t
    _ = ∑ j ∈ Finset.range L, ∑ t ∈ Finset.Icc 1 T,
          if 2 ^ j ∣ t then rebalanceCost j else 0 := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range L, 150000 * T := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        have hcard : (Finset.filter (fun t => 2 ^ j ∣ t) (Finset.Icc 1 T)).card ≤ T / 2 ^ j := by
          have hsub : Finset.filter (fun t => 2 ^ j ∣ t) (Finset.Icc 1 T) ⊆
              (Finset.Icc 1 (T / 2 ^ j)).image (fun m => m * 2 ^ j) := by
            intro t ht
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at ht ⊢
            rcases ht.2 with ⟨m, rfl⟩
            refine ⟨m, ⟨?_, ?_⟩, mul_comm _ _⟩
            · by_contra hm
              have : m = 0 := by omega
              subst this; simp at ht
            · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).mpr
                (by rw [mul_comm]; exact ht.1.2)
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
        calc (Finset.filter (fun t => 2 ^ j ∣ t) (Finset.Icc 1 T)).card * rebalanceCost j
            ≤ (T / 2 ^ j) * (150000 * 2 ^ j) := Nat.mul_le_mul hcard (rebalanceCost_le j)
          _ = 150000 * (T / 2 ^ j * 2 ^ j) := by ring
          _ ≤ 150000 * T := Nat.mul_le_mul_left _ (Nat.div_mul_le_self T (2 ^ j))
    _ = 150000 * L * T := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

private theorem synth_applyOp_bits {n L : ℕ} {s : Set (BooleanFunction n)}
    {st : BitString n → HierStack L} (hst : stackBits st ⊆ s)
    {op : BitString n → StackOp}
    {isPush isPop c1 c2 : BooleanFunction n}
    (hPush : isPush ∈ s) (hPop : isPop ∈ s) (hc1 : c1 ∈ s) (hc2 : c2 ∈ s)
    (hop : ∀ x,
      (op x = .noop ↔ isPush x = false ∧ isPop x = false) ∧
      (op x = .pop ↔ isPush x = false ∧ isPop x = true) ∧
      (op x = .push (c1 x, c2 x) ↔ isPush x = true)) :
    Synthesis interpretation s (stackBits (fun x => (st x).applyOp (op x))) 100000 := by
  let b0 := fun x => (st x).level ⟨0, Nat.zero_lt_succ L⟩
  have hb0 : levelBufBits b0 ⊆ s :=
    (Set.subset_iUnion (fun i : Fin (L + 1) => levelBufBits (fun x => (st x).level i))
      ⟨0, Nat.zero_lt_succ L⟩).trans hst
  have hcBits := synth_cntBinBits hb0
  let s' := s ∪ {cntBinBit0 b0, cntBinBit1 b0, cntBinBit2 b0}
  have hc00 : cntBinBit0 b0 ∈ s' := Or.inr (by simp)
  have hc01 : cntBinBit1 b0 ∈ s' := Or.inr (by simp)
  have hc02 : cntBinBit2 b0 ∈ s' := Or.inr (by simp)
  have hcnt : Synthesis interpretation s'
      (Set.range fun c : Fin 6 => fun x =>
        decide ((((st x).applyOp (op x)).level ⟨0, Nat.zero_lt_succ L⟩).cnt = c))
      (6 * 400) := by
    have h := Synthesis.family (I := interpretation) (s := s')
      (fun c : Fin 6 => fun x =>
        decide ((((st x).applyOp (op x)).level ⟨0, Nat.zero_lt_succ L⟩).cnt = c))
      (fun _ => 400) fun c => by
        let g : Fin 5 → BooleanFunction n :=
          ![cntBinBit0 b0, cntBinBit1 b0, cntBinBit2 b0, isPush, isPop]
        have hg : ∀ t : Fin 5, g t ∈ s' := by
          intro t
          fin_cases t
          · exact hc00
          · exact hc01
          · exact hc02
          · exact Or.inl hPush
          · exact Or.inl hPop
        let φ : (Fin 5 → Bool) → Bool := fun v =>
          let c0 := binOf3 ![v 0, v 1, v 2]
          let c0' : Fin 6 :=
            if v 3 then ⟨min 5 (c0.val + 1), by omega⟩
            else if v 4 then ⟨c0.val - 1, by omega⟩
            else c0
          decide (c0' = c)
        have hsyn := (synth_of_available g hg φ).mono .rfl .rfl
          (by decide : 2 ^ 5 * (2 * 5 + 2) + 1 ≤ 400)
        refine Synthesis.congr_iff hsyn fun x => ?_
        simp only [φ, g, Matrix.cons_val, binOf3_cntBinBits]
        rcases hop x with ⟨hnoop, hpop, hpush⟩
        by_cases hp : isPush x = true
        · have heq : op x = .push (c1 x, c2 x) := hpush.mpr hp
          rw [heq, HierStack.applyOp_push_level_zero_cnt]
          simp only [hp, ↓reduceIte, b0]
        · have hpf : isPush x = false := Bool.eq_false_iff.mpr hp
          by_cases hq : isPop x = true
          · have heq : op x = .pop := hpop.mpr ⟨hpf, hq⟩
            rw [heq, HierStack.applyOp_pop_level_zero_cnt]
            simp only [hpf, hq, Bool.false_eq_true, ↓reduceIte, b0]
          · have hqf : isPop x = false := Bool.eq_false_iff.mpr hq
            have heq : op x = .noop := hnoop.mpr ⟨hpf, hqf⟩
            rw [heq, HierStack.applyOp_noop_level_zero]
            simp only [hpf, hqf, Bool.false_eq_true, ↓reduceIte, b0]
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hslot : Synthesis interpretation s'
      (Set.range fun p : Fin 5 × Fin (2 ^ 0) × Bool => fun x =>
        if p.2.2 then ((((st x).applyOp (op x)).level ⟨0, Nat.zero_lt_succ L⟩).slot p.1 p.2.1).2
        else ((((st x).applyOp (op x)).level ⟨0, Nat.zero_lt_succ L⟩).slot p.1 p.2.1).1)
      (10 * 900) := by
    have h := Synthesis.family (I := interpretation) (s := s')
      (fun p : Fin 5 × Fin (2 ^ 0) × Bool => fun x =>
        if p.2.2 then ((((st x).applyOp (op x)).level ⟨0, Nat.zero_lt_succ L⟩).slot p.1 p.2.1).2
        else ((((st x).applyOp (op x)).level ⟨0, Nat.zero_lt_succ L⟩).slot p.1 p.2.1).1)
      (fun _ => 900) fun ⟨r, i, bit⟩ => by
        let selBit (c : Cell) : Bool := if bit then c.2 else c.1
        let rPrev : Fin 5 := ⟨r.val - 1, by omega⟩
        let rNext : Fin 5 := if h : r.val + 1 < 5 then ⟨r.val + 1, h⟩ else 0
        let pushBit : BooleanFunction n := if bit then c2 else c1
        let g : Fin 6 → BooleanFunction n :=
          ![isPush, isPop, pushBit,
            fun x => selBit ((b0 x).slot r i),
            fun x => selBit ((b0 x).slot rPrev i),
            fun x => selBit ((b0 x).slot rNext i)]
        have hg : ∀ t : Fin 6, g t ∈ s' := by
          intro t
          fin_cases t
          · exact Or.inl hPush
          · exact Or.inl hPop
          · cases bit <;> [exact Or.inl hc1; exact Or.inl hc2]
          · exact Or.inl (hb0 (by cases bit <;>
              [exact slotBit1_mem_levelBufBits r i; exact slotBit2_mem_levelBufBits r i]))
          · exact Or.inl (hb0 (by cases bit <;>
              [exact slotBit1_mem_levelBufBits rPrev i; exact slotBit2_mem_levelBufBits rPrev i]))
          · exact Or.inl (hb0 (by cases bit <;>
              [exact slotBit1_mem_levelBufBits rNext i; exact slotBit2_mem_levelBufBits rNext i]))
        let φ : (Fin 6 → Bool) → Bool := fun v =>
          if v 0 then
            if r.val = 0 then v 2 else v 4
          else if v 1 then
            if r.val + 1 < 5 then v 5 else false
          else v 3
        have hsyn := (synth_of_available g hg φ).mono .rfl .rfl
          (by decide : 2 ^ 6 * (2 * 6 + 2) + 1 ≤ 900)
        refine Synthesis.congr_iff hsyn fun x => ?_
        rcases hop x with ⟨hnoop, hpop, hpush⟩
        simp only [φ, g, Matrix.cons_val]
        by_cases hp : isPush x = true
        · have heq : op x = .push (c1 x, c2 x) := hpush.mpr hp
          rw [heq, HierStack.applyOp_push_level_zero_slot]
          simp only [hp, ↓reduceIte, b0, pushBit, selBit]
          split_ifs <;> cases bit <;> rfl
        · have hpf : isPush x = false := Bool.eq_false_iff.mpr hp
          by_cases hq : isPop x = true
          · have heq : op x = .pop := hpop.mpr ⟨hpf, hq⟩
            rw [heq, HierStack.applyOp_pop_level_zero_slot]
            simp only [hpf, hq, Bool.false_eq_true, ↓reduceIte, b0, selBit, rNext]
            split_ifs <;> cases bit <;> simp
          · have hqf : isPop x = false := Bool.eq_false_iff.mpr hq
            have heq : op x = .noop := hnoop.mpr ⟨hpf, hqf⟩
            rw [heq, HierStack.applyOp_noop_level_zero]
            simp only [hpf, hqf, Bool.false_eq_true, ↓reduceIte, b0, selBit]
    simpa [Finset.sum_const, smul_eq_mul, Fintype.card_prod] using h
  have h0all := (hcBits.trans (hcnt.union hslot)).union (Synthesis.of_subset hst)
  refine h0all.mono .rfl ?_ (by omega)
  refine Set.iUnion_subset fun j => ?_
  by_cases hj0 : j.val = 0
  · have hjEq : j = ⟨0, Nat.zero_lt_succ L⟩ := Fin.ext hj0
    subst hjEq
    exact Set.subset_union_left
  · have hEq : (fun x => ((st x).applyOp (op x)).level j) = fun x => (st x).level j :=
      funext fun x => HierStack.applyOp_level_of_ne_zero (op x) (st x) hj0
    rw [hEq]
    exact (Set.subset_iUnion (fun i : Fin (L + 1) => levelBufBits (fun x => (st x).level i)) j)
      |>.trans Set.subset_union_right

private theorem synth_curBit {n L : ℕ} (t : ℕ) {s : Set (BooleanFunction n)}
    {tp : BitString n → ObliviousTape L}
    {wOpt : BitString n → Option Cell} {dir : BitString n → SignType}
    {wb dPos dNeg : BooleanFunction n}
    (hwb : wb ∈ s) (hdPos : dPos ∈ s) (hdNeg : dNeg ∈ s)
    (proj : Cell → Bool)
    (hLtop : (fun x => proj (tp x).left.top) ∈ s)
    (hRtop : (fun x => proj (tp x).right.top) ∈ s)
    (hw : ∀ x, proj ((wOpt x).getD (tp x).cur) = wb x)
    (hd : ∀ x, (dir x = .pos ↔ dPos x = true) ∧ (dir x = .neg ↔ dNeg x = true)) :
    Synthesis interpretation s
      {fun x => proj ((tp x).stepWork t (wOpt x) (dir x)).cur} 400 := by
  let g : Fin 5 → BooleanFunction n :=
    ![dPos, dNeg, wb, fun x => proj (tp x).right.top, fun x => proj (tp x).left.top]
  have hg : ∀ i : Fin 5, g i ∈ s := by intro i; fin_cases i <;> assumption
  let φ : (Fin 5 → Bool) → Bool := fun v => if v 0 then v 3 else if v 1 then v 4 else v 2
  have hsyn := (synth_of_available g hg φ).mono .rfl .rfl
    (by decide : 2 ^ 5 * (2 * 5 + 2) + 1 ≤ 400)
  refine Synthesis.congr_iff hsyn fun x => ?_
  rcases hd x with ⟨hp, hn⟩
  have hwx := hw x
  cases hdx : dir x with
  | zero =>
    have hpf : dPos x = false := Bool.eq_false_iff.mpr fun h => by
      have := hp.mpr h; rw [hdx] at this; exact SignType.noConfusion this
    have hnf : dNeg x = false := Bool.eq_false_iff.mpr fun h => by
      have := hn.mpr h; rw [hdx] at this; exact SignType.noConfusion this
    rw [ObliviousTape.stepWork_zero_cur, hwx]
    simp [φ, g, hpf, hnf]
  | pos =>
    have hpt : dPos x = true := hp.mp hdx
    rw [ObliviousTape.stepWork_pos_cur]
    simp [φ, g, hpt]
  | neg =>
    have hpf : dPos x = false := Bool.eq_false_iff.mpr fun h => by
      have := hp.mpr h; rw [hdx] at this; exact SignType.noConfusion this
    have hnt : dNeg x = true := hn.mp hdx
    rw [ObliviousTape.stepWork_neg_cur]
    simp [φ, g, hpf, hnt]

private theorem synth_stepWork {n L : ℕ} (t : ℕ) {s : Set (BooleanFunction n)}
    {tp : BitString n → ObliviousTape L} (htp : tapeBits tp ⊆ s)
    {wOpt : BitString n → Option Cell} {dir : BitString n → SignType}
    {w1 w2 dPos dNeg : BooleanFunction n}
    (hw1 : w1 ∈ s) (hw2 : w2 ∈ s) (hdPos : dPos ∈ s) (hdNeg : dNeg ∈ s)
    (hw : ∀ x, (wOpt x).getD (tp x).cur = (w1 x, w2 x))
    (hd : ∀ x, (dir x = .pos ↔ dPos x = true) ∧ (dir x = .neg ↔ dNeg x = true)) :
    Synthesis interpretation s (tapeBits (fun x => (tp x).stepWork t (wOpt x) (dir x)))
      (202000 + 2 * rebalanceStepCost L (t + 1)) := by
  have hL : stackBits (fun x => (tp x).left) ⊆ s :=
    (Set.subset_union_right.trans Set.subset_union_left).trans htp
  have hR : stackBits (fun x => (tp x).right) ⊆ s := Set.subset_union_right.trans htp
  have hLtop1 : (fun x => (tp x).left.top.1) ∈ s :=
    hL (Set.mem_iUnion.2 ⟨⟨0, Nat.zero_lt_succ L⟩, slotBit1_mem_levelBufBits 0 0⟩)
  have hLtop2 : (fun x => (tp x).left.top.2) ∈ s :=
    hL (Set.mem_iUnion.2 ⟨⟨0, Nat.zero_lt_succ L⟩, slotBit2_mem_levelBufBits 0 0⟩)
  have hRtop1 : (fun x => (tp x).right.top.1) ∈ s :=
    hR (Set.mem_iUnion.2 ⟨⟨0, Nat.zero_lt_succ L⟩, slotBit1_mem_levelBufBits 0 0⟩)
  have hRtop2 : (fun x => (tp x).right.top.2) ∈ s :=
    hR (Set.mem_iUnion.2 ⟨⟨0, Nat.zero_lt_succ L⟩, slotBit2_mem_levelBufBits 0 0⟩)
  have hNewCur1 := synth_curBit t hw1 hdPos hdNeg Prod.fst hLtop1 hRtop1
    (fun x => congrArg Prod.fst (hw x)) hd
  have hNewCur2 := synth_curBit t hw2 hdPos hdNeg Prod.snd hLtop2 hRtop2
    (fun x => congrArg Prod.snd (hw x)) hd
  let opOfDir (pDir qDir : SignType) : BitString n → StackOp := fun x =>
    if dir x = pDir then .push ((wOpt x).getD (tp x).cur)
    else if dir x = qDir then .pop else .noop
  have hDirOp : ∀ {st' : BitString n → HierStack L} (_ : stackBits st' ⊆ s)
      {pDir qDir : SignType} (hpq : pDir ≠ qDir) {dP dQ : BooleanFunction n}
      (_ : dP ∈ s) (_ : dQ ∈ s)
      (_ : ∀ x, (dir x = pDir ↔ dP x = true) ∧ (dir x = qDir ↔ dQ x = true)),
      Synthesis interpretation s (stackBits (fun x => (st' x).applyOp (opOfDir pDir qDir x)))
        100000 := by
    intro st' hst' pDir qDir hpq dP dQ hdP hdQ hdir
    refine synth_applyOp_bits hst' hdP hdQ hw1 hw2 fun x => ?_
    rcases hdir x with ⟨hP, hQ⟩
    have hwx := hw x
    by_cases hp : dir x = pDir
    · have hpt : dP x = true := hP.mp hp
      have hqf : dQ x = false := Bool.eq_false_iff.mpr fun h => hpq (hp.symm.trans (hQ.mpr h))
      simp [opOfDir, hp, hpt, hqf, hwx]
    · have hpf : dP x = false := Bool.eq_false_iff.mpr fun h => hp (hP.mpr h)
      by_cases hq : dir x = qDir
      · simp [opOfDir, hq, hpq.symm, hpf, hQ.mp hq]
      · have hqf : dQ x = false := Bool.eq_false_iff.mpr fun h => hq (hQ.mpr h)
        simp [opOfDir, hp, hq, hpf, hqf]
  have hLReb : Synthesis interpretation s
      (stackBits (fun x => ((tp x).stepWork t (wOpt x) (dir x)).left))
      (100000 + rebalanceStepCost L (t + 1)) := by
    have hEq : (fun x => ((tp x).stepWork t (wOpt x) (dir x)).left) =
        fun x => ((tp x).left.applyOp (opOfDir .pos .neg x)).rebalanceStep (t + 1) := by
      funext x
      cases h : dir x with
      | zero => rw [ObliviousTape.stepWork_zero_left]; simp [opOfDir, h]
      | pos => rw [ObliviousTape.stepWork_pos_left]; simp [opOfDir, h]
      | neg => rw [ObliviousTape.stepWork_neg_left]; simp [opOfDir, h]
    rw [hEq]
    exact (hDirOp hL (by decide) hdPos hdNeg hd).trans
      (synth_rebalanceStep (t + 1) Set.subset_union_right)
  have hRReb : Synthesis interpretation s
      (stackBits (fun x => ((tp x).stepWork t (wOpt x) (dir x)).right))
      (100000 + rebalanceStepCost L (t + 1)) := by
    have hEq : (fun x => ((tp x).stepWork t (wOpt x) (dir x)).right) =
        fun x => ((tp x).right.applyOp (opOfDir .neg .pos x)).rebalanceStep (t + 1) := by
      funext x
      cases h : dir x with
      | zero => rw [ObliviousTape.stepWork_zero_right]; simp [opOfDir, h]
      | pos => rw [ObliviousTape.stepWork_pos_right]; simp [opOfDir, h]
      | neg => rw [ObliviousTape.stepWork_neg_right]; simp [opOfDir, h]
    rw [hEq]
    exact (hDirOp hR (by decide) hdNeg hdPos fun x => (hd x).symm).trans
      (synth_rebalanceStep (t + 1) Set.subset_union_right)
  have hall := ((synth_pair hNewCur1 hNewCur2).union hLReb).union hRReb
  exact hall.mono .rfl Set.Subset.rfl (by omega)

private abbrev LocalSit (k : ℕ) (State : Type) := Option State × Cell × (Fin k → Cell)

private def simLocalSit {L : ℕ} (st : SimState k State L) : LocalSit k State :=
  (st.state, st.inTape.cur, fun i => (st.workTapes i).cur)

private def stepFixedCost (k : ℕ) (S : Type) [Fintype S] : ℕ :=
  let N := Fintype.card (LocalSit k S)
  N * (2 * (2 * k + 3) + 1) +
    (Fintype.card (Option S) + 4 + 2 + 4 * k) * (N + 1) +
    4 * (4 * N * 3 + 1) +
    (k + 1) * 202000 + 5000

private theorem synth_simStep {n L : ℕ} (t : ℕ) {st : BitString n → SimState k State L} :
    Synthesis interpretation (simStateBits st)
      (simStateBits (fun x => SimState.step tm t (st x)))
      (stepFixedCost k State + 2 * (k + 1) * rebalanceStepCost L (t + 1)) := by
  let s := simStateBits st
  let sitFn (u : LocalSit k State) : BooleanFunction n :=
    fun x => decide (simLocalSit (st x) = u)
  have hSit : Synthesis interpretation s (Set.range sitFn)
      (Fintype.card (LocalSit k State) * (2 * (2 * k + 3) + 1)) := by
    have h := Synthesis.family (I := interpretation) (s := s) sitFn
      (fun _ => 2 * (2 * k + 3) + 1) fun ⟨q, inC, wC⟩ => by
        let lits : List (BooleanFunction n × Bool) :=
          [(fun x => decide ((st x).state = q), true),
           (fun x => (st x).inTape.cur.1, inC.1),
           (fun x => (st x).inTape.cur.2, inC.2)] ++
          (List.finRange k).flatMap fun i =>
            [(fun x => ((st x).workTapes i).cur.1, (wC i).1),
             (fun x => ((st x).workTapes i).cur.2, (wC i).2)]
        have hlits : ∀ l ∈ lits, l.1 ∈ s := by
          intro l hl
          simp only [lits, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_finRange, true_and] at hl
          rcases hl with (rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
          · exact Or.inl (Or.inl (Or.inl ⟨q, rfl⟩))
          · exact Or.inl (Or.inr (Or.inl (Or.inl (by simp))))
          · exact Or.inl (Or.inr (Or.inl (Or.inl (by simp))))
          · exact Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl (Or.inl (by simp))⟩)
          · exact Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl (Or.inl (by simp))⟩)
        have hlen : lits.length = 2 * k + 3 := by
          simp [lits, List.length_flatMap]; omega
        have hsyn := (Synthesis.all_literal hlits).mono .rfl .rfl (by rw [hlen])
        refine Synthesis.congr_iff hsyn fun x => ?_
        simp only [lits, sitFn, simLocalSit, List.all_append, List.all_cons, List.all_nil,
          List.all_flatMap, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_finRange, forall_true_left, Prod.mk.injEq, funext_iff]
        constructor
        · rintro ⟨⟨hq, hc1, hc2⟩, hw⟩
          exact ⟨hq, Prod.ext hc1 hc2, fun i => Prod.ext (hw i).1 (hw i).2⟩
        · rintro ⟨hq, hc, hw⟩
          exact ⟨⟨hq, congrArg Prod.fst hc, congrArg Prod.snd hc⟩,
            fun i => ⟨congrArg Prod.fst (hw i), congrArg Prod.snd (hw i)⟩⟩
    simpa [Finset.sum_const, smul_eq_mul] using h
  let s1 := s ∪ Set.range sitFn
  have hPredOfSit : ∀ (P : LocalSit k State → Bool),
      Synthesis interpretation s1 {fun x => P (simLocalSit (st x))}
        (Fintype.card (LocalSit k State) + 1) := by
    intro P
    let acc := Finset.univ.filter fun u : LocalSit k State => P u = true
    have hcard : acc.card ≤ Fintype.card (LocalSit k State) := Finset.card_le_univ acc
    have h := Synthesis.exists_mem acc sitFn (fun _ => 0)
      (fun u _ => Synthesis.of_mem (show sitFn u ∈ s ∪ Set.range sitFn from Or.inr ⟨u, rfl⟩))
    refine (Synthesis.congr_iff h fun x => ?_).mono .rfl .rfl ?_
    · simp [acc, sitFn]
    · simp only [Finset.sum_const, smul_eq_mul, zero_add, mul_one]
      omega
  let nextStateOf : LocalSit k State → Option State
    | (none, _, _) => none
    | (some q, inC, wC) => (tm.tr q (inputOptOfCell inC) (fun i => optOfWorkCell (wC i))).state
  let outSymOf : LocalSit k State → Option Bool
    | (none, _, _) => none
    | (some q, inC, wC) => (tm.tr q (inputOptOfCell inC) (fun i => optOfWorkCell (wC i))).output
  let inDirOf : LocalSit k State → SignType
    | (none, _, _) => .zero
    | (some q, inC, wC) =>
      match (tm.tr q (inputOptOfCell inC) (fun i => optOfWorkCell (wC i))).inputTape with
      | .neg => if inC = cellBlank then .zero else .neg
      | .pos => if inC = cellRightBound then .zero else .pos
      | .zero => .zero
  let workWriteOf (i : Fin k) : LocalSit k State → Cell
    | (none, _, wC) => wC i
    | (some q, inC, wC) =>
      (((tm.tr q (inputOptOfCell inC) (fun j => optOfWorkCell (wC j))).workTapes i).1.map
        workCellOfOpt).getD (wC i)
  let workDirOf (i : Fin k) : LocalSit k State → SignType
    | (none, _, _) => .zero
    | (some q, inC, wC) =>
      ((tm.tr q (inputOptOfCell inC) (fun j => optOfWorkCell (wC j))).workTapes i).2
  let N := Fintype.card (LocalSit k State)
  have hNewState : Synthesis interpretation s1
      (Set.range fun q : Option State => fun x => decide ((SimState.step tm t (st x)).state = q))
      (Fintype.card (Option State) * (N + 1)) := by
    have h := Synthesis.family (I := interpretation) (s := s1)
      (fun q : Option State => fun x => decide ((SimState.step tm t (st x)).state = q))
      (fun _ => N + 1) fun q =>
        Synthesis.congr_iff (hPredOfSit fun u => decide (nextStateOf u = q)) fun x => by
          cases hq : (st x).state <;> simp [SimState.step, simLocalSit, nextStateOf, hq]
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hNewOut : Synthesis interpretation s1
      (Set.range fun o : OutView => fun x => decide ((SimState.step tm t (st x)).out = o))
      (4 * (4 * N * 3 + 1)) := by
    have h := Synthesis.family (I := interpretation) (s := s1)
      (fun o : OutView => fun x => decide ((SimState.step tm t (st x)).out = o))
      (fun _ => 4 * N * 3 + 1) fun o => by
        let pairs := Finset.univ.filter fun p : OutView × LocalSit k State =>
          p.1.push (outSymOf p.2) = o
        have hcard : pairs.card ≤ 4 * N := by
          simpa [Fintype.card_prod, OutView.card_eq, N] using Finset.card_le_univ pairs
        have h := Synthesis.exists_mem pairs
          (fun p x => decide ((st x).out = p.1) && sitFn p.2 x) (fun _ => 1) fun p _ =>
            (Synthesis.of_mem
              (show (fun x => decide ((st x).out = p.1)) ∈ s ∪ Set.range sitFn from
                Or.inl (Or.inl (Or.inl (Or.inr ⟨p.1, rfl⟩))))).and
              (Synthesis.of_mem (show sitFn p.2 ∈ s ∪ Set.range sitFn from Or.inr ⟨p.2, rfl⟩))
        refine (Synthesis.congr_iff h fun x => ?_).mono .rfl .rfl ?_
        · simp only [pairs, sitFn, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨o0, u⟩, hpush, ho0, hu⟩
            rw [← hu, ← ho0] at hpush
            cases hq : (st x).state <;>
              simpa [SimState.step, simLocalSit, outSymOf, hq, OutView.push] using hpush
          · intro hEq
            refine ⟨((st x).out, simLocalSit (st x)), ?_, rfl, rfl⟩
            cases hq : (st x).state <;>
              simpa [SimState.step, simLocalSit, outSymOf, hq, OutView.push] using hEq
        · simp only [Finset.sum_const, smul_eq_mul]
          omega
    simpa [Finset.sum_const, smul_eq_mul, OutView.card_eq] using h
  let inPos : BooleanFunction n := fun x => decide (inDirOf (simLocalSit (st x)) = .pos)
  let inNeg : BooleanFunction n := fun x => decide (inDirOf (simLocalSit (st x)) = .neg)
  have hInCtrl : Synthesis interpretation s1 {inPos, inNeg} (2 * (N + 1)) := by
    have h1 := hPredOfSit fun u => decide (inDirOf u = .pos)
    have h2 := hPredOfSit fun u => decide (inDirOf u = .neg)
    exact (synth_pair h1 h2).mono .rfl .rfl (by omega)
  let wBit1 (i : Fin k) : BooleanFunction n := fun x => (workWriteOf i (simLocalSit (st x))).1
  let wBit2 (i : Fin k) : BooleanFunction n := fun x => (workWriteOf i (simLocalSit (st x))).2
  let wPos (i : Fin k) : BooleanFunction n :=
    fun x => decide (workDirOf i (simLocalSit (st x)) = .pos)
  let wNeg (i : Fin k) : BooleanFunction n :=
    fun x => decide (workDirOf i (simLocalSit (st x)) = .neg)
  let workCtrlSet : Set (BooleanFunction n) :=
    ⋃ i : Fin k, {wBit1 i, wBit2 i, wPos i, wNeg i}
  have hWorkCtrl : Synthesis interpretation s1 workCtrlSet (4 * k * (N + 1)) := by
    have h := Synthesis.iUnion (I := interpretation) (s := s1)
      (fun i : Fin k => {wBit1 i, wBit2 i, wPos i, wNeg i})
      (fun _ => 4 * (N + 1)) fun i => by
        have h1 := hPredOfSit fun u => (workWriteOf i u).1
        have h2 := hPredOfSit fun u => (workWriteOf i u).2
        have h3 := hPredOfSit fun u => decide (workDirOf i u = .pos)
        have h4 := hPredOfSit fun u => decide (workDirOf i u = .neg)
        refine ((h1.union h2).union (h3.union h4)).mono .rfl ?_ (by omega)
        intro f hf
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
        rcases hf with rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    refine h.mono .rfl .rfl ?_
    simp [Finset.sum_const, smul_eq_mul]; ring_nf; omega
  let ctrlBits := {inPos, inNeg} ∪ workCtrlSet
  have hCtrl : Synthesis interpretation s1 ctrlBits ((2 + 4 * k) * (N + 1)) :=
    (hInCtrl.union hWorkCtrl).mono .rfl .rfl (by ring_nf; omega)
  let s2 := s1 ∪ ctrlBits
  have hInTape : Synthesis interpretation s2
      (tapeBits (fun x => (SimState.step tm t (st x)).inTape))
      (202000 + 2 * rebalanceStepCost L (t + 1)) := by
    have hEq : (fun x => (SimState.step tm t (st x)).inTape) =
        fun x => (st x).inTape.stepWork t none (inDirOf (simLocalSit (st x))) := by
      funext x
      cases hq : (st x).state with
      | none =>
        simp only [SimState.step, simLocalSit, inDirOf, hq]
        exact ObliviousTape.stepInput_zero _ _
      | some q =>
        simp only [SimState.step, simLocalSit, inDirOf, hq]
        cases (tm.tr q (inputOptOfCell (st x).inTape.cur)
          (fun i => optOfWorkCell ((st x).workTapes i).cur)).inputTape with
        | zero => exact ObliviousTape.stepInput_zero _ _
        | pos => exact ObliviousTape.stepInput_pos _ _
        | neg => exact ObliviousTape.stepInput_neg _ _
    rw [hEq]
    have htpSub : tapeBits (fun x => (st x).inTape) ⊆ s2 :=
      fun f hf => Or.inl (Or.inl (Or.inl (Or.inr hf)))
    refine synth_stepWork t htpSub
      (w1 := fun x => (st x).inTape.cur.1) (w2 := fun x => (st x).inTape.cur.2)
      (dPos := inPos) (dNeg := inNeg)
      (htpSub (Or.inl (Or.inl (by simp))))
      (htpSub (Or.inl (Or.inl (by simp))))
      (Or.inr (Or.inl (by simp))) (Or.inr (Or.inl (by simp)))
      (fun _ => rfl) (fun x => ⟨by simp [inPos], by simp [inNeg]⟩)
  have hWorkTapes : Synthesis interpretation s2
      (⋃ i : Fin k, tapeBits (fun x => (SimState.step tm t (st x)).workTapes i))
      (k * (202000 + 2 * rebalanceStepCost L (t + 1))) := by
    have h := Synthesis.iUnion (I := interpretation) (s := s2)
      (fun i : Fin k => tapeBits (fun x => (SimState.step tm t (st x)).workTapes i))
      (fun _ => 202000 + 2 * rebalanceStepCost L (t + 1)) fun i => by
        let wOpt (x : BitString n) : Option Cell :=
          match (st x).state with
          | none => none
          | some q =>
            ((tm.tr q (inputOptOfCell (st x).inTape.cur)
              (fun j => optOfWorkCell ((st x).workTapes j).cur)).workTapes i).1.map workCellOfOpt
        have hEq : (fun x => (SimState.step tm t (st x)).workTapes i) =
            fun x => ((st x).workTapes i).stepWork t (wOpt x)
              (workDirOf i (simLocalSit (st x))) := by
          funext x
          cases hq : (st x).state <;>
            simp [SimState.step, wOpt, simLocalSit, workDirOf, hq]
        rw [hEq]
        refine synth_stepWork t
          (fun f hf => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hf⟩))))
          (w1 := wBit1 i) (w2 := wBit2 i) (dPos := wPos i) (dNeg := wNeg i)
          (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, by simp⟩)))
          (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, by simp⟩)))
          (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, by simp⟩)))
          (Or.inr (Or.inr (Set.mem_iUnion.2 ⟨i, by simp⟩)))
          (fun x => by
            cases hq : (st x).state <;>
              simp [wOpt, wBit1, wBit2, simLocalSit, workWriteOf, hq])
          (fun x => ⟨by simp [wPos], by simp [wNeg]⟩)
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hTapes := hInTape.union hWorkTapes
  have hStage2 : Synthesis interpretation s1
      (simStateBits (fun x => SimState.step tm t (st x)))
      (Fintype.card (Option State) * (N + 1) + 4 * (4 * N * 3 + 1) +
        (2 + 4 * k) * (N + 1) +
        (202000 + 2 * rebalanceStepCost L (t + 1)) +
        k * (202000 + 2 * rebalanceStepCost L (t + 1))) := by
    have hA := (hNewState.union hNewOut).union (hCtrl.trans hTapes)
    refine hA.mono .rfl ?_ (by omega)
    rintro f (((hf | hf) | hf) | hf)
    · exact Or.inl (Or.inl hf)
    · exact Or.inl (Or.inr hf)
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  refine (hSit.trans hStage2).mono .rfl .rfl ?_
  unfold stepFixedCost
  have h1 : (202000 + 2 * rebalanceStepCost L (t + 1)) +
      k * (202000 + 2 * rebalanceStepCost L (t + 1)) =
      (k + 1) * 202000 + 2 * (k + 1) * rebalanceStepCost L (t + 1) := by ring
  have h2 : Fintype.card (Option State) * (N + 1) + (2 + 4 * k) * (N + 1) ≤
      (Fintype.card (Option State) + 4 + 2 + 4 * k) * (N + 1) := by nlinarith
  dsimp only [N] at h2 ⊢
  omega

private lemma inputCell_bits_mem {n : ℕ} (z : ℤ) :
    let base : Set (BooleanFunction n) :=
      inputs n ∪ (Set.range fun i : Fin n => fun x => !(x i)) ∪
        {fun _ => false, fun _ => true}
    (fun x : BitString n => (inputCell x z).1) ∈ base ∧
      (fun x : BitString n => (inputCell x z).2) ∈ base := by
  intro base
  by_cases h1 : z ≤ 0
  · have hEq : ∀ x : BitString n, inputCell x z = cellBlank := fun x => inputCell_of_le_zero x h1
    simp only [hEq, cellBlank_fst, cellBlank_snd]
    exact ⟨Or.inr (by simp), Or.inr (by simp)⟩
  · by_cases h2 : z ≤ n
    · let idx : Fin n := ⟨z.toNat - 1, by omega⟩
      have hEq1 : (fun x : BitString n => (inputCell x z).1) = fun x => x idx := by
        funext x; rw [inputCell_of_pos_le x h1 h2]; cases x idx <;> simp
      have hEq2 : (fun x : BitString n => (inputCell x z).2) = fun x => !(x idx) := by
        funext x; rw [inputCell_of_pos_le x h1 h2]; cases x idx <;> simp
      rw [hEq1, hEq2]
      exact ⟨Or.inl (Or.inl ⟨idx, rfl⟩), Or.inl (Or.inr ⟨idx, rfl⟩)⟩
    · have hEq : ∀ x : BitString n, inputCell x z = cellRightBound :=
        fun x => inputCell_of_gt x h1 h2
      simp only [hEq, cellRightBound_fst, cellRightBound_snd]
      exact ⟨Or.inr (by simp), Or.inr (by simp)⟩

omit [Fintype State] in
private theorem synth_simInit {n L : ℕ} :
    Synthesis interpretation (inputs n)
      (simStateBits (fun x : BitString n => SimState.init tm L x)) (n + 2) := by
  let base : Set (BooleanFunction n) :=
    inputs n ∪ (Set.range fun i : Fin n => fun x => !(x i)) ∪
      {fun _ => false, fun _ => true}
  have hneg : Synthesis interpretation (inputs n)
      (Set.range fun i : Fin n => fun x => !(x i)) n := by
    have h := Synthesis.family (I := interpretation) (s := inputs n)
      (fun i : Fin n => fun x => !(x i)) (fun _ => 1) fun i =>
        (Synthesis.of_mem (⟨i, rfl⟩ : (fun x : BitString n => x i) ∈ inputs n)).not
    simpa [Finset.sum_const, smul_eq_mul] using h
  have hconst : Synthesis interpretation (inputs n)
      {fun _ : BitString n => false, fun _ => true} 2 :=
    synth_pair (Synthesis.const false) (Synthesis.const true)
  have hbase : Synthesis interpretation (inputs n) base (n + 2) := by
    have h := (Synthesis.of_subset (Set.Subset.rfl : inputs n ⊆ inputs n)).union
      (hneg.union hconst)
    refine h.mono .rfl ?_ (by omega)
    rintro f ((hf | hf) | hf)
    · exact Or.inl hf
    · exact Or.inr (Or.inl hf)
    · exact Or.inr (Or.inr hf)
  refine hbase.mono .rfl ?_ le_rfl
  have hconstMem (b : Bool) : (fun _ : BitString n => b) ∈ base := by
    cases b <;> exact Or.inr (by simp)
  have hstackMem : ∀ f : BitString n → ℕ → Cell,
      (∀ m, (fun x => (f x m).1) ∈ base ∧ (fun x => (f x m).2) ∈ base) →
      stackBits (fun x : BitString n => HierStack.init L (f x)) ⊆ base := by
    intro f hf
    refine Set.iUnion_subset fun j => ?_
    rintro g (⟨c, rfl⟩ | ⟨⟨r, i, bit⟩, rfl⟩)
    · simp only [HierStack.init_level_cnt]
      exact hconstMem (decide (⟨2, by omega⟩ = c))
    · by_cases hr : r.val < 2
      · simp only [HierStack.init_level_slot_of_lt L _ j hr i]
        cases bit
        · exact (hf _).1
        · exact (hf _).2
      · simp only [HierStack.init_level_slot_of_ge L _ j hr i]
        cases bit <;> simp only [cellBlank_fst, cellBlank_snd, hconstMem]
  rintro f (((⟨q, rfl⟩ | ⟨o, rfl⟩) | ((hcur | hL) | hR)) | hi)
  · simp only [SimState.init]; exact hconstMem (decide (some tm.q₀ = q))
  · simp only [SimState.init]; exact hconstMem (decide (OutView.empty = o))
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcur
    rcases hcur with rfl | rfl
    · exact (inputCell_bits_mem 1).1
    · exact (inputCell_bits_mem 1).2
  · exact hstackMem (fun x i => inputCell x (1 - (i + 1 : ℤ)))
      (fun _ => inputCell_bits_mem _) hL
  · exact hstackMem (fun x i => inputCell x (1 + (i + 1 : ℤ)))
      (fun _ => inputCell_bits_mem _) hR
  · rcases Set.mem_iUnion.1 hi with ⟨i, htp⟩
    rcases htp with ((hcur | hL) | hR)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcur
      rcases hcur with rfl | rfl <;> exact hconstMem false
    · exact hstackMem (fun _ _ => cellBlank)
        (fun _ => ⟨hconstMem false, hconstMem false⟩) hL
    · exact hstackMem (fun _ _ => cellBlank)
        (fun _ => ⟨hconstMem false, hconstMem false⟩) hR

private theorem synth_simAt {n L : ℕ} :
    ∀ t : ℕ,
      Synthesis interpretation (inputs n) (simStateBits (fun x : BitString n => simAt tm L x t))
        (n + 2 + t * stepFixedCost k State +
          2 * (k + 1) * ∑ s ∈ Finset.Icc 1 t, rebalanceStepCost L s)
  | 0 => by simpa [simAt] using synth_simInit tm
  | t + 1 => by
    have ih := synth_simAt (n := n) (L := L) t
    have hstep : Synthesis interpretation (simStateBits (fun x : BitString n => simAt tm L x t))
        (simStateBits (fun x : BitString n => simAt tm L x (t + 1)))
        (stepFixedCost k State + 2 * (k + 1) * rebalanceStepCost L (t + 1)) :=
      synth_simStep tm t
    have hcomp := ih.trans (hstep.mono Set.subset_union_right Set.Subset.rfl le_rfl)
    refine hcomp.mono .rfl .rfl ?_
    have hsum : ∑ s ∈ Finset.Icc 1 (t + 1), rebalanceStepCost L s =
        (∑ s ∈ Finset.Icc 1 t, rebalanceStepCost L s) + rebalanceStepCost L (t + 1) := by
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    rw [hsum]
    ring_nf
    omega

end Simulation

/-! ### Main Pippenger–Fischer Theorems -/

/-- **Pippenger–Fischer Circuit Simulation.**
For every deterministic multi-tape Turing machine `tm` with binary alphabet and finitely many
states, there is a constant `C` such that for any time bound `T : ℕ → ℕ` and input length `n`,
the `n`-th slice of `acceptedWithin tm T` has Boolean circuit complexity at most
`C * (n + (T n + 1) * (Nat.log 2 (T n + 2) + 1)) + C`. -/
theorem pippengerFischer_complexity_slice_acceptedWithin_le {k : ℕ} {State : Type} [Finite State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) :
    ∃ C : ℕ, ∀ (T : ℕ → ℕ) (n : ℕ),
      complexity interpretation (single ((acceptedWithin tm T).slice n)) ≤
        C * (n + (T n + 1) * (Nat.log 2 (T n + 2) + 1)) + C := by
  have := Fintype.ofFinite State
  classical
  let C := max 2 (stepFixedCost k State + 300000 * (k + 1) * 2)
  refine ⟨C, fun T n => ?_⟩
  let L := Nat.clog 2 (T n + 2)
  have hL_ge : T n + 2 ≤ 2 ^ L := Nat.le_pow_clog (by decide) (T n + 2)
  have hLT : T n < 2 ^ L := by omega
  have hRad : T n ≤ 2 * (2 ^ (L + 1) - 1) := by
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have hL_le : L ≤ Nat.log 2 (T n + 2) + 1 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) (T n + 2)).le
  have hsyn := synth_simAt tm (n := n) (L := L) (T n)
  have houtMem : (fun x : BitString n => decide ((simAt tm L x (T n)).out = .one true)) ∈
      simStateBits (fun x : BitString n => simAt tm L x (T n)) :=
    Or.inl (Or.inl (Or.inr ⟨.one true, rfl⟩))
  have hslice : (acceptedWithin tm T).slice n =
      fun x : BitString n => decide ((simAt tm L x (T n)).out = .one true) := by
    funext x
    have hrel := simRel_simAt tm hLT hRad x (T n) le_rfl
    have hmem := mem_acceptedWithin_iff tm T (List.ofFn x)
    simp only [Language.slice, List.length_ofFn] at hmem ⊢
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hmem, hrel.2.1]
    rfl
  have hsingle : Synthesis interpretation (inputs n) {(acceptedWithin tm T).slice n}
      (n + 2 + T n * stepFixedCost k State +
        2 * (k + 1) * ∑ s ∈ Finset.Icc 1 (T n), rebalanceStepCost L s) := by
    rw [hslice]
    exact hsyn.mono .rfl (Set.singleton_subset_iff.mpr houtMem) le_rfl
  refine hsingle.complexity_le.trans ?_
  have hsum := sum_rebalanceStepCost_le L (T n)
  have hmul : 2 * (k + 1) * ∑ s ∈ Finset.Icc 1 (T n), rebalanceStepCost L s ≤
      300000 * (k + 1) * (L * T n) := by
    calc 2 * (k + 1) * ∑ s ∈ Finset.Icc 1 (T n), rebalanceStepCost L s
        ≤ 2 * (k + 1) * (150000 * L * T n) := Nat.mul_le_mul_left _ hsum
      _ = 300000 * (k + 1) * (L * T n) := by ring
  have hL_mul : L * T n ≤ (T n + 1) * (Nat.log 2 (T n + 2) + 1) := by
    calc L * T n ≤ (Nat.log 2 (T n + 2) + 1) * (T n + 1) :=
          Nat.mul_le_mul hL_le (Nat.le_succ _)
      _ = (T n + 1) * (Nat.log 2 (T n + 2) + 1) := Nat.mul_comm _ _
  have hT_le : T n ≤ (T n + 1) * (Nat.log 2 (T n + 2) + 1) :=
    (Nat.le_succ (T n)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hC1 : 2 ≤ C := le_max_left _ _
  have hC2 : stepFixedCost k State + 300000 * (k + 1) * 2 ≤ C := le_max_right _ _
  have hfin : ∀ (A B C' M t0 lt0 S : ℕ),
      S ≤ B * lt0 → t0 ≤ M → lt0 ≤ M → 2 ≤ C' → A + B * 2 ≤ C' →
      n + 2 + t0 * A + S ≤ C' * (n + M) + C' := by
    intro A B C' M t0 lt0 S hS ht0 hlt0 h2 hAB
    have hn : n ≤ C' * n := Nat.le_mul_of_pos_left n (by omega)
    have hA : t0 * A ≤ A * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left A ht0
    have hB : B * lt0 ≤ B * M := Nat.mul_le_mul_left B hlt0
    have hM : (A + B) * M ≤ C' * M := Nat.mul_le_mul_right M (by omega)
    calc n + 2 + t0 * A + S
        ≤ n + 2 + t0 * A + B * lt0 := Nat.add_le_add_left hS _
      _ ≤ n + C' + A * M + B * M := by omega
      _ = n + C' + (A + B) * M := by ring
      _ ≤ C' * n + C' + C' * M := by omega
      _ = C' * (n + M) + C' := by ring
  exact hfin (stepFixedCost k State) (300000 * (k + 1)) C
    ((T n + 1) * (Nat.log 2 (T n + 2) + 1)) (T n) (L * T n)
    (2 * (k + 1) * ∑ s ∈ Finset.Icc 1 (T n), rebalanceStepCost L s)
    hmul hT_le hL_mul hC1 hC2

/-- A Boolean function computable within time `t n` on encoded inputs of length `n` is the preimage
of a language whose `n`-th slice has Boolean circuit complexity
`O(n + (t n + 1) * (Nat.log 2 (t n + 2) + 1))`. -/
theorem exists_complexity_slice_le_mul_log_of_computableInTime {α : Type*} {enc : α ↪ List Bool}
    {f : α → Bool} {t s : ℕ → ℕ}
    (hf : ComputableInTimeAndSpace f enc encBool
      (fun a => t (enc a).length) (fun a => s (enc a).length)) :
    ∃ (L : Language Bool) (C : ℕ), (∀ a, f a = true ↔ enc a ∈ L) ∧
      ∀ n, complexity interpretation (single (L.slice n)) ≤
        C * (n + (t n + 1) * (Nat.log 2 (t n + 2) + 1)) + C := by
  obtain ⟨k, State, hfin, tm, htm⟩ := hf
  classical
  obtain ⟨C, hC⟩ := pippengerFischer_complexity_slice_acceptedWithin_le tm
  refine ⟨acceptedWithin tm t, C, fun a => ?_, hC t⟩
  rw [mem_acceptedWithin_iff, ((htm a).runFrom_of_le le_rfl).2, encBool_apply]
  simp [OutView.ofList]

/-- **Cook–Levin / Pippenger–Fischer Theorem for `DTIME`.**
Every language in `DTIME encBits t` has Boolean circuits of size
`O(n + (t n + 1) * (Nat.log 2 (t n + 2) + 1))`. -/
theorem DTIME_subset_SIZEO_mul_log (t : ℕ → ℕ) :
    Cslib.Complexity.DTIME encBits t ⊆
      SIZEO (fun n => n + (t n + 1) * (Nat.log 2 (t n + 2) + 1)) := by
  rintro A ⟨c₁, c₂, s, hA⟩
  obtain ⟨f, hf, hfA⟩ := decidableInTimeAndSpace_iff.mp hA
  obtain ⟨L, C, hL, hC⟩ :=
    exists_complexity_slice_le_mul_log_of_computableInTime (t := fun n => c₁ * t n + c₂) hf
  have hAL : A = L := Set.ext fun x => (hfA x).trans (hL x)
  rw [hAL]
  let K := (c₁ + c₂ + 2) * (Nat.log 2 (c₁ + c₂ + 2) + 2)
  refine ⟨C * K + C, Eventually.of_forall fun n => (hC n).trans ?_⟩
  have h1 : c₁ * t n + c₂ + 1 ≤ (c₁ + c₂ + 2) * (t n + 1) := by nlinarith
  have h2 : c₁ * t n + c₂ + 2 ≤ (c₁ + c₂ + 2) * (t n + 2) := by nlinarith
  have hlog : Nat.log 2 (c₁ * t n + c₂ + 2) + 1 ≤
      (Nat.log 2 (c₁ + c₂ + 2) + 2) * (Nat.log 2 (t n + 2) + 1) := by
    have hlog1 : Nat.log 2 (c₁ * t n + c₂ + 2) ≤
        Nat.log 2 ((c₁ + c₂ + 2) * (t n + 2)) := Nat.log_mono_right h2
    have hlog2 : Nat.log 2 ((c₁ + c₂ + 2) * (t n + 2)) ≤
        Nat.log 2 (c₁ + c₂ + 2) + Nat.log 2 (t n + 2) + 1 := by
      have ha : c₁ + c₂ + 2 < 2 ^ (Nat.log 2 (c₁ + c₂ + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have hb : t n + 2 < 2 ^ (Nat.log 2 (t n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have hprod : (c₁ + c₂ + 2) * (t n + 2) <
          2 ^ (Nat.log 2 (c₁ + c₂ + 2) + Nat.log 2 (t n + 2) + 2) := by
        calc (c₁ + c₂ + 2) * (t n + 2)
            < 2 ^ (Nat.log 2 (c₁ + c₂ + 2) + 1) * 2 ^ (Nat.log 2 (t n + 2) + 1) :=
              Nat.mul_lt_mul'' ha hb
          _ = 2 ^ (Nat.log 2 (c₁ + c₂ + 2) + Nat.log 2 (t n + 2) + 2) := by
              rw [← pow_add]; congr 1; omega
      have := Nat.log_lt_of_lt_pow (by positivity) hprod
      omega
    have : 1 ≤ Nat.log 2 (t n + 2) + 1 := Nat.succ_pos _
    nlinarith
  have hprod : (c₁ * t n + c₂ + 1) * (Nat.log 2 (c₁ * t n + c₂ + 2) + 1) ≤
      K * ((t n + 1) * (Nat.log 2 (t n + 2) + 1)) := by
    calc (c₁ * t n + c₂ + 1) * (Nat.log 2 (c₁ * t n + c₂ + 2) + 1)
        ≤ ((c₁ + c₂ + 2) * (t n + 1)) *
          ((Nat.log 2 (c₁ + c₂ + 2) + 2) * (Nat.log 2 (t n + 2) + 1)) :=
          Nat.mul_le_mul h1 hlog
      _ = K * ((t n + 1) * (Nat.log 2 (t n + 2) + 1)) := by dsimp [K]; ring
  have hK1 : 1 ≤ K := Nat.mul_pos (by omega) (by omega)
  have hn : n ≤ K * n := Nat.le_mul_of_pos_left n hK1
  have hsum : n + (c₁ * t n + c₂ + 1) * (Nat.log 2 (c₁ * t n + c₂ + 2) + 1) ≤
      K * (n + (t n + 1) * (Nat.log 2 (t n + 2) + 1)) :=
    (Nat.add_le_add hn hprod).trans_eq (Nat.mul_add K n _).symm
  calc C * (n + (c₁ * t n + c₂ + 1) * (Nat.log 2 (c₁ * t n + c₂ + 2) + 1)) + C
      ≤ C * (K * (n + (t n + 1) * (Nat.log 2 (t n + 2) + 1))) + C :=
        Nat.add_le_add_right (Nat.mul_le_mul_left C hsum) C
    _ = C * K * (n + (t n + 1) * (Nat.log 2 (t n + 2) + 1)) + C := by ring
    _ ≤ (C * K + C) * (n + (t n + 1) * (Nat.log 2 (t n + 2) + 1)) + (C * K + C) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_left _ _)

/-- Specialization of Pippenger–Fischer when `n ≤ t n`: `DTIME[t]` has circuits of size
`O((t n + 1) * (Nat.log 2 (t n + 2) + 1))`. -/
theorem DTIME_subset_SIZEO_mul_log_of_le {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    Cslib.Complexity.DTIME encBits t ⊆
      SIZEO (fun n => (t n + 1) * (Nat.log 2 (t n + 2) + 1)) :=
  (DTIME_subset_SIZEO_mul_log t).trans
    (SIZEO_mono_of_le_mul_add (C := 2) (Eventually.of_forall fun n => by
      have := ht n
      have h1 : t n ≤ (t n + 1) * (Nat.log 2 (t n + 2) + 1) :=
        (Nat.le_succ (t n)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      omega))

end CslibFrontier.Circuits.Boolean
