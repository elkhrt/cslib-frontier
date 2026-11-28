module

public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Classes.Category.Basic
public import CslibFrontier.Computability.Complexity.Classes.SymmetricAlternation

import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Languages.Probabilistic.Iteration
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Oracle Function Classes `FP^NP`, `FZPP^NP`, and Resource-Bounded Category in `E^NP`

Single-valued oracle function classes `FP^A`, `FP^NP`, `FZPP^A`, and `FZPP^NP`, the wire-counted
oracle circuit size `oracleCircuitSize` and exponential `NP`-oracle circuit lower-bound predicate
`ENPRequiresExpNPOracleCircuits`, and the result-class identity `R(FP^NP) = E^NP`. Every proof in
this module uses only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `CslibFrontier.Computability.Complexity.FPWithOracle`,
  `CslibFrontier.Computability.Complexity.FPNP`: deterministic polynomial-time oracle functions
  `FP^A` and `FP^NP`.
* `CslibFrontier.Computability.Complexity.ComputesWithZeroError`,
  `CslibFrontier.Computability.Complexity.FZPPWithOracle`,
  `CslibFrontier.Computability.Complexity.FZPPNP`: single-valued zero-error randomized
  polynomial-time oracle functions `FZPP^A` and `FZPP^NP`.
* `CslibFrontier.Computability.Complexity.oracleCircuitSize`: wire-weighted size of a Boolean
  oracle circuit (`C.size + C.program.cost OracleOp.queryArity`).
* `CslibFrontier.Computability.Complexity.RequiresExpOracleCircuits`,
  `CslibFrontier.Computability.Complexity.ENPRequiresExpNPOracleCircuits`: exponential oracle
  circuit lower-bound predicate for `E^NP`.

## Main results

* `CslibFrontier.Computability.Complexity.FP_subset_FPNP`,
  `CslibFrontier.Computability.Complexity.FPWithOracle_subset_FZPPWithOracle`,
  `CslibFrontier.Computability.Complexity.FPNP_subset_FZPPNP`: basic class inclusions.
* `CslibFrontier.Computability.Complexity.diagConstructor_mem_FPNP`: `FP^NP` is closed under
  `diagConstructor`.
* `CslibFrontier.Computability.Complexity.resultClass_FPWithOracle`: `R(FP^A) = E^A`.
* `CslibFrontier.Computability.Complexity.resultClass_FPNP`: `R(FP^NP) = E^NP`.
* `CslibFrontier.Computability.Complexity.not_requiresExpOracleCircuits_of_mem_PPoly`: languages in
  `P/poly` do not require exponential oracle circuits.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Complexity.Measure
  Cslib.Complexity.Ladner Cslib.Probability Turing Turing.MultiTapeMachine Turing.MultiTapeTM
  Turing.MultiTapePTM Turing.MultiTapePTM.Internal.Oracle Filter

/-! ### Deterministic and zero-error randomized oracle function classes -/

/-- The class `FP^A` of functions `{0,1}* → {0,1}*` computable in deterministic polynomial time
with oracle `A`. -/
def FPWithOracle (A : Set (List Bool)) : Set (List Bool → List Bool) :=
  {f | ComputableInPolyTimeWithOracle A f encBits encBits}

theorem mem_FPWithOracle_iff {A : Set (List Bool)} {f : List Bool → List Bool} :
    f ∈ FPWithOracle A ↔ ComputableInPolyTimeWithOracle A f encBits encBits :=
  Iff.rfl

/-- The class `FP^NP = ⋃_{A ∈ NP} FP^A` of functions computable in polynomial time with an `NP`
oracle. -/
def FPNP : Set (List Bool → List Bool) :=
  ⋃ A ∈ NP encBits, FPWithOracle A

theorem mem_FPNP_iff {f : List Bool → List Bool} :
    f ∈ FPNP ↔ ∃ A ∈ NP encBits, f ∈ FPWithOracle A := by
  simp only [FPNP, Set.mem_iUnion, exists_prop]

/-- Every polynomial-time function is in `FP^A`. -/
theorem FP_subset_FPWithOracle (A : Set (List Bool)) : FP ⊆ FPWithOracle A := fun _ hf =>
  (mem_FP_iff.mp hf).computableInPolyTimeWithOracle A

/-- Every polynomial-time function is in `FP^NP`. -/
theorem FP_subset_FPNP : FP ⊆ FPNP := fun _ hf =>
  mem_FPNP_iff.mpr ⟨∅, P_subset_NP empty_mem_P, FP_subset_FPWithOracle ∅ hf⟩

/-- If `f ∈ FP^A`, then `diagConstructor f n₀ ∈ FP^A`. -/
theorem diagConstructor_mem_FPWithOracle {A : Set (List Bool)} {f : List Bool → List Bool}
    (hf : f ∈ FPWithOracle A) (n₀ : ℕ) :
    diagConstructor f n₀ ∈ FPWithOracle A := by
  have hcomp : ComputableInPolyTimeWithOracle A
      (fun x : List Bool =>
        let n := padLevel x.length
        let pad := List.replicate (2 ^ n - x.length - 1) false
        let tt :=
          if n < n₀ then List.replicate (2 ^ n) false
          else (f (List.replicate (2 ^ n) false) ++ List.replicate (2 ^ n) false).take (2 ^ n)
        x ++ pad ++ tt) encBits encBits :=
    (hf.preprocess computableInPolyTime_diagQuery).map_with
      (g := fun x y =>
        let n := padLevel x.length
        let pad := List.replicate (2 ^ n - x.length - 1) false
        let tt :=
          if n < n₀ then List.replicate (2 ^ n) false
          else (y ++ List.replicate (2 ^ n) false).take (2 ^ n)
        x ++ pad ++ tt)
      (computableInPolyTime_diagPost n₀)
  have heq : diagConstructor f n₀ =
      fun x : List Bool =>
        let n := padLevel x.length
        let pad := List.replicate (2 ^ n - x.length - 1) false
        let tt :=
          if n < n₀ then List.replicate (2 ^ n) false
          else (f (List.replicate (2 ^ n) false) ++ List.replicate (2 ^ n) false).take (2 ^ n)
        x ++ pad ++ tt :=
    funext (diagConstructor_eq f n₀)
  rw [mem_FPWithOracle_iff, heq]
  exact hcomp

/-- If `f ∈ FP^NP`, then `diagConstructor f n₀ ∈ FP^NP`. -/
theorem diagConstructor_mem_FPNP {f : List Bool → List Bool} (hf : f ∈ FPNP) (n₀ : ℕ) :
    diagConstructor f n₀ ∈ FPNP := by
  obtain ⟨A, hA, hfA⟩ := mem_FPNP_iff.mp hf
  exact mem_FPNP_iff.mpr ⟨A, hA, diagConstructor_mem_FPWithOracle hfA n₀⟩

/-- Zero-error single-valued randomized computation of a total function `f : {0,1}* → {0,1}*` with
randomness bound `p`: on every input `x`, any `some y` returned by `V (x, r)` equals `f x`, and
at least half of the random strings of length `p(|x|)` produce a `some` answer. -/
def ComputesWithZeroError (p : Polynomial ℕ) (V : List Bool × List Bool → Option (List Bool))
    (f : List Bool → List Bool) : Prop :=
  ∀ x : List Bool,
    (∀ r : Fin (p.eval x.length) → Bool, ∀ y : List Bool,
      V (x, List.ofFn r) = some y → y = f x) ∧
    2 ^ p.eval x.length ≤
      2 * (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
        (V (x, List.ofFn r)).isSome).card

/-- Single-valued `FZPP^A`: total functions computed with zero error in randomized polynomial time
relative to oracle `A`. -/
def FZPPWithOracle (A : Set (List Bool)) : Set (List Bool → List Bool) :=
  {f | ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Option (List Bool)),
    ComputableInPolyTimeWithOracle A V (encPair encBits encBits) (encOption encBits) ∧
      ComputesWithZeroError p V f}

theorem mem_FZPPWithOracle_iff {A : Set (List Bool)} {f : List Bool → List Bool} :
    f ∈ FZPPWithOracle A ↔
      ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Option (List Bool)),
        ComputableInPolyTimeWithOracle A V (encPair encBits encBits) (encOption encBits) ∧
          ComputesWithZeroError p V f :=
  Iff.rfl

/-- Single-valued `FZPP^NP = ⋃_{A ∈ NP} FZPP^A`. -/
def FZPPNP : Set (List Bool → List Bool) :=
  ⋃ A ∈ NP encBits, FZPPWithOracle A

theorem mem_FZPPNP_iff {f : List Bool → List Bool} :
    f ∈ FZPPNP ↔ ∃ A ∈ NP encBits, f ∈ FZPPWithOracle A := by
  simp only [FZPPNP, Set.mem_iUnion, exists_prop]

/-- Deterministic oracle functions are zero-error randomized oracle functions (`FP^A ⊆ FZPP^A`). -/
theorem FPWithOracle_subset_FZPPWithOracle (A : Set (List Bool)) :
    FPWithOracle A ⊆ FZPPWithOracle A := by
  intro f hf
  refine ⟨0, fun p => some (f p.1), ?_, fun x => ?_⟩
  · have hsome : ComputableInPolyTime (Option.some : List Bool → Option (List Bool))
        encBits (encOption encBits) := by fun_prop
    exact (hf.preprocess (.fst encBits encBits)).map hsome
  · refine ⟨fun _ y hy => Option.some_injective _ hy.symm, ?_⟩
    simp [Finset.filter_true_of_mem]

/-- `FP^NP ⊆ FZPP^NP`. -/
theorem FPNP_subset_FZPPNP : FPNP ⊆ FZPPNP := by
  intro f hf
  obtain ⟨A, hA, hfA⟩ := mem_FPNP_iff.mp hf
  exact mem_FZPPNP_iff.mpr ⟨A, hA, FPWithOracle_subset_FZPPWithOracle A hfA⟩

/-! ### Result class of `FP^NP`: `R(FP^NP) = E^NP` -/

/-- One capped oracle step for simulating an `FP^A` constructor up to target length `n + 1`. -/
private def oracleCappedStep (prog : List Bool → WordQueryComp Unit (List Bool)) (n : ℕ)
    (z : List Bool) : WordQueryComp Unit (List Bool) :=
  if n < z.length then pure z else (fun w => w.take (n + 1)) <$> prog z

private theorem interpret_oracleCappedStep (prog : List Bool → WordQueryComp Unit (List Bool))
    (n : ℕ) (z : List Bool) :
    OracleComp.interpret ProbOracleComp.query (oracleCappedStep prog n z) =
      if n < z.length then pure z else
        (fun w => w.take (n + 1)) <$> OracleComp.interpret ProbOracleComp.query (prog z) := by
  unfold oracleCappedStep
  split_ifs <;> simp [OracleComp.interpret_map]

private theorem interpret_id_oracleCappedStep (A : Set (List Bool))
    {δ : List Bool → List Bool} {prog : List Bool → WordQueryComp Unit (List Bool)}
    (hprog : ∀ z, OracleComp.interpret (m := Id) (languageOracle A) (prog z) = δ z)
    (n : ℕ) (z : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle A) (oracleCappedStep prog n z) =
      if n < z.length then z else (δ z).take (n + 1) := by
  unfold oracleCappedStep
  split_ifs
  · rfl
  · rw [OracleComp.interpret_map, hprog z]
    rfl

private theorem constructorResult_mem_EWithOracle_of_mem_FPWithOracle {A : Set (List Bool)}
    {δ : List Bool → List Bool} (hδA : δ ∈ FPWithOracle A) (hδ : IsConstructor δ) :
    constructorResult δ ∈ EWithOracle A encBits := by
  obtain ⟨prog, hcert, hprog⟩ := hδA
  let loopProg (n : ℕ) : WordQueryComp Unit Bool :=
    (fun z : List Bool => z.getD n false) <$>
      OracleComp.iterate (n + 1) (oracleCappedStep prog n) []
  have hstepPPT : IsOraclePPTOn (encPair encUnary encBits) encBits
      (fun pair : ℕ × List Bool =>
        OracleComp.interpret ProbOracleComp.query (oracleCappedStep prog pair.1 pair.2)) := by
    have heq : (fun pair : ℕ × List Bool =>
        OracleComp.interpret ProbOracleComp.query (oracleCappedStep prog pair.1 pair.2)) =
        fun pair => if pair.1 < pair.2.length then pure pair.2 else
          (fun w => w.take (pair.1 + 1)) <$>
            OracleComp.interpret ProbOracleComp.query (prog pair.2) := by
      funext pair; exact interpret_oracleCappedStep prog pair.1 pair.2
    rw [heq]
    refine IsOraclePPTOn.ite (by fun_prop)
      (ComputableInPolyTime.snd encUnary encBits).isOraclePPTOn ?_
    exact (hcert.preprocess (.snd encUnary encBits)).map_with (by fun_prop)
  have hloopPPT : IsOraclePPTOn encUnary encBool
      (fun n : ℕ => OracleComp.interpret ProbOracleComp.query (loopProg n)) := by
    have hiter := (IsOraclePPTOn.iterateWith_spec (input := encUnary) (stateEncoding := encBits)
      (initial := fun _ : ℕ => ([] : List Bool)) (count := fun n : ℕ => n + 1)
      (step := fun n z => OracleComp.interpret ProbOracleComp.query (oracleCappedStep prog n z))
      (by fun_prop) (by fun_prop) hstepPPT
      (fun n _ z => z.length ≤ n + 1) (fun _ => by simp)
      (fun n _ z _ hz next hnext => by
        rw [interpret_oracleCappedStep] at hnext
        split_ifs at hnext
        · rw [OracleComp.eq_of_mem_supportWith_pure hnext]; exact hz
        · obtain ⟨w, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
          exact List.length_take_le _ _)
      (size := fun n => n + 1)
      (PolyBounded.of_forall_le 1 1 fun n => by simp [encUnary_apply])
      (fun _ _ _ _ hz => by simpa only [encBits_apply] using hz)).1
    have hmap := hiter.map_with (f := fun n z => z.getD n false) (by fun_prop)
    simpa only [loopProg, OracleComp.interpret_map, OracleComp.interpret_iterate] using hmap
  let stepFn (n : ℕ) (z : List Bool) : List Bool := if n < z.length then z else (δ z).take (n + 1)
  have hiter_eq (n k : ℕ) :
      OracleComp.interpret (m := Id) (languageOracle A)
        (OracleComp.iterate k (oracleCappedStep prog n) []) = (stepFn n)^[k] [] := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [OracleComp.iterate_succ, OracleComp.interpret_bind, ih, Function.iterate_succ_apply']
      exact interpret_id_oracleCappedStep A hprog n _
  have hinv (n k : ℕ) :
      (stepFn n)^[k] [] = δ^[k] [] ∨
        (((stepFn n)^[k] []).length = n + 1 ∧
          ∃ m, (stepFn n)^[k] [] = (δ^[m] []).take (n + 1) ∧ n + 1 ≤ (δ^[m] []).length) := by
    have hlen_le (j : ℕ) : ((stepFn n)^[j] []).length ≤ n + 1 := by
      induction j with
      | zero => simp
      | succ j ihj =>
        rw [Function.iterate_succ_apply']; dsimp only [stepFn]
        split_ifs
        · exact ihj
        · exact List.length_take_le _ _
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with heq | ⟨hlen, m, htake, hm⟩
      · rw [heq]; dsimp only [stepFn]
        split_ifs with hgt
        · have hle := hlen_le k; rw [heq] at hle
          have heqlen : (δ^[k] []).length = n + 1 := by omega
          exact Or.inr ⟨heqlen, k, by rw [← heqlen, List.take_length], by omega⟩
        · by_cases hnext : n + 1 ≤ (δ (δ^[k] [])).length
          · refine Or.inr ⟨by rw [List.length_take, min_eq_left hnext], k + 1, ?_, ?_⟩
            · rw [Function.iterate_succ_apply']
            · rw [Function.iterate_succ_apply']; exact hnext
          · exact Or.inl (by rw [Function.iterate_succ_apply', List.take_of_length_le (by omega)])
      · have hstep_of_lt : ∀ z : List Bool, n < z.length → stepFn n z = z := fun z hz => by
          dsimp only [stepFn]; simp only [hz, ↓reduceIte]
        rw [hstep_of_lt _ (by omega)]
        exact Or.inr ⟨hlen, m, htake, hm⟩
  have hbit (n : ℕ) :
      OracleComp.interpret (m := Id) (languageOracle A) (loopProg n) =
        (δ^[n + 1] []).getD n false := by
    simp only [loopProg, OracleComp.interpret_map, hiter_eq]
    rcases hinv n (n + 1) with heq | ⟨_, m, htake, hm⟩
    · rw [heq]; rfl
    · change ((stepFn n)^[n + 1] []).getD n false = _
      rw [htake, List.getD_eq_getElem _ _ (by rw [List.length_take]; omega), List.getElem_take,
        ← List.getD_eq_getElem _ _ (by omega)]
      exact hδ.getD_iterate_eq [] (by omega)
        (lt_of_lt_of_le (Nat.lt_succ_self n) (hδ.le_length_iterate_nil (n + 1)))
  let M : Set ℕ := {n | (δ^[n + 1] []).getD n false = true}
  have hM : M ∈ PWithOracle A encUnary :=
    ⟨fun n => (δ^[n + 1] []).getD n false, ⟨loopProg, hloopPPT, hbit⟩, fun _ => Iff.rfl⟩
  obtain ⟨d, S, hstd⟩ := exists_computableInO_stdIndex_unary
  have hpre := preimage_mem_EWithOracle hM hstd
  have heq : stdIndex ⁻¹' M = constructorResult δ := by
    ext w
    exact (mem_constructorResult_iff_of_lt hδ
      (lt_of_lt_of_le (Nat.lt_succ_self _) (hδ.le_length_iterate_nil _))).symm
  rwa [heq] at hpre

/-- An `IsOracleExpTimeOn` program composed with `z ↦ stdWord z.length` becomes `IsOraclePPTOn`,
since `2 ^ (stdWord |z|).length ≤ |z| + 1`. -/
private theorem isOraclePPTOn_comp_stdWord_length {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool} {program : List Bool → WordOracleComp Operation β}
    (h : IsOracleExpTimeOn encBits output program) :
    IsOraclePPTOn encBits output (fun z : List Bool => program (stdWord z.length)) := by
  obtain ⟨hops, k, Control, hfinC, machine, c, d, hmachine⟩ := h
  let _ := Fintype.ofFinite Operation
  obtain ⟨cf, hcfgSize⟩ :=
    length_encFiniteConfig_le (k := k) (State := Control) (Oracle := Operation)
  let clock (z : List Bool) : ℕ :=
    c * capPow 2 (d * (stdWord z.length).length) ((z.length + 1) ^ d)
  have hclock_eq (z : List Bool) : clock z = c * 2 ^ (d * (stdWord z.length).length) := by
    have hpow : 2 ^ (d * (stdWord z.length).length) ≤ (z.length + 1) ^ d := by
      rw [mul_comm d, pow_mul]
      exact Nat.pow_le_pow_left (two_pow_length_stdWord_le z.length) d
    simp only [clock, capPow, min_eq_left hpow]
  have hclockPoly : ComputableInPolyTime clock encBits encUnary := by
    unfold clock
    fun_prop
  have hclockPB : PolyBounded (fun z : List Bool => (encBits z).length) clock := by
    simpa only [encUnary_apply, List.length_replicate] using hclockPoly.polyBounded_length
  have hstart : ComputableInPolyTime
      (fun z : List Bool =>
        FiniteConfig.init (k := k) (Oracle := Operation) machine.initial (stdWord z.length))
      encBits encFiniteConfig := by fun_prop
  have hwordLen : PolyBounded (fun z : List Bool => (encBits z).length)
      (fun z : List Bool => (stdWord z.length).length) :=
    (show ComputableInPolyTime (fun z : List Bool => stdWord z.length) encBits encBits by
      fun_prop).polyBounded_length
  let step (z : List Bool) (cfg : FiniteConfig k Bool Control Operation) :
      WordOracleComp Operation (FiniteConfig k Bool Control Operation) :=
    machine.finiteStep (fun choices => choices <$> ProbOracleComp.sample (ProbComp.uniform Bool))
      (fun op query => List.take (clock z) <$> ProbOracleComp.query (op, query)) cfg
  have hstep : IsTidyOraclePPTOn (encPair encBits encFiniteConfig) encFiniteConfig
      (fun pair => step pair.1 pair.2) :=
    (IsTidyOraclePPTOn.finiteStep machine).preprocess
      (prepare := fun pair : List Bool × FiniteConfig k Bool Control Operation =>
        (clock pair.1, pair.2)) (by fun_prop)
  have hloop := (IsTidyOraclePPTOn.iterateWith_spec hclockPoly hstart hstep
    (fun z i cfg => FiniteConfig.SpaceBound (stdWord z.length).length i (clock z) cfg)
    (fun z => FiniteConfig.spaceBound_init _ _ _)
    (by
      intro z i cfg _ hcfg next hnext
      cases hstate : cfg.tapes.state <;>
        simp only [step, MultiTapeMachine.finiteStep, hstate] at hnext
      · exact (OracleComp.eq_of_mem_supportWith_pure hnext) ▸
          hcfg.mono le_rfl (Nat.le_succ i) le_rfl
      obtain ⟨action, _, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
      cases action with
      | step action symbol move =>
        exact (OracleComp.eq_of_mem_supportWith_pure hnext) ▸ hcfg.step action symbol move
      | query channel control =>
        obtain ⟨answer, hanswer, hnext⟩ := OracleComp.mem_supportWith_bind_iff.mp hnext
        obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hanswer
        exact (OracleComp.eq_of_mem_supportWith_pure hnext) ▸
          hcfg.receive channel control _ (List.length_take_le _ _))
    (size := fun z => cf * ((stdWord z.length).length + clock z + clock z + 1))
    ((PolyBounded.const cf).mul
      (((hwordLen.add hclockPB).add hclockPB).add (.const 1)))
    (fun z i cfg hi hcfg => (hcfgSize _ _ _ cfg hcfg).trans
      (Nat.mul_le_mul_left cf (by lia)))).1
  have htidy : IsTidyOraclePPTOn encBits encBits
      (fun z : List Bool => output <$> program (stdWord z.length)) := by
    refine (hloop.map (by fun_prop : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool Control Operation => cfg.tapes.output)
      encFiniteConfig encBits)).congr fun z State oracle s => ?_
    have hm := hmachine (stdWord z.length) State oracle s
    simp only [encBits_apply, ← hclock_eq z] at hm
    rw [hm, ← finiteRunFrom_take_runOracle]
    rfl
  exact (IsTidyOraclePPTOn.iff_encoded.mpr htidy).isOraclePPTOn

private theorem mem_resultClass_FPWithOracle_of_mem_EWithOracle {A L : Set (List Bool)}
    (hL : L ∈ EWithOracle A encBits) :
    L ∈ resultClass (FPWithOracle A) := by
  obtain ⟨f, ⟨prog, hcert, hprog⟩, hfL⟩ := hL
  have hcomp : ComputableInPolyTimeWithOracle A (fun z : List Bool => f (stdWord z.length))
      encBits encBool :=
    ⟨fun z => prog (stdWord z.length), isOraclePPTOn_comp_stdWord_length hcert,
      fun z => hprog (stdWord z.length)⟩
  let δ : List Bool → List Bool := fun z => z ++ [f (stdWord z.length)]
  have hδA : δ ∈ FPWithOracle A :=
    hcomp.map_with (g := fun z b => z ++ [b])
      (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst _ _)
        ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) fun b => [b]).comp
          (ComputableInPolyTime.snd _ _)))
  have hδc : IsConstructor δ := isConstructor_iff.mpr fun z => ⟨List.prefix_append _ _, by simp [δ]⟩
  have hres : constructorResult δ = L := by
    refine (constructorResult_unique hδc fun n => ?_).symm
    have hlen (k : ℕ) : (δ^[k] []).length = k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply']; simp [δ, ih]
    have hbits (k : ℕ) : ∀ j (hj : j < (δ^[k] []).length),
        (δ^[k] [])[j] = true ↔ stdWord j ∈ L := by
      induction k with
      | zero => intro j hj; simp at hj
      | succ k ih =>
        intro j hj
        have hlenk := hlen k
        have hstep : δ^[k + 1] [] = δ^[k] [] ++ [f (stdWord k)] := by
          rw [Function.iterate_succ_apply']
          change δ^[k] [] ++ [f (stdWord (δ^[k] []).length)] = _
          rw [hlenk]
        simp only [hstep] at hj ⊢
        by_cases hjk : j < k
        · rw [List.getElem_append_left (by omega)]
          exact ih j (by omega)
        · have hjeq : j = k := by simp [hlenk] at hj; omega
          subst hjeq
          rw [List.getElem_append_right (by omega)]
          simpa only [hlenk, Nat.sub_self, List.getElem_singleton] using (hfL (stdWord j)).symm
    rw [mem_cylinder_iff]
    exact charPrefix_eq_iff.mpr (hbits n)
  exact mem_resultClass_iff.mpr ⟨δ, hδA, hδc, hres⟩

/-- **`R(FP^A) = E^A`**: for any oracle language `A`, the result class of `FP^A` constructors
equals `E^A`. -/
theorem resultClass_FPWithOracle (A : Set (List Bool)) :
    resultClass (FPWithOracle A) = EWithOracle A encBits := by
  ext L
  rw [mem_resultClass_iff]
  refine ⟨?_, fun hL => mem_resultClass_iff.mp (mem_resultClass_FPWithOracle_of_mem_EWithOracle hL)⟩
  rintro ⟨δ, hδA, hδ, rfl⟩
  exact constructorResult_mem_EWithOracle_of_mem_FPWithOracle hδA hδ

/-- **`R(FP^NP) = E^NP`**: the result class of polynomial-time `NP`-oracle constructors equals
exponential time with an `NP` oracle. -/
theorem resultClass_FPNP : resultClass FPNP = ENP encBits := by
  ext L
  simp only [mem_resultClass_iff, mem_FPNP_iff, mem_ENP]
  constructor
  · rintro ⟨δ, ⟨A, hA, hδA⟩, hδ, rfl⟩
    exact ⟨A, hA, (resultClass_FPWithOracle A) ▸ mem_resultClass_iff.mpr ⟨δ, hδA, hδ, rfl⟩⟩
  · rintro ⟨A, hA, hLA⟩
    rw [← resultClass_FPWithOracle A, mem_resultClass_iff] at hLA
    obtain ⟨δ, hδA, hδ, rfl⟩ := hLA
    exact ⟨δ, ⟨A, hA, hδA⟩, hδ, rfl⟩

/-! ### Wire-counted oracle circuit size and exponential `NP`-oracle circuit hardness -/

/-- Wire-weighted size of a Boolean oracle circuit: number of gates plus the sum of query arities
of all oracle gates. Bounding `oracleCircuitSize C ≤ s` bounds both `C.size ≤ s` and
`C.FanInAtMost s` (preventing a single constant-gate-count oracle gate of huge arity from
hardwiring a truth table). -/
def oracleCircuitSize {n m : ℕ} (C : Circuit oracleSignature n m) : ℕ :=
  C.size + C.program.cost OracleOp.queryArity

/-- Gate count is at most the wire-weighted oracle circuit size. -/
theorem size_le_oracleCircuitSize {n m : ℕ} (C : Circuit oracleSignature n m) :
    C.size ≤ oracleCircuitSize C :=
  Nat.le_add_right _ _

/-- A De Morgan circuit embedded into the oracle basis has `oracleCircuitSize = size`. -/
@[simp]
theorem oracleCircuitSize_mapOp_toOracle {n m : ℕ} (C : Circuit signature n m) :
    oracleCircuitSize (C.mapOp toOracle) = C.size := by
  have hzero : (C.program.mapOp toOracle).cost OracleOp.queryArity = 0 := by
    rw [Program.cost_mapOp]
    exact (C.program.cost_const 0).trans (Nat.zero_mul _)
  change C.size + (C.program.mapOp toOracle).cost OracleOp.queryArity = C.size
  rw [hzero, add_zero]

/-- A pure wiring circuit has zero wire-weighted oracle circuit size. -/
@[simp]
theorem oracleCircuitSize_wiring {n m : ℕ} (select : Fin m → Fin n) :
    oracleCircuitSize (Circuit.wiring oracleSignature select) = 0 := by
  simp [oracleCircuitSize, Program.cost_eq_sum]

/-- If `oracleCircuitSize C ≤ s`, every oracle gate has arity at most `s`. -/
theorem fanInAtMost_of_oracleCircuitSize_le {n m : ℕ} {C : Circuit oracleSignature n m} {s : ℕ}
    (hs : 2 ≤ s) (h : oracleCircuitSize C ≤ s) :
    C.FanInAtMost s := by
  have hcost : C.program.cost OracleOp.queryArity ≤ s := (Nat.le_add_left _ _).trans h
  rw [Program.cost_eq_sum] at hcost
  refine Program.fanInAtMost_iff.mpr fun k => ?_
  have hle : OracleOp.queryArity (C.program.lines k).op ≤ s :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hcost
  cases hop : (C.program.lines k).op with
  | base op =>
    change signature.Arity op ≤ s
    cases op <;> simp <;> omega
  | query q =>
    rw [hop] at hle
    exact hle

/-- A language `L` requires `2^{Ω(n)}`-size `A`-oracle circuits: there exists `ε > 0` such that
for all sufficiently large `n`, every `A`-oracle circuit computing `L.slice n` has wire-weighted
size strictly greater than `2^{ε * n}`. -/
def RequiresExpOracleCircuits (A L : Language Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ C : Circuit oracleSignature n 1,
      C.Computes (oracleInterpretation A) (single (L.slice n)) →
        (2 : ℝ) ^ (ε * n) < (oracleCircuitSize C : ℝ)

/-- The derandomization hypothesis: `E^NP` requires `2^{Ω(n)}`-size `NP`-oracle (`SAT`-oracle)
circuits. -/
def ENPRequiresExpNPOracleCircuits : Prop :=
  ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
    RequiresExpOracleCircuits (encCNF '' SAT) L

/-- No language in `P/poly` requires exponential `A`-oracle circuits (for any oracle `A`). -/
theorem not_requiresExpOracleCircuits_of_mem_PPoly {A L : Language Bool} (hL : L ∈ PPoly) :
    ¬ RequiresExpOracleCircuits A L := by
  rintro ⟨ε, hε, hev⟩
  obtain ⟨C, p, hp, hC⟩ := mem_PPoly_iff_exists_circuits.mp hL
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp hp
  obtain ⟨k, hkpos, hk⟩ := Real.exists_nat_pos_inv_lt hε
  have hke : (1 : ℝ) / k ≤ ε := by simpa only [one_div] using hk.le
  have hpow : ∀ᶠ m : ℕ in atTop, c * (k * m + 1) ^ d < 2 ^ m :=
    Cslib.PolynomiallyBounded.eventually_lt_two_pow (f := fun m => c * (k * m + 1) ^ d)
      (by fun_prop)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hpow
  set m := max N₁ N₂
  set n := k * m
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (Nat.le_mul_of_pos_left m hkpos)
  have hbound := hN₁ n hnN₁ ((C n).mapOp toOracle) (hC n).2.mapOp
  rw [oracleCircuitSize_mapOp_toOracle] at hbound
  have hsize : ((C n).size : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
    have hnat : (C n).size < 2 ^ m := ((hC n).1.trans (hcd n)).trans_lt (hN₂ m (le_max_right N₁ N₂))
    exact_mod_cast hnat.le
  have hexp : (m : ℝ) ≤ ε * n := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
    calc (m : ℝ) = (1 / (k : ℝ)) * ((k : ℝ) * m) := by field_simp [hk0]
      _ ≤ ε * ((k : ℝ) * m) := mul_le_mul_of_nonneg_right hke (by positivity)
      _ = ε * (n : ℝ) := by simp [n]
  have hle : (2 : ℝ) ^ (m : ℝ) ≤ (2 : ℝ) ^ (ε * n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  linarith

end CslibFrontier.Computability.Complexity
