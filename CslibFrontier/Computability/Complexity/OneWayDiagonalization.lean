module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import CslibFrontier.Computability.Complexity.DistributionalLearning
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Computational.GeneratorReindex
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.Normalize
import CslibFrontier.Crypto.Computational.OneWay.Weak
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.BernoulliInequality
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.BitString.List.All
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinitely-often weak-to-strong one-way function amplification and PPT diagonalization

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
Yao's hardness amplification for infinitely-often weak one-way functions together with a countable
diagonalization principle for uniform strict-PPT inverters.

## Main definitions

* `CslibFrontier.Computability.Complexity.InfinitelyOftenWeakOneWayAt`: infinitely-often `(1 /
  q(n))`-weak one-way
  function on an infinite set of input lengths.

## Main results

* `CslibFrontier.Computability.Complexity.InfinitelyOftenWeakOneWayAt.exists_ioOneWay`: every
  infinitely-often weak
  one-way function yields an infinitely-often strong one-way function (`InfinitelyOftenOneWay`).
* `CslibFrontier.Computability.Complexity.exists_allSched_inverter_of_not_ioOWF`: assuming no
  infinitely-often
  one-way function exists, every polynomial-time function admits a single uniform strict-PPT
  inverter succeeding with probability at least `1 - 1 / q(sched k)` for all sufficiently large `k`
  along any strictly monotone schedule `sched`.

-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto Cslib.Probability Filter
  Turing Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### Part 1: Countable enumeration of uniform strict-PPT inverters and diagonalization -/

private def mapPTM {k m : ℕ} {State : Type} (e : State ≃ Fin m)
    (machine : MultiTapePTM k Bool State) : MultiTapePTM k Bool (Fin m) where
  initial := e machine.initial
  tr st sym work ans bit :=
    MultiTapeMachine.Action.mapState e (machine.tr (e.symm st) sym work ans bit)

private theorem runFrom_mapPTM {k m : ℕ} {State : Type} (e : State ≃ Fin m)
    (machine : MultiTapePTM k Bool State) (coin : ProbComp Bool) (fuel : ℕ)
    {input : List Bool} (cfg : MultiTapeMachine.Config k Bool State Empty input) :
    (mapPTM e machine).runFrom coin Empty.elim fuel (cfg.mapState e) =
      machine.runFrom coin Empty.elim fuel cfg := by
  induction fuel generalizing cfg with
  | zero => simp [MultiTapePTM.runFrom_zero]
  | succ fuel ih =>
    rw [MultiTapePTM.runFrom_succ, MultiTapePTM.runFrom_succ]
    cases hs : cfg.tapes.state with
    | none => simp [hs]
    | some st =>
      simp only [MultiTapeMachine.Config.mapState_tapes_state, hs, Option.map_some]
      congr 1 with bit : 1
      have hsym : (cfg.mapState e).tapes.inputSymbol = cfg.tapes.inputSymbol := rfl
      have hwork : (cfg.mapState e).tapes.workTapeSymbols = cfg.tapes.workTapeSymbols := rfl
      have hans : (cfg.mapState e).answerSymbols = cfg.answerSymbols := rfl
      simp only [mapPTM, e.symm_apply_apply, hsym, hwork, hans]
      cases htr : machine.tr st cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols
          cfg.answerSymbols bit with
      | step action symbol move =>
        simp only [MultiTapeMachine.Action.mapState, MultiTapeMachine.Config.mapState_step]
        exact ih _
      | query op _ => exact op.elim

private theorem runClosed_mapPTM {k m : ℕ} {State : Type} (e : State ≃ Fin m)
    (machine : MultiTapePTM k Bool State) (fuel : ℕ) (input : List Bool) :
    (mapPTM e machine).runClosed fuel input = machine.runClosed fuel input :=
  runFrom_mapPTM e machine (ProbComp.uniform Bool) fuel (machine.initialConfig input)

private def signTypeToFin3 : SignType → Fin 3
  | .zero => 0
  | .pos => 1
  | .neg => 2

private theorem signTypeToFin3_injective : Function.Injective signTypeToFin3 := by
  intro a b h
  cases a <;> cases b <;> simp [signTypeToFin3] at h ⊢

private theorem countable_turingAction (k m : ℕ) : Countable (Turing.Action k Bool (Fin m)) := by
  have : Countable SignType := signTypeToFin3_injective.countable
  have hinj : Function.Injective
      (fun a : Turing.Action k Bool (Fin m) => (a.inputTape, a.workTapes, a.output, a.state)) := by
    intro a b h
    cases a; cases b
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  exact hinj.countable

private theorem countable_multiTapePTM (k m : ℕ) : Countable (MultiTapePTM k Bool (Fin m)) := by
  have : Countable (Turing.Action k Bool (Fin m)) := countable_turingAction k m
  have : Countable (MultiTapeMachine.Action k Bool (Fin m) Empty) :=
    MultiTapeMachine.Action.emptyOracleEquiv.injective.countable
  have hinj : Function.Injective
      (fun M : MultiTapePTM k Bool (Fin m) =>
        (M.initial, fun st sym work bit => Id.run (M.tr st sym work Empty.elim bit))) := by
    intro M₁ M₂ h
    rcases M₁ with ⟨init₁, tr₁⟩
    rcases M₂ with ⟨init₂, tr₂⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, htr⟩
    congr 1
    funext st sym work ans bit
    have hans : ans = Empty.elim := funext fun e => e.elim
    subst hans
    exact congrFun (congrFun (congrFun (congrFun htr st) sym) work) bit
  exact hinj.countable

private abbrev PTMCode := Σ k m : ℕ, MultiTapePTM k Bool (Fin m) × ℕ × ℕ

private theorem countable_ptmCode : Countable PTMCode := by
  have (k m : ℕ) : Countable (MultiTapePTM k Bool (Fin m)) := countable_multiTapePTM k m
  infer_instance

private theorem nonempty_ptmCode : Nonempty PTMCode :=
  ⟨⟨0, 1, ⟨0, fun _ _ _ _ _ =>
    .step ⟨0, Fin.elim0, none, none⟩ Empty.elim Empty.elim⟩, 0, 0⟩⟩

private noncomputable def enumPTM : ℕ → PTMCode :=
  Classical.choose (@exists_surjective_nat PTMCode nonempty_ptmCode countable_ptmCode)

private theorem surjective_enumPTM : Function.Surjective enumPTM :=
  Classical.choose_spec (@exists_surjective_nat PTMCode nonempty_ptmCode countable_ptmCode)

private noncomputable def runCode (code : PTMCode) : Inverter :=
  fun n y =>
    let inp := encPair encUnary encBits (n, y)
    code.2.2.1.runClosed (code.2.2.2.1 * (inp.length + 1) ^ code.2.2.2.2) inp

private theorem isPPT_runCode (code : PTMCode) : IsPPT encBits (runCode code) := by
  refine IsPPTOn.isPPT ⟨code.1, Fin code.2.1, inferInstance, code.2.2.1,
    code.2.2.2.1, code.2.2.2.2, fun p => ?_⟩
  have henc : (⇑encBits : List Bool → List Bool) = id := funext encBits_apply
  simp only [runCode, henc, PMF.map_id]

private theorem exists_enumPTM_of_isPPT {A : Inverter} (hA : IsPPT encBits A) :
    ∃ i : ℕ, ∀ n y, ProbComp.eval (A n y) = ProbComp.eval (runCode (enumPTM i) n y) := by
  obtain ⟨k, State, hFin, machine, c, d, hlaw⟩ := hA.on
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin State
  let code : PTMCode := ⟨k, m, mapPTM e machine, c, d⟩
  obtain ⟨i, hi⟩ := surjective_enumPTM code
  refine ⟨i, fun n y => ?_⟩
  rw [hi]
  have h1 := hlaw (n, y)
  have henc : (⇑encBits : List Bool → List Bool) = id := funext encBits_apply
  rw [henc, PMF.map_id] at h1
  rw [h1]
  simp only [runCode, code]
  rw [runClosed_mapPTM]

private noncomputable def combineTwo (f : List Bool → List Bool) (A B : Inverter) : Inverter :=
  fun n y => do
    let x₁ ← A n y
    let x₂ ← B n y
    return (if f x₁ == y then x₁ else x₂)

private theorem isPPT_combineTwo {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) {A B : Inverter}
    (hA : IsPPT encBits A) (hB : IsPPT encBits B) :
    IsPPT encBits (combineTwo f A B) := by
  apply IsPPTOn.isPPT
  let E1 := encPair encUnary encBits
  let E2 := encPair E1 encBits
  have hB2 : IsPPTOn E2 encBits (fun q : (ℕ × List Bool) × List Bool => B q.1.1 q.1.2) :=
    hB.on.preprocess (ComputableInPolyTime.fst E1 encBits)
  have hpick : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
        if f q.1.2 == q.1.1.2 then q.1.2 else q.2)
      (encPair E2 encBits) encBits := by
    let E3 := encPair E2 encBits
    have hy : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.1.2)
        E3 encBits := by fun_prop
    have hx1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1.2)
        E3 encBits := by fun_prop
    have hx2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.2)
        E3 encBits := by fun_prop
    have hcond : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => f q.1.2 == q.1.1.2)
        E3 encBool :=
      ComputableInPolyTime.beq (hf.comp hx1) hy
    exact ComputableInPolyTime.ite hcond hx1 hx2
  have hstep : IsPPTOn E2 encBits
      (fun q : (ℕ × List Bool) × List Bool =>
        (fun x₂ => if f q.2 == q.1.2 then q.2 else x₂) <$> B q.1.1 q.1.2) :=
    IsPPTOn.map_with hB2 hpick
  have hbind : IsPPTOn E1 encBits
      (fun p : ℕ × List Bool => do
        let x₁ ← A p.1 p.2
        (fun x₂ => if f x₁ == p.2 then x₁ else x₂) <$> B p.1 p.2) :=
    hA.on.bind_with hstep
  refine hbind.congr fun p => ?_
  simp [combineTwo, ProbComp.eval_bind, ProbComp.eval_map, PMF.map]

private theorem succProb_le_combineTwo_left (f : List Bool → List Bool) (A B : Inverter) (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame f A n)) ≤
      Game.succProbability (ProbComp.eval (inversionGame f (combineTwo f A B) n)) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [inversionGame, inversionExperiment, combineTwo, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun x₁ _ => ?_
  by_cases h1 : f x₁ = f x
  · simp [h1, PMF.bind_const]
  · simp [h1]

private theorem succProb_le_combineTwo_right (f : List Bool → List Bool) (A B : Inverter) (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame f B n)) ≤
      Game.succProbability (ProbComp.eval (inversionGame f (combineTwo f A B) n)) := by
  apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
  simp only [inversionGame, inversionExperiment, combineTwo, ProbComp.eval_bind,
    BitString.eval_sampleList, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
  have hconst : ((ProbComp.eval (B n (f x))).bind fun x₂ => PMF.pure (f x₂ == f x)) true =
      ((ProbComp.eval (A n (f x))).bind fun _ =>
        (ProbComp.eval (B n (f x))).bind fun x₂ => PMF.pure (f x₂ == f x)) true := by
    rw [PMF.bind_const]
  rw [hconst]
  refine PMF.bind_apply_mono_on_support _ true fun x₁ _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun x₂ _ => ?_
  by_cases h1 : f x₁ = f x
  · by_cases h2 : f x₂ = f x <;> simp [h1, h2]
  · by_cases h2 : f x₂ = f x <;> simp [h1, h2]

private noncomputable def combInv (f : List Bool → List Bool) : ℕ → Inverter
  | 0 => runCode (enumPTM 0)
  | i + 1 => combineTwo f (combInv f i) (runCode (enumPTM (i + 1)))

private theorem isPPT_combInv {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) (i : ℕ) :
    IsPPT encBits (combInv f i) := by
  induction i with
  | zero => exact isPPT_runCode _
  | succ i ih => exact isPPT_combineTwo hf ih (isPPT_runCode _)

private theorem succProb_enumPTM_le_combInv (f : List Bool → List Bool) {j i : ℕ} (hji : j ≤ i)
    (n : ℕ) :
    Game.succProbability (ProbComp.eval (inversionGame f (runCode (enumPTM j)) n)) ≤
      Game.succProbability (ProbComp.eval (inversionGame f (combInv f i) n)) := by
  induction i with
  | zero =>
    obtain rfl : j = 0 := Nat.le_zero.mp hji
    exact le_rfl
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le hji with rfl | hlt
    · exact succProb_le_combineTwo_right f _ _ n
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (succProb_le_combineTwo_left f _ _ n)

/-! ### Part 2: Infinitely-often weak-to-strong Yao amplification -/

/-- Infinitely-often `(1 / q(n))`-weak one-way function against uniform strict-PPT inverters. -/
@[expose] def InfinitelyOftenWeakOneWayAt (f : List Bool → List Bool) (q : Polynomial ℕ) : Prop :=
  ComputableInPolyTime f encBits encBits ∧
    ∃ S : Set ℕ, S.Infinite ∧
      ∀ (adversary : Inverter), IsPPT encBits adversary →
        ∃ N₀ : ℕ, ∀ n ∈ S, N₀ ≤ n →
          (Game.succProbability (ProbComp.eval (inversionGame f adversary n)) : ℝ) <
            1 - 1 / ((q.eval n : ℕ) : ℝ)

private theorem inv_two_mul_le_one {m : ℕ} (hm : 0 < m) : 1 / (2 * (m : ℝ)) ≤ 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_one_of_le₀ (by linarith) (by positivity)

private theorem pow_one_sub_inv_two_mul_le {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (1 - 1 / (2 * (q : ℝ))) ^ (2 * q * r) ≤ (1 / 2 : ℝ) ^ r := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hα1 : 1 / (2 * (q : ℝ)) ≤ 1 := inv_two_mul_le_one hq
  have hbase : (1 - 1 / (2 * (q : ℝ))) ^ (2 * q) ≤ 1 / 2 := by
    have h := Real.one_sub_pow_le_one_div_one_add_mul (by positivity) hα1 (2 * q)
    have hmul : ((2 * q : ℕ) : ℝ) * (1 / (2 * (q : ℝ))) = 1 := by
      push_cast
      field_simp
    rw [hmul] at h
    have h11 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
    rwa [h11] at h
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hα1) _) hbase r

private theorem pow_one_sub_le_inv_two_mul {q m : ℕ} (hq : 0 < q) (hm : 0 < m) :
    (1 - 1 / (2 * (m : ℝ))) ^ (4 * q * m) ≤ 1 / (2 * (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h := Real.one_sub_pow_le_one_div_one_add_mul (by positivity) (inv_two_mul_le_one hm)
    (4 * q * m)
  have hmul : ((4 * q * m : ℕ) : ℝ) * (1 / (2 * (m : ℝ))) = 2 * (q : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hmul] at h
  exact h.trans (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_left zero_le_one))

private theorem yao_pointwise_real_bound {n q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    {famProb invProb gProb : ENNReal} (hinv_top : invProb ≠ ⊤) (hg_top : gProb ≠ ⊤)
    (hpar : famProb ≤ gProb ^ (2 * q * (n + 1)) +
      (2 * q * (n + 1) : ℕ) * ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ))))
    (hgood : gProb ≤ invProb +
      (1 - ENNReal.ofReal (1 / (2 * ((2 * q * (n + 1) * p : ℕ) : ℝ)))) ^
        (4 * q * (2 * q * (n + 1) * p)))
    (hweak : invProb.toReal < 1 - 1 / (q : ℝ))
    (hgeom : ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p : ℝ)) :
    famProb.toReal ≤ 1 / (p : ℝ) := by
  let k : ℕ := 2 * q * (n + 1)
  let m_np : ℕ := k * p
  have hk_pos : 0 < k := Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.succ_pos n)
  have hm_pos : 0 < m_np := Nat.mul_pos hk_pos hp
  let θ : ℝ := 1 / (2 * (m_np : ℝ))
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le_one : θ ≤ 1 := inv_two_mul_le_one hm_pos
  let c : ENNReal := ENNReal.ofReal θ
  have h1mc_top : (1 - c) ^ (4 * q * m_np) ≠ ⊤ :=
    ENNReal.pow_ne_top (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  have hgood_real : gProb.toReal ≤ invProb.toReal + (1 - θ) ^ (4 * q * m_np) := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinv_top, h1mc_top⟩) hgood
    rwa [ENNReal.toReal_add hinv_top h1mc_top, ENNReal.toReal_pow, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 hθ_nonneg, ENNReal.toReal_ofReal (sub_nonneg.mpr hθ_le_one)] at hle
  have ht_pow : (1 - θ) ^ (4 * q * m_np) ≤ 1 / (2 * (q : ℝ)) :=
    pow_one_sub_le_inv_two_mul hq hm_pos
  have hgood_lt : gProb.toReal ≤ 1 - 1 / (2 * (q : ℝ)) :=
    hgood_real.trans ((add_le_add hweak.le ht_pow).trans_eq (by ring))
  have hgood_pow_le : gProb.toReal ^ k ≤ (1 / 2 : ℝ) ^ (n + 1) :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg hgood_lt k).trans
      (pow_one_sub_inv_two_mul_le hq (n + 1))
  have hk_top : (k : ENNReal) * c ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) ENNReal.ofReal_ne_top
  have hg_pow_top : gProb ^ k ≠ ⊤ := ENNReal.pow_ne_top hg_top
  have hpar_real : famProb.toReal ≤ gProb.toReal ^ k + (k : ℝ) * θ := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_pow_top, hk_top⟩) hpar
    rwa [ENNReal.toReal_add hg_pow_top hk_top, ENNReal.toReal_pow, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hθ_nonneg] at hle
  have hkt : (k : ℝ) * θ = 1 / (2 * (p : ℝ)) := by
    dsimp [θ, m_np]
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    push_cast
    field_simp
  have hgeom' : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / (2 * (p : ℝ)) := by
    rw [pow_succ']
    have hnn : (1 / 2 : ℝ) ^ n ≤ 1 / (p : ℝ) := by simpa using hgeom
    calc (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hnn (by norm_num)
      _ = 1 / (2 * (p : ℝ)) := by ring
  have hhalf : 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ)) = 1 / (p : ℝ) := by ring
  linarith

private def ioPickPreimage (f : List Bool → List Bool) (y : List Bool)
    (cands : List (List Bool)) : List Bool :=
  (cands.filter (fun z => f z == y)).headD []

private theorem eval_ioPickPreimage {f : List Bool → List Bool} {y : List Bool}
    {cands : List (List Bool)} {x' : List Bool} (hx' : x' ∈ cands) (heq : f x' = y) :
    f (ioPickPreimage f y cands) = y := by
  have hmem : x' ∈ cands.filter (fun z => f z == y) :=
    List.mem_filter.mpr ⟨hx', beq_iff_eq.mpr heq⟩
  unfold ioPickPreimage
  cases h : cands.filter (fun z => f z == y) with
  | nil => simp [h] at hmem
  | cons a l =>
    have ha : a ∈ cands.filter (fun z => f z == y) := h ▸ List.mem_cons_self ..
    simpa [List.headD] using beq_iff_eq.mp (List.mem_filter.mp ha).2

private def ioSlotCand (k w : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y seed : List Bool) (j : ℕ) : List Bool :=
  BitString.listRow (w n) j
    (evalA (n, OneWayAmplification.plantedImage k w f n j y (seed.take (k n * w n)))
      (seed.drop (k n * w n)))

private def ioMegaTrial (k w : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y seed : List Bool) : List Bool :=
  ioPickPreimage f y ((List.range (k n)).map (ioSlotCand k w f evalA n y seed))

private def ioRunTrials (k w t seedLen : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n : ℕ) (y allSeeds : List Bool) : List Bool :=
  ioPickPreimage f y
    ((List.range (t n)).map (fun r =>
      ioMegaTrial k w f evalA n y (BitString.listRow (seedLen n) r allSeeds)))

private theorem computable_ioRunTrials {α : Type} {input : α ↪ List Bool}
    {k w t seedLen : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    {n : α → ℕ} {y allSeeds : α → List Bool}
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (hseedLen : ComputableInPolyTime seedLen encUnary encUnary)
    (hf : ComputableInPolyTime f encBits encBits)
    (hevalA : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => evalA p.1 p.2)
      (encPair (encPair encUnary encBits) encBits) encBits)
    (hn : ComputableInPolyTime n input encUnary)
    (hy : ComputableInPolyTime y input encBits)
    (hallSeeds : ComputableInPolyTime allSeeds input encBits) :
    ComputableInPolyTime
      (fun a => ioRunTrials k w t seedLen f evalA (n a) (y a) (allSeeds a)) input encBits := by
  have hpick {γ : Type} {encIn : γ ↪ List Bool} {yy : γ → List Bool}
      {cs : γ → List (List Bool)}
      (hyy : ComputableInPolyTime yy encIn encBits)
      (hcs : ComputableInPolyTime cs encIn (encList encBits)) :
      ComputableInPolyTime (fun a => ioPickPreimage f (yy a) (cs a)) encIn encBits := by
    fun_prop [ioPickPreimage]
  have hplant {γ : Type} {encIn : γ ↪ List Bool} {nn jj : γ → ℕ} {yy ZZ : γ → List Bool}
      (hnn : ComputableInPolyTime nn encIn encUnary)
      (hjj : ComputableInPolyTime jj encIn encUnary)
      (hyy : ComputableInPolyTime yy encIn encBits)
      (hZZ : ComputableInPolyTime ZZ encIn encBits) :
      ComputableInPolyTime
        (fun a => OneWayAmplification.plantedImage k w f (nn a) (jj a) (yy a) (ZZ a))
        encIn encBits := by
    unfold OneWayAmplification.plantedImage
    apply ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hk.comp hnn))
    have hfst := ComputableInPolyTime.fst encIn encUnary
    have hsnd := ComputableInPolyTime.snd encIn encUnary
    have hrow := ComputableInPolyTime.bitsRowWithInput
      ((hw.comp hnn).comp hfst) hsnd (hZZ.comp hfst)
    have hcond : ComputableInPolyTime
        (fun p : γ × ℕ => decide (p.2 = jj p.1)) (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.unary_beq hsnd (hjj.comp hfst)
    exact ComputableInPolyTime.ite_decide hcond (hyy.comp hfst) (hf.comp hrow)
  have hslot {γ : Type} {encIn : γ ↪ List Bool} {nn jj : γ → ℕ} {yy sd : γ → List Bool}
      (hnn : ComputableInPolyTime nn encIn encUnary)
      (hjj : ComputableInPolyTime jj encIn encUnary)
      (hyy : ComputableInPolyTime yy encIn encBits)
      (hsd : ComputableInPolyTime sd encIn encBits) :
      ComputableInPolyTime
        (fun a => ioSlotCand k w f evalA (nn a) (yy a) (sd a) (jj a)) encIn encBits := by
    unfold ioSlotCand
    have hkw := ComputableInPolyTime.unary_mul' (hk.comp hnn) (hw.comp hnn)
    have hZ := ComputableInPolyTime.bitsTakeWithInput hsd hkw
    have hcoins := ComputableInPolyTime.bitsDropWithInput hsd hkw
    have hp := hplant hnn hjj hyy hZ
    exact ComputableInPolyTime.bitsRowWithInput (hw.comp hnn) hjj
      (hevalA.comp ((hnn.prod hp).prod hcoins))
  have hmega {γ : Type} {encIn : γ ↪ List Bool} {nn : γ → ℕ} {yy sd : γ → List Bool}
      (hnn : ComputableInPolyTime nn encIn encUnary)
      (hyy : ComputableInPolyTime yy encIn encBits)
      (hsd : ComputableInPolyTime sd encIn encBits) :
      ComputableInPolyTime
        (fun a => ioMegaTrial k w f evalA (nn a) (yy a) (sd a)) encIn encBits := by
    unfold ioMegaTrial
    apply hpick hyy
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp (hk.comp hnn))
    have hfst := ComputableInPolyTime.fst encIn encUnary
    have hsnd := ComputableInPolyTime.snd encIn encUnary
    exact hslot (hnn.comp hfst) hsnd (hyy.comp hfst) (hsd.comp hfst)
  unfold ioRunTrials
  apply hpick hy
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp (ht.comp hn))
  have hfst := ComputableInPolyTime.fst input encUnary
  have hsnd := ComputableInPolyTime.snd input encUnary
  have hrow := ComputableInPolyTime.bitsRowWithInput
    ((hseedLen.comp hn).comp hfst) hsnd (hallSeeds.comp hfst)
  exact hmega (hn.comp hfst) (hy.comp hfst) hrow

private theorem io_slot_event_eq_planted {k w : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (n B : ℕ) (good : List Bool → Bool) {j : ℕ} (hj : j < k n) :
    (((BitString.uniformList (k n * w n)).bind (fun X =>
      (BitString.uniformList B).map (fun coins =>
        !good (BitString.listRow (w n) j X) &&
          (f (BitString.listRow (w n) j
            (evalA (n, OneWayAmplification.parallelCore k w f n X) coins)) ==
            f (BitString.listRow (w n) j X))))) true) =
    (((BitString.uniformList (w n)).bind (fun x =>
      (BitString.uniformList (k n * w n + B)).map (fun seed =>
        !good x && (f (ioSlotCand k w f evalA n (f x) seed j) == f x)))) true) := by
  congr 1
  conv_lhs =>
    rw [← BitString.uniformList_replaceRow (w n) (k n) ⟨j, hj⟩, PMF.bind_bind]
  apply PMF.bind_congr_on_support
  intro x hx
  have hx_len : x.length = w n := BitString.length_of_mem_support_uniformList hx
  rw [PMF.bind_map]
  simp only [Function.comp_def, PMF.map]
  rw [← BitString.uniformList_bind_split (k n * w n) B]
  simp only [BitString.listRow_replaceRow hx_len _ hj, ↓reduceIte,
    OneWayAmplification.parallelCore_replaceRow f n j hx_len, ioSlotCand]

private noncomputable def ioGoodInput (k w : ℕ → ℕ) (f : List Bool → List Bool)
    (evalA : (ℕ × List Bool) → List Bool → List Bool)
    (n seedLen : ℕ) (c : ENNReal) (x : List Bool) : Bool := by
  classical
  exact decide (∃ j < k n, c ≤
    ((BitString.uniformList seedLen).map (fun seed =>
      f (ioSlotCand k w f evalA n (f x) seed j) == f x)) true)

private theorem io_parallelCore_inversion_le {k w outLen : ℕ → ℕ} {f : List Bool → List Bool}
    (hlen : ∀ x, (f x).length = outLen x.length)
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (n B : ℕ) (c : ENNReal) :
    let good := ioGoodInput k w f evalA n (k n * w n + B) c
    (((BitString.uniformList (k n * w n)).bind (fun X =>
      (BitString.uniformList B).map (fun coins =>
        OneWayAmplification.parallelCore k w f n
          (evalA (n, OneWayAmplification.parallelCore k w f n X) coins) ==
          OneWayAmplification.parallelCore k w f n X))) true) ≤
      (((BitString.uniformList (w n)).map good) true) ^ (k n) + (k n : ENNReal) * c := by
  classical
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList (k n * w n)).bind (fun X =>
      (BitString.uniformList B).map (fun coins => (X, coins)))
  let E (p : List Bool × List Bool) : Bool :=
    OneWayAmplification.parallelCore k w f n
      (evalA (n, OneWayAmplification.parallelCore k w f n p.1) p.2) ==
      OneWayAmplification.parallelCore k w f n p.1
  let E₀ (p : List Bool × List Bool) : Bool :=
    (List.range (k n)).all (fun j => good (BitString.listRow (w n) j p.1))
  let F (j : ℕ) (p : List Bool × List Bool) : Bool :=
    !good (BitString.listRow (w n) j p.1) &&
      (f (BitString.listRow (w n) j
        (evalA (n, OneWayAmplification.parallelCore k w f n p.1) p.2)) ==
        f (BitString.listRow (w n) j p.1))
  have hjoint_map (G : List Bool × List Bool → Bool) :
      (joint.map G) true =
        ((BitString.uniformList (k n * w n)).bind (fun X =>
          (BitString.uniformList B).map (fun coins => G (X, coins)))) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ p ∈ joint.support, E p = true →
      E₀ p = true ∨ ((List.range (k n)).any (fun j => F j p)) = true := by
    rintro ⟨X, coins⟩ _ hE
    by_cases h0 : E₀ (X, coins) = true
    · exact Or.inl h0
    · right
      obtain ⟨j, hj_mem, hj_bad⟩ := List.all_eq_false.mp (Bool.eq_false_iff.mpr h0)
      rw [List.any_eq_true]
      refine ⟨j, hj_mem, ?_⟩
      have hrow_eq := OneWayAmplification.parallelCore_eq_imp_row_eq hlen (beq_iff_eq.mp hE)
        (List.mem_range.mp hj_mem)
      simp [F, Bool.eq_false_iff.mpr hj_bad, hrow_eq]
  have hle1 : (joint.map E) true ≤
      (joint.map E₀) true + ∑ j ∈ Finset.range (k n), (joint.map (F j)) true :=
    (PMF.map_true_le_add joint hsplit).trans
      (add_le_add_right (PMF.map_any_range_true_le_sum joint (k n) F) _)
  have hE0_eq : (joint.map E₀) true =
      (((BitString.uniformList (w n)).map good) true) ^ (k n) := by
    rw [hjoint_map E₀]
    have hbind : ((BitString.uniformList (k n * w n)).bind (fun X =>
        (BitString.uniformList B).map (fun coins => E₀ (X, coins)))) =
      (BitString.uniformList (k n * w n)).map (fun X =>
        (List.range (k n)).all (fun j => good (BitString.listRow (w n) j X))) := by
      simp only [E₀, PMF.map, Function.comp_def, PMF.bind_const]
    rw [hbind, BitString.uniformList_all_listRow_true]
  have hF_le : ∀ j ∈ Finset.range (k n), (joint.map (F j)) true ≤ c := by
    intro j hj
    have hj_lt : j < k n := Finset.mem_range.mp hj
    rw [hjoint_map (F j), io_slot_event_eq_planted n B good hj_lt]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · simp [hgx]
    · have hgf : good x = false := Bool.eq_false_iff.mpr hgx
      have hnot : ¬(∃ j' < k n, c ≤
          ((BitString.uniformList (k n * w n + B)).map (fun seed =>
            f (ioSlotCand k w f evalA n (f x) seed j') == f x)) true) := by
        simpa [good, ioGoodInput] using hgf
      simpa [hgf] using le_of_not_ge fun hlt => hnot ⟨j, hj_lt, hlt⟩
  have hsum_le : ∑ j ∈ Finset.range (k n), (joint.map (F j)) true ≤ (k n : ENNReal) * c := by
    simpa using Finset.sum_le_sum hF_le
  rw [← hjoint_map E]
  exact hle1.trans (by rw [hE0_eq]; exact add_le_add_right hsum_le _)

private theorem io_good_prob_le_runTrials {k w t seedLen : ℕ → ℕ} {f : List Bool → List Bool}
    {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (n : ℕ) (c : ENNReal) :
    let good := ioGoodInput k w f evalA n (seedLen n) c
    (((BitString.uniformList (w n)).map good) true) ≤
      (((BitString.uniformList (w n)).bind (fun x =>
        (BitString.uniformList (t n * seedLen n)).map (fun allSeeds =>
          f (ioRunTrials k w t seedLen f evalA n (f x) allSeeds) == f x))) true) +
        (1 - c) ^ (t n) := by
  classical
  intro good
  let joint : PMF (List Bool × List Bool) :=
    (BitString.uniformList (w n)).bind (fun x =>
      (BitString.uniformList (t n * seedLen n)).map (fun allSeeds => (x, allSeeds)))
  let G (p : List Bool × List Bool) : Bool := good p.1
  let S (p : List Bool × List Bool) : Bool :=
    f (ioRunTrials k w t seedLen f evalA n (f p.1) p.2) == f p.1
  let R (p : List Bool × List Bool) : Bool :=
    good p.1 && !(f (ioRunTrials k w t seedLen f evalA n (f p.1) p.2) == f p.1)
  have hjoint_map (H : List Bool × List Bool → Bool) :
      (joint.map H) true =
        ((BitString.uniformList (w n)).bind (fun x =>
          (BitString.uniformList (t n * seedLen n)).map
            (fun allSeeds => H (x, allSeeds)))) true := by
    simp [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hsplit : ∀ p ∈ joint.support, G p = true → S p = true ∨ R p = true := by
    rintro ⟨x, allSeeds⟩ _ hG
    by_cases hS : S (x, allSeeds) = true
    · exact Or.inl hS
    · exact Or.inr (by simp [G, R, S, hG, Bool.eq_false_iff.mpr hS])
  have hG_eq : (joint.map G) true = ((BitString.uniformList (w n)).map good) true := by
    rw [hjoint_map G]
    simp only [G, PMF.map, Function.comp_def, PMF.bind_const]
  have hR_le : (joint.map R) true ≤ (1 - c) ^ (t n) := by
    rw [hjoint_map R]
    refine PMF.bind_apply_le_on_support _ fun x _ => ?_
    by_cases hgx : good x = true
    · have hex : ∃ j < k n, c ≤
          ((BitString.uniformList (seedLen n)).map (fun seed =>
            f (ioSlotCand k w f evalA n (f x) seed j) == f x)) true := by
        simpa [good, ioGoodInput] using hgx
      obtain ⟨j, hj_lt, hj_c⟩ := hex
      let succSeed (seed : List Bool) : Bool :=
        f (ioMegaTrial k w f evalA n (f x) seed) == f x
      let failSeed (seed : List Bool) : Bool := !succSeed seed
      have hle_all :
          ((BitString.uniformList (t n * seedLen n)).map (fun allSeeds => R (x, allSeeds))) true ≤
            ((BitString.uniformList (t n * seedLen n)).map (fun allSeeds =>
              (List.range (t n)).all (fun r =>
                failSeed (BitString.listRow (seedLen n) r allSeeds)))) true := by
        refine PMF.map_true_mono _ fun allSeeds _ hR_true => ?_
        dsimp [R] at hR_true
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hR_true
        rw [List.all_eq_true]
        intro r hr
        rw [Bool.not_eq_true']
        by_cases h : f (ioMegaTrial k w f evalA n (f x)
            (BitString.listRow (seedLen n) r allSeeds)) == f x
        · have hrun : f (ioRunTrials k w t seedLen f evalA n (f x) allSeeds) = f x :=
            eval_ioPickPreimage (List.mem_map_of_mem hr) (beq_iff_eq.mp h)
          exact False.elim (Bool.false_ne_true (hR_true.2.symm.trans (beq_iff_eq.mpr hrun)))
        · exact Bool.eq_false_iff.mpr h
      rw [BitString.uniformList_all_listRow_true] at hle_all
      refine hle_all.trans (pow_le_pow_left' ?_ (t n))
      have hsucc_ge : c ≤ ((BitString.uniformList (seedLen n)).map succSeed) true :=
        hj_c.trans (PMF.map_true_mono _ fun seed _ hs =>
          beq_iff_eq.mpr (eval_ioPickPreimage (List.mem_map_of_mem (List.mem_range.mpr hj_lt))
            (beq_iff_eq.mp hs)))
      rw [show failSeed = fun seed => !succSeed seed from rfl, PMF.map_not_true]
      exact tsub_le_tsub_left hsucc_ge 1
    · simp [R, Bool.eq_false_iff.mpr hgx]
  have h1 := PMF.map_true_le_add joint hsplit
  rw [hG_eq, hjoint_map S] at h1
  exact h1.trans (add_le_add_right hR_le _)

/-- Infinitely-often Yao amplification: every infinitely-often weak one-way function yields an
infinitely-often strong one-way function. -/
theorem InfinitelyOftenWeakOneWayAt.exists_ioOneWay {f : List Bool → List Bool} {q : Polynomial ℕ}
    (hq_pos : ∀ n, 0 < q.eval n) (hf : InfinitelyOftenWeakOneWayAt f q) :
    ∃ F : List Bool → List Bool, InfinitelyOftenOneWay F := by
  classical
  obtain ⟨hf_poly, S, hSinf, hSweak⟩ := hf
  -- Step 1: normalize output length while preserving infinitely-often weak hardness on `S`.
  obtain ⟨cf, df, hflen⟩ := hf_poly.polyBounded_length.exists_le
  let bound : ℕ → ℕ := fun n => cf * (n + 1) ^ df
  have hbound_poly : ComputableInPolyTime bound encUnary encUnary := by dsimp [bound]; fun_prop
  let g : List Bool → List Bool := OneWayNormalization.normalize f bound
  let outLen : ℕ → ℕ := fun n => 2 * bound n + 1
  have hg_poly : ComputableInPolyTime g encBits encBits :=
    OneWayNormalization.computableInPolyTime_normalize hf_poly hbound_poly
  have houtLen_poly : ComputableInPolyTime outLen encUnary encUnary := by dsimp [outLen]; fun_prop
  have hglen : ∀ x, (g x).length = outLen x.length := fun x => BitString.length_padWord (hflen x)
  have hg_weak : ∀ A : Inverter, IsPPT encBits A →
      ∃ N₀, ∀ n ∈ S, N₀ ≤ n →
        (Game.succProbability (ProbComp.eval (inversionGame g A n)) : ℝ) <
          1 - 1 / ((q.eval n : ℕ) : ℝ) := by
    intro A hA
    have hred : IsPPT encBits (fun n img => A n (BitString.padWord (bound n) img)) := by ppt
    obtain ⟨N₀, hN₀⟩ := hSweak _ hred
    refine ⟨N₀, fun n hnS hn => ?_⟩
    exact (mod_cast OneWayNormalization.inversion_le f bound A n : _ ≤ _).trans_lt (hN₀ n hnS hn)
  -- Step 2: parallel direct product on strictly monotone schedule `m n = k n * (n + 1)`.
  let w : ℕ → ℕ := fun n => n + 1
  let k : ℕ → ℕ := fun n => 2 * q.eval (w n) * w n
  let m : ℕ → ℕ := fun n => k n * w n
  have hw_poly : ComputableInPolyTime w encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  have hk_poly : ComputableInPolyTime k encUnary encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (.const 2)
        ((ComputableInPolyTime.unary_eval q).comp hw_poly))
      hw_poly
  have hm_poly : ComputableInPolyTime m encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hk_poly hw_poly
  have hm_ge : ∀ n, n + 1 ≤ m n := fun n =>
    Nat.le_mul_of_pos_left (w n)
      (Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos (w n))) (Nat.succ_pos n))
  have hm_strict : StrictMono m := by
    intro a b hab
    have hq_le : q.eval (w a) ≤ q.eval (w b) := by
      have hwab : w a ≤ w b := by dsimp [w]; omega
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
      exact Finset.sum_le_sum fun i _ =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwab i)
    have hk_lt : k a < k b := by
      dsimp [k, w] at hq_le ⊢
      have hqa : 0 < q.eval (a + 1) := hq_pos (a + 1)
      have h2a : 2 * q.eval (a + 1) ≤ 2 * q.eval (b + 1) := by omega
      have h1 : 2 * q.eval (a + 1) * (a + 1) < 2 * q.eval (a + 1) * (b + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right (b + 1) h2a)
    have hwa : 0 < w a := Nat.succ_pos a
    have hkb : 0 < k b := by
      dsimp [k]; exact Nat.mul_pos (Nat.mul_pos (by decide) (hq_pos _)) (Nat.succ_pos b)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hk_lt hwa)
      (Nat.mul_le_mul_left (k b) (by dsimp [w]; omega))
  have hcore_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => OneWayAmplification.parallelCore k w g p.1 p.2)
      (encPair encUnary encBits) encBits := by
    unfold OneWayAmplification.parallelCore
    have hfst := ComputableInPolyTime.fst encUnary encBits
    have hsnd := ComputableInPolyTime.snd encUnary encBits
    apply ComputableInPolyTime.flatMapToBitsWithInput
      (ComputableInPolyTime.range.comp (hk_poly.comp hfst))
    have hfst2 := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
    have hsnd2 := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
    exact hg_poly.comp
      (ComputableInPolyTime.bitsRowWithInput ((hw_poly.comp hfst).comp hfst2) hsnd2
        (hsnd.comp hfst2))
  let F : List Bool → List Bool :=
    OneWayReindex.reindex m (OneWayAmplification.parallelCore k w g)
  let S₁ : Set ℕ := {n | n + 1 ∈ S}
  have hS₁_inf : S₁.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨x, hxS, hxgt⟩ := hSinf.exists_gt (N + 1)
    exact ⟨x - 1, by dsimp [S₁]; rwa [Nat.sub_add_cancel (by omega)], by omega⟩
  let S' : Set ℕ := m '' S₁
  have hS'_inf : S'.Infinite := hS₁_inf.image hm_strict.injective.injOn
  refine ⟨F, OneWayReindex.computableInPolyTime_reindex hm_poly hcore_poly, S', hS'_inf, ?_⟩
  intro A hA deg
  obtain ⟨famA, hfamA_ppt, hfamA_le⟩ :=
    OneWayReindex.exists_familyInverter_inversion_le hm_poly hm_ge hcore_poly A hA
  -- Bound `(m n + 1) ^ deg` by a unary polynomial `p n = C * (n + 1) ^ D + 1`.
  obtain ⟨cm, dm, hm_pb⟩ := hm_poly.polyBounded.exists_le
  have hm_deg_pb : PolynomiallyBounded (fun n => (m n + 1) ^ deg) := by
    have h1 : PolynomiallyBounded m := hm_poly.polynomiallyBounded
    exact (h1.add (.const 1)).pow deg
  obtain ⟨Cp, Dp, hp_le⟩ := polynomiallyBounded_iff_le.mp hm_deg_pb
  let p : ℕ → ℕ := fun n => Cp * (n + 1) ^ Dp + 1
  have hp_pos : ∀ n, 0 < p n := fun n => by dsimp [p]; positivity
  have hp_ge : ∀ n, (m n + 1) ^ deg ≤ p n := fun n => by
    have := hp_le n; dsimp [p]; omega
  have hp_poly : ComputableInPolyTime p encUnary encUnary := by dsimp [p]; fun_prop
  -- Build Yao planted-slot inverter `B_inv` for `g`.
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := hfamA_ppt.on.exists_total_seeded_evaluator
  let B : ℕ → ℕ := fun n => cA * (2 * n + k n * outLen (w n) + 2) ^ dA
  let seedLen : ℕ → ℕ := fun n => k n * w n + B n
  let t : ℕ → ℕ := fun n => 4 * q.eval (w n) * (k n * p n)
  let B_inv (N : ℕ) (y : List Bool) : ProbComp (List Bool) :=
    ioRunTrials k w t seedLen g evalA (N - 1) y <$>
      BitString.sampleList (t (N - 1) * seedLen (N - 1))
  have hB_ppt : IsPPT encBits B_inv := by
    have ht_poly : ComputableInPolyTime t encUnary encUnary :=
      ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_mul' (.const 4)
          ((ComputableInPolyTime.unary_eval q).comp hw_poly))
        (ComputableInPolyTime.unary_mul' hk_poly hp_poly)
    have hseedLen_poly : ComputableInPolyTime seedLen encUnary encUnary := by
      dsimp [seedLen, B]
      exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk_poly hw_poly)
        (ComputableInPolyTime.unary_mul' (.const cA)
          ((ComputableInPolyTime.unary_pow dA).comp
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_add'
                (ComputableInPolyTime.unary_mul' (.const 2) .id')
                (ComputableInPolyTime.unary_mul' hk_poly (houtLen_poly.comp hw_poly)))
              (.const 2))))
    have hn_sub : ComputableInPolyTime (fun pair : ℕ × List Bool => pair.1 - 1)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst encUnary encBits) (.const 1)
    have hfst2 := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    exact IsPPTOn.isPPT (IsPPTOn.map_with
      ((ComputableInPolyTime.unary_mul' ht_poly hseedLen_poly).comp hn_sub).sampleList
      (computable_ioRunTrials hk_poly hw_poly ht_poly hseedLen_poly hg_poly hevalA
        (hn_sub.comp hfst2)
        ((ComputableInPolyTime.snd encUnary encBits).comp hfst2)
        (ComputableInPolyTime.snd _ encBits)))
  obtain ⟨N₁, hN₁⟩ := hg_weak B_inv hB_ppt
  have hgeom_ev : ∀ᶠ n in atTop, ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p n : ℝ) :=
    (negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)).eventually_le_inv_polynomial
      (hp_poly.polynomiallyBounded) hp_pos
  rw [Filter.eventually_atTop] at hgeom_ev
  obtain ⟨N₂, hN₂⟩ := hgeom_ev
  let N₀ := max N₁ N₂
  refine ⟨m N₀, fun M hMS' hMN₀ => ?_⟩
  rcases hMS' with ⟨n, hnS₁, rfl⟩
  have hn_ge : N₀ ≤ n := by
    by_contra hlt
    exact not_lt_of_ge hMN₀ (hm_strict (Nat.lt_of_not_ge hlt))
  have hM0 : m 0 ≤ m n := hm_strict.monotone (Nat.zero_le n)
  have hred := hfamA_le hM0
  rw [GeneratorReindex.parameter_apply_of_strictMono hm_strict n] at hred
  have hweak_n :
      (Game.succProbability (ProbComp.eval (inversionGame g B_inv (w n))) : ℝ) <
        1 - 1 / ((q.eval (w n) : ℕ) : ℝ) :=
    hN₁ (n + 1) hnS₁ (by omega)
  have hgeom_n : ((1 / 2 : ℝ≥0) ^ n : ℝ) ≤ 1 / (p n : ℝ) :=
    hN₂ n (le_trans (le_max_right _ _) hn_ge)
  let c_thr : ENNReal := ENNReal.ofReal (1 / (2 * ((k n * p n : ℕ) : ℝ)))
  have hfam_eq :
      (ProbComp.eval (OneWayReindex.familyInversionGame m
        (OneWayAmplification.parallelCore k w g) famA n)) true =
        (((BitString.uniformList (k n * w n)).bind (fun X =>
          (BitString.uniformList (B n)).map (fun coins =>
            OneWayAmplification.parallelCore k w g n
              (evalA (n, OneWayAmplification.parallelCore k w g n X) coins) ==
              OneWayAmplification.parallelCore k w g n X))) true) := by
    unfold OneWayReindex.familyInversionGame
    simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
    congr 1
    apply PMF.bind_congr_on_support
    intro X _
    have hbudget :
        cA * ((encPair encUnary encBits (n, OneWayAmplification.parallelCore k w g n X)).length +
          1) ^ dA ≤ B n := by
      rw [length_encPair]
      simp only [encUnary_apply, List.length_replicate, encBits_apply,
        OneWayAmplification.length_parallelCore hglen, B]
      have heq : 2 * n + 1 + k n * outLen (w n) + 1 = 2 * n + k n * outLen (w n) + 2 := by omega
      rw [heq]
    rw [hlawA (n, OneWayAmplification.parallelCore k w g n X) (B n) hbudget, PMF.bind_map]
    simp only [PMF.map, Function.comp_def, m, OneWayAmplification.parallelCore_take]
  have hinv_eq :
      (ProbComp.eval (inversionGame g B_inv (w n))) true =
        (((BitString.uniformList (w n)).bind (fun x =>
          (BitString.uniformList (t n * seedLen n)).map (fun allSeeds =>
            g (ioRunTrials k w t seedLen g evalA n (g x) allSeeds) == g x))) true) := by
    simp [inversionGame, inversionExperiment, B_inv, w, PMF.map]
  have hpar_le :=
    io_parallelCore_inversion_le (k := k) (w := w) (evalA := evalA) hglen n (B n) c_thr
  have hgood_le := io_good_prob_le_runTrials (k := k) (w := w) (t := t) (seedLen := seedLen)
    (f := g) (evalA := evalA) n c_thr
  rw [← hfam_eq] at hpar_le
  rw [← hinv_eq] at hgood_le
  have hbound_real :
      (Game.succProbability (ProbComp.eval (OneWayReindex.familyInversionGame m
        (OneWayAmplification.parallelCore k w g) famA n)) : ℝ) ≤ 1 / (p n : ℝ) := by
    exact yao_pointwise_real_bound (hq_pos (w n)) (hp_pos n)
      ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
      ((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne
      hpar_le hgood_le hweak_n hgeom_n
  have hstep1 :
      (Game.succProbability (ProbComp.eval (inversionGame F A (m n))) : ℝ) ≤
        1 / ((m n + 1 : ℝ) ^ deg) := by
    have h1 : (Game.succProbability (ProbComp.eval (inversionGame F A (m n))) : ℝ) ≤
        1 / (p n : ℝ) := (mod_cast hred : _ ≤ _).trans hbound_real
    have h2 : (1 : ℝ) / (p n : ℝ) ≤ 1 / (((m n + 1) ^ deg : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp_ge n)
    have h3 : (((m n + 1) ^ deg : ℕ) : ℝ) = (m n + 1 : ℝ) ^ deg := by push_cast; rfl
    rw [← h3]
    exact h1.trans h2
  rw [one_div] at hstep1
  exact_mod_cast hstep1

/-- Countable PPT diagonalization: if no infinitely-often one-way function exists, every
polynomial-time function admits a single uniform strict-PPT inverter achieving success probability
at least `1 - 1 / q(sched k)` for all sufficiently large `k` on any strictly monotone `sched`. -/
theorem exists_allSched_inverter_of_not_ioOWF
    (hnoOWF : ¬∃ F : List Bool → List Bool, InfinitelyOftenOneWay F)
    {f : List Bool → List Bool} (hf : ComputableInPolyTime f encBits encBits)
    {sched : ℕ → ℕ} (hsched : StrictMono sched)
    {q : Polynomial ℕ} (hq_pos : ∀ n, 0 < q.eval n) :
    ∃ (Inv : Inverter) (K₀ : ℕ), IsPPT encBits Inv ∧
      ∀ k, K₀ ≤ k →
        1 - 1 / ((q.eval (sched k) : ℕ) : ℝ) ≤
          (Game.succProbability (ProbComp.eval (inversionGame f Inv (sched k))) : ℝ) := by
  classical
  by_contra hnot
  push Not at hnot
  -- Recursively choose `idx 0 < idx 1 < ...` where `combInv f i` fails at `sched (idx i)`.
  have hstep : ∀ (i bound : ℕ), ∃ k ≥ bound,
      (Game.succProbability (ProbComp.eval (inversionGame f (combInv f i) (sched k))) : ℝ) <
        1 - 1 / ((q.eval (sched k) : ℕ) : ℝ) := fun i bound =>
    hnot (combInv f i) bound (isPPT_combInv hf i)
  let idx : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 0))
    (fun i prev => Classical.choose (hstep (i + 1) (prev + 1)))
  have hidx_fail : ∀ i,
      (Game.succProbability (ProbComp.eval (inversionGame f (combInv f i) (sched (idx i)))) : ℝ) <
        1 - 1 / ((q.eval (sched (idx i)) : ℕ) : ℝ) := by
    intro i
    cases i with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ i => exact (Classical.choose_spec (hstep (i + 1) (idx i + 1))).2
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun i => by
    have := (Classical.choose_spec (hstep (i + 1) (idx i + 1))).1
    change idx i + 1 ≤ idx (i + 1) at this
    omega
  have hcomp_strict : StrictMono (fun i => sched (idx i)) := hsched.comp hidx_strict
  let S : Set ℕ := Set.range (fun i => sched (idx i))
  have hSinf : S.Infinite := Set.infinite_range_of_injective hcomp_strict.injective
  have hweak : InfinitelyOftenWeakOneWayAt f q := by
    refine ⟨hf, S, hSinf, fun A hA => ?_⟩
    obtain ⟨j, hj⟩ := exists_enumPTM_of_isPPT hA
    refine ⟨sched (idx j), fun n hnS hnge => ?_⟩
    rcases hnS with ⟨i, rfl⟩
    have hji : j ≤ i := by
      by_contra hlt
      exact not_lt_of_ge hnge (hcomp_strict (Nat.lt_of_not_ge hlt))
    have heq : ProbComp.eval (inversionGame f A (sched (idx i))) =
        ProbComp.eval (inversionGame f (runCode (enumPTM j)) (sched (idx i))) := by
      simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
        ProbComp.eval_pure]
      congr 1 with x : 1
      rw [hj]
    rw [heq]
    have hmono :
        (Game.succProbability (ProbComp.eval (inversionGame f (runCode (enumPTM j))
          (sched (idx i)))) : ℝ) ≤
        (Game.succProbability (ProbComp.eval (inversionGame f (combInv f i)
          (sched (idx i)))) : ℝ) :=
      mod_cast succProb_enumPTM_le_combInv f hji (sched (idx i))
    exact hmono.trans_lt (hidx_fail i)
  exact hnoOWF (hweak.exists_ioOneWay hq_pos)


end CslibFrontier.Computability.Complexity
