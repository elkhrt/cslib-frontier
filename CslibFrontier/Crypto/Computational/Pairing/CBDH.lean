module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Computational Bilinear Diffie–Hellman assumption and reductions

This module formalizes the Computational Bilinear Diffie–Hellman (CBDH) hardness assumption over
prime-order pairing group families (`Cslib.Crypto.PairingGroupFamily`) together with uniform
strict PPT reductions placing CBDH between Decision BDH and source-group CDH / Discrete Logarithm:

* Fixed-group and asymptotic Computational BDH experiments (`cbdhExperiment`, `cbdhAdvantage`,
  `cbdhGame`, `CBDH`).
* Quantitative and asymptotic reduction from CBDH to Decision BDH (`cbdhToDBDH`,
  `cbdhToDBDHDistinguisher`, `cbdhAdvantage_le_dbdhAdvantage_add`, `decisionBDH_implies_cbdh`):
  whenever supported group orders satisfy `m n ≤ q` with `1 / m n` negligible, `DecisionBDH`
  implies `CBDH`.
* Reduction from source-group CDH (and hence Discrete Logarithm) to CBDH (`cdhToCBDH`,
  `cdhToCBDHAdversary`, `cbdh_implies_cdh`, `cbdh_implies_discreteLog`).

## Main definitions

* `Cslib.Crypto.cbdhExperiment`, `Cslib.Crypto.cbdhAdvantage`: fixed-group Computational BDH
  experiment and advantage.
* `Cslib.Crypto.PairingGroupFamily.CBDHInput`,
  `Cslib.Crypto.PairingGroupFamily.encCBDHInput`,
  `Cslib.Crypto.PairingGroupFamily.CBDHAdversary`,
  `Cslib.Crypto.PairingGroupFamily.cbdhGame`,
  `Cslib.Crypto.PairingGroupFamily.CBDH`: asymptotic CBDH game and hardness assumption over
  `PairingGroupFamily`.
* `Cslib.Crypto.cbdhToDBDH`, `Cslib.Crypto.PairingGroupFamily.cbdhToDBDHDistinguisher`: reduction
  from CBDH to Decision BDH.
* `Cslib.Crypto.cdhToCBDH`, `Cslib.Crypto.PairingGroupFamily.cdhToCBDHAdversary`: reduction from
  source-group CDH to CBDH.

## Main results

* `Cslib.Crypto.cbdhAdvantage_le_dbdhAdvantage_add`,
  `Cslib.Crypto.PairingGroupFamily.decisionBDH_implies_cbdh`: `DecisionBDH` implies `CBDH` when
  `1 / m n` is negligible.
* `Cslib.Crypto.PairingGroupFamily.cbdh_implies_cdh`,
  `Cslib.Crypto.PairingGroupFamily.cbdh_implies_discreteLog`: `CBDH` implies `CDH` and
  `DiscreteLog` in the first source group `G₀`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Fixed-group Computational Bilinear Diffie–Hellman -/

section FixedCBDH

variable {G₀ G₁ GT : Type} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [DecidableEq GT] (q : ℕ) [NeZero q]
  [Module (ZMod q) G₀] [Module (ZMod q) G₁] [Module (ZMod q) GT]
  (g₀ : G₀) (g₁ : G₁) (gT : GT)

/-- The Computational Bilinear Diffie–Hellman (CBDH) experiment in fixed groups `G₀, G₁, GT` of
order `q`: draw uniform `a, b, c : ZMod q`, give `(a • g₀, b • g₁, c • g₀)` to `A`, and accept
when `A` outputs `(a * b * c) • gT`. -/
@[expose] noncomputable def cbdhExperiment (A : G₀ → G₁ → G₀ → ProbComp GT) : Experiment := do
  let a ← $ᵗ ZMod q
  let b ← $ᵗ ZMod q
  let c ← $ᵗ ZMod q
  let z ← A (a • g₀) (b • g₁) (c • g₀)
  return z = (a * b * c) • gT

/-- The CBDH advantage of `A`: its success probability in `cbdhExperiment`. -/
@[expose] noncomputable def cbdhAdvantage (A : G₀ → G₁ → G₀ → ProbComp GT) : ℝ≥0 :=
  Experiment.succProbability (cbdhExperiment q g₀ g₁ gT A)

/-- Reduction from CBDH to Decision BDH: given `(u₀, u₁, v₀, w₁, z)`, run `A u₀ w₁ v₀` and test
equality with `z`. -/
@[expose] def cbdhToDBDH (A : G₀ → G₁ → G₀ → ProbComp GT)
    (u₀ : G₀) (_u₁ : G₁) (v₀ : G₀) (w₁ : G₁) (z : GT) : ProbComp Bool := do
  let guess ← A u₀ w₁ v₀
  return guess = z

/-- In the real Decision BDH world, `cbdhToDBDH A` has the exact same law as `cbdhExperiment A`. -/
theorem eval_dbdhRealExperiment_cbdhToDBDH (A : G₀ → G₁ → G₀ → ProbComp GT) :
    ProbComp.eval (dbdhRealExperiment q g₀ g₁ gT (cbdhToDBDH A)) =
      ProbComp.eval (cbdhExperiment q g₀ g₁ gT A) := by
  simp only [dbdhRealExperiment, cbdhExperiment, cbdhToDBDH, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform]
  refine congrArg _ (funext fun a => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun b => congrArg _ (funext fun c => ?_))
  simp only [mul_right_comm a c b]

/-- In the random Decision BDH world, `cbdhToDBDH A` accepts with probability at most `1 / q`
when `c ↦ c • gT` is injective. -/
theorem probability_dbdhRandomExperiment_cbdhToDBDH_le
    (hgT : Function.Injective fun c : ZMod q => c • gT) (A : G₀ → G₁ → G₀ → ProbComp GT) :
    Pr[dbdhRandomExperiment q g₀ g₁ gT (cbdhToDBDH A)] ≤ 1 / q := by
  have hle :
      ProbComp.eval (dbdhRandomExperiment q g₀ g₁ gT (cbdhToDBDH A)) true ≤ (q : ℝ≥0∞)⁻¹ := by
    simp only [dbdhRandomExperiment, cbdhToDBDH, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform]
    refine PMF.bind_apply_le_on_support _ fun a _ => ?_
    refine PMF.bind_apply_le_on_support _ fun b _ => ?_
    refine PMF.bind_apply_le_on_support _ fun c _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_apply_le_on_support _ fun z _ => ?_
    refine (PMF.uniformOfFintype_bind_pure_apply_true_le fun d hd d' hd' =>
      hgT ((of_decide_eq_true hd).symm.trans (of_decide_eq_true hd'))).trans_eq ?_
    rw [ZMod.card]
  simpa only [one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (by simp [NeZero.ne q]) hle

/-- Fixed-group CBDH advantage is at most the Decision BDH advantage of `cbdhToDBDH` plus `1 / q`
when `c ↦ c • gT` is injective. -/
theorem cbdhAdvantage_le_dbdhAdvantage_add
    (hgT : Function.Injective fun c : ZMod q => c • gT) (A : G₀ → G₁ → G₀ → ProbComp GT) :
    cbdhAdvantage q g₀ g₁ gT A ≤ dbdhAdvantage q g₀ g₁ gT (cbdhToDBDH A) + 1 / q := by
  have hreal : (cbdhAdvantage q g₀ g₁ gT A : ℝ) =
      Pr[dbdhRealExperiment q g₀ g₁ gT (cbdhToDBDH A)] := by
    simp only [cbdhAdvantage, Experiment.coe_succProbability, eval_dbdhRealExperiment_cbdhToDBDH]
  have hrand := probability_dbdhRandomExperiment_cbdhToDBDH_le q g₀ g₁ gT hgT A
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [hreal, dbdhAdvantage, Experiment.coe_advantage]
  have hle : Pr[dbdhRealExperiment q g₀ g₁ gT (cbdhToDBDH A)] -
      Pr[dbdhRandomExperiment q g₀ g₁ gT (cbdhToDBDH A)] ≤
      |Pr[dbdhRealExperiment q g₀ g₁ gT (cbdhToDBDH A)] -
        Pr[dbdhRandomExperiment q g₀ g₁ gT (cbdhToDBDH A)]| :=
    le_abs_self _
  linarith

/-- Fixed-group reduction from CDH in `G₀` to CBDH via a pairing `e`. -/
@[expose] def cdhToCBDH (e : G₀ → G₁ → GT) (A : G₀ → G₀ → ProbComp G₀)
    (u₀ : G₀) (u₁ : G₁) (v₀ : G₀) : ProbComp GT := do
  let w ← A u₀ v₀
  return e w u₁

/-- Fixed-group CDH advantage in `G₀` is bounded by the CBDH advantage of `cdhToCBDH`. -/
theorem cdhAdvantage_le_cbdhAdvantage_cdhToCBDH (e : G₀ → G₁ → GT)
    (he : ∀ (x : ZMod q) (y : ZMod q), e (x • g₀) (y • g₁) = (x * y) • gT)
    [DecidableEq G₀] (A : G₀ → G₀ → ProbComp G₀) :
    cdhAdvantage q g₀ A ≤ cbdhAdvantage q g₀ g₁ gT (cdhToCBDH e A) := by
  refine Game.succProbability_mono ?_
  simp only [cdhExperiment, cbdhExperiment, cdhToCBDH, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_mono_on_support _ _ fun a _ => ?_
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_apply_mono_on_support _ _ fun c _ => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (ZMod q)) (PMF.bind _ _)]
  refine PMF.bind_apply_mono_on_support _ _ fun b _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun w _ => ?_
  by_cases hw : w = (a * c) • g₀
  · simp [hw, he, mul_right_comm]
  · simp [hw]

end FixedCBDH

/-! ### Asymptotic Computational BDH over `PairingGroupFamily` -/

namespace PairingGroupFamily

variable (P : PairingGroupFamily)

/-- Input of a Computational BDH adversary: security parameter, group parameters `d`, and the
three challenge elements `(a • g₀, b • g₁, c • g₀)`. -/
structure CBDHInput where
  /-- The security parameter, given to machines in unary. -/
  secParam : ℕ
  /-- Public parameters selecting the pairing groups. -/
  groupParameters : P.G₀.Desc
  /-- First source challenge `a • g₀ ∈ G₀`. -/
  firstZero : P.G₀.Carrier groupParameters
  /-- Second source challenge `b • g₁ ∈ G₁`. -/
  secondOne : P.G₁.Carrier groupParameters
  /-- Third source challenge `c • g₀ ∈ G₀`. -/
  thirdZero : P.G₀.Carrier groupParameters

/-- Encoding of `CBDHInput P`: unary security parameter, `P.G₀.encDesc`, and the three encoded
group elements, each framed except the last. -/
enc_structure encCBDHInput (P : PairingGroupFamily) : CBDHInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  firstZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters),
  secondOne : (P.G₁.encode groupParameters) using (P.G₁.encode_injective groupParameters),
  thirdZero : (P.G₀.encode groupParameters) using (P.G₀.encode_injective groupParameters)

/-- A Computational BDH adversary over `P`: given `(n, d, a • g₀, b • g₁, c • g₀)`, it outputs
an element of `P.GT.Carrier d`. -/
abbrev CBDHAdversary : Type :=
  ℕ → (d : P.G₀.Desc) → P.G₀.Carrier d → P.G₁.Carrier d → P.G₀.Carrier d →
    ProbComp (P.GT.Carrier d)

variable {P} in
/-- Uniform strict PPT admissibility of a Computational BDH adversary. -/
@[expose] def CBDHAdversary.IsPPT (adversary : P.CBDHAdversary) : Prop :=
  IsPPTOn P.encCBDHInput encBits fun x =>
    P.GT.encode x.groupParameters <$>
      adversary x.secParam x.groupParameters x.firstZero x.secondOne x.thirdZero

/-- Asymptotic Computational BDH game over `setup`. -/
@[expose] noncomputable def cbdhGame (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.CBDHAdversary) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d =>
    cbdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d) (P.GT.generator d)
      (adversary n d)

/-- The Computational Bilinear Diffie–Hellman assumption over a pairing group family `P` and setup
law `setup`: every uniform strict PPT CBDH adversary wins `cbdhGame` with negligible
probability. -/
@[expose] def CBDH (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ adversary : P.CBDHAdversary, adversary.IsPPT →
    Negligible fun n => Game.succProbability (P.cbdhGame setup adversary n)

/-- Lift a CBDH adversary to a Decision BDH distinguisher. -/
@[expose] def cbdhToDBDHDistinguisher (adversary : P.CBDHAdversary) : P.DBDHDistinguisher :=
  fun n d => cbdhToDBDH (adversary n d)

/-- In the real Decision BDH game, `cbdhToDBDHDistinguisher` has the same law as `cbdhGame`. -/
theorem dbdhRealGame_cbdhToDBDHDistinguisher (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.CBDHAdversary) (n : ℕ) :
    P.dbdhRealGame setup (P.cbdhToDBDHDistinguisher adversary) n =
      P.cbdhGame setup adversary n := by
  simp only [dbdhRealGame, cbdhGame, cbdhToDBDHDistinguisher, Game.withSetup]
  refine congrArg _ (funext fun d => ?_)
  exact eval_dbdhRealExperiment_cbdhToDBDH (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
    (P.GT.generator d) (adversary n d)

/-- In the random Decision BDH game, `cbdhToDBDHDistinguisher` accepts with probability at most
`1 / m` when every supported group has order at least `m > 0`. -/
theorem succProbability_dbdhRandomGame_cbdhToDBDHDistinguisher_le
    (setup : ℕ → PMF P.G₀.Desc) (adversary : P.CBDHAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ P.G₀.order d) :
    Game.succProbability (P.dbdhRandomGame setup (P.cbdhToDBDHDistinguisher adversary) n) ≤
      1 / m :=
  Game.succProbability_withSetup_le _ _ fun d hd => by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact (probability_dbdhRandomExperiment_cbdhToDBDH_le (P.G₀.order d) (P.G₀.generator d)
      (P.G₁.generator d) (P.GT.generator d) (P.GT.toFamily.smul_generator_injective d)
      (adversary n d)).trans
      (one_div_le_one_div_of_le (by exact_mod_cast hm0) (by exact_mod_cast hm d hd))

/-- Quantitative reduction from CBDH to Decision BDH. -/
theorem succProbability_cbdhGame_le_advantage_dbdh_add (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.CBDHAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ P.G₀.order d) :
    Game.succProbability (P.cbdhGame setup adversary n) ≤
      Game.advantage (P.dbdhRealGame setup (P.cbdhToDBDHDistinguisher adversary) n)
        (P.dbdhRandomGame setup (P.cbdhToDBDHDistinguisher adversary) n) + 1 / m := by
  game_trans
    [P.dbdhRealGame setup (P.cbdhToDBDHDistinguisher adversary) n,
     P.dbdhRandomGame setup (P.cbdhToDBDHDistinguisher adversary) n]
    using [P.dbdhRealGame_cbdhToDBDHDistinguisher setup adversary n, le_rfl,
      P.succProbability_dbdhRandomGame_cbdhToDBDHDistinguisher_le setup adversary n m hm0 hm]

variable {P} in
/-- `cbdhToDBDHDistinguisher` preserves uniform strict PPT. -/
theorem isPPT_cbdhToDBDHDistinguisher {adversary : P.CBDHAdversary} (hA : adversary.IsPPT) :
    (P.cbdhToDBDHDistinguisher adversary).IsPPT := by
  have hflat : ComputableInPolyTime
      (fun x : P.DBDHInput =>
        (x.secParam, x.groupParameters, P.G₀.encode x.groupParameters x.leftZero,
          P.G₁.encode x.groupParameters x.leftOne, P.G₀.encode x.groupParameters x.rightZero,
          P.G₁.encode x.groupParameters x.thirdOne,
          P.GT.encode x.groupParameters x.candidateTarget))
      P.encDBDHInput
      (encPair encUnary (encPair P.G₀.encDesc
        (encPair encBits (encPair encBits (encPair encBits (encPair encBits encBits)))))) :=
    (ComputableInPolyTime.id' (encIn := P.encDBDHInput)).of_enc_eq fun x =>
      (P.encDBDHInput_apply x).symm
  have hsec : ComputableInPolyTime (fun x : P.DBDHInput => x.secParam) P.encDBDHInput encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hflat).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime (fun x : P.DBDHInput => x.groupParameters)
      P.encDBDHInput P.G₀.encDesc :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hflat)).of_enc_eq
      fun _ => rfl
  have hu₀ : ComputableInPolyTime (fun x : P.DBDHInput => P.G₀.encode x.groupParameters x.leftZero)
      P.encDBDHInput encBits :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hflat))).of_enc_eq fun _ => rfl
  have hv₀ : ComputableInPolyTime (fun x : P.DBDHInput => P.G₀.encode x.groupParameters x.rightZero)
      P.encDBDHInput encBits :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hflat))))).of_enc_eq fun _ => rfl
  have hw₁ : ComputableInPolyTime (fun x : P.DBDHInput => P.G₁.encode x.groupParameters x.thirdOne)
      P.encDBDHInput encBits :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          hflat)))))).of_enc_eq fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun x : P.DBDHInput =>
        (⟨x.secParam, x.groupParameters, x.leftZero, x.thirdOne, x.rightZero⟩ : P.CBDHInput))
      P.encDBDHInput P.encCBDHInput :=
    (P.encCBDHInput_mk_polyTime hsec hd hu₀ hw₁ hv₀).of_enc_eq fun _ => rfl
  have hcand : ComputableInPolyTime
      (fun x : P.DBDHInput => P.GT.encode x.groupParameters x.candidateTarget)
      P.encDBDHInput encBits :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
          hflat)))))).of_enc_eq fun _ => rfl
  refine ((IsPPTOn.preprocess hA hprep).map_with
    (f := fun x z => decide (z = P.GT.encode x.groupParameters x.candidateTarget))
    ((ComputableInPolyTime.snd _ _).decide_eq'
      (hcand.comp (ComputableInPolyTime.fst _ _)))).congr fun x => by
    simp [cbdhToDBDHDistinguisher, cbdhToDBDH, (P.GT.encode_injective _).eq_iff]

variable {P} in
/-- Decision BDH implies Computational BDH whenever supported group orders grow so `1 / m n` is
negligible. -/
theorem decisionBDH_implies_cbdh {setup : ℕ → PMF P.G₀.Desc} (hDBDH : P.DecisionBDH setup)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ P.G₀.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) : P.CBDH setup := by
  intro adversary hA
  have hdbdh := hDBDH _ (isPPT_cbdhToDBDHDistinguisher hA)
  negligible using fun n =>
    P.succProbability_cbdhGame_le_advantage_dbdh_add setup adversary n (m n) (hm0 n) (hm n)

/-- Lift a CDH adversary in `P.G₀` to a CBDH adversary over `P`. -/
@[expose] def cdhToCBDHAdversary (adversary : P.G₀.CDHAdversary) : P.CBDHAdversary :=
  fun n d => cdhToCBDH (fun x y => P.pair d x y) (adversary n d)

/-- CDH success probability in `P.G₀` is bounded by the CBDH success probability of
`cdhToCBDHAdversary`. -/
theorem succProbability_cdhGame_le_cbdhGame (setup : ℕ → PMF P.G₀.Desc)
    (adversary : P.G₀.CDHAdversary) (n : ℕ) :
    Game.succProbability (P.G₀.cdhGame setup adversary n) ≤
      Game.succProbability (P.cbdhGame setup (P.cdhToCBDHAdversary adversary) n) := by
  simp only [PrimeOrderGroupFamily.cdhGame, cbdhGame, Game.withSetup]
  refine Game.succProbability_mono (PMF.bind_apply_mono_on_support _ _ fun d _ => ?_)
  exact (ENNReal.toNNReal_le_toNNReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (cdhAdvantage_le_cbdhAdvantage_cdhToCBDH (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
      (P.GT.generator d) (fun x y => P.pair d x y)
      (fun x y => P.pair_smul_generator_smul_generator x y) (adversary n d))

variable {P} in
/-- `cdhToCBDHAdversary` preserves uniform strict PPT. -/
theorem isPPT_cdhToCBDHAdversary {adversary : P.G₀.CDHAdversary} (hA : adversary.IsPPT) :
    (P.cdhToCBDHAdversary adversary).IsPPT := by
  have hflat : ComputableInPolyTime
      (fun x : P.CBDHInput =>
        (x.secParam, x.groupParameters, P.G₀.encode x.groupParameters x.firstZero,
          P.G₁.encode x.groupParameters x.secondOne, P.G₀.encode x.groupParameters x.thirdZero))
      P.encCBDHInput
      (encPair encUnary (encPair P.G₀.encDesc
        (encPair encBits (encPair encBits encBits)))) :=
    (ComputableInPolyTime.id' (encIn := P.encCBDHInput)).of_enc_eq fun x =>
      (P.encCBDHInput_apply x).symm
  have hsec : ComputableInPolyTime (fun x : P.CBDHInput => x.secParam)
      P.encCBDHInput encUnary :=
    ((ComputableInPolyTime.fst _ _).comp hflat).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime (fun x : P.CBDHInput => x.groupParameters)
      P.encCBDHInput P.G₀.encDesc :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hflat)).of_enc_eq
      fun _ => rfl
  have hu₀ : ComputableInPolyTime (fun x : P.CBDHInput => P.G₀.encode x.groupParameters x.firstZero)
      P.encCBDHInput encBits :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp hflat))).of_enc_eq fun _ => rfl
  have hu₁ : ComputableInPolyTime
      (fun x : P.CBDHInput => P.G₁.encode x.groupParameters x.secondOne)
      P.encCBDHInput encBits :=
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hflat)))).of_enc_eq
      fun _ => rfl
  have hv₀ : ComputableInPolyTime (fun x : P.CBDHInput => P.G₀.encode x.groupParameters x.thirdZero)
      P.encCBDHInput encBits :=
    ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hflat)))).of_enc_eq
      fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun x : P.CBDHInput =>
        (⟨x.secParam, x.groupParameters, x.firstZero, x.thirdZero⟩ : P.G₀.CDHInput))
      P.encCBDHInput P.G₀.encCDHInput :=
    (P.G₀.encCDHInput_mk_polyTime hsec hd hu₀ hv₀).of_enc_eq fun _ => rfl
  have hpost : ComputableInPolyTime
      (fun p : P.CBDHInput × List Bool =>
        P.pairEncoded (p.1.groupParameters, p.2,
          P.G₁.encode p.1.groupParameters p.1.secondOne))
      (encPair P.encCBDHInput encBits) encBits :=
    P.computableInPolyTime_pairEncoded.comp
      ((hd.comp (ComputableInPolyTime.fst _ _)).prod
        ((ComputableInPolyTime.snd _ _).prod (hu₁.comp (ComputableInPolyTime.fst _ _))))
  refine ((IsPPTOn.preprocess hA hprep).map_with
    (f := fun x w => P.pairEncoded (x.groupParameters, w,
      P.G₁.encode x.groupParameters x.secondOne))
    hpost).congr fun x => ?_
  simp [cdhToCBDHAdversary, cdhToCBDH, P.pairEncoded_encode]

variable {P} in
/-- Computational BDH implies Computational Diffie–Hellman in `G₀`. -/
theorem cbdh_implies_cdh {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) :
    P.G₀.CDH setup := by
  intro adversary hA
  have hcbdh := hCBDH _ (isPPT_cdhToCBDHAdversary hA)
  negligible using P.succProbability_cdhGame_le_cbdhGame setup adversary

variable {P} in
/-- Computational BDH implies Discrete Logarithm hardness in `G₀`. -/
theorem cbdh_implies_discreteLog {setup : ℕ → PMF P.G₀.Desc} (hCBDH : P.CBDH setup) :
    P.G₀.DiscreteLog setup :=
  (cbdh_implies_cdh hCBDH).discreteLog

end PairingGroupFamily

end Cslib.Crypto
