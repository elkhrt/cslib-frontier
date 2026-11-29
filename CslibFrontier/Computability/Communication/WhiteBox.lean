module

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Probability.PMF.Event
import Mathlib.Logic.Embedding.Set
import Mathlib.Tactic.Positivity

/-!
# White-Box Multi-Party Communication and Adaptive Streaming Models

This module formalizes one-way `(k + 1)`-party communication protocols and insertion-only
streaming algorithms in the white-box adversarial model, where an adaptive adversary observes all
previously generated inputs and random coins before choosing the next party's input or stream item.

## Main definitions

* `CslibFrontier.Computability.Communication.WhiteBoxProtocol`: `(k + 1)`-party one-way
  white-box communication protocol with per-party private randomness.
* `CslibFrontier.Computability.Communication.WhiteBoxAdversary`,
  `CslibFrontier.Computability.Communication.DetWhiteBoxAdversary`: adaptive randomized and
  deterministic white-box adversaries.
* `CslibFrontier.Computability.Communication.DetOneWayProtocol`: deterministic `(k + 1)`-party
  one-way communication protocol.
* `CslibFrontier.Computability.Communication.WhiteBoxStreaming`,
  `CslibFrontier.Computability.Communication.StreamingAdversary`: white-box insertion-only
  streaming algorithms with bounded state space and adaptive white-box streaming adversaries.

## Main results

* `CslibFrontier.Computability.Communication.WhiteBoxProtocol.exists_det_le_successProb`: every
  randomized white-box adversary can be replaced by a deterministic white-box adversary without
  increasing the protocol's success probability.
* `CslibFrontier.Computability.Communication.WhiteBoxProtocol.solves_iff_solvesDet`: solving a
  relation against all randomized white-box adversaries is equivalent to solving it against all
  deterministic white-box adversaries.
* `CslibFrontier.Computability.Communication.streamingToWhiteBoxProtocol`: any `b`-bit
  white-box streaming algorithm solving a stream relation induces a `(k + 1)`-party white-box
  communication protocol with `b`-bit messages and at least the same success probability for any
  block-encoded relation.
* `CslibFrontier.Computability.Communication.detStreamingToDetOneWay`: any `b`-bit
  deterministic streaming algorithm induces a `b`-bit deterministic `(k + 1)`-party one-way
  communication protocol.
-/

public section

namespace CslibFrontier.Computability.Communication

open scoped ENNReal

/-- A `(k + 1)`-party one-way communication protocol in the white-box model.
Parties `0, ..., k - 1` compute intermediate messages in `Msg` from the incoming message, their
input, and their private randomness; party `k` outputs a value in `Y`. -/
structure WhiteBoxProtocol (k : ℕ) (X : Fin (k + 1) → Type*) (Y : Type*) where
  /-- Message alphabet shared across intermediate links. -/
  Msg : Type*
  /-- Initial message `m₀` passed to the first party. -/
  init : Msg
  /-- Private randomness type for each party. -/
  Rand : Fin (k + 1) → Type*
  /-- Distribution of private coins for each party. -/
  rand : ∀ i, PMF (Rand i)
  /-- Transition function of intermediate party `i : Fin k`. -/
  step : ∀ i : Fin k, Msg → X i.castSucc → Rand i.castSucc → Msg
  /-- Output function of the last party `k`. -/
  final : Msg → X (Fin.last k) → Rand (Fin.last k) → Y

namespace WhiteBoxProtocol

/-- A protocol has communication at most `C` bits per intermediate party when its message alphabet
injects into `C`-bit strings. -/
@[expose] def CommLE {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (C : ℕ) : Prop :=
  ∃ enc : π.Msg → Cslib.BitString C, Function.Injective enc

theorem commLE_of_card_le {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) [Fintype π.Msg] {C : ℕ}
    (hC : Fintype.card π.Msg ≤ 2 ^ C) : π.CommLE C := by
  have hcard : Fintype.card π.Msg ≤ Fintype.card (Cslib.BitString C) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hC
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

theorem CommLE.card_le {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    {π : WhiteBoxProtocol k X Y} {C : ℕ} (h : π.CommLE C) [Fintype π.Msg] :
    Fintype.card π.Msg ≤ 2 ^ C := by
  obtain ⟨enc, henc⟩ := h
  have hle := Fintype.card_le_of_injective enc henc
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- Restrict a `(k + 2)`-party protocol to its last `k + 1` parties starting from message `m`. -/
@[expose] def tail {k : ℕ} {X : Fin (k + 2) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol (k + 1) X Y) (m : π.Msg) :
    WhiteBoxProtocol k (fun i => X i.succ) Y where
  Msg := π.Msg
  init := m
  Rand := fun i => π.Rand i.succ
  rand i := π.rand i.succ
  step i msg x r := π.step i.succ msg x r
  final msg x r := π.final msg x r

@[simp] theorem tail_msg {k : ℕ} {X : Fin (k + 2) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol (k + 1) X Y) (m : π.Msg) : (π.tail m).Msg = π.Msg :=
  rfl

@[simp] theorem tail_rand {k : ℕ} {X : Fin (k + 2) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol (k + 1) X Y) (m : π.Msg) (i : Fin (k + 1)) :
    (π.tail m).rand i = π.rand i.succ :=
  rfl

theorem CommLE.tail {k : ℕ} {X : Fin (k + 2) → Type*} {Y : Type*}
    {π : WhiteBoxProtocol (k + 1) X Y} {C : ℕ} (h : π.CommLE C) (m : π.Msg) :
    (π.tail m).CommLE C :=
  h

end WhiteBoxProtocol

section
universe uX uR

/-- An adaptive randomized white-box adversary against a `(k + 1)`-party protocol with input
types `X` and protocol randomness types `R`. At each step, the adversary chooses the next party's
input (possibly randomly) as a function of all previous inputs and all previous coins. -/
inductive WhiteBoxAdversary :
    (k : ℕ) → (Fin (k + 1) → Type uX) → (Fin (k + 1) → Type uR) → Type _ where
  /-- Single-party adversary picking the unique input distribution. -/
  | base {X : Fin 1 → Type uX} {R : Fin 1 → Type uR} (pick : PMF (X 0)) :
      WhiteBoxAdversary 0 X R
  /-- Multi-party adversary picking party `0`'s input and continuing adaptively after observing
  `x₀` and `r₀`. -/
  | step {k : ℕ} {X : Fin (k + 2) → Type uX} {R : Fin (k + 2) → Type uR}
      (pick : PMF (X 0))
      (next : X 0 → R 0 → WhiteBoxAdversary k (fun i => X i.succ) (fun i => R i.succ)) :
      WhiteBoxAdversary (k + 1) X R

/-- An adaptive deterministic white-box adversary against a `(k + 1)`-party protocol. -/
inductive DetWhiteBoxAdversary :
    (k : ℕ) → (Fin (k + 1) → Type uX) → (Fin (k + 1) → Type uR) → Type _ where
  /-- Single-party deterministic adversary choosing `x₀`. -/
  | base {X : Fin 1 → Type uX} {R : Fin 1 → Type uR} (pick : X 0) :
      DetWhiteBoxAdversary 0 X R
  /-- Multi-party deterministic adversary choosing `x₀` and continuing adaptively after seeing
  `r₀`. -/
  | step {k : ℕ} {X : Fin (k + 2) → Type uX} {R : Fin (k + 2) → Type uR}
      (pick : X 0)
      (next : R 0 → DetWhiteBoxAdversary k (fun i => X i.succ) (fun i => R i.succ)) :
      DetWhiteBoxAdversary (k + 1) X R

end

namespace DetWhiteBoxAdversary

/-- Embed a deterministic white-box adversary as a randomized white-box adversary. -/
@[expose] noncomputable def toRand :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {R : Fin (k + 1) → Type*} →
    DetWhiteBoxAdversary k X R → WhiteBoxAdversary k X R
  | 0, _, _, .base x₀ => WhiteBoxAdversary.base (PMF.pure x₀)
  | _ + 1, _, _, .step x₀ next => WhiteBoxAdversary.step (PMF.pure x₀) fun _ r₀ => (next r₀).toRand

end DetWhiteBoxAdversary

namespace WhiteBoxAdversary

/-- A deterministic non-adaptive adversary always generating a fixed input tuple `x`. -/
@[expose] noncomputable def ofInputs :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {R : Fin (k + 1) → Type*} →
    (∀ i, X i) → WhiteBoxAdversary k X R
  | 0, _, _, x => WhiteBoxAdversary.base (PMF.pure (x 0))
  | _ + 1, _, _, x => WhiteBoxAdversary.step (PMF.pure (x 0)) fun _ _ => ofInputs fun i => x i.succ

end WhiteBoxAdversary

/-- Joint distribution of `(inputs, output)` generated by running `π` against `adv`. -/
@[expose] noncomputable def WhiteBoxProtocol.run :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → WhiteBoxAdversary k X π.Rand → PMF ((∀ i, X i) × Y)
  | 0, _, _, π, .base pick =>
      pick.bind fun x₀ =>
        (π.rand 0).bind fun r₀ =>
          PMF.pure (Fin.cons x₀ (fun i : Fin 0 => i.elim0), π.final π.init x₀ r₀)
  | _ + 1, _, _, π, .step pick next =>
      pick.bind fun x₀ =>
        (π.rand 0).bind fun r₀ =>
          (run (π.tail (π.step 0 π.init x₀ r₀)) (next x₀ r₀)).bind fun (x', y) =>
            PMF.pure (Fin.cons x₀ x', y)

/-- Success probability of `π` in solving relation `rel` against adversary `adv`. -/
@[expose] noncomputable def WhiteBoxProtocol.successProb {k : ℕ} {X : Fin (k + 1) → Type*}
    {Y : Type*} (π : WhiteBoxProtocol k X Y) (rel : (∀ i, X i) → Y → Prop)
    (adv : WhiteBoxAdversary k X π.Rand) : ℝ :=
  ((π.run adv).toOuterMeasure {p | rel p.1 p.2}).toReal

theorem WhiteBoxProtocol.successProb_nonneg {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (rel : (∀ i, X i) → Y → Prop)
    (adv : WhiteBoxAdversary k X π.Rand) :
    0 ≤ π.successProb rel adv :=
  ENNReal.toReal_nonneg

theorem WhiteBoxProtocol.successProb_le_one {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (rel : (∀ i, X i) → Y → Prop)
    (adv : WhiteBoxAdversary k X π.Rand) :
    π.successProb rel adv ≤ 1 := by
  unfold successProb
  have h1 : (π.run adv).toOuterMeasure {p | rel p.1 p.2} ≤ 1 :=
    Cslib.Probability.PMF.toOuterMeasure_le_one _ _
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

/-- `π` solves relation `rel` with success probability at least `δ` against all white-box
adversaries. -/
@[expose] def WhiteBoxProtocol.Solves {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (δ : ℝ) (rel : (∀ i, X i) → Y → Prop) : Prop :=
  ∀ adv : WhiteBoxAdversary k X π.Rand, δ ≤ π.successProb rel adv

/-- `π` solves relation `rel` with success probability at least `δ` against all deterministic
white-box adversaries. -/
@[expose] def WhiteBoxProtocol.SolvesDet {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (δ : ℝ) (rel : (∀ i, X i) → Y → Prop) : Prop :=
  ∀ adv : DetWhiteBoxAdversary k X π.Rand, δ ≤ π.successProb rel adv.toRand

/-- `π` solves a total function `f` with probability at least `δ`. -/
@[expose] def WhiteBoxProtocol.SolvesFun {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (δ : ℝ) (f : (∀ i, X i) → Y) : Prop :=
  π.Solves δ (fun x y => y = f x)

private lemma exists_bind_toReal_le {α β : Type*} (μ : PMF α) (f : α → PMF β) (E : Set β) :
    ∃ a ∈ μ.support, ((f a).toOuterMeasure E).toReal ≤ ((μ.bind f).toOuterMeasure E).toReal := by
  by_contra h
  push Not at h
  have hne : (μ.bind f).toOuterMeasure E ≠ ⊤ :=
    Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hlt : ∀ a ∈ μ.support, (μ.bind f).toOuterMeasure E < (f a).toOuterMeasure E := by
    intro a ha
    have hlt_real := h a ha
    rwa [← ENNReal.toReal_lt_toReal hne (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have hstrict : μ a₀ * (μ.bind f).toOuterMeasure E < μ a₀ * (f a₀).toOuterMeasure E :=
    ENNReal.mul_lt_mul_right ha₀ (PMF.apply_ne_top μ a₀) (hlt a₀ ha₀)
  have hle : ∀ a, μ a * (μ.bind f).toOuterMeasure E ≤ μ a * (f a).toOuterMeasure E := by
    intro a
    by_cases ha : a ∈ μ.support
    · exact mul_le_mul_right (hlt a ha).le _
    · rw [PMF.apply_eq_zero_iff _ _ |>.mpr ha, zero_mul, zero_mul]
  have hne_sum : (∑' a, μ a * (μ.bind f).toOuterMeasure E) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    exact hne
  have hsum : (∑' a, μ a * (μ.bind f).toOuterMeasure E) < ∑' a, μ a * (f a).toOuterMeasure E :=
    ENNReal.tsum_lt_tsum hne_sum hle hstrict
  rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul, ← PMF.toOuterMeasure_bind_apply] at hsum
  exact lt_irrefl _ hsum

private lemma toReal_bind_le_of_forall {α β : Type*} (μ : PMF α) (f g : α → PMF β) (E : Set β)
    (h : ∀ a, ((f a).toOuterMeasure E).toReal ≤ ((g a).toOuterMeasure E).toReal) :
    ((μ.bind f).toOuterMeasure E).toReal ≤ ((μ.bind g).toOuterMeasure E).toReal := by
  refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun a => mul_le_mul_right ?_ _
  rw [← ENNReal.toReal_le_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact h a

/-- Every randomized white-box adversary can be replaced by a deterministic white-box adversary
without increasing the protocol's success probability. -/
theorem WhiteBoxProtocol.exists_det_le_successProb :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (π : WhiteBoxProtocol k X Y) → (rel : (∀ i, X i) → Y → Prop) →
    (adv : WhiteBoxAdversary k X π.Rand) →
    ∃ d : DetWhiteBoxAdversary k X π.Rand, π.successProb rel d.toRand ≤ π.successProb rel adv
  | 0, _, _, π, rel, .base pick => by
    obtain ⟨x₀, _, hx₀⟩ := exists_bind_toReal_le pick
      (fun x₀ => (π.rand 0).bind fun r₀ =>
        PMF.pure (Fin.cons x₀ (fun i : Fin 0 => i.elim0), π.final π.init x₀ r₀))
      {p | rel p.1 p.2}
    refine ⟨DetWhiteBoxAdversary.base x₀, ?_⟩
    simpa [successProb, run, DetWhiteBoxAdversary.toRand] using hx₀
  | _ + 1, _, Y, π, rel, .step pick next => by
    let stepFn := fun x₀ => (π.rand 0).bind fun r₀ =>
      ((π.tail (π.step 0 π.init x₀ r₀)).run (next x₀ r₀)).bind fun (x', y) =>
        PMF.pure (Fin.cons x₀ x', y)
    obtain ⟨x₀, _, hx₀⟩ := exists_bind_toReal_le pick stepFn {p | rel p.1 p.2}
    have ih := fun r₀ => exists_det_le_successProb (π.tail (π.step 0 π.init x₀ r₀))
      (fun x' y => rel (Fin.cons x₀ x') y) (next x₀ r₀)
    choose d_next hd_next using ih
    refine ⟨DetWhiteBoxAdversary.step x₀ d_next, ?_⟩
    have hstep :
        ((WhiteBoxProtocol.run π (DetWhiteBoxAdversary.step x₀ d_next).toRand).toOuterMeasure
          {p | rel p.1 p.2}).toReal ≤ (stepFn x₀ |>.toOuterMeasure {p | rel p.1 p.2}).toReal := by
      have hr : WhiteBoxProtocol.run π (DetWhiteBoxAdversary.step x₀ d_next).toRand =
          (π.rand 0).bind fun r₀ =>
            ((π.tail (π.step 0 π.init x₀ r₀)).run (d_next r₀).toRand).bind fun p =>
              PMF.pure (Fin.cons x₀ p.1, p.2) :=
        PMF.pure_bind x₀ _
      rw [hr]
      refine toReal_bind_le_of_forall (π.rand 0) _ _ _ fun r₀ => ?_
      have hsub := hd_next r₀
      have heq (adv' : WhiteBoxAdversary _ _ (π.tail (π.step 0 π.init x₀ r₀)).Rand) :
          (((π.tail (π.step 0 π.init x₀ r₀)).run adv').bind fun p =>
              PMF.pure (Fin.cons x₀ p.1, p.2)).toOuterMeasure {p | rel p.1 p.2} =
            ((π.tail (π.step 0 π.init x₀ r₀)).run adv').toOuterMeasure
              {p | rel (Fin.cons x₀ p.1) p.2} := by
        rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun ⟨x', y⟩ => ?_
        simp [PMF.toOuterMeasure_pure_apply, Set.indicator]
      rw [heq (d_next r₀).toRand]
      have hheqR := heq (next x₀ r₀)
      rw [hheqR]
      exact hsub
    exact show _ ≤ ((pick.bind stepFn).toOuterMeasure {p | rel p.1 p.2}).toReal from
      hstep.trans hx₀

/-- Solving against all randomized white-box adversaries is equivalent to solving against all
deterministic white-box adversaries. -/
theorem WhiteBoxProtocol.solves_iff_solvesDet {k : ℕ} {X : Fin (k + 1) → Type*} {Y : Type*}
    (π : WhiteBoxProtocol k X Y) (δ : ℝ) (rel : (∀ i, X i) → Y → Prop) :
    π.Solves δ rel ↔ π.SolvesDet δ rel := by
  refine ⟨fun h adv => h adv.toRand, fun h adv => ?_⟩
  obtain ⟨d, hd⟩ := π.exists_det_le_successProb rel adv
  exact (h d).trans hd

/-- A deterministic `(k + 1)`-party one-way communication protocol. -/
structure DetOneWayProtocol (k : ℕ) (X : Fin (k + 1) → Type*) (Y : Type*) (Msg : Type*) where
  /-- Initial message passed to party `0`. -/
  init : Msg
  /-- Deterministic message computed by party `i : Fin k`. -/
  step : ∀ i : Fin k, Msg → X i.castSucc → Msg
  /-- Deterministic output computed by party `k`. -/
  final : Msg → X (Fin.last k) → Y

namespace DetOneWayProtocol

/-- Execute a deterministic one-way protocol from party `0` to `k`. -/
@[expose] def runFrom : {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y Msg : Type*} →
    DetOneWayProtocol k X Y Msg → (∀ i, X i) → Y
  | 0, _, _, _, p, x => p.final p.init (x 0)
  | _ + 1, _, _, _, p, x =>
      let p' : DetOneWayProtocol _ _ _ _ :=
        { init := p.step 0 p.init (x 0)
          step := fun i => p.step i.succ
          final := p.final }
      runFrom p' (fun i => x i.succ)

/-- A deterministic one-way protocol solves relation `rel` if its output satisfies `rel` on all
inputs. -/
@[expose] def Solves {k : ℕ} {X : Fin (k + 1) → Type*} {Y Msg : Type*}
    (p : DetOneWayProtocol k X Y Msg) (rel : (∀ i, X i) → Y → Prop) : Prop :=
  ∀ x, rel x (p.runFrom x)

/-- A deterministic one-way protocol computes a total function `f` if it agrees with `f` everywhere.
-/
@[expose] def ComputesFun {k : ℕ} {X : Fin (k + 1) → Type*} {Y Msg : Type*}
    (p : DetOneWayProtocol k X Y Msg) (f : (∀ i, X i) → Y) : Prop :=
  ∀ x, p.runFrom x = f x

/-- Communication bound of a deterministic protocol in bits. -/
@[expose] def CommLE {k : ℕ} {X : Fin (k + 1) → Type*} {Y Msg : Type*}
    (_ : DetOneWayProtocol k X Y Msg) (C : ℕ) : Prop :=
  ∃ enc : Msg → Cslib.BitString C, Function.Injective enc

theorem commLE_of_card_le {k : ℕ} {X : Fin (k + 1) → Type*} {Y Msg : Type*}
    [Fintype Msg] (p : DetOneWayProtocol k X Y Msg) {C : ℕ}
    (hC : Fintype.card Msg ≤ 2 ^ C) : p.CommLE C := by
  have hcard : Fintype.card Msg ≤ Fintype.card (Cslib.BitString C) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hC
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

theorem CommLE.card_le {k : ℕ} {X : Fin (k + 1) → Type*} {Y Msg : Type*}
    {p : DetOneWayProtocol k X Y Msg} {C : ℕ} (h : p.CommLE C) [Fintype Msg] :
    Fintype.card Msg ≤ 2 ^ C := by
  obtain ⟨enc, henc⟩ := h
  have hle := Fintype.card_le_of_injective enc henc
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hle

/-- Embed a deterministic protocol as a white-box protocol with trivial randomness. -/
@[expose] noncomputable def toWhiteBox {k : ℕ} {X : Fin (k + 1) → Type*} {Y Msg : Type*}
    (p : DetOneWayProtocol k X Y Msg) : WhiteBoxProtocol k X Y where
  Msg := Msg
  init := p.init
  Rand := fun _ => Unit
  rand _ := PMF.pure ()
  step i m x _ := p.step i m x
  final m x _ := p.final m x

end DetOneWayProtocol

/-- A white-box insertion-only streaming algorithm over item type `α`, memory state type `σ`,
output type `β`, and per-step randomness type `R`. -/
structure WhiteBoxStreaming (σ α β R : Type*) where
  /-- Initial memory state. -/
  init : σ
  /-- Per-step coin distribution. -/
  rand : PMF R
  /-- Memory update upon reading one stream item and drawing fresh coins. -/
  update : σ → α → R → σ
  /-- Output extracted from the final memory state. -/
  output : σ → β

namespace WhiteBoxStreaming

/-- `S` uses at most `b` bits of space when its state space injects into `b`-bit strings. -/
@[expose] def SpaceLE {σ α β R : Type*} (_ : WhiteBoxStreaming σ α β R) (b : ℕ) : Prop :=
  ∃ enc : σ → Cslib.BitString b, Function.Injective enc

theorem spaceLE_of_card_le {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R) [Fintype σ]
    {b : ℕ} (hb : Fintype.card σ ≤ 2 ^ b) : S.SpaceLE b := by
  have hcard : Fintype.card σ ≤ Fintype.card (Cslib.BitString b) := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hb
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

/-- Run `S` on a fixed list `u` from state `q`, returning the distribution over `(coins, state)`.
-/
@[expose] noncomputable def runListFrom {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R) :
    σ → (u : List α) → PMF ((Fin u.length → R) × σ)
  | q, [] => PMF.pure (Fin.elim0, q)
  | q, a :: u =>
      S.rand.bind fun r =>
        (S.runListFrom (S.update q a r) u).bind fun (rs, q') =>
          PMF.pure (Fin.cons r rs, q')

end WhiteBoxStreaming

/-- An adaptive white-box streaming adversary for streams of length `m` over `α` against
per-step coins `R`. At each step, the adversary chooses the next stream element (possibly randomly)
as a function of all previously chosen items and previously drawn coins. -/
inductive StreamingAdversary (α R : Type*) : ℕ → Type _ where
  /-- Empty stream of length `0`. -/
  | nil : StreamingAdversary α R 0
  /-- Choose the next stream element `a` and continue adaptively after observing `a` and `r`. -/
  | cons {m : ℕ} (pick : PMF α) (next : α → R → StreamingAdversary α R m) :
      StreamingAdversary α R (m + 1)

/-- Joint distribution of `(stream, finalOutput)` when running streaming algorithm `S` from state
`q` against white-box streaming adversary `adv`. -/
@[expose] noncomputable def WhiteBoxStreaming.runFrom {σ α β R : Type*}
    (S : WhiteBoxStreaming σ α β R) (q : σ) :
    {m : ℕ} → StreamingAdversary α R m → PMF (List α × β)
  | 0, .nil => PMF.pure ([], S.output q)
  | _ + 1, .cons pick next =>
      pick.bind fun a =>
        S.rand.bind fun r =>
          (S.runFrom (S.update q a r) (next a r)).bind fun (u, y) =>
            PMF.pure (a :: u, y)

/-- `S` solves stream relation `rel` on streams of length `m` against all white-box streaming
adversaries with success probability at least `δ`. -/
@[expose] def WhiteBoxStreaming.Solves {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    (m : ℕ) (δ : ℝ) (rel : List α → β → Prop) : Prop :=
  ∀ adv : StreamingAdversary α R m,
    δ ≤ ((S.runFrom S.init adv).toOuterMeasure {p | rel p.1 p.2}).toReal

section StreamingToCommunication

private noncomputable def piCoins {R : Type*} (p : PMF R) : (n : ℕ) → PMF (Fin n → R)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => p.bind fun r => (piCoins p n).map (Fin.cons r)

private def streamBlockStep {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R) :
    σ → (u : List α) → (Fin u.length → R) → σ
  | q, [], _ => q
  | q, a :: u, rs => streamBlockStep S (S.update q a (rs 0)) u (Fin.tail rs)

private lemma runListFrom_eq_map {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    (q : σ) (u : List α) :
    S.runListFrom q u =
      (piCoins S.rand u.length).map fun rs => (rs, streamBlockStep S q u rs) := by
  induction u generalizing q with
  | nil =>
    rw [WhiteBoxStreaming.runListFrom, PMF.map]
    rw [show piCoins S.rand [].length = PMF.pure Fin.elim0 from rfl]
    rw [PMF.pure_bind]
    rfl
  | cons a u ih =>
    rw [WhiteBoxStreaming.runListFrom, PMF.map]
    rw [show piCoins S.rand (a :: u).length =
      S.rand.bind fun r => (piCoins S.rand u.length).map (Fin.cons r) from rfl]
    simp only [ih, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (S.rand.bind ·) (funext fun r => ?_)
    simp only [streamBlockStep]
    rfl

private noncomputable def blockStreamProtocol {σ α β R : Type*}
    (S : WhiteBoxStreaming σ α β R) (q : σ) (k : ℕ) {X : Fin (k + 1) → Type*} {Y : Type*}
    (len : Fin (k + 1) → ℕ) (enc : ∀ i, X i → List α)
    (henc : ∀ i x, (enc i x).length = len i) (dec : β → Y) :
    WhiteBoxProtocol k X Y where
  Msg := σ
  init := q
  Rand i := Fin (len i) → R
  rand i := piCoins S.rand (len i)
  step i msg x rs :=
    streamBlockStep S msg (enc i.castSucc x) (fun j => rs (Fin.cast (henc _ x) j))
  final msg x rs :=
    dec (S.output (streamBlockStep S msg (enc (Fin.last k) x)
      (fun j => rs (Fin.cast (henc _ x) j))))

private noncomputable def feedBlock {α R : Type*} :
    (u : List α) → {m : ℕ} → ((Fin u.length → R) → StreamingAdversary α R m) →
    StreamingAdversary α R (u.length + m)
  | [], _, cont => (Nat.zero_add _).symm ▸ cont Fin.elim0
  | a :: u, m, cont =>
      (Nat.add_right_comm u.length m 1) ▸
        StreamingAdversary.cons (PMF.pure a) fun _ r => feedBlock u (fun rs => cont (Fin.cons r rs))

private lemma runFrom_cast {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R) (q : σ)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (adv : StreamingAdversary α R m₁) :
    S.runFrom q (h ▸ adv) = S.runFrom q adv := by
  subst h
  rfl

private lemma runFrom_feedBlock {σ α β R : Type*} (S : WhiteBoxStreaming σ α β R)
    (q : σ) (u : List α) {m : ℕ} (cont : (Fin u.length → R) → StreamingAdversary α R m) :
    S.runFrom q (feedBlock u cont) =
      (S.runListFrom q u).bind fun (rs, q') =>
        (S.runFrom q' (cont rs)).bind fun (v, y) =>
          PMF.pure (u ++ v, y) := by
  induction u generalizing q with
  | nil =>
    simp only [feedBlock, WhiteBoxStreaming.runListFrom, PMF.pure_bind, List.nil_append]
    rw [runFrom_cast]
    simp
  | cons a u ih =>
    simp only [feedBlock]
    rw [runFrom_cast]
    simp only [WhiteBoxStreaming.runFrom, PMF.pure_bind, WhiteBoxStreaming.runListFrom,
      PMF.bind_bind]
    refine congrArg (S.rand.bind ·) (funext fun r => ?_)
    rw [ih]
    simp only [PMF.bind_bind, PMF.pure_bind, List.cons_append]

/-- Flatten encoded party inputs into a single stream. -/
@[expose] def flattenEncoded {α : Type*} : {k : ℕ} → {X : Fin (k + 1) → Type*} →
    (∀ i, X i → List α) → (∀ i, X i) → List α
  | 0, _, enc, x => enc 0 (x 0)
  | _ + 1, _, enc, x => enc 0 (x 0) ++ flattenEncoded (fun i => enc i.succ) (fun i => x i.succ)

private noncomputable def detAdvToStreamAdv {α R : Type*} :
    {k : ℕ} → {X : Fin (k + 1) → Type*} →
    (len : Fin (k + 1) → ℕ) → (enc : ∀ i, X i → List α) →
    (henc : ∀ i x, (enc i x).length = len i) →
    DetWhiteBoxAdversary k X (fun i => Fin (len i) → R) →
    StreamingAdversary α R (∑ i, len i)
  | 0, _, len, enc, henc, .base x₀ =>
      let adv₀ : StreamingAdversary α R ((enc 0 x₀).length + 0) :=
        feedBlock (enc 0 x₀) fun _ => .nil
      have hlen : (enc 0 x₀).length + 0 = ∑ i : Fin 1, len i := by
        rw [Nat.add_zero, henc 0 x₀, Fin.sum_univ_one]
      hlen ▸ adv₀
  | k + 1, _, len, enc, henc, .step x₀ next =>
      let adv₀ := feedBlock (enc 0 x₀) fun rs =>
        detAdvToStreamAdv (fun i => len i.succ) (fun i => enc i.succ) (fun i => henc i.succ)
          (next fun j => rs (Fin.cast (henc 0 x₀).symm j))
      have hlen : (enc 0 x₀).length + ∑ i : Fin (k + 1), len i.succ = ∑ i : Fin (k + 2), len i := by
        rw [henc 0 x₀]
        exact (Fin.sum_univ_succ len).symm
      hlen ▸ adv₀

private lemma piCoins_cast_bind {R γ : Type*} (p : PMF R) {n m : ℕ} (h : n = m)
    (f : (Fin n → R) → PMF γ) :
    (piCoins p m).bind (fun rs => f fun j => rs (Fin.cast h j)) = (piCoins p n).bind f := by
  subst h
  rfl

private lemma run_blockStreamProtocol_eq_stream {σ α β R : Type*}
    (S : WhiteBoxStreaming σ α β R) (q : σ) :
    {k : ℕ} → {X : Fin (k + 1) → Type*} → {Y : Type*} →
    (len : Fin (k + 1) → ℕ) → (enc : ∀ i, X i → List α) →
    (henc : ∀ i x, (enc i x).length = len i) → (dec : β → Y) →
    (d : DetWhiteBoxAdversary k X (fun i => Fin (len i) → R)) →
    ((blockStreamProtocol S q k len enc henc dec).run d.toRand).map
        (fun (x, y) => (flattenEncoded enc x, y)) =
      (S.runFrom q (detAdvToStreamAdv len enc henc d)).map
        (fun (u, b) => (u, dec b))
  | 0, _, _, len, enc, henc, dec, .base x₀ => by
    simp only [blockStreamProtocol, WhiteBoxProtocol.run, DetWhiteBoxAdversary.toRand,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, flattenEncoded, detAdvToStreamAdv]
    rw [runFrom_cast, runFrom_feedBlock, runListFrom_eq_map, PMF.map, PMF.bind_bind, PMF.bind_bind]
    simp only [WhiteBoxStreaming.runFrom, PMF.pure_bind, List.append_nil, Function.comp_def,
      Fin.cons_zero]
    change (piCoins S.rand (len 0)).bind (fun rs => PMF.pure (enc 0 x₀,
      dec (S.output (streamBlockStep S q (enc 0 x₀) fun j => rs (Fin.cast (henc 0 x₀) j))))) = _
    exact piCoins_cast_bind S.rand (henc 0 x₀)
      (fun a => PMF.pure (enc 0 x₀, dec (S.output (streamBlockStep S q (enc 0 x₀) a))))
  | k + 1, X, Y, len, enc, henc, dec, .step x₀ next => by
    simp only [blockStreamProtocol, WhiteBoxProtocol.run, DetWhiteBoxAdversary.toRand,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, detAdvToStreamAdv]
    rw [runFrom_cast, runFrom_feedBlock, runListFrom_eq_map, PMF.map, PMF.bind_bind, PMF.bind_bind]
    simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [← piCoins_cast_bind S.rand (henc 0 x₀)]
    refine congrArg ((piCoins S.rand (len 0)).bind ·) (funext fun rs => ?_)
    have heq_map : (((blockStreamProtocol S q (k + 1) len enc henc dec).tail
        (streamBlockStep S q (enc 0 x₀) fun j => rs (Fin.cast (henc 0 x₀) j))).run
          (next rs).toRand).map (fun (x', y) => (flattenEncoded enc (Fin.cons x₀ x'), y)) =
        ((S.runFrom (streamBlockStep S q (enc 0 x₀) fun j => rs (Fin.cast (henc 0 x₀) j))
          (detAdvToStreamAdv (fun i => len i.succ) (fun i => enc i.succ) (fun i => henc i.succ)
            (next rs))).bind fun (v, y) => PMF.pure (enc 0 x₀ ++ v, dec y)) := by
      have hflat : (fun (p : (∀ i : Fin (k + 1), X i.succ) × Y) =>
          (flattenEncoded enc (Fin.cons x₀ p.1), p.2)) =
          (fun (q : List α × Y) => (enc 0 x₀ ++ q.1, q.2)) ∘
            (fun (p : (∀ i : Fin (k + 1), X i.succ) × Y) =>
              (flattenEncoded (fun i => enc i.succ) p.1, p.2)) := by
        ext ⟨x', y⟩ <;> simp [flattenEncoded]
      rw [hflat, ← PMF.map_comp]
      change PMF.map (fun q => (enc 0 x₀ ++ q.1, q.2))
          (PMF.map (fun p => (flattenEncoded (fun i => enc i.succ) p.1, p.2))
            ((blockStreamProtocol S
              (streamBlockStep S q (enc 0 x₀) fun j => rs (Fin.cast (henc 0 x₀) j))
              k (fun i => len i.succ) (fun i => enc i.succ) (fun i => henc i.succ) dec).run
              (next rs).toRand)) = _
      have ih' := run_blockStreamProtocol_eq_stream S
        (streamBlockStep S q (enc 0 x₀) fun j => rs (Fin.cast (henc 0 x₀) j))
        (fun i => len i.succ) (fun i => enc i.succ) (fun i => henc i.succ) dec (next rs)
      rw [ih', PMF.map_comp, PMF.map]
      rfl
    have hcast_rs : (fun j : Fin (len 0) =>
        rs (Fin.cast (henc 0 x₀) (Fin.cast (henc 0 x₀).symm j))) = rs := by
      funext j
      simp
    simp only [hcast_rs, flattenEncoded, PMF.map] at heq_map ⊢
    exact heq_map

section
universe uσ uα uβ uR uX uY

/-- Any white-box streaming algorithm using space `b` that solves a stream relation `relStream` on
streams of length `∑ i, len i` with success probability at least `δ` induces a `(k + 1)`-party
white-box communication protocol with communication at most `b` and success probability at least
`δ` for any relation `rel` whose encoded blocks reduce to `relStream`. -/
theorem streamingToWhiteBoxProtocol
    {σ : Type uσ} {α : Type uα} {β : Type uβ} {R : Type uR}
    (S : WhiteBoxStreaming σ α β R) {b : ℕ} (hb : S.SpaceLE b)
    (k : ℕ) {X : Fin (k + 1) → Type uX} {Y : Type uY}
    (len : Fin (k + 1) → ℕ) (enc : ∀ i, X i → List α)
    (henc : ∀ i x, (enc i x).length = len i) (dec : β → Y)
    {relStream : List α → β → Prop} {rel : (∀ i, X i) → Y → Prop}
    (hrel : ∀ x y, relStream (flattenEncoded enc x) y → rel x (dec y))
    {δ : ℝ} (hS : S.Solves (∑ i, len i) δ relStream) :
    ∃ π : WhiteBoxProtocol.{uX, uY, uσ, uR} k X Y, π.CommLE b ∧ π.Solves δ rel := by
  let π := blockStreamProtocol S S.init k len enc henc dec
  refine ⟨π, hb, ?_⟩
  rw [WhiteBoxProtocol.solves_iff_solvesDet]
  intro d
  have hstream := hS (detAdvToStreamAdv len enc henc d)
  have heq := run_blockStreamProtocol_eq_stream S S.init len enc henc dec d
  have hle : (S.runFrom S.init (detAdvToStreamAdv len enc henc d)).toOuterMeasure
      {p | relStream p.1 p.2} ≤ (π.run d.toRand).toOuterMeasure {p | rel p.1 p.2} := by
    let g₁ : (∀ i, X i) × Y → List α × Y := fun (x, y) => (flattenEncoded enc x, y)
    let g₂ : List α × β → List α × Y := fun (u, b) => (u, dec b)
    let E : Set (List α × Y) := {q | ∀ x, flattenEncoded enc x = q.1 → rel x q.2}
    have h1 : (S.runFrom S.init (detAdvToStreamAdv len enc henc d)).toOuterMeasure
        {p | relStream p.1 p.2} ≤
        ((S.runFrom S.init (detAdvToStreamAdv len enc henc d)).map g₂).toOuterMeasure E := by
      rw [PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.OuterMeasure.mono _ fun ⟨u, b⟩ hu x hux => ?_
      exact hrel x b (hux.symm ▸ hu)
    have h2 : (π.run d.toRand).toOuterMeasure (g₁ ⁻¹' E) ≤
        (π.run d.toRand).toOuterMeasure {p | rel p.1 p.2} :=
      MeasureTheory.OuterMeasure.mono _ fun ⟨x, y⟩ hx => hx x rfl
    calc (S.runFrom S.init (detAdvToStreamAdv len enc henc d)).toOuterMeasure
          {p | relStream p.1 p.2}
        ≤ ((S.runFrom S.init (detAdvToStreamAdv len enc henc d)).map g₂).toOuterMeasure E := h1
      _ = ((π.run d.toRand).map g₁).toOuterMeasure E :=
          congrArg (fun p => p.toOuterMeasure E) heq.symm
      _ = (π.run d.toRand).toOuterMeasure (g₁ ⁻¹' E) := PMF.toOuterMeasure_map_apply _ _ _
      _ ≤ (π.run d.toRand).toOuterMeasure {p | rel p.1 p.2} := h2
  exact hstream.trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hle)

end

private lemma detStreaming_aux {σ α β : Type*} [Nonempty σ]
    (A : Cslib.Streaming.Algorithm σ α β) {m b : ℕ} {encState : σ → Cslib.BitString b}
    (hencState : Set.InjOn encState (A.reachable m)) :
    ∀ (k : ℕ) {X : Fin (k + 1) → Type*} {Y : Type*}
      (enc : ∀ i, X i → List α) (dec : β → Y) (pref : List α)
      (x : ∀ i, X i), (pref ++ flattenEncoded enc x).length ≤ m →
      let p : DetOneWayProtocol k X Y (Cslib.BitString b) :=
        { init := encState (A.state pref)
          step := fun i msg xi =>
            encState (A.stateFrom (Function.invFunOn encState (A.reachable m) msg)
              (enc i.castSucc xi))
          final := fun msg xk =>
            dec (A.output (A.stateFrom (Function.invFunOn encState (A.reachable m) msg)
              (enc (Fin.last k) xk))) }
      p.runFrom x = dec (A.run (pref ++ flattenEncoded enc x)) := by
  intro k
  induction k with
  | zero =>
    intro X Y enc dec pref x hlen p
    have hpref : pref.length ≤ m := by
      rw [List.length_append] at hlen
      omega
    have hdec : Function.invFunOn encState (A.reachable m) (encState (A.state pref)) =
        A.state pref :=
      hencState.leftInvOn_invFunOn (A.state_mem_reachable hpref)
    simp only [p, DetOneWayProtocol.runFrom, hdec, flattenEncoded, Cslib.Streaming.Algorithm.run,
      Cslib.Streaming.Algorithm.state_append]
    rfl
  | succ k ih =>
    intro X Y enc dec pref x hlen p
    have hpref : pref.length ≤ m := by
      rw [List.length_append] at hlen
      omega
    have hdec : Function.invFunOn encState (A.reachable m) (encState (A.state pref)) =
        A.state pref :=
      hencState.leftInvOn_invFunOn (A.state_mem_reachable hpref)
    have hlen' : ((pref ++ enc 0 (x 0)) ++
        flattenEncoded (fun i => enc i.succ) (fun i => x i.succ)).length ≤ m := by
      simpa [flattenEncoded, List.append_assoc] using hlen
    have ih_res := ih (fun i => enc i.succ) dec (pref ++ enc 0 (x 0)) (fun i => x i.succ) hlen'
    have hstep : p.step 0 p.init (x 0) = encState (A.state (pref ++ enc 0 (x 0))) := by
      simp only [p, hdec, Cslib.Streaming.Algorithm.state_append]
      rfl
    rw [DetOneWayProtocol.runFrom, hstep]
    simpa [p, flattenEncoded, List.append_assoc] using ih_res

/-- A deterministic streaming algorithm with space bound `b` induces a deterministic one-way
`(k + 1)`-party communication protocol with communication at most `b`. -/
theorem detStreamingToDetOneWay {σ α β : Type*}
    (A : Cslib.Streaming.Algorithm σ α β) {m b : ℕ} (hA : A.SpaceLE m b)
    (k : ℕ) {X : Fin (k + 1) → Type*} {Y : Type*}
    (enc : ∀ i, X i → List α) (dec : β → Y)
    (hlen : ∀ x : ∀ i, X i, (flattenEncoded enc x).length ≤ m) :
    ∃ p : DetOneWayProtocol k X Y (Cslib.BitString b),
      p.CommLE b ∧ ∀ x, p.runFrom x = dec (A.run (flattenEncoded enc x)) := by
  classical
  let _ : Nonempty σ := ⟨A.init⟩
  obtain ⟨encState, hencState⟩ := hA
  let decode : Cslib.BitString b → σ := Function.invFunOn encState (A.reachable m)
  let p : DetOneWayProtocol k X Y (Cslib.BitString b) :=
    { init := encState A.init
      step := fun i msg xi => encState (A.stateFrom (decode msg) (enc i.castSucc xi))
      final := fun msg xk => dec (A.output (A.stateFrom (decode msg) (enc (Fin.last k) xk))) }
  refine ⟨p, ⟨id, fun _ _ h => h⟩, fun x => ?_⟩
  have h := detStreaming_aux A hencState k enc dec [] x (by simpa using hlen x)
  simpa [p, decode, Cslib.Streaming.Algorithm.state] using h

end StreamingToCommunication

end CslibFrontier.Computability.Communication
