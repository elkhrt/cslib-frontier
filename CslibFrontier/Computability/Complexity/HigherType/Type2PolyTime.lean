/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.HigherType.SecondOrderPoly
public import CslibFrontier.Computability.Complexity.HigherType.FunctionOracleMachine
public import CslibFrontier.Computability.Complexity.HigherType.CantorMeasure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type-2 polynomial time and Basic Feasible Functionals

This module brings together second-order polynomials
(`CslibFrontier/Computability/Complexity/HigherType/SecondOrderPoly.lean`), deterministic
function-oracle machines with output-length-dependent step costs
(`CslibFrontier/Computability/Complexity/HigherType/FunctionOracleMachine.lean`), and Cantor-space
resource-bounded martingale and measure basics
(`CslibFrontier/Computability/Complexity/HigherType/CantorMeasure.lean`) to develop the theory of
type-2 polynomial-time computability and Basic Feasible Functionals (`BFF`).

## Main definitions

* `Cslib.Complexity.HigherType.Type2PolyTime`: type-2 functionals `(ℕ → ℕ) → ℕ → ℕ` computable by
  a deterministic function-oracle machine within a second-order polynomial operational cost bound
  `P(|f|, |x|)`.
* `Cslib.Complexity.HigherType.limitedRecAux`,
  `Cslib.Complexity.HigherType.limitedRecOnNotation`: limited recursion on binary notation.
* `Cslib.Complexity.HigherType.IsBFF`: the inductive algebra of Basic Feasible Functionals (`BFF`),
  generated from polynomial-time functions, oracle application, pairing, type-1 and type-2
  composition, and limited recursion on notation.
* `Cslib.Complexity.HigherType.prefixParityOracle`: a concrete `BFF` functional combining oracle
  queries with limited recursion on notation.
* `Cslib.Complexity.HigherType.iterOracle`: unbounded oracle iteration `f^[x.size] x`.

## Main results

* `Cslib.Complexity.HigherType.Type2PolyTime.of_polyTime`, `.oracleApply`, `.comp`, `.pair`,
  `.compOracle`, `.limitedRecOnNotation`, `.of_limitedRecOnNotation`: base generators and closure
  of type-2 polynomial time under composition, pairing, functional substitution, and bounded
  recursion on notation.
* `Cslib.Complexity.HigherType.IsBFF.type2PolyTime`: every Basic Feasible Functional is computable
  in type-2 polynomial time.
* `Cslib.Complexity.HigherType.type2PolyTime_constOracle_iff_computableInPolyTime`,
  `Cslib.Complexity.HigherType.isBFF_constOracle_iff_computableInPolyTime`: exact three-way
  equivalence of `ComputableInPolyTime`, `Type2PolyTime`, and `IsBFF` on first-order functions.
* `Cslib.Complexity.HigherType.Type2PolyTime.collapse_cantor`: every type-2 polynomial-time
  functional collapses to a uniform ordinary polynomial cost bound across all Cantor-space oracles
  `cantorOracle ω`.
* `Cslib.Complexity.HigherType.IsBFF.iterApplyConst`,
  `Cslib.Complexity.HigherType.isBFF_prefixParityOracle`: concrete non-vacuity theorems.
* `Cslib.Complexity.HigherType.not_type2PolyTime_iterOracle`,
  `Cslib.Complexity.HigherType.not_isBFF_iterOracle`: separation of unbounded oracle iteration
  from `Type2PolyTime` and `IsBFF`.
-/

public section

namespace Cslib.Complexity.HigherType

open Turing Turing.MultiTapeTM Cslib.Complexity

/-! ### Type-2 polynomial time and subroutine simulation helpers -/

/-- A type-2 functional `Φ : (ℕ → ℕ) → ℕ → ℕ` is computable in **type-2 polynomial time** if some
deterministic function-oracle machine `M` computes `Φ` within a second-order polynomial operational
cost bound `P(|f|, |x|)`. -/
def Type2PolyTime (Φ : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∃ (State : Type) (M : FunctionOracleMachine State) (P : SecondOrderPoly),
    M.ComputesInCost Φ P

theorem Type2PolyTime.congr {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ)
    (heq : ∀ f x, Φ f x = Ψ f x) : Type2PolyTime Ψ := by
  obtain ⟨State, M, P, hM⟩ := h
  exact ⟨State, M, P, fun f x => by simpa only [heq f x] using hM f x⟩

/-- Every type-2 polynomial-time functional has output bit-length bounded by a second-order
polynomial in `(|f|, |x|)`. -/
theorem Type2PolyTime.exists_size_bound {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ) :
    ∃ P : SecondOrderPoly, ∀ f x, (Φ f x).size ≤ P.eval (oracleLength f) x.size := by
  obtain ⟨State, M, P, hM⟩ := h
  refine ⟨P, fun f x => ?_⟩
  obtain ⟨fuel, hcur, hcost⟩ := hM f x
  exact (M.output_size_le_cost f hcur).trans hcost

/-- The length function of `Φ f` is bounded pointwise by a second-order polynomial in `|f|`. -/
theorem Type2PolyTime.exists_oracleLength_bound {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ) :
    ∃ P : SecondOrderPoly, ∀ f n, oracleLength (Φ f) n ≤ P.eval (oracleLength f) n := by
  obtain ⟨P, hP⟩ := h.exists_size_bound
  refine ⟨P, fun f n => (oracleLength_le_iff (Φ f) n _).mpr fun x hx => ?_⟩
  exact (hP f x).trans (P.eval_mono_nat (oracleLength_mono f) hx)

/-- Extract the first halting transition of a halting run of `M`. -/
private theorem exists_first_halt {State : Type} (M : FunctionOracleMachine State)
    (f : ℕ → ℕ) {fuel x out : ℕ} (hcur : (M.run f fuel x).current = .inr out) :
    ∃ k s,
      (M.run f k x).current = .inl s ∧
      M.step s = .halt out ∧
      (M.run f (k + 1) x).current = .inr out ∧
      (M.run f (k + 1) x).cost ≤ (M.run f fuel x).cost ∧
      k + 1 ≤ (M.run f (k + 1) x).cost := by
  induction fuel with
  | zero =>
    simp [FunctionOracleMachine.run, FunctionOracleMachine.initialRunState] at hcur
  | succ k ih =>
    cases hk : (M.run f k x).current with
    | inr out' =>
      have hsame : M.run f (k + 1) x = M.run f k x := by
        rw [M.run_succ, M.stepRunState_halted f hk]
      rw [hsame, hk] at hcur
      obtain ⟨j, s, hj, hstep, hj1, hcost, hjle⟩ := ih (hk.trans hcur)
      exact ⟨j, s, hj, hstep, hj1, hcost.trans (by rw [hsame]), hjle⟩
    | inl s =>
      have hsucc := M.run_succ f k x
      cases hact : M.step s with
      | compute next =>
        rw [hsucc, M.stepRunState_compute f hk hact] at hcur
        cases hcur
      | query arg r =>
        rw [hsucc, M.stepRunState_query f hk hact] at hcur
        cases hcur
      | halt out' =>
        rw [hsucc, M.stepRunState_halt f hk hact] at hcur
        have hout : out' = out := Sum.inr.inj hcur
        subst hout
        have hstep_eq : (M.run f k x).steps = k :=
          M.steps_run_eq_of_not_halted f (by simp [hk])
        have hinv := (M.costInvariant_run f (k + 1) x).steps_le
        have hsteps_k1 : (M.run f (k + 1) x).steps = k + 1 := by
          rw [M.run_succ, M.stepRunState_halt f hk hact]
          dsimp only
          omega
        refine ⟨k, s, hk, hact, ?_, le_rfl, by omega⟩
        rw [M.run_succ, M.stepRunState_halt f hk hact]

private theorem initial_cost_le {State : Type} (M : FunctionOracleMachine State)
    (f : ℕ → ℕ) {fuel x B : ℕ} (hcost : (M.run f fuel x).cost ≤ B) :
    x.size + (M.encState (M.init x)).length + 1 ≤ B := by
  have h := (M.cost_mono_runFrom f (Nat.zero_le fuel) (M.initialRunState x)).trans hcost
  simpa only [FunctionOracleMachine.runFrom_zero, FunctionOracleMachine.initialRunState] using h

/-- Generic embedded-subroutine simulation lemma: if `BigM` embeds `M` via `embed` with affine
state-encoding overhead `(A, K)`, preserving `.compute` and `.query`/`.resume` transitions, then
`k` non-halting steps of `M` are simulated step-for-step by `BigM` with bounded cost overhead. -/
private theorem simulate_embedded_phase {S BigS : Type}
    (M : FunctionOracleMachine S) (BigM : FunctionOracleMachine BigS)
    (embed : S → BigS) (A K : ℕ) (hA : 1 ≤ A)
    (hcomp : ∀ s next, M.step s = .compute next → BigM.step (embed s) = .compute (embed next))
    (hquery : ∀ s arg r, M.step s = .query arg r →
      BigM.step (embed s) = .query arg (embed r) ∧
      ∀ ans, BigM.resume (embed r) ans = embed (M.resume r ans))
    (hlen : ∀ s, (BigM.encState (embed s)).length ≤ A * (M.encState s).length + K)
    (f : ℕ → ℕ) (x : ℕ) (rs₀ : RunState BigS)
    (hinit : rs₀.current = .inl (embed (M.init x))) :
    ∀ k s, (M.run f k x).current = .inl s →
      (BigM.runFrom f k rs₀).current = .inl (embed s) ∧
      (BigM.runFrom f k rs₀).cost ≤
        rs₀.cost + A * ((M.run f k x).cost - (M.initialRunState x).cost) + 3 * K * k := by
  intro k
  induction k with
  | zero =>
    intro s hs
    simp only [FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero,
      FunctionOracleMachine.initialRunState, Sum.inl.injEq] at hs
    subst hs
    exact ⟨hinit, by simp⟩
  | succ k ih =>
    intro s' hs'
    have hprev_cur : ∃ s, (M.run f k x).current = .inl s := by
      cases hcur : (M.run f k x).current with
      | inl s => exact ⟨s, rfl⟩
      | inr out =>
        have hsame : M.run f (k + 1) x = M.run f k x := by
          rw [M.run_succ, M.stepRunState_halted f hcur]
        rw [hsame, hcur] at hs'
        cases hs'
    obtain ⟨s, hs⟩ := hprev_cur
    obtain ⟨hbig_cur, hbig_cost⟩ := ih s hs
    have hinit_le : (M.initialRunState x).cost ≤ (M.run f k x).cost :=
      M.cost_mono_runFrom f (Nat.zero_le k) (M.initialRunState x)
    have hbig_succ := BigM.runFrom_succ f k rs₀
    have hm_succ := M.run_succ f k x
    cases hact : M.step s with
    | halt out =>
      rw [hm_succ, M.stepRunState_halt f hs hact] at hs'
      cases hs'
    | compute next =>
      rw [hm_succ, M.stepRunState_compute f hs hact] at hs'
      have hnext : next = s' := Sum.inl.inj hs'
      subst hnext
      have hbact := hcomp s next hact
      rw [hbig_succ, BigM.stepRunState_compute f hbig_cur hbact]
      refine ⟨rfl, ?_⟩
      dsimp only
      have hl1 := hlen s
      have hl2 := hlen next
      rw [hm_succ, M.stepRunState_compute f hs hact]
      dsimp only
      have hsub :
          (M.run f k x).cost + (M.encState s).length + (M.encState next).length + 1 -
            (M.initialRunState x).cost =
          ((M.run f k x).cost - (M.initialRunState x).cost) +
            ((M.encState s).length + (M.encState next).length + 1) := by omega
      rw [hsub, Nat.mul_add]
      have h2 : A * (M.encState s).length + A * (M.encState next).length + 1 ≤
          A * ((M.encState s).length + (M.encState next).length + 1) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
        omega
      have h3 : 3 * K * (k + 1) = 3 * K * k + 3 * K := by ring
      omega
    | query arg r =>
      rw [hm_succ, M.stepRunState_query f hs hact] at hs'
      have hnext : M.resume r (f arg) = s' := Sum.inl.inj hs'
      subst hnext
      obtain ⟨hbact, hbres⟩ := hquery s arg r hact
      rw [hbig_succ, BigM.stepRunState_query f hbig_cur hbact, hbres (f arg)]
      refine ⟨rfl, ?_⟩
      dsimp only
      have hl1 := hlen s
      have hl2 := hlen r
      have hl3 := hlen (M.resume r (f arg))
      rw [hm_succ, M.stepRunState_query f hs hact]
      dsimp only
      set Δ := (M.encState s).length + arg.size + (M.encState r).length + (f arg).size +
        (M.encState (M.resume r (f arg))).length + 1
      have hsub :
          (M.run f k x).cost + (M.encState s).length + arg.size + (M.encState r).length +
              (f arg).size + (M.encState (M.resume r (f arg))).length + 1 -
            (M.initialRunState x).cost =
          ((M.run f k x).cost - (M.initialRunState x).cost) + Δ := by
        dsimp only [Δ]; omega
      rw [hsub, Nat.mul_add]
      have hA_arg : arg.size ≤ A * arg.size := Nat.le_mul_of_pos_left _ hA
      have hA_ans : (f arg).size ≤ A * (f arg).size := Nat.le_mul_of_pos_left _ hA
      have hA_Δ : A * (M.encState s).length + arg.size + A * (M.encState r).length +
          (f arg).size + A * (M.encState (M.resume r (f arg))).length + 1 ≤ A * Δ := by
        dsimp only [Δ]
        have hmul_sum :
            A * ((M.encState s).length + arg.size + (M.encState r).length + (f arg).size +
              (M.encState (M.resume r (f arg))).length + 1) =
            A * (M.encState s).length + A * arg.size + A * (M.encState r).length +
              A * (f arg).size + A * (M.encState (M.resume r (f arg))).length + A := by ring
        omega
      have h3 : 3 * K * (k + 1) = 3 * K * k + 3 * K := by ring
      omega

/-- Embedded-subroutine simulation up to the first halting configuration of `M`. -/
private theorem simulate_embedded_until_halt {S BigS : Type}
    (M : FunctionOracleMachine S) (BigM : FunctionOracleMachine BigS)
    (embed : S → BigS) (A K : ℕ) (hA : 1 ≤ A)
    (hcomp : ∀ s next, M.step s = .compute next → BigM.step (embed s) = .compute (embed next))
    (hquery : ∀ s arg r, M.step s = .query arg r →
      BigM.step (embed s) = .query arg (embed r) ∧
      ∀ ans, BigM.resume (embed r) ans = embed (M.resume r ans))
    (hlen : ∀ s, (BigM.encState (embed s)).length ≤ A * (M.encState s).length + K)
    {f : ℕ → ℕ} {x fuel out B : ℕ}
    (hcur : (M.run f fuel x).current = .inr out) (hcost : (M.run f fuel x).cost ≤ B)
    (rs₀ : RunState BigS) (hinit : rs₀.current = .inl (embed (M.init x))) :
    ∃ k s,
      M.step s = .halt out ∧
      (M.encState s).length ≤ B ∧
      out.size ≤ B ∧
      (BigM.runFrom f k rs₀).current = .inl (embed s) ∧
      (BigM.runFrom f k rs₀).cost ≤ rs₀.cost + (A + 3 * K) * B := by
  obtain ⟨k, s, hk, hact, hk1_cur, hk1_cost, hkle⟩ := exists_first_halt M f hcur
  obtain ⟨hbig_cur, hbig_cost⟩ :=
    simulate_embedded_phase M BigM embed A K hA hcomp hquery hlen f x rs₀ hinit k s hk
  have hB1 : (M.run f (k + 1) x).cost ≤ B := hk1_cost.trans hcost
  have hBk : (M.run f k x).cost ≤ B :=
    (M.cost_mono_runFrom f (Nat.le_succ k) (M.initialRunState x)).trans hB1
  have hs_le : (M.encState s).length ≤ B := (M.state_length_le_cost f hk).trans hBk
  have hout_le : out.size ≤ B := (M.output_size_le_cost f hk1_cur).trans hB1
  have hk_le : k ≤ B := by omega
  have hcost_final : (BigM.runFrom f k rs₀).cost ≤ rs₀.cost + (A + 3 * K) * B := by
    have h1 : A * ((M.run f k x).cost - (M.initialRunState x).cost) ≤ A * B :=
      Nat.mul_le_mul_left A ((Nat.sub_le _ _).trans hBk)
    have h2 : 3 * K * k ≤ 3 * K * B := Nat.mul_le_mul_left (3 * K) hk_le
    rw [Nat.add_mul]
    omega
  exact ⟨k, s, hact, hs_le, hout_le, hbig_cur, hcost_final⟩

/-! ### Composite function-oracle machine constructors -/

private def compMachine {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ) :
    FunctionOracleMachine (SΨ ⊕ SΦ) where
  encState := encSum MΨ.encState MΦ.encState
  init x := .inl (MΨ.init x)
  step := Sum.elim
    (fun s => match MΨ.step s with
      | .halt y => .compute (.inr (MΦ.init y))
      | .compute next => .compute (.inl next)
      | .query q r => .query q (.inl r))
    (fun s => match MΦ.step s with
      | .halt out => .halt out
      | .compute next => .compute (.inr next)
      | .query q r => .query q (.inr r))
  resume rs a := rs.elim (fun r => .inl (MΨ.resume r a)) (fun r => .inr (MΦ.resume r a))
  init_poly := (ComputableInPolyTime.sumInl MΨ.encState MΦ.encState).comp MΨ.init_poly
  step_poly := ComputableInPolyTime.sumElim
    (computableInPolyTime_oracleAction_elim MΨ.step_poly
      (computableInPolyTime_oracleAction_compute
        ((ComputableInPolyTime.sumInr MΨ.encState MΦ.encState).comp
          (MΦ.init_poly.comp (ComputableInPolyTime.snd MΨ.encState encNat))))
      (computableInPolyTime_oracleAction_compute
        ((ComputableInPolyTime.sumInl MΨ.encState MΦ.encState).comp
          (ComputableInPolyTime.snd MΨ.encState MΨ.encState)))
      (computableInPolyTime_oracleAction_query
        ((ComputableInPolyTime.fst encNat MΨ.encState).comp
          (ComputableInPolyTime.snd MΨ.encState (encPair encNat MΨ.encState)))
        ((ComputableInPolyTime.sumInl MΨ.encState MΦ.encState).comp
          ((ComputableInPolyTime.snd encNat MΨ.encState).comp
            (ComputableInPolyTime.snd MΨ.encState (encPair encNat MΨ.encState))))))
    (computableInPolyTime_oracleAction_elim MΦ.step_poly
      (computableInPolyTime_oracleAction_halt (ComputableInPolyTime.snd MΦ.encState encNat))
      (computableInPolyTime_oracleAction_compute
        ((ComputableInPolyTime.sumInr MΨ.encState MΦ.encState).comp
          (ComputableInPolyTime.snd MΦ.encState MΦ.encState)))
      (computableInPolyTime_oracleAction_query
        ((ComputableInPolyTime.fst encNat MΦ.encState).comp
          (ComputableInPolyTime.snd MΦ.encState (encPair encNat MΦ.encState)))
        ((ComputableInPolyTime.sumInr MΨ.encState MΦ.encState).comp
          ((ComputableInPolyTime.snd encNat MΦ.encState).comp
            (ComputableInPolyTime.snd MΦ.encState (encPair encNat MΦ.encState))))))
  resume_poly := by
    let encBig := encSum MΨ.encState MΦ.encState
    have hswap : ComputableInPolyTime (fun p : (SΨ ⊕ SΦ) × ℕ => (p.2, p.1))
        (encPair encBig encNat) (encPair encNat encBig) :=
      (ComputableInPolyTime.snd encBig encNat).prod (ComputableInPolyTime.fst encBig encNat)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × (SΨ ⊕ SΦ) =>
          p.2.elim (fun r => (.inl (MΨ.resume r p.1) : SΨ ⊕ SΦ))
            (fun r => .inr (MΦ.resume r p.1)))
        (encPair encNat encBig) encBig :=
      ComputableInPolyTime.sumElimSnd
        (left := fun a (r : SΨ) => (.inl (MΨ.resume r a) : SΨ ⊕ SΦ))
        (right := fun a (r : SΦ) => (.inr (MΦ.resume r a) : SΨ ⊕ SΦ))
        ((ComputableInPolyTime.sumInl MΨ.encState MΦ.encState).comp
          (MΨ.resume_poly.comp
            ((ComputableInPolyTime.snd encNat MΨ.encState).prod
              (ComputableInPolyTime.fst encNat MΨ.encState))))
        ((ComputableInPolyTime.sumInr MΨ.encState MΦ.encState).comp
          (MΦ.resume_poly.comp
            ((ComputableInPolyTime.snd encNat MΦ.encState).prod
              (ComputableInPolyTime.fst encNat MΦ.encState))))
    exact hbody.comp hswap

private def pairMachine {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ) :
    FunctionOracleMachine ((ℕ × SΦ) ⊕ (ℕ × SΨ)) where
  encState := encSum (encPair encNat MΦ.encState) (encPair encNat MΨ.encState)
  init x := .inl (x, MΦ.init x)
  step := Sum.elim
    (fun p => match MΦ.step p.2 with
      | .halt y₁ => .compute (.inr (y₁, MΨ.init p.1))
      | .compute next => .compute (.inl (p.1, next))
      | .query q r => .query q (.inl (p.1, r)))
    (fun p => match MΨ.step p.2 with
      | .halt y₂ => .halt (Nat.pair p.1 y₂)
      | .compute next => .compute (.inr (p.1, next))
      | .query q r => .query q (.inr (p.1, r)))
  resume rs a :=
    rs.elim (fun p => .inl (p.1, MΦ.resume p.2 a)) (fun p => .inr (p.1, MΨ.resume p.2 a))
  init_poly :=
    (ComputableInPolyTime.sumInl (encPair encNat MΦ.encState) (encPair encNat MΨ.encState)).comp
      (ComputableInPolyTime.id'.prod MΦ.init_poly)
  step_poly := by
    let encL := encPair encNat MΦ.encState
    let encR := encPair encNat MΨ.encState
    exact ComputableInPolyTime.sumElim
      (computableInPolyTime_oracleAction_elim
        (MΦ.step_poly.comp (ComputableInPolyTime.snd encNat MΦ.encState))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.sumInr encL encR).comp
            ((ComputableInPolyTime.snd encL encNat).prod
              (MΨ.init_poly.comp
                ((ComputableInPolyTime.fst encNat MΦ.encState).comp
                  (ComputableInPolyTime.fst encL encNat))))))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.sumInl encL encR).comp
            (((ComputableInPolyTime.fst encNat MΦ.encState).comp
                (ComputableInPolyTime.fst encL MΦ.encState)).prod
              (ComputableInPolyTime.snd encL MΦ.encState))))
        (computableInPolyTime_oracleAction_query
          ((ComputableInPolyTime.fst encNat MΦ.encState).comp
            (ComputableInPolyTime.snd encL (encPair encNat MΦ.encState)))
          ((ComputableInPolyTime.sumInl encL encR).comp
            (((ComputableInPolyTime.fst encNat MΦ.encState).comp
                (ComputableInPolyTime.fst encL (encPair encNat MΦ.encState))).prod
              ((ComputableInPolyTime.snd encNat MΦ.encState).comp
                (ComputableInPolyTime.snd encL (encPair encNat MΦ.encState)))))))
      (computableInPolyTime_oracleAction_elim
        (MΨ.step_poly.comp (ComputableInPolyTime.snd encNat MΨ.encState))
        (computableInPolyTime_oracleAction_halt
          (ComputableInPolyTime.binary_pair'
            ((ComputableInPolyTime.fst encNat MΨ.encState).comp
              (ComputableInPolyTime.fst encR encNat))
            (ComputableInPolyTime.snd encR encNat)))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.sumInr encL encR).comp
            (((ComputableInPolyTime.fst encNat MΨ.encState).comp
                (ComputableInPolyTime.fst encR MΨ.encState)).prod
              (ComputableInPolyTime.snd encR MΨ.encState))))
        (computableInPolyTime_oracleAction_query
          ((ComputableInPolyTime.fst encNat MΨ.encState).comp
            (ComputableInPolyTime.snd encR (encPair encNat MΨ.encState)))
          ((ComputableInPolyTime.sumInr encL encR).comp
            (((ComputableInPolyTime.fst encNat MΨ.encState).comp
                (ComputableInPolyTime.fst encR (encPair encNat MΨ.encState))).prod
              ((ComputableInPolyTime.snd encNat MΨ.encState).comp
                (ComputableInPolyTime.snd encR (encPair encNat MΨ.encState)))))))
  resume_poly := by
    let encL := encPair encNat MΦ.encState
    let encR := encPair encNat MΨ.encState
    let encBig := encSum encL encR
    have hswap : ComputableInPolyTime (fun p : ((ℕ × SΦ) ⊕ (ℕ × SΨ)) × ℕ => (p.2, p.1))
        (encPair encBig encNat) (encPair encNat encBig) :=
      (ComputableInPolyTime.snd encBig encNat).prod (ComputableInPolyTime.fst encBig encNat)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × ((ℕ × SΦ) ⊕ (ℕ × SΨ)) =>
          p.2.elim (fun q => (.inl (q.1, MΦ.resume q.2 p.1) : (ℕ × SΦ) ⊕ (ℕ × SΨ)))
            (fun q => .inr (q.1, MΨ.resume q.2 p.1)))
        (encPair encNat encBig) encBig :=
      ComputableInPolyTime.sumElimSnd
        (left := fun a (q : ℕ × SΦ) => (.inl (q.1, MΦ.resume q.2 a) : (ℕ × SΦ) ⊕ (ℕ × SΨ)))
        (right := fun a (q : ℕ × SΨ) => (.inr (q.1, MΨ.resume q.2 a) : (ℕ × SΦ) ⊕ (ℕ × SΨ)))
        ((ComputableInPolyTime.sumInl encL encR).comp
          (((ComputableInPolyTime.fst encNat MΦ.encState).comp
              (ComputableInPolyTime.snd encNat encL)).prod
            (MΦ.resume_poly.comp
              (((ComputableInPolyTime.snd encNat MΦ.encState).comp
                  (ComputableInPolyTime.snd encNat encL)).prod
                (ComputableInPolyTime.fst encNat encL)))))
        ((ComputableInPolyTime.sumInr encL encR).comp
          (((ComputableInPolyTime.fst encNat MΨ.encState).comp
              (ComputableInPolyTime.snd encNat encR)).prod
            (MΨ.resume_poly.comp
              (((ComputableInPolyTime.snd encNat MΨ.encState).comp
                  (ComputableInPolyTime.snd encNat encR)).prod
                (ComputableInPolyTime.fst encNat encR)))))
    exact hbody.comp hswap

private def compOracleMachine {SΦ SΨ : Type}
    (MΦ : FunctionOracleMachine SΦ) (MΨ : FunctionOracleMachine SΨ) :
    FunctionOracleMachine (SΦ ⊕ (SΦ × SΨ)) where
  encState := encSum MΦ.encState (encPair MΦ.encState MΨ.encState)
  init x := .inl (MΦ.init x)
  step := Sum.elim
    (fun s => match MΦ.step s with
      | .halt out => .halt out
      | .compute next => .compute (.inl next)
      | .query q r => .compute (.inr (r, MΨ.init q)))
    (fun p => match MΨ.step p.2 with
      | .halt ans => .compute (.inl (MΦ.resume p.1 ans))
      | .compute next => .compute (.inr (p.1, next))
      | .query q r => .query q (.inr (p.1, r)))
  resume rs a := rs.elim (fun s => .inl s) (fun p => .inr (p.1, MΨ.resume p.2 a))
  init_poly :=
    (ComputableInPolyTime.sumInl MΦ.encState (encPair MΦ.encState MΨ.encState)).comp MΦ.init_poly
  step_poly := by
    let encR := encPair MΦ.encState MΨ.encState
    exact ComputableInPolyTime.sumElim
      (computableInPolyTime_oracleAction_elim MΦ.step_poly
        (computableInPolyTime_oracleAction_halt (ComputableInPolyTime.snd MΦ.encState encNat))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.sumInl MΦ.encState encR).comp
            (ComputableInPolyTime.snd MΦ.encState MΦ.encState)))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.sumInr MΦ.encState encR).comp
            (((ComputableInPolyTime.snd encNat MΦ.encState).comp
                (ComputableInPolyTime.snd MΦ.encState (encPair encNat MΦ.encState))).prod
              (MΨ.init_poly.comp
                ((ComputableInPolyTime.fst encNat MΦ.encState).comp
                  (ComputableInPolyTime.snd MΦ.encState (encPair encNat MΦ.encState))))))))
      (computableInPolyTime_oracleAction_elim
        (MΨ.step_poly.comp (ComputableInPolyTime.snd MΦ.encState MΨ.encState))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.sumInl MΦ.encState encR).comp
            (MΦ.resume_poly.comp
              (((ComputableInPolyTime.fst MΦ.encState MΨ.encState).comp
                  (ComputableInPolyTime.fst encR encNat)).prod
                (ComputableInPolyTime.snd encR encNat)))))
        (computableInPolyTime_oracleAction_compute
          ((ComputableInPolyTime.sumInr MΦ.encState encR).comp
            (((ComputableInPolyTime.fst MΦ.encState MΨ.encState).comp
                (ComputableInPolyTime.fst encR MΨ.encState)).prod
              (ComputableInPolyTime.snd encR MΨ.encState))))
        (computableInPolyTime_oracleAction_query
          ((ComputableInPolyTime.fst encNat MΨ.encState).comp
            (ComputableInPolyTime.snd encR (encPair encNat MΨ.encState)))
          ((ComputableInPolyTime.sumInr MΦ.encState encR).comp
            (((ComputableInPolyTime.fst MΦ.encState MΨ.encState).comp
                (ComputableInPolyTime.fst encR (encPair encNat MΨ.encState))).prod
              ((ComputableInPolyTime.snd encNat MΨ.encState).comp
                (ComputableInPolyTime.snd encR (encPair encNat MΨ.encState)))))))
  resume_poly := by
    let encR := encPair MΦ.encState MΨ.encState
    let encBig := encSum MΦ.encState encR
    have hswap : ComputableInPolyTime (fun p : (SΦ ⊕ (SΦ × SΨ)) × ℕ => (p.2, p.1))
        (encPair encBig encNat) (encPair encNat encBig) :=
      (ComputableInPolyTime.snd encBig encNat).prod (ComputableInPolyTime.fst encBig encNat)
    have hbody : ComputableInPolyTime
        (fun p : ℕ × (SΦ ⊕ (SΦ × SΨ)) =>
          p.2.elim (fun s => (.inl s : SΦ ⊕ (SΦ × SΨ))) (fun q => .inr (q.1, MΨ.resume q.2 p.1)))
        (encPair encNat encBig) encBig :=
      ComputableInPolyTime.sumElimSnd
        (left := fun _ (s : SΦ) => (.inl s : SΦ ⊕ (SΦ × SΨ)))
        (right := fun a (q : SΦ × SΨ) => (.inr (q.1, MΨ.resume q.2 a) : SΦ ⊕ (SΦ × SΨ)))
        ((ComputableInPolyTime.sumInl MΦ.encState encR).comp
          (ComputableInPolyTime.snd encNat MΦ.encState))
        ((ComputableInPolyTime.sumInr MΦ.encState encR).comp
          (((ComputableInPolyTime.fst MΦ.encState MΨ.encState).comp
              (ComputableInPolyTime.snd encNat encR)).prod
            (MΨ.resume_poly.comp
              (((ComputableInPolyTime.snd MΦ.encState MΨ.encState).comp
                  (ComputableInPolyTime.snd encNat encR)).prod
                (ComputableInPolyTime.fst encNat encR)))))
    exact hbody.comp hswap

private abbrev LrnState (Sg Sh Sb : Type) :=
  ((ℕ × ℕ) × Sg) ⊕
    (((ℕ × ℕ) × (ℕ × ℕ)) ⊕
      ((((ℕ × ℕ) × ℕ) × Sh) ⊕
        (((((ℕ × ℕ) × ℕ) × ℕ) × Sb))))

private def lrnMachine {Sg Sh Sb : Type}
    (Mg : FunctionOracleMachine Sg) (Mh : FunctionOracleMachine Sh)
    (Mb : FunctionOracleMachine Sb) :
    FunctionOracleMachine (LrnState Sg Sh Sb) where
  encState :=
    encSum (encPair (encPair encNat encNat) Mg.encState)
      (encSum (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encSum (encPair (encPair (encPair encNat encNat) encNat) Mh.encState)
          (encPair (encPair (encPair (encPair encNat encNat) encNat) encNat) Mb.encState)))
  init p := .inl (p.unpair, Mg.init p.unpair.2)
  step := Sum.elim
    (fun st => match Mg.step st.2 with
      | .halt raw0 =>
        .compute (.inr (.inr (.inr ((((st.1, 0), raw0), Mb.init (Nat.pair 0 st.1.2))))))
      | .compute next => .compute (.inl (st.1, next))
      | .query q r => .query q (.inl (st.1, r)))
    (Sum.elim
      (fun st =>
        let x := st.1.1
        let y := st.1.2
        let i := st.2.1
        let acc := st.2.2
        if decide (i < x.size) then
          let z := x >>> (x.size - (i + 1))
          .compute (.inr (.inr (.inl ((st.1, i), Mh.init (Nat.pair z (Nat.pair y acc))))))
        else
          .halt acc)
      (Sum.elim
        (fun st => match Mh.step st.2 with
          | .halt raw =>
            let x := st.1.1.1
            let y := st.1.1.2
            let i := st.1.2
            let z := x >>> (x.size - (i + 1))
            .compute (.inr (.inr (.inr (((st.1.1, i + 1), raw), Mb.init (Nat.pair z y)))))
          | .compute next => .compute (.inr (.inr (.inl (st.1, next))))
          | .query q r => .query q (.inr (.inr (.inl (st.1, r)))))
        (fun st => match Mb.step st.2 with
          | .halt bnd =>
            .compute (.inr (.inl (st.1.1.1, (st.1.1.2, min st.1.2 bnd))))
          | .compute next => .compute (.inr (.inr (.inr (st.1, next))))
          | .query q r => .query q (.inr (.inr (.inr (st.1, r)))))))
  resume rs a :=
    rs.elim
      (fun st => .inl (st.1, Mg.resume st.2 a))
      (Sum.elim
        (fun st => .inr (.inl st))
        (Sum.elim
          (fun st => .inr (.inr (.inl (st.1, Mh.resume st.2 a))))
          (fun st => .inr (.inr (.inr (st.1, Mb.resume st.2 a))))))
  init_poly := by
    let enc2 := encPair encNat encNat
    let enc3 := encPair enc2 encNat
    let enc4 := encPair enc3 encNat
    let encS0 := encPair enc2 Mg.encState
    let encS1 := encPair enc2 enc2
    let encS2 := encPair enc3 Mh.encState
    let encS3 := encPair enc4 Mb.encState
    exact (ComputableInPolyTime.sumInl encS0 (encSum encS1 (encSum encS2 encS3))).comp
      (computableInPolyTime_binary_unpair.prod
        (Mg.init_poly.comp
          ((ComputableInPolyTime.snd encNat encNat).comp computableInPolyTime_binary_unpair)))
  step_poly := by
    let Ctx2 := ℕ × ℕ
    let Ctx3 := Ctx2 × ℕ
    let Ctx4 := Ctx3 × ℕ
    let enc2 : Ctx2 ↪ List Bool := encPair encNat encNat
    let enc3 : Ctx3 ↪ List Bool := encPair enc2 encNat
    let enc4 : Ctx4 ↪ List Bool := encPair enc3 encNat
    let S0 := Ctx2 × Sg
    let S1 := Ctx2 × (ℕ × ℕ)
    let S2 := Ctx3 × Sh
    let S3 := Ctx4 × Sb
    let encS0 : S0 ↪ List Bool := encPair enc2 Mg.encState
    let encS1 : S1 ↪ List Bool := encPair enc2 enc2
    let encS2 : S2 ↪ List Bool := encPair enc3 Mh.encState
    let encS3 : S3 ↪ List Bool := encPair enc4 Mb.encState
    let encBig : LrnState Sg Sh Sb ↪ List Bool := encSum encS0 (encSum encS1 (encSum encS2 encS3))
    let mk0 : S0 → LrnState Sg Sh Sb := Sum.inl
    let mk1 : S1 → LrnState Sg Sh Sb := fun s => .inr (.inl s)
    let mk2 : S2 → LrnState Sg Sh Sb := fun s => .inr (.inr (.inl s))
    let mk3 : S3 → LrnState Sg Sh Sb := fun s => .inr (.inr (.inr s))
    have hmk0 : ComputableInPolyTime mk0 encS0 encBig :=
      ComputableInPolyTime.sumInl encS0 (encSum encS1 (encSum encS2 encS3))
    have hmk1 : ComputableInPolyTime mk1 encS1 encBig :=
      (ComputableInPolyTime.sumInr encS0 (encSum encS1 (encSum encS2 encS3))).comp
        (ComputableInPolyTime.sumInl encS1 (encSum encS2 encS3))
    have hmk2 : ComputableInPolyTime mk2 encS2 encBig :=
      (ComputableInPolyTime.sumInr encS0 (encSum encS1 (encSum encS2 encS3))).comp
        ((ComputableInPolyTime.sumInr encS1 (encSum encS2 encS3)).comp
          (ComputableInPolyTime.sumInl encS2 encS3))
    have hmk3 : ComputableInPolyTime mk3 encS3 encBig :=
      (ComputableInPolyTime.sumInr encS0 (encSum encS1 (encSum encS2 encS3))).comp
        ((ComputableInPolyTime.sumInr encS1 (encSum encS2 encS3)).comp
          (ComputableInPolyTime.sumInr encS2 encS3))
    have hbinSize : ComputableInPolyTime Nat.size encNat encNat :=
      ComputableInPolyTime.unary_to_binary.comp ComputableInPolyTime.binary_size
    have hstep0 : ComputableInPolyTime
        (fun st : S0 => match Mg.step st.2 with
          | .halt raw0 => .compute (mk3 (((st.1, 0), raw0), Mb.init (Nat.pair 0 st.1.2)))
          | .compute next => .compute (mk0 (st.1, next))
          | .query q r => .query q (mk0 (st.1, r)))
        encS0 (encOracleAction encBig) :=
      computableInPolyTime_oracleAction_elim
        (Mg.step_poly.comp (ComputableInPolyTime.snd enc2 Mg.encState))
        (computableInPolyTime_oracleAction_compute
          (hmk3.comp
            ((((ComputableInPolyTime.fst enc2 Mg.encState).comp
                  (ComputableInPolyTime.fst encS0 encNat)).prod
                (ComputableInPolyTime.const 0)).prod
              (ComputableInPolyTime.snd encS0 encNat) |>.prod
              (Mb.init_poly.comp
                (ComputableInPolyTime.binary_pair' (ComputableInPolyTime.const 0)
                  ((ComputableInPolyTime.snd encNat encNat).comp
                    ((ComputableInPolyTime.fst enc2 Mg.encState).comp
                      (ComputableInPolyTime.fst encS0 encNat))))))))
        (computableInPolyTime_oracleAction_compute
          (hmk0.comp
            (((ComputableInPolyTime.fst enc2 Mg.encState).comp
                (ComputableInPolyTime.fst encS0 Mg.encState)).prod
              (ComputableInPolyTime.snd encS0 Mg.encState))))
        (computableInPolyTime_oracleAction_query
          ((ComputableInPolyTime.fst encNat Mg.encState).comp
            (ComputableInPolyTime.snd encS0 (encPair encNat Mg.encState)))
          (hmk0.comp
            (((ComputableInPolyTime.fst enc2 Mg.encState).comp
                (ComputableInPolyTime.fst encS0 (encPair encNat Mg.encState))).prod
              ((ComputableInPolyTime.snd encNat Mg.encState).comp
                (ComputableInPolyTime.snd encS0 (encPair encNat Mg.encState))))))
    have hstep1 : ComputableInPolyTime
        (fun st : S1 =>
          if decide (st.2.1 < st.1.1.size) then
            .compute (mk2 ((st.1, st.2.1),
              Mh.init (Nat.pair (st.1.1 >>> (st.1.1.size - (st.2.1 + 1)))
                (Nat.pair st.1.2 st.2.2))))
          else
            .halt st.2.2)
        encS1 (encOracleAction encBig) := by
      have hx : ComputableInPolyTime (fun st : S1 => st.1.1) encS1 encNat :=
        (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.fst enc2 enc2)
      have hy : ComputableInPolyTime (fun st : S1 => st.1.2) encS1 encNat :=
        (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.fst enc2 enc2)
      have hi : ComputableInPolyTime (fun st : S1 => st.2.1) encS1 encNat :=
        (ComputableInPolyTime.fst encNat encNat).comp (ComputableInPolyTime.snd enc2 enc2)
      have hacc : ComputableInPolyTime (fun st : S1 => st.2.2) encS1 encNat :=
        (ComputableInPolyTime.snd encNat encNat).comp (ComputableInPolyTime.snd enc2 enc2)
      have hxsz : ComputableInPolyTime (fun st : S1 => st.1.1.size) encS1 encNat :=
        hbinSize.comp hx
      have hcond := ComputableInPolyTime.binary_lt' hi hxsz
      have hz : ComputableInPolyTime
          (fun st : S1 => st.1.1 >>> (st.1.1.size - (st.2.1 + 1))) encS1 encNat :=
        ComputableInPolyTime.binary_shiftRight' hx
          (ComputableInPolyTime.binary_sub' hxsz
            (ComputableInPolyTime.binary_add' hi (ComputableInPolyTime.const 1)))
      have harg := ComputableInPolyTime.binary_pair' hz
        (ComputableInPolyTime.binary_pair' hy hacc)
      have hthen := computableInPolyTime_oracleAction_compute
        (hmk2.comp ((((ComputableInPolyTime.fst enc2 enc2).prod hi)).prod
          (Mh.init_poly.comp harg)))
      have helse := computableInPolyTime_oracleAction_halt (encState := encBig) hacc
      exact ComputableInPolyTime.ite' hcond hthen helse
    have hstep2 : ComputableInPolyTime
        (fun st : S2 => match Mh.step st.2 with
          | .halt raw =>
            .compute (mk3 (((st.1.1, st.1.2 + 1), raw),
              Mb.init (Nat.pair (st.1.1.1 >>> (st.1.1.1.size - (st.1.2 + 1))) st.1.1.2)))
          | .compute next => .compute (mk2 (st.1, next))
          | .query q r => .query q (mk2 (st.1, r)))
        encS2 (encOracleAction encBig) := by
      have hst1 : ComputableInPolyTime (fun p : S2 × ℕ => p.1.1) (encPair encS2 encNat) enc3 :=
        (ComputableInPolyTime.fst enc3 Mh.encState).comp (ComputableInPolyTime.fst encS2 encNat)
      have hxy : ComputableInPolyTime (fun p : S2 × ℕ => p.1.1.1) (encPair encS2 encNat) enc2 :=
        (ComputableInPolyTime.fst enc2 encNat).comp hst1
      have hx : ComputableInPolyTime (fun p : S2 × ℕ => p.1.1.1.1)
          (encPair encS2 encNat) encNat :=
        (ComputableInPolyTime.fst encNat encNat).comp hxy
      have hy : ComputableInPolyTime (fun p : S2 × ℕ => p.1.1.1.2)
          (encPair encS2 encNat) encNat :=
        (ComputableInPolyTime.snd encNat encNat).comp hxy
      have hi : ComputableInPolyTime (fun p : S2 × ℕ => p.1.1.2)
          (encPair encS2 encNat) encNat :=
        (ComputableInPolyTime.snd enc2 encNat).comp hst1
      have hi1 := ComputableInPolyTime.binary_add' hi (ComputableInPolyTime.const 1)
      have hz := ComputableInPolyTime.binary_shiftRight' hx
        (ComputableInPolyTime.binary_sub' (hbinSize.comp hx) hi1)
      have hhalt := computableInPolyTime_oracleAction_compute
        (hmk3.comp (((hxy.prod hi1).prod (ComputableInPolyTime.snd encS2 encNat)).prod
          (Mb.init_poly.comp (ComputableInPolyTime.binary_pair' hz hy))))
      exact computableInPolyTime_oracleAction_elim
        (Mh.step_poly.comp (ComputableInPolyTime.snd enc3 Mh.encState))
        hhalt
        (computableInPolyTime_oracleAction_compute
          (hmk2.comp
            (((ComputableInPolyTime.fst enc3 Mh.encState).comp
                (ComputableInPolyTime.fst encS2 Mh.encState)).prod
              (ComputableInPolyTime.snd encS2 Mh.encState))))
        (computableInPolyTime_oracleAction_query
          ((ComputableInPolyTime.fst encNat Mh.encState).comp
            (ComputableInPolyTime.snd encS2 (encPair encNat Mh.encState)))
          (hmk2.comp
            (((ComputableInPolyTime.fst enc3 Mh.encState).comp
                (ComputableInPolyTime.fst encS2 (encPair encNat Mh.encState))).prod
              ((ComputableInPolyTime.snd encNat Mh.encState).comp
                (ComputableInPolyTime.snd encS2 (encPair encNat Mh.encState))))))
    have hstep3 : ComputableInPolyTime
        (fun st : S3 => match Mb.step st.2 with
          | .halt bnd => .compute (mk1 (st.1.1.1, (st.1.1.2, min st.1.2 bnd)))
          | .compute next => .compute (mk3 (st.1, next))
          | .query q r => .query q (mk3 (st.1, r)))
        encS3 (encOracleAction encBig) := by
      have hst1 : ComputableInPolyTime (fun p : S3 × ℕ => p.1.1) (encPair encS3 encNat) enc4 :=
        (ComputableInPolyTime.fst enc4 Mb.encState).comp (ComputableInPolyTime.fst encS3 encNat)
      have hctx3 := (ComputableInPolyTime.fst enc3 encNat).comp hst1
      have hxy := (ComputableInPolyTime.fst enc2 encNat).comp hctx3
      have hnextI := (ComputableInPolyTime.snd enc2 encNat).comp hctx3
      have hraw := (ComputableInPolyTime.snd enc3 encNat).comp hst1
      have hbnd := ComputableInPolyTime.snd encS3 encNat
      have hmin := ComputableInPolyTime.binary_min' hraw hbnd
      have hhalt := computableInPolyTime_oracleAction_compute
        (hmk1.comp (hxy.prod (hnextI.prod hmin)))
      exact computableInPolyTime_oracleAction_elim
        (Mb.step_poly.comp (ComputableInPolyTime.snd enc4 Mb.encState))
        hhalt
        (computableInPolyTime_oracleAction_compute
          (hmk3.comp
            (((ComputableInPolyTime.fst enc4 Mb.encState).comp
                (ComputableInPolyTime.fst encS3 Mb.encState)).prod
              (ComputableInPolyTime.snd encS3 Mb.encState))))
        (computableInPolyTime_oracleAction_query
          ((ComputableInPolyTime.fst encNat Mb.encState).comp
            (ComputableInPolyTime.snd encS3 (encPair encNat Mb.encState)))
          (hmk3.comp
            (((ComputableInPolyTime.fst enc4 Mb.encState).comp
                (ComputableInPolyTime.fst encS3 (encPair encNat Mb.encState))).prod
              ((ComputableInPolyTime.snd encNat Mb.encState).comp
                (ComputableInPolyTime.snd encS3 (encPair encNat Mb.encState))))))
    exact ComputableInPolyTime.sumElim hstep0
      (ComputableInPolyTime.sumElim hstep1 (ComputableInPolyTime.sumElim hstep2 hstep3))
  resume_poly := by
    let Ctx2 := ℕ × ℕ
    let Ctx3 := Ctx2 × ℕ
    let Ctx4 := Ctx3 × ℕ
    let enc2 : Ctx2 ↪ List Bool := encPair encNat encNat
    let enc3 : Ctx3 ↪ List Bool := encPair enc2 encNat
    let enc4 : Ctx4 ↪ List Bool := encPair enc3 encNat
    let S0 := Ctx2 × Sg
    let S1 := Ctx2 × (ℕ × ℕ)
    let S2 := Ctx3 × Sh
    let S3 := Ctx4 × Sb
    let encS0 : S0 ↪ List Bool := encPair enc2 Mg.encState
    let encS1 : S1 ↪ List Bool := encPair enc2 enc2
    let encS2 : S2 ↪ List Bool := encPair enc3 Mh.encState
    let encS3 : S3 ↪ List Bool := encPair enc4 Mb.encState
    let encBig : LrnState Sg Sh Sb ↪ List Bool := encSum encS0 (encSum encS1 (encSum encS2 encS3))
    let mk0 : S0 → LrnState Sg Sh Sb := Sum.inl
    let mk1 : S1 → LrnState Sg Sh Sb := fun s => .inr (.inl s)
    let mk2 : S2 → LrnState Sg Sh Sb := fun s => .inr (.inr (.inl s))
    let mk3 : S3 → LrnState Sg Sh Sb := fun s => .inr (.inr (.inr s))
    have hmk0 : ComputableInPolyTime mk0 encS0 encBig :=
      ComputableInPolyTime.sumInl encS0 (encSum encS1 (encSum encS2 encS3))
    have hmk1 : ComputableInPolyTime mk1 encS1 encBig :=
      (ComputableInPolyTime.sumInr encS0 (encSum encS1 (encSum encS2 encS3))).comp
        (ComputableInPolyTime.sumInl encS1 (encSum encS2 encS3))
    have hmk2 : ComputableInPolyTime mk2 encS2 encBig :=
      (ComputableInPolyTime.sumInr encS0 (encSum encS1 (encSum encS2 encS3))).comp
        ((ComputableInPolyTime.sumInr encS1 (encSum encS2 encS3)).comp
          (ComputableInPolyTime.sumInl encS2 encS3))
    have hmk3 : ComputableInPolyTime mk3 encS3 encBig :=
      (ComputableInPolyTime.sumInr encS0 (encSum encS1 (encSum encS2 encS3))).comp
        ((ComputableInPolyTime.sumInr encS1 (encSum encS2 encS3)).comp
          (ComputableInPolyTime.sumInr encS2 encS3))
    have hswap : ComputableInPolyTime (fun p : LrnState Sg Sh Sb × ℕ => (p.2, p.1))
        (encPair encBig encNat) (encPair encNat encBig) :=
      (ComputableInPolyTime.snd encBig encNat).prod (ComputableInPolyTime.fst encBig encNat)
    have hres0 : ComputableInPolyTime
        (fun p : ℕ × S0 => mk0 (p.2.1, Mg.resume p.2.2 p.1)) (encPair encNat encS0) encBig :=
      hmk0.comp
        (((ComputableInPolyTime.fst enc2 Mg.encState).comp
            (ComputableInPolyTime.snd encNat encS0)).prod
          (Mg.resume_poly.comp
            (((ComputableInPolyTime.snd enc2 Mg.encState).comp
                (ComputableInPolyTime.snd encNat encS0)).prod
              (ComputableInPolyTime.fst encNat encS0))))
    have hres1 : ComputableInPolyTime
        (fun p : ℕ × S1 => mk1 p.2) (encPair encNat encS1) encBig :=
      hmk1.comp (ComputableInPolyTime.snd encNat encS1)
    have hres2 : ComputableInPolyTime
        (fun p : ℕ × S2 => mk2 (p.2.1, Mh.resume p.2.2 p.1)) (encPair encNat encS2) encBig :=
      hmk2.comp
        (((ComputableInPolyTime.fst enc3 Mh.encState).comp
            (ComputableInPolyTime.snd encNat encS2)).prod
          (Mh.resume_poly.comp
            (((ComputableInPolyTime.snd enc3 Mh.encState).comp
                (ComputableInPolyTime.snd encNat encS2)).prod
              (ComputableInPolyTime.fst encNat encS2))))
    have hres3 : ComputableInPolyTime
        (fun p : ℕ × S3 => mk3 (p.2.1, Mb.resume p.2.2 p.1)) (encPair encNat encS3) encBig :=
      hmk3.comp
        (((ComputableInPolyTime.fst enc4 Mb.encState).comp
            (ComputableInPolyTime.snd encNat encS3)).prod
          (Mb.resume_poly.comp
            (((ComputableInPolyTime.snd enc4 Mb.encState).comp
                (ComputableInPolyTime.snd encNat encS3)).prod
              (ComputableInPolyTime.fst encNat encS3))))
    have hres23 := ComputableInPolyTime.sumElimSnd
      (left := fun a (s : S2) => mk2 (s.1, Mh.resume s.2 a))
      (right := fun a (s : S3) => mk3 (s.1, Mb.resume s.2 a)) hres2 hres3
    have hres123 := ComputableInPolyTime.sumElimSnd
      (left := fun _ (s : S1) => mk1 s)
      (right := fun a (s : S2 ⊕ S3) =>
        s.elim (fun st => mk2 (st.1, Mh.resume st.2 a))
          (fun st => mk3 (st.1, Mb.resume st.2 a))) hres1 hres23
    have hresAll := ComputableInPolyTime.sumElimSnd
      (left := fun a (s : S0) => mk0 (s.1, Mg.resume s.2 a))
      (right := fun a (s : S1 ⊕ (S2 ⊕ S3)) =>
        s.elim (fun st => mk1 st)
          (Sum.elim (fun st => mk2 (st.1, Mh.resume st.2 a))
            (fun st => mk3 (st.1, Mb.resume st.2 a)))) hres0 hres123
    exact hresAll.comp hswap

/-! ### Base generators and closure properties of `Type2PolyTime` -/

/-- Every first-order polynomial-time computable function `g : ℕ → ℕ` defines a type-2
polynomial-time functional (making zero oracle queries, with a depth-0 cost bound). -/
theorem Type2PolyTime.of_polyTime {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encNat encNat) :
    Type2PolyTime (fun _ x => g x) := by
  let M : FunctionOracleMachine ℕ :=
    { encState := encNat
      init := id
      step := fun x => .halt (g x)
      resume := fun s _ => s
      init_poly := ComputableInPolyTime.id'
      step_poly := computableInPolyTime_oracleAction_halt hg
      resume_poly := ComputableInPolyTime.fst encNat encNat }
  obtain ⟨c, d, hlen⟩ := hg.polyBounded_length.exists_le
  let P : SecondOrderPoly :=
    .add (.add (.mul (.const 3) .var) (SecondOrderPoly.polyBound c d)) (.const 2)
  refine ⟨ℕ, M, P, fun f x => ⟨1, ?_, ?_⟩⟩
  · rw [M.run_succ, FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero]
    rw [M.stepRunState_halt f rfl rfl]
    rfl
  · rw [M.run_succ, FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero]
    rw [M.stepRunState_halt f rfl rfl]
    dsimp only [FunctionOracleMachine.initialRunState, M, P]
    have hgx : (g x).size ≤ c * (x.size + 1) ^ d := by
      simpa only [length_encNat] using hlen x
    simp only [length_encNat, id_eq, SecondOrderPoly.eval_add, SecondOrderPoly.eval_mul,
      SecondOrderPoly.eval_const, SecondOrderPoly.eval_var, SecondOrderPoly.eval_polyBound]
    omega

theorem Type2PolyTime.id : Type2PolyTime (fun _ x => x) :=
  Type2PolyTime.of_polyTime ComputableInPolyTime.id'

theorem Type2PolyTime.const (c : ℕ) : Type2PolyTime (fun _ _ => c) :=
  Type2PolyTime.of_polyTime (ComputableInPolyTime.const c)

/-- Oracle application `(f, x) ↦ f x` is in `Type2PolyTime`, directly exercising the
output-length-dependent query charge `(f x).size + 1`. -/
theorem Type2PolyTime.oracleApply : Type2PolyTime (fun f x => f x) := by
  let encS : ℕ ⊕ ℕ ↪ List Bool := encSum encNat encNat
  let M : FunctionOracleMachine (ℕ ⊕ ℕ) :=
    { encState := encS
      init := Sum.inl
      step := Sum.elim (fun x => .query x (.inl 0)) (fun a => .halt a)
      resume := fun _ a => .inr a
      init_poly := ComputableInPolyTime.sumInl encNat encNat
      step_poly := ComputableInPolyTime.sumElim
        (computableInPolyTime_oracleAction_query ComputableInPolyTime.id'
          (ComputableInPolyTime.const (Sum.inl 0 : ℕ ⊕ ℕ)))
        (computableInPolyTime_oracleAction_halt ComputableInPolyTime.id')
      resume_poly := (ComputableInPolyTime.sumInr encNat encNat).comp
        (ComputableInPolyTime.snd encS encNat) }
  let P : SecondOrderPoly :=
    .add (.add (.mul (.const 4) .var) (.mul (.const 4) (.apply .var))) (.const 8)
  refine ⟨ℕ ⊕ ℕ, M, P, fun f x => ⟨2, ?_, ?_⟩⟩
  · have h1 : M.run f 1 x =
        { current := .inl (.inr (f x))
          steps := 1
          cost := (M.initialRunState x).cost + (M.encState (.inl x)).length + x.size +
            (M.encState (.inl 0)).length + (f x).size + (M.encState (.inr (f x))).length + 1
          queries := [x] } := by
      rw [M.run_succ, FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero]
      rw [M.stepRunState_query f rfl rfl]
      rfl
    rw [M.run_succ, h1, M.stepRunState_halt f rfl rfl]
  · have h1 : M.run f 1 x =
        { current := .inl (.inr (f x))
          steps := 1
          cost := (M.initialRunState x).cost + (M.encState (.inl x)).length + x.size +
            (M.encState (.inl 0)).length + (f x).size + (M.encState (.inr (f x))).length + 1
          queries := [x] } := by
      rw [M.run_succ, FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero]
      rw [M.stepRunState_query f rfl rfl]
      rfl
    rw [M.run_succ, h1, M.stepRunState_halt f rfl rfl]
    dsimp only [FunctionOracleMachine.initialRunState, M, encS, P]
    simp only [length_encSum, Sum.elim_inl, Sum.elim_inr, length_encNat, Nat.size_zero,
      SecondOrderPoly.eval_add, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const,
      SecondOrderPoly.eval_var, SecondOrderPoly.eval_apply]
    have hfx : (f x).size ≤ oracleLength f x.size := size_apply_le_oracleLength_self f x
    omega

/-- **Closure under type-1 composition**: if `Φ` and `Ψ` are in `Type2PolyTime`, then so is
`(f, x) ↦ Φ f (Ψ f x)`. -/
theorem Type2PolyTime.comp {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ}
    (hΦ : Type2PolyTime Φ) (hΨ : Type2PolyTime Ψ) :
    Type2PolyTime (fun f x => Φ f (Ψ f x)) := by
  obtain ⟨SΦ, MΦ, PΦ, hMΦ⟩ := hΦ
  obtain ⟨SΨ, MΨ, PΨ, hMΨ⟩ := hΨ
  let BigM := compMachine MΦ MΨ
  let PΦ' : SecondOrderPoly := PΦ.substVar PΨ
  let P : SecondOrderPoly :=
    .add (.add (.mul (.const 8) PΨ) (.mul (.const 8) PΦ')) (.const 8)
  refine ⟨SΨ ⊕ SΦ, BigM, P, fun f x => ?_⟩
  have henc_l : ∀ s : SΨ, (BigM.encState (.inl s)).length = (MΨ.encState s).length + 1 := fun s =>
    length_encSum MΨ.encState MΦ.encState (.inl s)
  have henc_r : ∀ s : SΦ, (BigM.encState (.inr s)).length = (MΦ.encState s).length + 1 := fun s =>
    length_encSum MΨ.encState MΦ.encState (.inr s)
  obtain ⟨fuelΨ, hcurΨ, hcostΨ⟩ := hMΨ f x
  set y := Ψ f x
  set BΨ := PΨ.eval (oracleLength f) x.size
  have hy_sz : y.size ≤ BΨ := (MΨ.output_size_le_cost f hcurΨ).trans hcostΨ
  obtain ⟨fuelΦ, hcurΦ, hcostΦ⟩ := hMΦ f y
  set BΦ := PΦ'.eval (oracleLength f) x.size
  have hcostΦ' : (MΦ.run f fuelΦ y).cost ≤ BΦ := by
    refine hcostΦ.trans ?_
    simpa only [BΦ, PΦ', SecondOrderPoly.eval_substVar] using
      PΦ.eval_mono_nat (oracleLength_mono f) hy_sz
  obtain ⟨k₁, sΨ, hactΨ, hsΨ_le, _, hbig1_cur, hbig1_cost⟩ :=
    simulate_embedded_until_halt MΨ BigM Sum.inl 1 1 le_rfl
      (fun s next h => by simp only [BigM, compMachine, Sum.elim_inl, h])
      (fun s arg r h => ⟨by simp only [BigM, compMachine, Sum.elim_inl, h], fun _ => rfl⟩)
      (fun s => by rw [henc_l]; omega)
      hcurΨ hcostΨ (BigM.initialRunState x) rfl
  set rs1 := BigM.runFrom f k₁ (BigM.initialRunState x)
  set rsMid := BigM.stepRunState f rs1
  have hmid_eq : rsMid =
      { current := .inl (.inr (MΦ.init y))
        steps := rs1.steps + 1
        cost := rs1.cost + (BigM.encState (.inl sΨ)).length +
          (BigM.encState (.inr (MΦ.init y))).length + 1
        queries := rs1.queries } :=
    BigM.stepRunState_compute f hbig1_cur (by simp only [BigM, compMachine, Sum.elim_inl, hactΨ])
  have hinitΨ_le : (MΨ.encState (MΨ.init x)).length + x.size + 1 ≤ BΨ := by
    have := initial_cost_le MΨ f hcostΨ; omega
  have hinitΦ_le : (MΦ.encState (MΦ.init y)).length ≤ BΦ := by
    have := initial_cost_le MΦ f hcostΦ'; omega
  obtain ⟨k₂, sΦ, hactΦ, hsΦ_le, hout_le, hbig2_cur, hbig2_cost⟩ :=
    simulate_embedded_until_halt MΦ BigM Sum.inr 1 1 le_rfl
      (fun s next h => by simp only [BigM, compMachine, Sum.elim_inr, h])
      (fun s arg r h => ⟨by simp only [BigM, compMachine, Sum.elim_inr, h], fun _ => rfl⟩)
      (fun s => by rw [henc_r]; omega)
      hcurΦ hcostΦ' rsMid (by rw [hmid_eq])
  refine ⟨k₁ + 1 + k₂ + 1, ?_, ?_⟩
  · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
    change (BigM.stepRunState f (BigM.runFrom f k₂ rsMid)).current = .inr (Φ f y)
    rw [BigM.stepRunState_halt f hbig2_cur
      (by simp only [BigM, compMachine, Sum.elim_inr, hactΦ]; rfl)]
  · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
    change (BigM.stepRunState f (BigM.runFrom f k₂ rsMid)).cost ≤ P.eval (oracleLength f) x.size
    rw [BigM.stepRunState_halt f hbig2_cur
      (by simp only [BigM, compMachine, Sum.elim_inr, hactΦ]; rfl)]
    dsimp only
    have hinit_big : (BigM.initialRunState x).cost ≤ BΨ + 1 := by
      change x.size + (BigM.encState (.inl (MΨ.init x))).length + 1 ≤ BΨ + 1
      rw [henc_l]; omega
    have hmid_cost : rsMid.cost ≤ rs1.cost + BΨ + BΦ + 3 := by
      rw [hmid_eq]; dsimp only; rw [henc_l, henc_r]; omega
    rw [henc_r]
    have hPeval : P.eval (oracleLength f) x.size = 8 * BΨ + 8 * BΦ + 8 := by
      simp only [P, SecondOrderPoly.eval_add, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_const,
        BΨ, BΦ]
    rw [hPeval]
    omega

/-- **Closure under Cantor pairing**: if `Φ` and `Ψ` are in `Type2PolyTime`, then so is
`(f, x) ↦ Nat.pair (Φ f x) (Ψ f x)`. -/
theorem Type2PolyTime.pair {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ}
    (hΦ : Type2PolyTime Φ) (hΨ : Type2PolyTime Ψ) :
    Type2PolyTime (fun f x => Nat.pair (Φ f x) (Ψ f x)) := by
  obtain ⟨SΦ, MΦ, PΦ, hMΦ⟩ := hΦ
  obtain ⟨SΨ, MΨ, PΨ, hMΨ⟩ := hΨ
  let BigM := pairMachine MΦ MΨ
  let Psum : SecondOrderPoly := .add (.add PΦ PΨ) (.add .var (.const 2))
  let P : SecondOrderPoly := .mul (.const 20) (.mul Psum Psum)
  refine ⟨(ℕ × SΦ) ⊕ (ℕ × SΨ), BigM, P, fun f x => ?_⟩
  have henc_l : ∀ (a : ℕ) (s : SΦ),
      (BigM.encState (.inl (a, s))).length = 2 * a.size + 1 + (MΦ.encState s).length + 1 :=
    fun a s => by
      change (encSum (encPair encNat MΦ.encState) (encPair encNat MΨ.encState) (.inl (a, s))).length
        = _
      rw [length_encSum, Sum.elim_inl, length_encPair, length_encNat]
  have henc_r : ∀ (a : ℕ) (s : SΨ),
      (BigM.encState (.inr (a, s))).length = 2 * a.size + 1 + (MΨ.encState s).length + 1 :=
    fun a s => by
      change (encSum (encPair encNat MΦ.encState) (encPair encNat MΨ.encState) (.inr (a, s))).length
        = _
      rw [length_encSum, Sum.elim_inr, length_encPair, length_encNat]
  obtain ⟨fuelΦ, hcurΦ, hcostΦ⟩ := hMΦ f x
  obtain ⟨fuelΨ, hcurΨ, hcostΨ⟩ := hMΨ f x
  set y₁ := Φ f x
  set y₂ := Ψ f x
  set BΦ := PΦ.eval (oracleLength f) x.size
  set BΨ := PΨ.eval (oracleLength f) x.size
  set M := BΦ + BΨ + (x.size + 2)
  have hinitΦ_le : (MΦ.encState (MΦ.init x)).length ≤ BΦ := by
    have := initial_cost_le MΦ f hcostΦ; omega
  have hinitΨ_le : (MΨ.encState (MΨ.init x)).length ≤ BΨ := by
    have := initial_cost_le MΨ f hcostΨ; omega
  obtain ⟨k₁, sΦ, hactΦ, hsΦ_le, hy₁_le, hbig1_cur, hbig1_cost⟩ :=
    simulate_embedded_until_halt MΦ BigM (fun s => .inl (x, s)) 1 (2 * x.size + 2) le_rfl
      (fun s next h => by simp only [BigM, pairMachine, Sum.elim_inl, h])
      (fun s arg r h => ⟨by simp only [BigM, pairMachine, Sum.elim_inl, h], fun _ => rfl⟩)
      (fun s => by rw [henc_l]; omega)
      hcurΦ hcostΦ (BigM.initialRunState x) rfl
  set rs1 := BigM.runFrom f k₁ (BigM.initialRunState x)
  set rsMid := BigM.stepRunState f rs1
  have hmid_eq : rsMid =
      { current := .inl (.inr (y₁, MΨ.init x))
        steps := rs1.steps + 1
        cost := rs1.cost + (BigM.encState (.inl (x, sΦ))).length +
          (BigM.encState (.inr (y₁, MΨ.init x))).length + 1
        queries := rs1.queries } :=
    BigM.stepRunState_compute f hbig1_cur (by simp only [BigM, pairMachine, Sum.elim_inl, hactΦ])
  obtain ⟨k₂, sΨ, hactΨ, hsΨ_le, hy₂_le, hbig2_cur, hbig2_cost⟩ :=
    simulate_embedded_until_halt MΨ BigM (fun s => .inr (y₁, s)) 1 (2 * y₁.size + 2) le_rfl
      (fun s next h => by simp only [BigM, pairMachine, Sum.elim_inr, h])
      (fun s arg r h => ⟨by simp only [BigM, pairMachine, Sum.elim_inr, h], fun _ => rfl⟩)
      (fun s => by rw [henc_r]; omega)
      hcurΨ hcostΨ rsMid (by rw [hmid_eq])
  refine ⟨k₁ + 1 + k₂ + 1, ?_, ?_⟩
  · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
    change (BigM.stepRunState f (BigM.runFrom f k₂ rsMid)).current = .inr (Nat.pair y₁ y₂)
    rw [BigM.stepRunState_halt f hbig2_cur
      (by simp only [BigM, pairMachine, Sum.elim_inr, hactΨ]; rfl)]
  · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
    change (BigM.stepRunState f (BigM.runFrom f k₂ rsMid)).cost ≤ P.eval (oracleLength f) x.size
    rw [BigM.stepRunState_halt f hbig2_cur
      (by simp only [BigM, pairMachine, Sum.elim_inr, hactΨ]; rfl)]
    dsimp only
    have hinit_big : (BigM.initialRunState x).cost ≤ 3 * x.size + BΦ + 3 := by
      change x.size + (BigM.encState (.inl (x, MΦ.init x))).length + 1 ≤ _
      rw [henc_l]; omega
    have hmid_cost : rsMid.cost ≤ rs1.cost + 2 * x.size + 3 * BΦ + BΨ + 5 := by
      rw [hmid_eq]; dsimp only; rw [henc_l, henc_r]; omega
    have hsΨ_enc : (BigM.encState (.inr (y₁, sΨ))).length ≤ 2 * BΦ + BΨ + 2 := by
      rw [henc_r]; omega
    have hpair_sz : (Nat.pair y₁ y₂).size ≤ 2 * (BΦ + BΨ) := by
      have hp := Nat.size_pair_le y₁ y₂; omega
    have hPeval : P.eval (oracleLength f) x.size = 20 * (M * M) := by
      simp only [P, Psum, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_add,
        SecondOrderPoly.eval_const, SecondOrderPoly.eval_var, BΦ, BΨ, M]
    rw [hPeval]
    have h1 : (1 + 3 * (2 * x.size + 2)) * BΦ ≤ 7 * (M * M) :=
      calc (1 + 3 * (2 * x.size + 2)) * BΦ
          ≤ (7 * M) * M := Nat.mul_le_mul (by omega) (by omega)
        _ = 7 * (M * M) := Nat.mul_assoc 7 M M
    have h2 : (1 + 3 * (2 * y₁.size + 2)) * BΨ ≤ 7 * (M * M) :=
      calc (1 + 3 * (2 * y₁.size + 2)) * BΨ
          ≤ (7 * M) * M := Nat.mul_le_mul (by omega) (by omega)
        _ = 7 * (M * M) := Nat.mul_assoc 7 M M
    have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
    omega

/-- **Closure under type-2 (functional) substitution**: if `Φ` and `Ψ` are in `Type2PolyTime`,
then so is the higher-order composition `(f, x) ↦ Φ (Ψ f) x`. -/
theorem Type2PolyTime.compOracle {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ}
    (hΦ : Type2PolyTime Φ) (hΨ : Type2PolyTime Ψ) :
    Type2PolyTime (fun f x => Φ (Ψ f) x) := by
  obtain ⟨SΦ, MΦ, PΦ, hMΦ⟩ := hΦ
  obtain ⟨SΨ, MΨ, PΨ, hMΨ⟩ := hΨ
  let BigM := compOracleMachine MΦ MΨ
  let Pout : SecondOrderPoly := PΦ.substOracle PΨ
  let Pin : SecondOrderPoly := PΨ.substVar Pout
  let Ptot : SecondOrderPoly := .add (.add Pout Pin) (.const 2)
  let P : SecondOrderPoly := .mul (.const 20) (.mul Ptot (.mul Ptot Ptot))
  refine ⟨SΦ ⊕ (SΦ × SΨ), BigM, P, fun f x => ?_⟩
  have henc_l : ∀ s : SΦ, (BigM.encState (.inl s)).length = (MΦ.encState s).length + 1 := fun s =>
    length_encSum MΦ.encState (encPair MΦ.encState MΨ.encState) (.inl s)
  have henc_r : ∀ (r : SΦ) (u : SΨ),
      (BigM.encState (.inr (r, u))).length =
        2 * (MΦ.encState r).length + 1 + (MΨ.encState u).length + 1 := fun r u => by
    change (encSum MΦ.encState (encPair MΦ.encState MΨ.encState) (.inr (r, u))).length = _
    rw [length_encSum, Sum.elim_inr, length_encPair]
  let g : ℕ → ℕ := Ψ f
  have hg_len : ∀ m, oracleLength g m ≤ PΨ.eval (oracleLength f) m := by
    intro m
    refine (oracleLength_le_iff g m _).mpr fun q hq => ?_
    obtain ⟨fuelq, hcurq, hcostq⟩ := hMΨ f q
    exact ((MΨ.output_size_le_cost f hcurq).trans hcostq).trans
      (PΨ.eval_mono_nat (oracleLength_mono f) hq)
  set Bout := Pout.eval (oracleLength f) x.size
  set Bin := Pin.eval (oracleLength f) x.size
  set M := Bout + Bin + 2
  obtain ⟨fuelΦ, hcurΦ, hcostΦ⟩ := hMΦ g x
  have hcostΦ' : (MΦ.run g fuelΦ x).cost ≤ Bout := by
    refine hcostΦ.trans ?_
    have hmono : Monotone (PΨ.eval (oracleLength f)) := PΨ.eval_mono_nat (oracleLength_mono f)
    simpa only [Bout, Pout, SecondOrderPoly.eval_substOracle] using
      PΦ.eval_mono_oracle hmono hg_len x.size
  obtain ⟨kΦ, sΦ_halt, hkΦ_cur, hactΦ_halt, _, hkΦ_cost, hkΦ_le⟩ :=
    exists_first_halt MΦ g hcurΦ
  have hkΦ_B : (MΦ.run g (kΦ + 1) x).cost ≤ Bout := hkΦ_cost.trans hcostΦ'
  have hstep_cost_bound : ∀ t ≤ kΦ, ∀ s, (MΦ.run g t x).current = .inl s →
      ∃ stepFuel,
        (BigM.runFrom f stepFuel (BigM.initialRunState x)).current = .inl (.inl s) ∧
        (BigM.runFrom f stepFuel (BigM.initialRunState x)).cost ≤
          (BigM.initialRunState x).cost + t * (16 * (M * M)) := by
    intro t
    induction t with
    | zero =>
      intro _ s hs
      simp only [FunctionOracleMachine.run, FunctionOracleMachine.runFrom_zero,
        FunctionOracleMachine.initialRunState, Sum.inl.injEq] at hs
      subst hs
      exact ⟨0, rfl, by simp⟩
    | succ t ih =>
      intro ht s' hs'
      have hprev : ∃ s, (MΦ.run g t x).current = .inl s := by
        cases hcur : (MΦ.run g t x).current with
        | inl s => exact ⟨s, rfl⟩
        | inr out =>
          have hsame : MΦ.run g (t + 1) x = MΦ.run g t x := by
            rw [MΦ.run_succ, MΦ.stepRunState_halted g hcur]
          rw [hsame, hcur] at hs'
          cases hs'
      obtain ⟨s, hs⟩ := hprev
      obtain ⟨ft, hbig_cur, hbig_cost⟩ := ih (Nat.le_of_succ_le ht) s hs
      set rs_t := BigM.runFrom f ft (BigM.initialRunState x)
      have hcost_t1 : (MΦ.run g (t + 1) x).cost ≤ Bout :=
        (MΦ.cost_mono_runFrom g (Nat.le_succ_of_le ht) (MΦ.initialRunState x)).trans hkΦ_B
      have hcost_t : (MΦ.run g t x).cost ≤ Bout :=
        (MΦ.cost_mono_runFrom g (Nat.le_succ t) (MΦ.initialRunState x)).trans hcost_t1
      have hs_le : (MΦ.encState s).length ≤ Bout := (MΦ.state_length_le_cost g hs).trans hcost_t
      have hs'_le : (MΦ.encState s').length ≤ Bout :=
        (MΦ.state_length_le_cost g hs').trans hcost_t1
      cases hact : MΦ.step s with
      | halt out =>
        rw [MΦ.run_succ, MΦ.stepRunState_halt g hs hact] at hs'
        cases hs'
      | compute next =>
        rw [MΦ.run_succ, MΦ.stepRunState_compute g hs hact] at hs'
        have hnext : next = s' := Sum.inl.inj hs'
        subst hnext
        refine ⟨ft + 1, ?_, ?_⟩
        · rw [BigM.runFrom_add, BigM.runFrom_succ, BigM.runFrom_zero]
          rw [BigM.stepRunState_compute f hbig_cur
            (by simp only [BigM, compOracleMachine, Sum.elim_inl, hact]; rfl)]
        · rw [BigM.runFrom_add, BigM.runFrom_succ, BigM.runFrom_zero]
          rw [BigM.stepRunState_compute f hbig_cur
            (by simp only [BigM, compOracleMachine, Sum.elim_inl, hact]; rfl)]
          dsimp only
          rw [henc_l s, henc_l next]
          have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
          have : (t + 1) * (16 * (M * M)) = t * (16 * (M * M)) + 16 * (M * M) := by ring
          omega
      | query q r =>
        rw [MΦ.run_succ, MΦ.stepRunState_query g hs hact] at hs'
        have hnext : MΦ.resume r (g q) = s' := Sum.inl.inj hs'
        subst hnext
        have hqr_cost : q.size + (MΦ.encState r).length ≤ Bout := by
          have h1 : (MΦ.run g (t + 1) x).cost =
              (MΦ.run g t x).cost + (MΦ.encState s).length + q.size + (MΦ.encState r).length +
              (g q).size + (MΦ.encState (MΦ.resume r (g q))).length + 1 := by
            rw [MΦ.run_succ, MΦ.stepRunState_query g hs hact]
          omega
        have hq_le : q.size ≤ Bout := by omega
        have hr_le : (MΦ.encState r).length ≤ Bout := by omega
        obtain ⟨fuelq, hcurq, hcostq⟩ := hMΨ f q
        have hcostq' : (MΨ.run f fuelq q).cost ≤ Bin := by
          refine hcostq.trans ?_
          simpa only [Bin, Pin, SecondOrderPoly.eval_substVar] using
            PΨ.eval_mono_nat (oracleLength_mono f) hq_le
        have hinitq_le : (MΨ.encState (MΨ.init q)).length ≤ Bin := by
          have := initial_cost_le MΨ f hcostq'; omega
        set rs_enter := BigM.stepRunState f rs_t
        have henter_eq : rs_enter =
            { current := .inl (.inr (r, MΨ.init q))
              steps := rs_t.steps + 1
              cost := rs_t.cost + (BigM.encState (.inl s)).length +
                (BigM.encState (.inr (r, MΨ.init q))).length + 1
              queries := rs_t.queries } :=
          BigM.stepRunState_compute f hbig_cur
            (by simp only [BigM, compOracleMachine, Sum.elim_inl, hact])
        obtain ⟨kq, sΨ, hactq, hsΨ_le, _, hbigq_cur, hbigq_cost⟩ :=
          simulate_embedded_until_halt MΨ BigM (fun u => .inr (r, u)) 1 (2 * Bout + 2) le_rfl
            (fun u next hu => by simp only [BigM, compOracleMachine, Sum.elim_inr, hu])
            (fun u arg r' hu =>
              ⟨by simp only [BigM, compOracleMachine, Sum.elim_inr, hu], fun _ => rfl⟩)
            (fun u => by rw [henc_r]; omega)
            hcurq hcostq' rs_enter (by rw [henter_eq])
        refine ⟨ft + 1 + kq + 1, ?_, ?_⟩
        · rw [BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
          change (BigM.stepRunState f (BigM.runFrom f kq rs_enter)).current =
            .inl (.inl (MΦ.resume r (g q)))
          rw [BigM.stepRunState_compute f hbigq_cur
            (by simp only [BigM, compOracleMachine, Sum.elim_inr, hactq]; rfl)]
        · rw [BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
          change (BigM.stepRunState f (BigM.runFrom f kq rs_enter)).cost ≤
            (BigM.initialRunState x).cost + (t + 1) * (16 * (M * M))
          rw [BigM.stepRunState_compute f hbigq_cur
            (by simp only [BigM, compOracleMachine, Sum.elim_inr, hactq]; rfl)]
          dsimp only
          have henter_cost : rs_enter.cost ≤ rs_t.cost + 3 * Bout + Bin + 4 := by
            rw [henter_eq]; dsimp only; rw [henc_l, henc_r]; omega
          have hret1 : (BigM.encState (.inr (r, sΨ))).length ≤ 2 * Bout + Bin + 2 := by
            rw [henc_r]; omega
          have hret2 : (BigM.encState (.inl (MΦ.resume r (Ψ f q)))).length ≤ Bout + 1 := by
            rw [henc_l]; exact Nat.add_le_add_right hs'_le 1
          have hmul_q : (1 + 3 * (2 * Bout + 2)) * Bin ≤ 7 * (M * M) :=
            calc (1 + 3 * (2 * Bout + 2)) * Bin
                ≤ (7 * M) * M := Nat.mul_le_mul (by omega) (by omega)
              _ = 7 * (M * M) := Nat.mul_assoc 7 M M
          have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
          have : (t + 1) * (16 * (M * M)) = t * (16 * (M * M)) + 16 * (M * M) := by ring
          omega
  obtain ⟨fk, hfk_cur, hfk_cost⟩ := hstep_cost_bound kΦ le_rfl sΦ_halt hkΦ_cur
  have hinit_big : (BigM.initialRunState x).cost ≤ Bout + 1 := by
    have := initial_cost_le MΦ g hcostΦ'
    change x.size + (BigM.encState (.inl (MΦ.init x))).length + 1 ≤ Bout + 1
    rw [henc_l]; omega
  have hkΦ_cost' : (MΦ.run g kΦ x).cost ≤ Bout :=
    (MΦ.cost_mono_runFrom g (Nat.le_succ kΦ) (MΦ.initialRunState x)).trans hkΦ_B
  have hsΦ_le : (MΦ.encState sΦ_halt).length ≤ Bout :=
    (MΦ.state_length_le_cost g hkΦ_cur).trans hkΦ_cost'
  have hout_le : (Φ g x).size ≤ Bout := (MΦ.output_size_le_cost g hcurΦ).trans hcostΦ'
  refine ⟨fk + 1, ?_, ?_⟩
  · rw [FunctionOracleMachine.run, BigM.runFrom_succ]
    rw [BigM.stepRunState_halt f hfk_cur
      (by simp only [BigM, compOracleMachine, Sum.elim_inl, hactΦ_halt]; rfl)]
  · rw [FunctionOracleMachine.run, BigM.runFrom_succ]
    rw [BigM.stepRunState_halt f hfk_cur
      (by simp only [BigM, compOracleMachine, Sum.elim_inl, hactΦ_halt]; rfl)]
    dsimp only
    rw [henc_l]
    have hPeval : P.eval (oracleLength f) x.size = 20 * (M * (M * M)) := by
      simp only [P, Ptot, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_add,
        SecondOrderPoly.eval_const, Bout, Bin, M]
    rw [hPeval]
    have hkΦ_le' : kΦ ≤ M := by omega
    have hmul_k : kΦ * (16 * (M * M)) ≤ 16 * (M * (M * M)) :=
      calc kΦ * (16 * (M * M))
          ≤ M * (16 * (M * M)) := Nat.mul_le_mul_right _ hkΦ_le'
        _ = 16 * (M * (M * M)) := by ring
    have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
    have hM3 : 2 * (M * M) ≤ M * (M * M) := Nat.mul_le_mul_right (M * M) (by omega)
    omega

/-! ### Limited recursion on binary notation -/

/-- Auxiliary binary-notation recursion on `x` (halving `x ↦ x / 2`), clamped at every step by the
bounding functional `b`. -/
def limitedRecAux (g h b : (ℕ → ℕ) → ℕ → ℕ) (f : ℕ → ℕ) (x y : ℕ) : ℕ :=
  if hx : x = 0 then
    min (g f y) (b f (Nat.pair 0 y))
  else
    min (h f (Nat.pair x (Nat.pair y (limitedRecAux g h b f (x / 2) y))))
      (b f (Nat.pair x y))
termination_by x
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hx) Nat.one_lt_two

@[simp]
theorem limitedRecAux_zero (g h b : (ℕ → ℕ) → ℕ → ℕ) (f : ℕ → ℕ) (y : ℕ) :
    limitedRecAux g h b f 0 y = min (g f y) (b f (Nat.pair 0 y)) := by
  rw [limitedRecAux]
  simp

theorem limitedRecAux_pos (g h b : (ℕ → ℕ) → ℕ → ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : 0 < x) (y : ℕ) :
    limitedRecAux g h b f x y =
      min (h f (Nat.pair x (Nat.pair y (limitedRecAux g h b f (x / 2) y))))
        (b f (Nat.pair x y)) := by
  rw [limitedRecAux]
  simp only [Nat.ne_of_gt hx, ↓reduceDIte]

theorem limitedRecAux_le_bound (g h b : (ℕ → ℕ) → ℕ → ℕ) (f : ℕ → ℕ) (x y : ℕ) :
    limitedRecAux g h b f x y ≤ b f (Nat.pair x y) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [limitedRecAux_zero]; exact Nat.min_le_right _ _
  · rw [limitedRecAux_pos g h b f hx]; exact Nat.min_le_right _ _

/-- **Limited recursion on notation (LRN)** packaged as a unary type-2 functional via Cantor
pairing `p = Nat.pair x y`. -/
def limitedRecOnNotation (g h b : (ℕ → ℕ) → ℕ → ℕ) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  limitedRecAux g h b f p.unpair.1 p.unpair.2

theorem limitedRecOnNotation_pair (g h b : (ℕ → ℕ) → ℕ → ℕ) (f : ℕ → ℕ) (x y : ℕ) :
    limitedRecOnNotation g h b f (Nat.pair x y) = limitedRecAux g h b f x y := by
  simp only [limitedRecOnNotation, Nat.unpair_pair]

private theorem shiftRight_size_eq_zero (x : ℕ) : x >>> x.size = 0 := by
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_size_self x)

private theorem shiftRight_pos_of_lt_size {x i : ℕ} (hi : i < x.size) :
    0 < x >>> (x.size - (i + 1)) := by
  rw [Nat.shiftRight_eq_div_pow]
  have hx0 : x ≠ 0 := by
    intro h0; subst h0; simp at hi
  have hge : 2 ^ (x.size - 1) ≤ x :=
    Nat.lt_size.mp (show x.size - 1 < x.size by omega)
  have hpow : 2 ^ (x.size - (i + 1)) ≤ 2 ^ (x.size - 1) :=
    Nat.pow_le_pow_right two_pos (by omega)
  exact Nat.div_pos (hpow.trans hge) (Nat.pow_pos two_pos)

private theorem shiftRight_div_two_of_lt_size {x i : ℕ} (hi : i < x.size) :
    (x >>> (x.size - (i + 1))) / 2 = x >>> (x.size - i) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← Nat.pow_succ, show (x.size - (i + 1)).succ = x.size - i by omega]

/-- **Closure of type-2 polynomial time under limited recursion on notation**: if `g`, `h`, and `b`
are in `Type2PolyTime`, then so is `limitedRecOnNotation g h b`. -/
theorem Type2PolyTime.limitedRecOnNotation {g h b : (ℕ → ℕ) → ℕ → ℕ}
    (hg : Type2PolyTime g) (hh : Type2PolyTime h) (hb : Type2PolyTime b) :
    Type2PolyTime (HigherType.limitedRecOnNotation g h b) := by
  obtain ⟨Sg, Mg, Pg, hMg⟩ := hg
  obtain ⟨Sh, Mh, Ph, hMh⟩ := hh
  obtain ⟨Sb, Mb, Pb, hMb⟩ := hb
  let BigM := lrnMachine Mg Mh Mb
  let mk0 : ((ℕ × ℕ) × Sg) → LrnState Sg Sh Sb := Sum.inl
  let mk1 : ((ℕ × ℕ) × (ℕ × ℕ)) → LrnState Sg Sh Sb := fun s => .inr (.inl s)
  let mk2 : (((ℕ × ℕ) × ℕ) × Sh) → LrnState Sg Sh Sb := fun s => .inr (.inr (.inl s))
  let mk3 : ((((ℕ × ℕ) × ℕ) × ℕ) × Sb) → LrnState Sg Sh Sb := fun s => .inr (.inr (.inr s))
  have henc0 : ∀ (x y : ℕ) (s : Sg),
      (BigM.encState (mk0 ((x, y), s))).length =
        4 * x.size + 2 * y.size + (Mg.encState s).length + 4 := fun x y s => by
    change (encSum _ _ (Sum.inl ((x, y), s))).length = _
    simp only [length_encSum, Sum.elim_inl, length_encPair, length_encNat]
    omega
  have henc1 : ∀ (x y i a : ℕ),
      (BigM.encState (mk1 ((x, y), (i, a)))).length =
        4 * x.size + 2 * y.size + 2 * i.size + a.size + 6 := fun x y i a => by
    change (encSum _ (encSum _ _) (Sum.inr (Sum.inl ((x, y), (i, a))))).length = _
    simp only [length_encSum, Sum.elim_inr, Sum.elim_inl, length_encPair, length_encNat]
    omega
  have henc2 : ∀ (x y i : ℕ) (s : Sh),
      (BigM.encState (mk2 (((x, y), i), s))).length =
        8 * x.size + 4 * y.size + 2 * i.size + (Mh.encState s).length + 10 := fun x y i s => by
    change (encSum _ (encSum _ (encSum _ _)) (Sum.inr (Sum.inr (Sum.inl (((x, y), i), s))))).length
      = _
    simp only [length_encSum, Sum.elim_inr, Sum.elim_inl, length_encPair, length_encNat]
    omega
  have henc3 : ∀ (x y i r : ℕ) (s : Sb),
      (BigM.encState (mk3 ((((x, y), i), r), s))).length =
        16 * x.size + 8 * y.size + 4 * i.size + 2 * r.size + (Mb.encState s).length + 18 :=
    fun x y i r s => by
      change (encSum _ (encSum _ (encSum _ _))
        (Sum.inr (Sum.inr (Sum.inr ((((x, y), i), r), s))))).length = _
      simp only [length_encSum, Sum.elim_inr, length_encPair, length_encNat]
      omega
  let Pb' : SecondOrderPoly := Pb.substVar (.mul (.const 2) .var)
  let PhArg : SecondOrderPoly := .mul (.const 4) (.add .var Pb')
  let Ph' : SecondOrderPoly := Ph.substVar PhArg
  let Ptot : SecondOrderPoly := .add (.add (.add Pg Ph') Pb') (.add .var (.const 2))
  let P : SecondOrderPoly := .mul (.const 1000) (.mul Ptot (.mul Ptot Ptot))
  refine ⟨LrnState Sg Sh Sb, BigM, P, fun f p => ?_⟩
  set x := p.unpair.1
  set y := p.unpair.2
  set n := p.size
  have hx_sz : x.size ≤ n := by
    have hle : x ≤ p := by
      simpa only [Nat.pair_unpair] using left_le_pair p.unpair.1 p.unpair.2
    exact Nat.size_le_size hle
  have hy_sz : y.size ≤ n := by
    have hle : y ≤ p := by
      simpa only [Nat.pair_unpair] using right_le_pair p.unpair.1 p.unpair.2
    exact Nat.size_le_size hle
  set Bg := Pg.eval (oracleLength f) n
  set Bb := Pb'.eval (oracleLength f) n
  set Bh := Ph'.eval (oracleLength f) n
  set M := Bg + Bh + Bb + (n + 2)
  have hmono_f := oracleLength_mono f
  have hMb_bound : ∀ z, z.size ≤ n →
      ∃ fuelb, (Mb.run f fuelb (Nat.pair z y)).current = .inr (b f (Nat.pair z y)) ∧
        (Mb.run f fuelb (Nat.pair z y)).cost ≤ Bb ∧
        (b f (Nat.pair z y)).size ≤ Bb ∧
        (Mb.encState (Mb.init (Nat.pair z y))).length ≤ Bb := by
    intro z hz
    obtain ⟨fb, hcb, hcostb⟩ := hMb f (Nat.pair z y)
    have hpsz : (Nat.pair z y).size ≤ 2 * n := by
      have hp := Nat.size_pair_le z y; omega
    have hcb_le : (Mb.run f fb (Nat.pair z y)).cost ≤ Bb := by
      refine hcostb.trans ?_
      simpa only [Bb, Pb', SecondOrderPoly.eval_substVar, SecondOrderPoly.eval_mul,
        SecondOrderPoly.eval_const, SecondOrderPoly.eval_var] using
        Pb.eval_mono_nat hmono_f hpsz
    have hb_sz := (Mb.output_size_le_cost f hcb).trans hcb_le
    have hinit_b : (Mb.encState (Mb.init (Nat.pair z y))).length ≤ Bb := by
      have := initial_cost_le Mb f hcb_le; omega
    exact ⟨fb, hcb, hcb_le, hb_sz, hinit_b⟩
  -- Phase 0: run `Mg` on `y`, then `Mb` on `(0, y)`.
  obtain ⟨fg, hcg, hcostg⟩ := hMg f y
  have hcostg' : (Mg.run f fg y).cost ≤ Bg :=
    hcostg.trans (Pg.eval_mono_nat hmono_f hy_sz)
  have hinitg_le : (Mg.encState (Mg.init y)).length ≤ Bg := by
    have := initial_cost_le Mg f hcostg'; omega
  obtain ⟨k0, sg, hactg, hsg_le, hraw0_le, hbig0_cur, hbig0_cost⟩ :=
    simulate_embedded_until_halt Mg BigM (fun s => mk0 ((x, y), s)) 1 (6 * n + 4) le_rfl
      (fun s next hs => by simp only [BigM, lrnMachine, mk0, Sum.elim_inl, hs])
      (fun s arg r hs => ⟨by simp only [BigM, lrnMachine, mk0, Sum.elim_inl, hs], fun _ => rfl⟩)
      (fun s => by rw [henc0]; omega)
      hcg hcostg' (BigM.initialRunState p) rfl
  set rs0 := BigM.runFrom f k0 (BigM.initialRunState p)
  set rsB0_start := BigM.stepRunState f rs0
  have hB0_start : rsB0_start =
      { current := .inl (mk3 ((((x, y), 0), g f y), Mb.init (Nat.pair 0 y)))
        steps := rs0.steps + 1
        cost := rs0.cost + (BigM.encState (mk0 ((x, y), sg))).length +
          (BigM.encState (mk3 ((((x, y), 0), g f y), Mb.init (Nat.pair 0 y)))).length + 1
        queries := rs0.queries } :=
    BigM.stepRunState_compute f hbig0_cur
      (by simp only [BigM, lrnMachine, mk0, mk3, Sum.elim_inl, hactg])
  obtain ⟨fb0, hcb0, hcostb0, _, hinitb0_le⟩ := hMb_bound 0 (by simp)
  obtain ⟨kb0, sb0, hactb0, hsb0_le, hbnd0_le, hbigb0_cur, hbigb0_cost⟩ :=
    simulate_embedded_until_halt Mb BigM (fun s => mk3 ((((x, y), 0), g f y), s))
      1 (24 * n + 2 * Bg + 18) le_rfl
      (fun s next hs => by simp only [BigM, lrnMachine, mk3, Sum.elim_inr, hs])
      (fun s arg r hs => ⟨by simp only [BigM, lrnMachine, mk3, Sum.elim_inr, hs], fun _ => rfl⟩)
      (fun s => by rw [henc3, Nat.size_zero]; omega)
      hcb0 hcostb0 rsB0_start (by rw [hB0_start])
  set rsCtrl0 := BigM.stepRunState f (BigM.runFrom f kb0 rsB0_start)
  have hctrl0_eq : rsCtrl0 =
      { current := .inl (mk1 ((x, y), (0, min (g f y) (b f (Nat.pair 0 y)))))
        steps := (BigM.runFrom f kb0 rsB0_start).steps + 1
        cost := (BigM.runFrom f kb0 rsB0_start).cost +
          (BigM.encState (mk3 ((((x, y), 0), g f y), sb0))).length +
          (BigM.encState (mk1 ((x, y), (0, min (g f y) (b f (Nat.pair 0 y)))))).length + 1
        queries := (BigM.runFrom f kb0 rsB0_start).queries } :=
    BigM.stepRunState_compute f hbigb0_cur
      (by simp only [BigM, lrnMachine, mk3, mk1, Sum.elim_inr, hactb0])
  have hctrl0_cur : rsCtrl0.current = .inl (mk1 ((x, y), (0, limitedRecAux g h b f 0 y))) := by
    rw [hctrl0_eq, limitedRecAux_zero]
  have hM2 : 2 * M ≤ M * M := Nat.mul_le_mul_right M (by omega)
  have hctrl0_cost : rsCtrl0.cost ≤ 200 * (M * M) := by
    have hinit_big : (BigM.initialRunState p).cost ≤ 7 * n + Bg + 5 := by
      change p.size + (BigM.encState (mk0 ((x, y), Mg.init y))).length + 1 ≤ _
      rw [henc0]; omega
    have hstart_cost : rsB0_start.cost ≤ rs0.cost + 30 * n + 3 * Bg + Bb + 23 := by
      rw [hB0_start]; dsimp only; rw [henc0, henc3, Nat.size_zero]; omega
    have hctrl0_step : rsCtrl0.cost ≤ (BigM.runFrom f kb0 rsB0_start).cost +
        30 * n + 2 * Bg + 2 * Bb + 25 := by
      rw [hctrl0_eq]; dsimp only; rw [henc3, henc1, Nat.size_zero]
      have hmin_sz : (min (g f y) (b f (Nat.pair 0 y))).size ≤ Bb :=
        (Nat.size_le_size (Nat.min_le_right _ _)).trans hbnd0_le
      omega
    have hmul1 : (1 + 3 * (6 * n + 4)) * Bg ≤ 18 * (M * M) :=
      calc (1 + 3 * (6 * n + 4)) * Bg
          ≤ (18 * M) * M := Nat.mul_le_mul (by omega) (by omega)
        _ = 18 * (M * M) := Nat.mul_assoc 18 M M
    have hmul2 : (1 + 3 * (24 * n + 2 * Bg + 18)) * Bb ≤ 72 * (M * M) :=
      calc (1 + 3 * (24 * n + 2 * Bg + 18)) * Bb
          ≤ (72 * M) * M := Nat.mul_le_mul (by omega) (by omega)
        _ = 72 * (M * M) := Nat.mul_assoc 72 M M
    omega
  -- Loop induction across `i = 0 .. x.size`.
  have hloop : ∀ i ≤ x.size,
      ∃ fuel_i,
        (BigM.run f fuel_i p).current =
          .inl (mk1 ((x, y), (i, limitedRecAux g h b f (x >>> (x.size - i)) y))) ∧
        (BigM.run f fuel_i p).cost ≤ 200 * (M * M) + i * (300 * (M * M)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨k0 + 1 + kb0 + 1, ?_, ?_⟩
      · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
        change rsCtrl0.current = _
        rw [hctrl0_cur, Nat.sub_zero, shiftRight_size_eq_zero]
      · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add]
        change rsCtrl0.cost ≤ _
        simpa only [Nat.zero_mul, Nat.add_zero] using hctrl0_cost
    | succ i ih =>
      intro hi1
      have hi_lt : i < x.size := Nat.lt_of_succ_le hi1
      obtain ⟨fi, hfi_cur, hfi_cost⟩ := ih (Nat.le_of_lt hi_lt)
      set rs_i := BigM.run f fi p
      set z := x >>> (x.size - (i + 1))
      set z_prev := x >>> (x.size - i)
      set acc := limitedRecAux g h b f z_prev y
      have hz_pos : 0 < z := shiftRight_pos_of_lt_size hi_lt
      have hz_div : z / 2 = z_prev := shiftRight_div_two_of_lt_size hi_lt
      have hz_le_x : z ≤ x := by
        dsimp only [z]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      have hz_sz : z.size ≤ n := (Nat.size_le_size hz_le_x).trans hx_sz
      have hzprev_sz : z_prev.size ≤ n := by
        have : z_prev ≤ x := by
          dsimp only [z_prev]; rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
        exact (Nat.size_le_size this).trans hx_sz
      have hi_sz : i.size ≤ n := (Nat.size_le_size (by omega : i ≤ x.size)).trans
        ((Nat.size_le_self x.size).trans hx_sz)
      have hi1_sz : (i + 1).size ≤ n := (Nat.size_le_size hi1).trans
        ((Nat.size_le_self x.size).trans hx_sz)
      obtain ⟨_, _, _, hbprev_sz, _⟩ := hMb_bound z_prev hzprev_sz
      have hacc_sz : acc.size ≤ Bb :=
        (Nat.size_le_size (limitedRecAux_le_bound g h b f z_prev y)).trans hbprev_sz
      set argH := Nat.pair z (Nat.pair y acc)
      have hargH_sz : argH.size ≤ 4 * (n + Bb) := by
        have h1 := Nat.size_pair_le y acc
        have h2 := Nat.size_pair_le z (Nat.pair y acc)
        dsimp only [argH]; omega
      obtain ⟨fh, hch, hcosth⟩ := hMh f argH
      have hcosth' : (Mh.run f fh argH).cost ≤ Bh := by
        refine hcosth.trans ?_
        simpa only [Bh, Ph', PhArg, SecondOrderPoly.eval_substVar, SecondOrderPoly.eval_mul,
          SecondOrderPoly.eval_add, SecondOrderPoly.eval_const, SecondOrderPoly.eval_var] using
          Ph.eval_mono_nat hmono_f hargH_sz
      have hinith_le : (Mh.encState (Mh.init argH)).length ≤ Bh := by
        have := initial_cost_le Mh f hcosth'; omega
      set rsH_start := BigM.stepRunState f rs_i
      have hH_start : rsH_start =
          { current := .inl (mk2 (((x, y), i), Mh.init argH))
            steps := rs_i.steps + 1
            cost := rs_i.cost + (BigM.encState (mk1 ((x, y), (i, acc)))).length +
              (BigM.encState (mk2 (((x, y), i), Mh.init argH))).length + 1
            queries := rs_i.queries } :=
        BigM.stepRunState_compute f hfi_cur (by
          simp only [BigM, lrnMachine, mk1, mk2, Sum.elim_inr, Sum.elim_inl, hi_lt, decide_true,
            ↓reduceIte, z, argH])
      obtain ⟨kh, sh, hacth, hsh_le, hraw_le, hbigh_cur, hbigh_cost⟩ :=
        simulate_embedded_until_halt Mh BigM (fun s => mk2 (((x, y), i), s))
          1 (14 * n + 10) le_rfl
          (fun s next hs => by simp only [BigM, lrnMachine, mk2, Sum.elim_inr, Sum.elim_inl, hs])
          (fun s arg r hs =>
            ⟨by simp only [BigM, lrnMachine, mk2, Sum.elim_inr, Sum.elim_inl, hs], fun _ => rfl⟩)
          (fun s => by rw [henc2]; omega)
          hch hcosth' rsH_start (by rw [hH_start])
      set raw := h f argH
      set rsB_start := BigM.stepRunState f (BigM.runFrom f kh rsH_start)
      have hB_start : rsB_start =
          { current := .inl (mk3 ((((x, y), i + 1), raw), Mb.init (Nat.pair z y)))
            steps := (BigM.runFrom f kh rsH_start).steps + 1
            cost := (BigM.runFrom f kh rsH_start).cost +
              (BigM.encState (mk2 (((x, y), i), sh))).length +
              (BigM.encState (mk3 ((((x, y), i + 1), raw), Mb.init (Nat.pair z y)))).length + 1
            queries := (BigM.runFrom f kh rsH_start).queries } :=
        BigM.stepRunState_compute f hbigh_cur
          (by simp only [BigM, lrnMachine, mk2, mk3, Sum.elim_inr, Sum.elim_inl, hacth, z, raw])
      obtain ⟨fb, hcb, hcostb, _, hinitb_le⟩ := hMb_bound z hz_sz
      obtain ⟨kb, sb, hactb, hsb_le, hbnd_le, hbigb_cur, hbigb_cost⟩ :=
        simulate_embedded_until_halt Mb BigM (fun s => mk3 ((((x, y), i + 1), raw), s))
          1 (28 * n + 2 * Bh + 18) le_rfl
          (fun s next hs => by simp only [BigM, lrnMachine, mk3, Sum.elim_inr, hs])
          (fun s arg r hs => ⟨by simp only [BigM, lrnMachine, mk3, Sum.elim_inr, hs], fun _ => rfl⟩)
          (fun s => by rw [henc3]; omega)
          hcb hcostb rsB_start (by rw [hB_start])
      set rsNext := BigM.stepRunState f (BigM.runFrom f kb rsB_start)
      have hNext_eq : rsNext =
          { current := .inl (mk1 ((x, y), (i + 1, min raw (b f (Nat.pair z y)))))
            steps := (BigM.runFrom f kb rsB_start).steps + 1
            cost := (BigM.runFrom f kb rsB_start).cost +
              (BigM.encState (mk3 ((((x, y), i + 1), raw), sb))).length +
              (BigM.encState (mk1 ((x, y), (i + 1, min raw (b f (Nat.pair z y)))))).length + 1
            queries := (BigM.runFrom f kb rsB_start).queries } :=
        BigM.stepRunState_compute f hbigb_cur
          (by simp only [BigM, lrnMachine, mk3, mk1, Sum.elim_inr, hactb])
      refine ⟨fi + 1 + kh + 1 + kb + 1, ?_, ?_⟩
      · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add,
          BigM.runFrom_add, BigM.runFrom_add]
        change rsNext.current = _
        rw [hNext_eq]
        have hrec_eq : min raw (b f (Nat.pair z y)) = limitedRecAux g h b f z y := by
          rw [limitedRecAux_pos g h b f hz_pos, hz_div]
        rw [hrec_eq]
      · rw [FunctionOracleMachine.run, BigM.runFrom_add, BigM.runFrom_add, BigM.runFrom_add,
          BigM.runFrom_add, BigM.runFrom_add]
        change rsNext.cost ≤ 200 * (M * M) + (i + 1) * (300 * (M * M))
        rw [hNext_eq]
        dsimp only
        have h1_cost : rsH_start.cost ≤ rs_i.cost + 24 * n + Bb + Bh + 18 := by
          rw [hH_start]; dsimp only; rw [henc1, henc2]; omega
        have h2_cost : rsB_start.cost ≤
            (BigM.runFrom f kh rsH_start).cost + 44 * n + 3 * Bh + Bb + 30 := by
          rw [hB_start]; dsimp only; rw [henc2, henc3]; omega
        have h3_enc : (BigM.encState (mk3 ((((x, y), i + 1), raw), sb))).length +
            (BigM.encState (mk1 ((x, y), (i + 1, min raw (b f (Nat.pair z y)))))).length + 1 ≤
            38 * n + 2 * Bh + 2 * Bb + 26 := by
          rw [henc3, henc1]
          have hmin_sz : (min raw (b f (Nat.pair z y))).size ≤ Bb :=
            (Nat.size_le_size (Nat.min_le_right _ _)).trans hbnd_le
          omega
        have hmul_h : (1 + 3 * (14 * n + 10)) * Bh ≤ 42 * (M * M) :=
          calc (1 + 3 * (14 * n + 10)) * Bh
              ≤ (42 * M) * M := Nat.mul_le_mul (by omega) (by omega)
            _ = 42 * (M * M) := Nat.mul_assoc 42 M M
        have hmul_b : (1 + 3 * (28 * n + 2 * Bh + 18)) * Bb ≤ 84 * (M * M) :=
          calc (1 + 3 * (28 * n + 2 * Bh + 18)) * Bb
              ≤ (84 * M) * M := Nat.mul_le_mul (by omega) (by omega)
            _ = 84 * (M * M) := Nat.mul_assoc 84 M M
        have hstep_sum : (i + 1) * (300 * (M * M)) = i * (300 * (M * M)) + 300 * (M * M) := by ring
        omega
  obtain ⟨f_end, hend_cur, hend_cost⟩ := hloop x.size le_rfl
  rw [Nat.sub_self, Nat.shiftRight_zero] at hend_cur
  obtain ⟨_, _, _, hbx_sz, _⟩ := hMb_bound x hx_sz
  have hout_sz : (limitedRecAux g h b f x y).size ≤ Bb :=
    (Nat.size_le_size (limitedRecAux_le_bound g h b f x y)).trans hbx_sz
  have hxsz_sz : x.size.size ≤ n := (Nat.size_le_self x.size).trans hx_sz
  refine ⟨f_end + 1, ?_, ?_⟩
  · rw [BigM.run_succ]
    rw [BigM.stepRunState_halt f hend_cur (by
      simp only [BigM, lrnMachine, mk1, Sum.elim_inr, Sum.elim_inl, lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte]; rfl)]
    rfl
  · rw [BigM.run_succ]
    rw [BigM.stepRunState_halt f hend_cur (by
      simp only [BigM, lrnMachine, mk1, Sum.elim_inr, Sum.elim_inl, lt_irrefl, decide_false,
        Bool.false_eq_true, ↓reduceIte]; rfl)]
    dsimp only
    have henc_end : (BigM.encState (mk1 ((x, y), (x.size, limitedRecAux g h b f x y)))).length ≤
        8 * n + Bb + 6 := by
      rw [henc1]; omega
    have hPeval : P.eval (oracleLength f) n = 1000 * (M * (M * M)) := by
      simp only [P, Ptot, SecondOrderPoly.eval_mul, SecondOrderPoly.eval_add,
        SecondOrderPoly.eval_const, SecondOrderPoly.eval_var, Bg, Bh, Bb, M]
    rw [hPeval]
    have hxM : x.size ≤ M := by omega
    have hmul_x : x.size * (300 * (M * M)) ≤ 300 * (M * (M * M)) :=
      calc x.size * (300 * (M * M))
          ≤ M * (300 * (M * M)) := Nat.mul_le_mul_right _ hxM
        _ = 300 * (M * (M * M)) := by ring
    have hM3 : 2 * (M * M) ≤ M * (M * M) := Nat.mul_le_mul_right (M * M) (by omega)
    omega

/-- Unclipped limited recursion on notation: any functional `F : (ℕ → ℕ) → ℕ → ℕ → ℕ` satisfying
the base, step, and upper-bound equations with `g, h, b` in `Type2PolyTime` is itself in
`Type2PolyTime` (via Cantor pairing). -/
theorem Type2PolyTime.of_limitedRecOnNotation {F : (ℕ → ℕ) → ℕ → ℕ → ℕ}
    {g h b : (ℕ → ℕ) → ℕ → ℕ}
    (hg : Type2PolyTime g) (hh : Type2PolyTime h) (hb : Type2PolyTime b)
    (h0 : ∀ f y, F f 0 y = g f y)
    (hstep : ∀ f x y, 0 < x → F f x y = h f (Nat.pair x (Nat.pair y (F f (x / 2) y))))
    (hbound : ∀ f x y, F f x y ≤ b f (Nat.pair x y)) :
    Type2PolyTime (fun f p => F f p.unpair.1 p.unpair.2) := by
  refine (Type2PolyTime.limitedRecOnNotation hg hh hb).congr fun f p => ?_
  suffices ∀ x y, limitedRecAux g h b f x y = F f x y from this p.unpair.1 p.unpair.2
  intro x y
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [limitedRecAux_zero, ← h0 f y, Nat.min_eq_left (hbound f 0 y)]
    · rw [limitedRecAux_pos g h b f hx, ih (x / 2) (Nat.div_lt_self hx Nat.one_lt_two),
        ← hstep f x y hx, Nat.min_eq_left (hbound f x y)]

/-! ### Basic Feasible Functionals (`BFF`) -/

/-- The inductive algebra of **Basic Feasible Functionals** (`BFF`): the smallest class of type-2
functionals `(ℕ → ℕ) → ℕ → ℕ` containing all polynomial-time first-order functions and oracle
application `Ap(f, x) = f x`, and closed under type-1 composition, Cantor pairing, type-2
(functional) substitution, and limited recursion on notation. -/
inductive IsBFF : ((ℕ → ℕ) → ℕ → ℕ) → Prop where
  /-- Every polynomial-time computable function `g : ℕ → ℕ` is a Basic Feasible Functional. -/
  | ofPolyTime {g : ℕ → ℕ} (hg : ComputableInPolyTime g encNat encNat) :
      IsBFF (fun _ x => g x)
  /-- Oracle application `(f, x) ↦ f x`. -/
  | oracleApply : IsBFF (fun f x => f x)
  /-- Type-1 composition `(f, x) ↦ Φ f (Ψ f x)`. -/
  | comp {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ} (hΦ : IsBFF Φ) (hΨ : IsBFF Ψ) :
      IsBFF (fun f x => Φ f (Ψ f x))
  /-- Cantor pairing `(f, x) ↦ Nat.pair (Φ f x) (Ψ f x)`. -/
  | pair {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ} (hΦ : IsBFF Φ) (hΨ : IsBFF Ψ) :
      IsBFF (fun f x => Nat.pair (Φ f x) (Ψ f x))
  /-- Type-2 (functional) substitution `(f, x) ↦ Φ (Ψ f) x`. -/
  | compOracle {Φ Ψ : (ℕ → ℕ) → ℕ → ℕ} (hΦ : IsBFF Φ) (hΨ : IsBFF Ψ) :
      IsBFF (fun f x => Φ (Ψ f) x)
  /-- Limited recursion on binary notation. -/
  | limitedRecOnNotation {g h b : (ℕ → ℕ) → ℕ → ℕ}
      (hg : IsBFF g) (hh : IsBFF h) (hb : IsBFF b) :
      IsBFF (HigherType.limitedRecOnNotation g h b)

/-- **Soundness of `BFF`**: every Basic Feasible Functional is computable in type-2 polynomial
time by a deterministic function-oracle machine with output-length-dependent step costs. -/
theorem IsBFF.type2PolyTime {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : IsBFF Φ) : Type2PolyTime Φ := by
  induction h with
  | ofPolyTime hg => exact Type2PolyTime.of_polyTime hg
  | oracleApply => exact Type2PolyTime.oracleApply
  | comp _ _ ihΦ ihΨ => exact ihΦ.comp ihΨ
  | pair _ _ ihΦ ihΨ => exact ihΦ.pair ihΨ
  | compOracle _ _ ihΦ ihΨ => exact ihΦ.compOracle ihΨ
  | limitedRecOnNotation _ _ _ ihg ihh ihb => exact Type2PolyTime.limitedRecOnNotation ihg ihh ihb

theorem IsBFF.exists_size_bound {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : IsBFF Φ) :
    ∃ P : SecondOrderPoly, ∀ f x, (Φ f x).size ≤ P.eval (oracleLength f) x.size :=
  h.type2PolyTime.exists_size_bound

theorem IsBFF.id : IsBFF (fun _ x => x) :=
  IsBFF.ofPolyTime ComputableInPolyTime.id'

theorem IsBFF.const (c : ℕ) : IsBFF (fun _ _ => c) :=
  IsBFF.ofPolyTime (ComputableInPolyTime.const c)

/-- Cobham's smash operation `p ↦ smash p.unpair.1 p.unpair.2` is in `BFF`. -/
theorem IsBFF.smash : IsBFF (fun _ p => HigherType.smash p.unpair.1 p.unpair.2) :=
  IsBFF.ofPolyTime (computableInPolyTime_smash.comp computableInPolyTime_binary_unpair)

/-- Constant-depth oracle iteration `(f, x) ↦ f^[k] x` is in `BFF` for every fixed `k : ℕ`. -/
theorem IsBFF.iterApplyConst (k : ℕ) : IsBFF (fun f x => f^[k] x) := by
  induction k with
  | zero => exact IsBFF.id
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using IsBFF.oracleApply.comp ih

/-- Concrete non-vacuous `BFF` functional combining oracle queries and limited recursion on
notation: the XOR/parity of `f(x >>> i)` across all `x.size + 1` binary prefixes of `x`. -/
def prefixParityOracle (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  limitedRecAux
    (fun f _ => f 0 &&& 1)
    (fun f p => (f p.unpair.1 ^^^ p.unpair.2.unpair.2) &&& 1)
    (fun _ _ => 1)
    f x 0

theorem prefixParityOracle_zero (f : ℕ → ℕ) : prefixParityOracle f 0 = f 0 &&& 1 := by
  unfold prefixParityOracle
  rw [limitedRecAux_zero]
  have hle : (f 0 &&& 1) ≤ 1 := Nat.and_le_right
  exact Nat.min_eq_left hle

theorem prefixParityOracle_pos (f : ℕ → ℕ) {x : ℕ} (hx : 0 < x) :
    prefixParityOracle f x = (f x ^^^ prefixParityOracle f (x / 2)) &&& 1 := by
  unfold prefixParityOracle
  rw [limitedRecAux_pos _ _ _ f hx]
  simp only [Nat.unpair_pair]
  have hle : ((f x ^^^ limitedRecAux (fun f _ => f 0 &&& 1)
      (fun f p => (f p.unpair.1 ^^^ p.unpair.2.unpair.2) &&& 1)
      (fun _ _ => 1) f (x / 2) 0) &&& 1) ≤ 1 := Nat.and_le_right
  exact Nat.min_eq_left hle

/-- `prefixParityOracle` is a Basic Feasible Functional (and hence in `Type2PolyTime`). -/
theorem isBFF_prefixParityOracle : IsBFF prefixParityOracle := by
  have hg : IsBFF (fun f _ => f 0 &&& 1) := by
    have hbit : ComputableInPolyTime (fun n : ℕ => n &&& 1) encNat encNat :=
      ComputableInPolyTime.binary_and' ComputableInPolyTime.id' (ComputableInPolyTime.const 1)
    exact (IsBFF.ofPolyTime hbit).comp (IsBFF.oracleApply.comp (IsBFF.const 0))
  have hh : IsBFF (fun f p => (f p.unpair.1 ^^^ p.unpair.2.unpair.2) &&& 1) := by
    have hfst : ComputableInPolyTime (fun p : ℕ => p.unpair.1) encNat encNat :=
      (ComputableInPolyTime.fst encNat encNat).comp computableInPolyTime_binary_unpair
    have hacc : ComputableInPolyTime (fun p : ℕ => p.unpair.2.unpair.2) encNat encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (computableInPolyTime_binary_unpair.comp
          ((ComputableInPolyTime.snd encNat encNat).comp computableInPolyTime_binary_unpair))
    have hpost : ComputableInPolyTime (fun q : ℕ => (q.unpair.1 ^^^ q.unpair.2) &&& 1)
        encNat encNat :=
      ComputableInPolyTime.binary_and'
        (ComputableInPolyTime.binary_xor'
          ((ComputableInPolyTime.fst encNat encNat).comp computableInPolyTime_binary_unpair)
          ((ComputableInPolyTime.snd encNat encNat).comp computableInPolyTime_binary_unpair))
        (ComputableInPolyTime.const 1)
    have hcomb := (IsBFF.ofPolyTime hpost).comp
      ((IsBFF.oracleApply.comp (IsBFF.ofPolyTime hfst)).pair (IsBFF.ofPolyTime hacc))
    simpa only [Nat.unpair_pair] using hcomb
  have hb : IsBFF (fun _ _ => 1) := IsBFF.const 1
  have hlrn := IsBFF.limitedRecOnNotation hg hh hb
  have hwrap := hlrn.comp (IsBFF.id.pair (IsBFF.const 0))
  convert hwrap using 1
  funext f x
  simp only [HigherType.limitedRecOnNotation, Nat.unpair_pair, prefixParityOracle]

/-! ### Exact first-order equivalence, Cantor collapse, and separation -/

/-- **First-order equivalence (`Type2PolyTime ↔ ComputableInPolyTime`)**: a first-order function
`g : ℕ → ℕ` (seen as an oracle-independent type-2 functional) is in `Type2PolyTime` if and only if
it is computable in polynomial time on a multi-tape Turing machine. -/
theorem type2PolyTime_constOracle_iff_computableInPolyTime {g : ℕ → ℕ} :
    Type2PolyTime (fun _ x => g x) ↔ ComputableInPolyTime g encNat encNat := by
  refine ⟨fun h => ?_, Type2PolyTime.of_polyTime⟩
  obtain ⟨State, M, P, hM⟩ := h
  obtain ⟨c, d, hP⟩ := P.exists_poly_bound_const
  let f₀ : ℕ → ℕ := fun _ => 0
  let count : ℕ → ℕ := fun x => c * (x.size + 1) ^ d
  let encCfg : State ⊕ ℕ ↪ List Bool := encSum M.encState encNat
  let step0 : State ⊕ ℕ → State ⊕ ℕ :=
    Sum.elim
      (fun s => match M.step s with
        | .halt out => .inr out
        | .compute next => .inl next
        | .query _ r => .inl (M.resume r 0))
      Sum.inr
  have hstep_run : ∀ k x, step0^[k] (.inl (M.init x)) = (M.run f₀ k x).current := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, M.run_succ]
      cases hcur : (M.run f₀ k x).current with
      | inr out =>
        rw [M.stepRunState_halted f₀ hcur]
        simp only [step0, Sum.elim_inr, hcur]
      | inl s =>
        cases hact : M.step s with
        | halt out =>
          rw [M.stepRunState_halt f₀ hcur hact]
          simp only [step0, Sum.elim_inl, hact]
        | compute next =>
          rw [M.stepRunState_compute f₀ hcur hact]
          simp only [step0, Sum.elim_inl, hact]
        | query arg r =>
          rw [M.stepRunState_query f₀ hcur hact]
          simp only [step0, Sum.elim_inl, hact, f₀]
  have hcount_poly : ComputableInPolyTime count encNat encUnary := by
    have hs1 : ComputableInPolyTime (fun x : ℕ => x.size + 1) encNat encUnary :=
      ComputableInPolyTime.unary_add.comp
        (ComputableInPolyTime.binary_size.prod (ComputableInPolyTime.const 1))
    have hpow : ComputableInPolyTime (fun x : ℕ => (x.size + 1) ^ d) encNat encUnary :=
      (ComputableInPolyTime.unary_pow d).comp hs1
    exact ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const c).prod hpow)
  have hinit0 : ComputableInPolyTime (fun x => (.inl (M.init x) : State ⊕ ℕ)) encNat encCfg :=
    (ComputableInPolyTime.sumInl M.encState encNat).comp M.init_poly
  have hstep0_poly : ComputableInPolyTime step0 encCfg encCfg :=
    ComputableInPolyTime.sumElim
      (computableInPolyTime_oracleAction_elim M.step_poly
        ((ComputableInPolyTime.sumInr M.encState encNat).comp
          (ComputableInPolyTime.snd M.encState encNat))
        ((ComputableInPolyTime.sumInl M.encState encNat).comp
          (ComputableInPolyTime.snd M.encState M.encState))
        ((ComputableInPolyTime.sumInl M.encState encNat).comp
          (M.resume_poly.comp
            (((ComputableInPolyTime.snd encNat M.encState).comp
                (ComputableInPolyTime.snd M.encState (encPair encNat M.encState))).prod
              (ComputableInPolyTime.const 0)))))
      (ComputableInPolyTime.sumInr M.encState encNat)
  have hB0 : ∀ x, P.eval (oracleLength f₀) x.size ≤ count x := by
    intro x
    have hf0 : ∀ m, oracleLength f₀ m = 0 := oracleLength_const_zero
    have heq : P.eval (oracleLength f₀) x.size = P.eval (fun _ => 0) x.size := by
      congr 1; funext m; exact hf0 m
    rw [heq]
    simpa only [Nat.zero_max, count] using hP 0 x.size
  have hiter : ComputableInPolyTime (fun x => step0^[count x] (.inl (M.init x))) encNat encCfg := by
    refine ComputableInPolyTime.iterate hcount_poly hinit0 hstep0_poly
      (bound := fun x => count x + 1) ?_ ?_
    · refine PolyBounded.of_forall_le (c + 1) d fun x => ?_
      simp only [length_encNat, count]
      have hpos : 1 ≤ (x.size + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro x i hi
      rw [hstep_run i x, length_encSum]
      have hinv := (M.costInvariant_run f₀ i x).current_le
      have hrun_at := (M.computesInCost_iff_run_at_bound (fun _ x => g x) P).mp hM f₀ x
      have hcost_cnt : (M.run f₀ (count x) x).cost ≤ count x := by
        rw [M.run_eq_of_halted f₀ hrun_at.1 (hB0 x)]
        exact hrun_at.2.trans (hB0 x)
      have hmono := (M.cost_mono_runFrom f₀ hi (M.initialRunState x)).trans hcost_cnt
      have hlen_eq : (M.run f₀ i x).current.elim (fun s => (M.encState s).length)
          (fun a => (encNat a).length) =
          (M.run f₀ i x).current.elim (fun s => (M.encState s).length) Nat.size := by
        cases (M.run f₀ i x).current <;> simp only [Sum.elim_inl, Sum.elim_inr, length_encNat]
      rw [hlen_eq]
      exact Nat.succ_le_succ (hinv.trans hmono)
  have hproj : ComputableInPolyTime (Sum.elim (fun _ : State => (0 : ℕ)) id) encCfg encNat :=
    ComputableInPolyTime.sumElim (ComputableInPolyTime.const 0) ComputableInPolyTime.id'
  refine (hproj.comp hiter).of_enc_eq fun x => congrArg encNat ?_
  have hrun_at := (M.computesInCost_iff_run_at_bound (fun _ x => g x) P).mp hM f₀ x
  have hcur_cnt : (M.run f₀ (count x) x).current = .inr (g x) := by
    rw [M.run_eq_of_halted f₀ hrun_at.1 (hB0 x)]
    exact hrun_at.1
  simp only [Function.comp_def, hstep_run, hcur_cnt, Sum.elim_inr, id_eq]

/-- **First-order equivalence (`IsBFF ↔ ComputableInPolyTime`)**: on oracle-independent functions
`g : ℕ → ℕ`, Basic Feasible Functionals coincide identically with polynomial-time functions. -/
theorem isBFF_constOracle_iff_computableInPolyTime {g : ℕ → ℕ} :
    IsBFF (fun _ x => g x) ↔ ComputableInPolyTime g encNat encNat :=
  ⟨fun h => type2PolyTime_constOracle_iff_computableInPolyTime.mp h.type2PolyTime,
    IsBFF.ofPolyTime⟩

/-- **Collapse on Cantor-space oracles**: every type-2 polynomial-time functional collapses on
Cantor-space oracles `cantorOracle ω` (`ω : ℕ → Bool`) to a single uniform ordinary polynomial
bound `q : Polynomial ℕ` on operational cost, query count, query lengths, and output length. -/
theorem Type2PolyTime.collapse_cantor {Φ : (ℕ → ℕ) → ℕ → ℕ} (h : Type2PolyTime Φ) :
    ∃ (State : Type) (M : FunctionOracleMachine State) (q : Polynomial ℕ),
      ∀ (ω : ℕ → Bool) (x : ℕ),
        let B := q.eval x.size
        (M.run (cantorOracle ω) B x).current = .inr (Φ (cantorOracle ω) x) ∧
        (M.run (cantorOracle ω) B x).cost ≤ B ∧
        (Φ (cantorOracle ω) x).size ≤ B ∧
        (M.run (cantorOracle ω) B x).queries.length ≤ B := by
  obtain ⟨State, M, P, hM⟩ := h
  refine ⟨State, M, P.collapseConst 1, fun ω x => ?_⟩
  have hrun_at := (M.computesInCost_iff_run_at_bound Φ P).mp hM (cantorOracle ω) x
  have hB_le : P.eval (oracleLength (cantorOracle ω)) x.size ≤ (P.collapseConst 1).eval x.size :=
    P.eval_le_collapseConst (oracleLength_cantorOracle_le_one ω) x.size
  have heq : M.run (cantorOracle ω) ((P.collapseConst 1).eval x.size) x =
      M.run (cantorOracle ω) (P.eval (oracleLength (cantorOracle ω)) x.size) x :=
    M.run_eq_of_halted (cantorOracle ω) hrun_at.1 hB_le
  dsimp only
  rw [heq]
  have hcost : (M.run (cantorOracle ω) (P.eval (oracleLength (cantorOracle ω)) x.size) x).cost ≤
      (P.collapseConst 1).eval x.size := hrun_at.2.trans hB_le
  have hinv := M.costInvariant_run (cantorOracle ω)
    (P.eval (oracleLength (cantorOracle ω)) x.size) x
  refine ⟨hrun_at.1, hcost, (M.output_size_le_cost _ hrun_at.1).trans hcost, ?_⟩
  have := hinv.queries_length_le
  have := hinv.steps_le
  omega

/-- Unbounded oracle iteration `iterOracle f x = f^[x.size] x`. -/
def iterOracle (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  f^[x.size] x

private theorem size_two_pow_sub_one (m : ℕ) : (2 ^ m - 1).size = m := by
  cases m with
  | zero => simp
  | succ k =>
    have hlt : 2 ^ (k + 1) - 1 < 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega
    have hge : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    exact le_antisymm (Nat.size_le.mpr hlt) (Nat.lt_size.mpr hge)

/-- **Strict separation**: unbounded oracle iteration `iterOracle(f, x) = f^[x.size] x` is NOT
computable in type-2 polynomial time (contrast with `IsBFF.iterApplyConst` for every fixed `k`).
-/
theorem not_type2PolyTime_iterOracle : ¬ Type2PolyTime iterOracle := by
  intro h
  obtain ⟨P, hP⟩ := h.exists_size_bound
  let expOracle : ℕ → ℕ := fun y => 2 ^ (2 ^ y.size) - 1
  have hexp_sz : ∀ y : ℕ, (expOracle y).size = 2 ^ y.size := fun y =>
    size_two_pow_sub_one (2 ^ y.size)
  have hexp_len : ∀ m : ℕ, oracleLength expOracle m = 2 ^ m := by
    intro m
    apply le_antisymm
    · refine (oracleLength_le_iff expOracle m (2 ^ m)).mpr fun y hy => ?_
      rw [hexp_sz]
      exact Nat.pow_le_pow_right two_pos hy
    · have hx : (2 ^ m - 1).size ≤ m := by rw [size_two_pow_sub_one]
      have hle := size_apply_le_oracleLength expOracle hx
      rwa [hexp_sz, size_two_pow_sub_one] at hle
  have hiter_sz : ∀ k x : ℕ, (expOracle^[k] x).size = SecondOrderPoly.superExp k x.size := by
    intro k x
    induction k with
    | zero => simp only [Function.iterate_zero, id_eq, SecondOrderPoly.superExp_zero]
    | succ k ih =>
      rw [Function.iterate_succ_apply', hexp_sz, ih, SecondOrderPoly.superExp_succ]
  obtain ⟨c, d, _, hbound⟩ := P.eval_two_pow_le_superExp
  obtain ⟨n, hn_ge, hn_lt⟩ := SecondOrderPoly.exists_ge_poly_lt_two_pow (P.depth + 1) c d
  let x : ℕ := 2 ^ n - 1
  have hx_sz : x.size = n := size_two_pow_sub_one n
  have hle := hP expOracle x
  rw [iterOracle, hiter_sz, hx_sz] at hle
  have heq_len : oracleLength expOracle = fun m => 2 ^ m := funext hexp_len
  rw [heq_len] at hle
  have hlt : P.eval (fun m => 2 ^ m) n < SecondOrderPoly.superExp n n :=
    calc P.eval (fun m => 2 ^ m) n
        ≤ SecondOrderPoly.superExp P.depth (c * (n + 1) ^ d) := hbound n
      _ < SecondOrderPoly.superExp P.depth (2 ^ n) := SecondOrderPoly.superExp_strictMono _ hn_lt
      _ = SecondOrderPoly.superExp (P.depth + 1) n := SecondOrderPoly.superExp_two_pow _ n
      _ ≤ SecondOrderPoly.superExp n n := SecondOrderPoly.superExp_mono_depth hn_ge n
  exact not_lt_of_ge hle hlt

/-- Unbounded oracle iteration `iterOracle` is not a Basic Feasible Functional. -/
theorem not_isBFF_iterOracle : ¬ IsBFF iterOracle :=
  fun h => not_type2PolyTime_iterOracle h.type2PolyTime

end Cslib.Complexity.HigherType
