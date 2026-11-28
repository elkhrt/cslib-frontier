module

public import CslibFrontier.Foundations.Data.Code.Justesen
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Transcript
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.Code.ReedSolomon
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust PCP Verifiers, Locally Computable Proofs, and Perfect Zero Knowledge

This module develops a self-contained framework for non-adaptive robust probabilistically checkable
proof (PCP) verifiers, adaptive query-bounded malicious verifiers, perfect zero knowledge
(standard, black-box, and proximity), locally computable proof transformations, and binary-alphabet
reduction with robust soundness.

## Main definitions

- `CslibFrontier.PCP.relHammingDist`, `CslibFrontier.PCP.relHammingDistSet`: relative Hamming
  distance between words and from a word to a set.
- `CslibFrontier.PCP.NonAdaptiveVerifier`: non-adaptive PCP verifier with local views, accepting
  view sets, expected view distance, expected robustness, and robust soundness.
- `CslibFrontier.PCP.runDetWithLog`, `CslibFrontier.PCP.evalDet`, `CslibFrontier.PCP.traceDet`:
  deterministic execution and transcript logging for adaptive oracle computations.
- `CslibFrontier.PCP.AdaptiveVerifier`, `CslibFrontier.PCP.IsPerfectZK`,
  `CslibFrontier.PCP.IsBlackBoxPZK`, `CslibFrontier.PCP.IsPerfectZKPCPP`: adaptive query-bounded
  verifiers and perfect zero knowledge definitions.
- `CslibFrontier.PCP.evalLocal`, `CslibFrontier.PCP.IsLocallyComputable`: locally computable
  proof transformations.
- `CslibFrontier.PCP.BinaryECC`, `CslibFrontier.PCP.alphabetReductionVerifier`,
  `CslibFrontier.PCP.justesenBinaryECC`: binary error-correcting codes, binary-alphabet reduction
  of robust PCPs, and a concrete constant-rate constant-distance binary ECC from Justesen codes.

## Main results

- `CslibFrontier.PCP.NonAdaptiveVerifier.robustSoundness_of_expectedRobustness`: expected
  robustness `ρ` implies robust-soundness error at most `1 - ε` with robustness `ρ - ε`.
- `CslibFrontier.PCP.locallyComputable_implies_zk`,
  `CslibFrontier.PCP.locallyComputable_implies_blackBoxPZK`, and
  `CslibFrontier.PCP.locallyComputable_implies_zk_pcpp`: `ℓ`-local computability preserves perfect
  zero knowledge (scaling the query bound from `q*` to `q* / ℓ`).
- `CslibFrontier.PCP.alphabetReduction_complete`,
  `CslibFrontier.PCP.alphabetReduction_pointwise_robust`,
  `CslibFrontier.PCP.alphabetReduction_robustSoundness`, and
  `CslibFrontier.PCP.alphabetReduction_perfectZK`: binary-alphabet reduction preserves completeness,
  robust soundness (scaling robustness by `E.relDist / 4`), and perfect zero knowledge.
-/

public section

namespace CslibFrontier.PCP

open Finset Cslib Cslib.Code Cslib.OracleComp Cslib.Probability

section Hamming

variable {ι : Type*} [Fintype ι] {α : Type*} [DecidableEq α]

/-- Relative Hamming distance `Δ(x, y) = |{i : x i ≠ y i}| / |ι|` on a finite index type `ι`. -/
noncomputable def relHammingDist (x y : ι → α) : ℝ :=
  (hammingDist x y : ℝ) / (Fintype.card ι : ℝ)

/-- Unfolding identity for `relHammingDist`. -/
theorem relHammingDist_eq (x y : ι → α) :
    relHammingDist x y = (hammingDist x y : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

/-- `relHammingDist` is nonnegative. -/
theorem relHammingDist_nonneg (x y : ι → α) : 0 ≤ relHammingDist x y := by
  unfold relHammingDist
  positivity

/-- `relHammingDist` is at most `1`. -/
theorem relHammingDist_le_one (x y : ι → α) : relHammingDist x y ≤ 1 := by
  unfold relHammingDist
  by_cases hι : Fintype.card ι = 0
  · simp [hι]
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hι)
    rw [div_le_one hpos]
    exact_mod_cast hammingDist_le_card_fintype (x := x) (y := y)

/-- `relHammingDist x x = 0`. -/
theorem relHammingDist_self (x : ι → α) : relHammingDist x x = 0 := by
  simp [relHammingDist]

/-- Symmetry of `relHammingDist`. -/
theorem relHammingDist_comm (x y : ι → α) : relHammingDist x y = relHammingDist y x := by
  simp [relHammingDist, hammingDist_comm]

/-- Triangle inequality for `relHammingDist`. -/
theorem relHammingDist_triangle (x y z : ι → α) :
    relHammingDist x z ≤ relHammingDist x y + relHammingDist y z := by
  unfold relHammingDist
  rw [← add_div]
  have htri : (hammingDist x z : ℝ) ≤ (hammingDist x y : ℝ) + (hammingDist y z : ℝ) := by
    exact_mod_cast hammingDist_triangle x y z
  exact div_le_div_of_nonneg_right htri (Nat.cast_nonneg _)

/-- Relative Hamming distance from a word `x` to a set `S ⊆ (ι → α)` (`1` if `S` is empty,
otherwise `sInf {Δ(x, y) | y ∈ S}`). -/
noncomputable def relHammingDistSet (x : ι → α) (S : Set (ι → α)) : ℝ :=
  @ite _ S.Nonempty (Classical.propDecidable _)
    (sInf ((fun y => relHammingDist x y) '' S)) 1

private theorem bddBelow_image_relHammingDist (x : ι → α) (S : Set (ι → α)) :
    BddBelow ((fun y => relHammingDist x y) '' S) :=
  ⟨0, fun _ ⟨z, _, hz⟩ => hz ▸ relHammingDist_nonneg x z⟩

/-- `relHammingDistSet` is nonnegative. -/
theorem relHammingDistSet_nonneg (x : ι → α) (S : Set (ι → α)) :
    0 ≤ relHammingDistSet x S := by
  classical
  unfold relHammingDistSet
  split_ifs with hS
  · exact Real.sInf_nonneg fun _ ⟨y, _, hy⟩ => hy ▸ relHammingDist_nonneg x y
  · norm_num

/-- `relHammingDistSet` is at most `1`. -/
theorem relHammingDistSet_le_one (x : ι → α) (S : Set (ι → α)) :
    relHammingDistSet x S ≤ 1 := by
  classical
  unfold relHammingDistSet
  split_ifs with hS
  · obtain ⟨y, hy⟩ := hS
    exact (csInf_le (bddBelow_image_relHammingDist x S) ⟨y, hy, rfl⟩).trans
      (relHammingDist_le_one x y)
  · exact le_rfl

/-- Distance to `S` is bounded by distance to any member `y ∈ S`. -/
theorem relHammingDistSet_le_of_mem {x y : ι → α} {S : Set (ι → α)} (hy : y ∈ S) :
    relHammingDistSet x S ≤ relHammingDist x y := by
  classical
  have hS : S.Nonempty := ⟨y, hy⟩
  rw [relHammingDistSet, ite_eq_left hS]
  exact csInf_le (bddBelow_image_relHammingDist x S) ⟨y, hy, rfl⟩

/-- Lower-bound characterization of `relHammingDistSet`. -/
theorem le_relHammingDistSet_iff {x : ι → α} {S : Set (ι → α)} {r : ℝ} (hr : r ≤ 1) :
    r ≤ relHammingDistSet x S ↔ ∀ y ∈ S, r ≤ relHammingDist x y := by
  classical
  unfold relHammingDistSet
  split_ifs with hS
  · rw [le_csInf_iff (bddBelow_image_relHammingDist x S) (hS.image _)]
    constructor
    · intro h y hy
      exact h _ ⟨y, hy, rfl⟩
    · rintro h _ ⟨y, hy, rfl⟩
      exact h y hy
  · simp only [Set.not_nonempty_iff_eq_empty] at hS
    simp [hS, hr]

/-- Members of `S` have distance `0` to `S`. -/
theorem relHammingDistSet_eq_zero_of_mem {x : ι → α} {S : Set (ι → α)} (hx : x ∈ S) :
    relHammingDistSet x S = 0 :=
  le_antisymm ((relHammingDistSet_le_of_mem hx).trans (by rw [relHammingDist_self]))
    (relHammingDistSet_nonneg x S)

end Hamming

/-- A non-adaptive PCP verifier parameterized by randomness space `R`, query index space `Q`,
proof domain `Dom`, and alphabet `Alph`. -/
@[ext]
structure NonAdaptiveVerifier (R Q Dom Alph : Type*) where
  /-- Query algorithm selecting `Q`-indexed proof locations from randomness `r : R`. -/
  query : R → Q → Dom
  /-- Decision predicate on randomness `r : R` and queried answers `Q → Alph`. -/
  decide : R → (Q → Alph) → Bool

namespace NonAdaptiveVerifier

variable {R Q Dom Alph : Type*}

/-- Local view read by `V` on proof `π` and randomness `r`. -/
def view (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (r : R) : Q → Alph :=
  fun i => π (V.query r i)

/-- Evaluation formula for `view`. -/
theorem view_apply (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (r : R) (i : Q) :
    V.view π r i = π (V.query r i) := by
  rfl

/-- Set of accepting local views for randomness `r`. -/
def acceptingViews (V : NonAdaptiveVerifier R Q Dom Alph) (r : R) : Set (Q → Alph) :=
  {a | V.decide r a = true}

/-- Membership characterization for `acceptingViews`. -/
theorem mem_acceptingViews_iff (V : NonAdaptiveVerifier R Q Dom Alph) (r : R) (a : Q → Alph) :
    a ∈ V.acceptingViews r ↔ V.decide r a = true := by
  rfl

/-- Boolean acceptance indicator for proof `π` on randomness `r`. -/
def accepts (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (r : R) : Bool :=
  V.decide r (V.view π r)

/-- Unfolding identity for `accepts`. -/
theorem accepts_eq_decide (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (r : R) :
    V.accepts π r = V.decide r (V.view π r) := by
  rfl

/-- Expected relative Hamming distance of `V`'s local view from `V.acceptingViews r` over uniform
randomness `r : R`. -/
noncomputable def expectedViewDist [Fintype R] [Fintype Q] [DecidableEq Alph]
    (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) : ℝ :=
  (∑ r : R, relHammingDistSet (V.view π r) (V.acceptingViews r)) / (Fintype.card R : ℝ)

/-- Probability over uniform `r : R` that `V`'s local view is within relative Hamming distance `ρ`
of `V.acceptingViews r`. -/
noncomputable def robustAcceptProb [Fintype R] [Fintype Q] [DecidableEq Alph]
    (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (ρ : ℝ) : ℝ :=
  (#(@Finset.filter R (fun r => relHammingDistSet (V.view π r) (V.acceptingViews r) ≤ ρ)
      (Classical.decPred _) univ) : ℝ) / (Fintype.card R : ℝ)

/-- Unfolding identity for `robustAcceptProb`. -/
theorem robustAcceptProb_eq [Fintype R] [Fintype Q] [DecidableEq Alph]
    (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (ρ : ℝ) :
    V.robustAcceptProb π ρ =
      (#(@Finset.filter R (fun r => relHammingDistSet (V.view π r) (V.acceptingViews r) ≤ ρ)
          (Classical.decPred _) univ) : ℝ) / (Fintype.card R : ℝ) := by
  rfl

/-- Expected robustness lower bound `ρ` on proof `π`. -/
def HasExpectedRobustness [Fintype R] [Fintype Q] [DecidableEq Alph]
    (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (ρ : ℝ) : Prop :=
  ρ ≤ V.expectedViewDist π

/-- Robust-soundness error bound `s` with robustness parameter `ρ` on proof `π`. -/
def HasRobustSoundness [Fintype R] [Fintype Q] [DecidableEq Alph]
    (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (s ρ : ℝ) : Prop :=
  V.robustAcceptProb π ρ ≤ s

/-- Characterization of `HasRobustSoundness`. -/
theorem hasRobustSoundness_iff [Fintype R] [Fintype Q] [DecidableEq Alph]
    (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) (s ρ : ℝ) :
    V.HasRobustSoundness π s ρ ↔ V.robustAcceptProb π ρ ≤ s := by
  rfl

/-- Markov-type reduction from expected robustness to robust soundness: expected robustness `ρ`
implies robust-soundness error at most `1 - ε` with robustness parameter `ρ - ε` for any `ε ≤ ρ`.
-/
theorem robustSoundness_of_expectedRobustness [Fintype R] [Nonempty R] [Fintype Q]
    [DecidableEq Alph] (V : NonAdaptiveVerifier R Q Dom Alph) (π : Dom → Alph) {ρ ε : ℝ}
    (hερ : ε ≤ ρ) (hExp : V.HasExpectedRobustness π ρ) :
    V.HasRobustSoundness π (1 - ε) (ρ - ε) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
  unfold HasRobustSoundness robustAcceptProb
  unfold HasExpectedRobustness expectedViewDist at hExp
  set d : R → ℝ := fun r => relHammingDistSet (V.view π r) (V.acceptingViews r)
  set S : Finset R := univ.filter fun r : R => d r ≤ ρ - ε
  have hpoint : ∀ r : R, d r ≤ (ρ - ε) + (if d r ≤ ρ - ε then (0 : ℝ) else 1) := by
    intro r
    split_ifs with hr
    · linarith
    · linarith [relHammingDistSet_le_one (V.view π r) (V.acceptingViews r), hερ]
  have hsum : ∑ r : R, d r ≤
      ∑ r : R, ((ρ - ε) + (if d r ≤ ρ - ε then (0 : ℝ) else 1)) :=
    Finset.sum_le_sum fun r _ => hpoint r
  have hcard_compl :
      ∑ r : R, (if d r ≤ ρ - ε then (0 : ℝ) else 1) = (Fintype.card R : ℝ) - (#S : ℝ) := by
    have hsplit : (#S : ℕ) + #(univ.filter fun r : R => ¬ d r ≤ ρ - ε) = Fintype.card R := by
      simpa [S] using Finset.card_filter_add_card_filter_not (s := (univ : Finset R))
        (p := fun r : R => d r ≤ ρ - ε)
    have hite :
        ∑ r : R, (if d r ≤ ρ - ε then (0 : ℝ) else 1) =
          (#(univ.filter fun r : R => ¬ d r ≤ ρ - ε) : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hite]
    have hcast :
        (#S : ℝ) + (#(univ.filter fun r : R => ¬ d r ≤ ρ - ε) : ℝ) = Fintype.card R := by
      exact_mod_cast hsplit
    linarith
  have hsum' :
      ∑ r : R, d r ≤ (Fintype.card R : ℝ) * (ρ - ε) + ((Fintype.card R : ℝ) - (#S : ℝ)) := by
    calc ∑ r : R, d r
        ≤ ∑ r : R, ((ρ - ε) + (if d r ≤ ρ - ε then (0 : ℝ) else 1)) := hsum
      _ = (∑ _r : R, (ρ - ε)) + ∑ r : R, (if d r ≤ ρ - ε then (0 : ℝ) else 1) :=
          Finset.sum_add_distrib
      _ = (Fintype.card R : ℝ) * (ρ - ε) + ((Fintype.card R : ℝ) - (#S : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_compl]
  have hdiv : ρ ≤ (ρ - ε) + (1 - (#S : ℝ) / (Fintype.card R : ℝ)) := by
    calc ρ ≤ (∑ r : R, d r) / (Fintype.card R : ℝ) := hExp
      _ ≤ ((Fintype.card R : ℝ) * (ρ - ε) + ((Fintype.card R : ℝ) - (#S : ℝ))) /
            (Fintype.card R : ℝ) := div_le_div_of_nonneg_right hsum' hcard_pos.le
      _ = (ρ - ε) + (1 - (#S : ℝ) / (Fintype.card R : ℝ)) := by
          field_simp [hcard_pos.ne']
  have hS_eq :
      (#(@Finset.filter R (fun r => relHammingDistSet (V.view π r) (V.acceptingViews r) ≤ ρ - ε)
          (Classical.decPred _) univ) : ℝ) = (#S : ℝ) := by
    congr 2
  rw [hS_eq]
  linarith

end NonAdaptiveVerifier

section ZeroKnowledge

/-- Execute a deterministic adaptive oracle algorithm against a fixed oracle `π`, returning its
output together with the chronological list of `(query, answer)` pairs. -/
def runDetWithLog {Dom Alph Out : Type}
    (prog : OracleComp (fun _ : Dom => Alph) Out) (π : Dom → Alph) : Out × List (Dom × Alph) :=
  match prog with
  | .pure a => (a, [])
  | .liftBind q cont =>
      let ans := π q
      let res := runDetWithLog (cont ans) π
      (res.1, (q, ans) :: res.2)

/-- Output of `runDetWithLog`. -/
def evalDet {Dom Alph Out : Type} (prog : OracleComp (fun _ : Dom => Alph) Out) (π : Dom → Alph) :
    Out :=
  (runDetWithLog prog π).1

/-- Query-answer transcript of `runDetWithLog`. -/
def traceDet {Dom Alph Out : Type} (prog : OracleComp (fun _ : Dom => Alph) Out) (π : Dom → Alph) :
    List (Dom × Alph) :=
  (runDetWithLog prog π).2

@[simp]
theorem runDetWithLog_pure {Dom Alph Out : Type} (a : Out) (π : Dom → Alph) :
    runDetWithLog (Dom := Dom) (Alph := Alph) (pure a) π = (a, []) := by
  rfl

@[simp]
theorem evalDet_pure {Dom Alph Out : Type} (a : Out) (π : Dom → Alph) :
    evalDet (Dom := Dom) (Alph := Alph) (pure a) π = a := by
  rfl

@[simp]
theorem traceDet_pure {Dom Alph Out : Type} (a : Out) (π : Dom → Alph) :
    traceDet (Dom := Dom) (Alph := Alph) (pure a) π = [] := by
  rfl

/-- Evaluation of a `liftBind` step in `evalDet`. -/
theorem evalDet_liftBind {Dom Alph Out : Type} (q : Dom)
    (cont : Alph → OracleComp (fun _ : Dom => Alph) Out) (π : Dom → Alph) :
    evalDet (.liftBind q cont) π = evalDet (cont (π q)) π := by
  rfl

/-- Evaluation of a `liftBind` step in `traceDet`. -/
theorem traceDet_liftBind {Dom Alph Out : Type} (q : Dom)
    (cont : Alph → OracleComp (fun _ : Dom => Alph) Out) (π : Dom → Alph) :
    traceDet (.liftBind q cont) π = (q, π q) :: traceDet (cont (π q)) π := by
  rfl

/-- Composition law for `runDetWithLog` across monadic `bind`. -/
theorem runDetWithLog_bind {Dom Alph α β : Type}
    (prog : OracleComp (fun _ : Dom => Alph) α)
    (next : α → OracleComp (fun _ : Dom => Alph) β) (π : Dom → Alph) :
    runDetWithLog (prog >>= next) π =
      let r₁ := runDetWithLog prog π
      let r₂ := runDetWithLog (next r₁.1) π
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction prog with
  | pure a => simp
  | liftBind q cont ih =>
      change runDetWithLog (.liftBind q (fun ans => cont ans >>= next)) π = _
      simp only [runDetWithLog, ih (π q)]
      simp

/-- Composition law for `evalDet` across monadic `bind`. -/
theorem evalDet_bind {Dom Alph α β : Type}
    (prog : OracleComp (fun _ : Dom => Alph) α)
    (next : α → OracleComp (fun _ : Dom => Alph) β) (π : Dom → Alph) :
    evalDet (prog >>= next) π = evalDet (next (evalDet prog π)) π := by
  simp [evalDet, runDetWithLog_bind]

/-- Composition law for `traceDet` across monadic `bind`. -/
theorem traceDet_bind {Dom Alph α β : Type}
    (prog : OracleComp (fun _ : Dom => Alph) α)
    (next : α → OracleComp (fun _ : Dom => Alph) β) (π : Dom → Alph) :
    traceDet (prog >>= next) π = traceDet prog π ++ traceDet (next (evalDet prog π)) π := by
  simp [traceDet, evalDet, runDetWithLog_bind]

@[simp]
theorem evalDet_query {Dom Alph : Type} (q : Dom) (π : Dom → Alph) :
    evalDet (OracleComp.query (spec := fun _ : Dom => Alph) q) π = π q := by
  rfl

/-- Replay a deterministic oracle program from a recorded answer transcript `T`. -/
def replayDetWithLog {Dom Alph Out : Type}
    (prog : OracleComp (fun _ : Dom => Alph) Out) (T : List (Dom × Alph)) :
    Option (Out × List (Dom × Alph)) :=
  match prog with
  | .pure a => some (a, T)
  | .liftBind _ cont =>
      match T with
      | [] => none
      | (_, ans) :: rest => replayDetWithLog (cont ans) rest

/-- Replaying `prog` on `traceDet prog π ++ suf` recovers `(evalDet prog π, suf)`. -/
theorem replayDetWithLog_append {Dom Alph Out : Type}
    (prog : OracleComp (fun _ : Dom => Alph) Out) (π : Dom → Alph) (suf : List (Dom × Alph)) :
    replayDetWithLog prog (traceDet prog π ++ suf) = some (evalDet prog π, suf) := by
  induction prog using OracleComp.induction generalizing suf with
  | pure a => rfl
  | query_bind q cont ih =>
      change replayDetWithLog (cont (π q)) (traceDet (cont (π q)) π ++ suf) =
        some (evalDet (cont (π q)) π, suf)
      exact ih (π q) suf

/-- An adaptive randomized verifier querying an oracle `Dom → Alph`. -/
structure AdaptiveVerifier (Rand Dom Alph : Type) where
  /-- Distribution of random coins. -/
  coins : PMF Rand
  /-- Adaptive deterministic query tree for each coin string. -/
  run : Rand → OracleComp (fun _ : Dom => Alph) Unit

namespace AdaptiveVerifier

variable {Rand Dom Alph : Type}

/-- `V` makes at most `q` oracle queries on every coin string. -/
def IsQueryBounded (V : AdaptiveVerifier Rand Dom Alph) (q : ℕ) : Prop :=
  ∀ r : Rand, (V.run r).IsQueryBounded q

/-- Characterization of `IsQueryBounded`. -/
theorem isQueryBounded_iff (V : AdaptiveVerifier Rand Dom Alph) (q : ℕ) :
    V.IsQueryBounded q ↔ ∀ r : Rand, (V.run r).IsQueryBounded q := by
  rfl

/-- View distribution `(r, T)` of `V` given oracle access to a fixed proof `π`. -/
noncomputable def viewOfOracle (V : AdaptiveVerifier Rand Dom Alph) (π : Dom → Alph) :
    PMF (Rand × List (Dom × Alph)) :=
  V.coins.map fun r => (r, traceDet (V.run r) π)

/-- Real view distribution of `V` interacting with a randomized prover distribution `P`. -/
noncomputable def realView (V : AdaptiveVerifier Rand Dom Alph) (P : PMF (Dom → Alph)) :
    PMF (Rand × List (Dom × Alph)) :=
  P.bind fun π => V.viewOfOracle π

/-- Congruence of `realView` in the proof distribution. -/
theorem realView_congr {V : AdaptiveVerifier Rand Dom Alph} {P₁ P₂ : PMF (Dom → Alph)}
    (h : P₁ = P₂) : V.realView P₁ = V.realView P₂ :=
  congrArg V.realView h

end AdaptiveVerifier

/-- Perfect zero knowledge for a proof distribution `P` on relation `Rel` against adaptive
`qStar`-query-bounded verifiers. -/
def IsPerfectZK {Inst Wit Dom Alph : Type} (Rel : Inst → Wit → Prop)
    (P : Inst → Wit → PMF (Dom → Alph)) (qStar : Inst → ℕ) : Prop :=
  ∀ (Rand : Type) (Vstar : Inst → AdaptiveVerifier Rand Dom Alph),
    (∀ x, (Vstar x).IsQueryBounded (qStar x)) →
    ∃ Sim : Inst → PMF (Rand × List (Dom × Alph)),
      ∀ x w, Rel x w → Sim x = (Vstar x).realView (P x w)

/-- Black-box perfect zero knowledge: a single uniform simulator works for every adaptive
`qStar`-query-bounded verifier. -/
def IsBlackBoxPZK {Inst Wit Dom Alph : Type} (Rel : Inst → Wit → Prop)
    (P : Inst → Wit → PMF (Dom → Alph)) (qStar : Inst → ℕ) : Prop :=
  ∃ Sim : ∀ (Rand : Type), (Inst → AdaptiveVerifier Rand Dom Alph) →
      Inst → PMF (Rand × List (Dom × Alph)),
    ∀ (Rand : Type) (Vstar : Inst → AdaptiveVerifier Rand Dom Alph),
      (∀ x, (Vstar x).IsQueryBounded (qStar x)) →
      ∀ x w, Rel x w → Sim Rand Vstar x = (Vstar x).realView (P x w)

/-- Perfect zero knowledge for a PCP of proximity on explicit input `x` and implicit oracle `y`. -/
def IsPerfectZKPCPP {Inst DomIn DomProof Alph : Type} (Lang : Inst → (DomIn → Alph) → Prop)
    (P : Inst → (DomIn → Alph) → PMF (DomProof → Alph)) (qStar : Inst → ℕ) : Prop :=
  ∀ (Rand : Type) (Vstar : Inst → AdaptiveVerifier Rand (DomIn ⊕ DomProof) Alph),
    (∀ x, (Vstar x).IsQueryBounded (qStar x)) →
    ∃ Sim : Inst → (DomIn → Alph) → PMF (Rand × List ((DomIn ⊕ DomProof) × Alph)),
      ∀ x y, Lang x y → Sim x y = (Vstar x).realView ((P x y).map (Sum.elim y))

end ZeroKnowledge

section LocallyComputable

variable {Dom₀ Alph₀ Dom Alph Out : Type}

/-- Evaluate a local oracle-algorithm family `f` on an underlying proof `π₀` to obtain a derived
proof `Dom → Alph`. -/
def evalLocal (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph) (π₀ : Dom₀ → Alph₀) :
    Dom → Alph :=
  fun α => evalDet (f α) π₀

/-- `P` is `ℓ`-locally computable from `P₀` on `Rel` if every coordinate of `P` is deterministically
computed from `P₀` using at most `ℓ x` oracle queries. -/
def IsLocallyComputable {Inst Wit : Type} (Rel : Inst → Wit → Prop) (ℓ : Inst → ℕ)
    (P₀ : Inst → Wit → PMF (Dom₀ → Alph₀)) (P : Inst → Wit → PMF (Dom → Alph)) : Prop :=
  ∃ f : Inst → Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph,
    (∀ x α, (f x α).IsQueryBounded (ℓ x)) ∧
    ∀ x w, Rel x w → P x w = (P₀ x w).map (evalLocal (f x))

/-- Query-budget sequencing lemma for `OracleComp.IsQueryBounded`. -/
theorem isQueryBounded_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {p : OracleComp spec α} {k : α → OracleComp spec β} {n m : ℕ}
    (hp : p.IsQueryBounded n) (hk : ∀ a, (k a).IsQueryBounded m) :
    (p >>= k).IsQueryBounded (n + m) := by
  induction hp with
  | pure a n =>
      simpa only [pure_bind] using (hk a).mono (Nat.le_add_left m n)
  | liftBind q cont n _ ih =>
      have hbind : (OracleComp.query q >>= cont) >>= k =
          OracleComp.query q >>= fun a => cont a >>= k := by
        simp [bind_assoc]
      rw [hbind]
      have hstep := OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) q
        (fun a => cont a >>= k) (n + m) ih
      simpa [Nat.add_right_comm] using hstep

/-- Compose an adaptive oracle program over `(Dom → Alph)` with a local evaluator `f`. -/
def composeDet (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (prog : OracleComp (fun _ : Dom => Alph) Out) :
    OracleComp (fun _ : Dom₀ => Alph₀) Out :=
  match prog with
  | .pure a => pure a
  | .liftBind α cont => f α >>= fun β => composeDet f (cont β)

/-- Composing a `q`-query program with an `ℓ`-local evaluator uses at most `q * ℓ` queries. -/
theorem isQueryBounded_composeDet (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    {prog : OracleComp (fun _ : Dom => Alph) Out} {q ℓ : ℕ}
    (hq : prog.IsQueryBounded q) (hf : ∀ α, (f α).IsQueryBounded ℓ) :
    (composeDet f prog).IsQueryBounded (q * ℓ) := by
  induction hq with
  | pure a n =>
      exact OracleComp.IsCostBounded.pure a (n * ℓ)
  | liftBind α cont n _ ih =>
      change (f α >>= fun β => composeDet f (cont β)).IsQueryBounded ((n + 1) * ℓ)
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact isQueryBounded_bind (hf α) ih

/-- Replay `prog` on a transcript produced by `composeDet f prog`, recovering `prog`'s own
transcript. -/
def replayComposed (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (prog : OracleComp (fun _ : Dom => Alph) Out) (T₀ : List (Dom₀ × Alph₀)) :
    List (Dom × Alph) :=
  match prog with
  | .pure _ => []
  | .liftBind α cont =>
      match replayDetWithLog (f α) T₀ with
      | none => []
      | some (β, rest) => (α, β) :: replayComposed f (cont β) rest

private theorem replayComposed_traceDet_composeDet_append
    (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (prog : OracleComp (fun _ : Dom => Alph) Out) (π₀ : Dom₀ → Alph₀)
    (suf : List (Dom₀ × Alph₀)) :
    replayComposed f prog (traceDet (composeDet f prog) π₀ ++ suf) =
      traceDet prog (evalLocal f π₀) := by
  induction prog generalizing suf with
  | pure a =>
      change [] = traceDet (pure a) (evalLocal f π₀)
      rw [traceDet_pure]
  | liftBind α cont ih =>
      simp only [composeDet, traceDet_bind, List.append_assoc, replayComposed,
        replayDetWithLog_append, traceDet_liftBind, evalLocal]
      rw [ih (evalDet (f α) π₀) suf]

/-- Exact replay identity for `replayComposed`. -/
theorem replayComposed_traceDet_composeDet
    (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (prog : OracleComp (fun _ : Dom => Alph) Out) (π₀ : Dom₀ → Alph₀) :
    replayComposed f prog (traceDet (composeDet f prog) π₀) =
      traceDet prog (evalLocal f π₀) := by
  simpa using replayComposed_traceDet_composeDet_append f prog π₀ []

/-- Hybrid adversary querying `π₀` by emulating each query of `Vstar` through `f`. -/
def composedAdversary {Rand : Type}
    (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (Vstar : AdaptiveVerifier Rand Dom Alph) :
    AdaptiveVerifier Rand Dom₀ Alph₀ where
  coins := Vstar.coins
  run r := composeDet f (Vstar.run r)

/-- Query bound for `composedAdversary`. -/
theorem composedAdversary_isQueryBounded {Rand : Type}
    (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (Vstar : AdaptiveVerifier Rand Dom Alph) {q ℓ : ℕ}
    (hq : Vstar.IsQueryBounded q) (hf : ∀ α, (f α).IsQueryBounded ℓ) :
    (composedAdversary f Vstar).IsQueryBounded (q * ℓ) := by
  rw [AdaptiveVerifier.isQueryBounded_iff] at hq ⊢
  exact fun r => isQueryBounded_composeDet f (hq r) hf

/-- Replay-based simulator translating a view of `composedAdversary f Vstar` into a view of
`Vstar`. -/
noncomputable def fullSimulator {Rand : Type}
    (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (Vstar : AdaptiveVerifier Rand Dom Alph)
    (sim₀ : PMF (Rand × List (Dom₀ × Alph₀))) :
    PMF (Rand × List (Dom × Alph)) :=
  sim₀.map fun p => (p.1, replayComposed f (Vstar.run p.1) p.2)

/-- Distributional correctness of `fullSimulator`. -/
theorem fullSimulator_realView_eq {Rand : Type}
    (f : Dom → OracleComp (fun _ : Dom₀ => Alph₀) Alph)
    (Vstar : AdaptiveVerifier Rand Dom Alph) (P₀ : PMF (Dom₀ → Alph₀)) :
    fullSimulator f Vstar ((composedAdversary f Vstar).realView P₀) =
      Vstar.realView (P₀.map (evalLocal f)) := by
  simp only [fullSimulator, AdaptiveVerifier.realView, AdaptiveVerifier.viewOfOracle,
    composedAdversary]
  rw [PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind P₀) (funext fun π₀ => ?_)
  rw [PMF.map_comp]
  refine congrArg (PMF.map · Vstar.coins) (funext fun r => ?_)
  simp only [Function.comp_apply, replayComposed_traceDet_composeDet]

/-- `ℓ`-local computability preserves perfect zero knowledge with query bound `qStar / ℓ`. -/
theorem locallyComputable_implies_zk {Inst Wit : Type} {Rel : Inst → Wit → Prop}
    {P₀ : Inst → Wit → PMF (Dom₀ → Alph₀)} {P : Inst → Wit → PMF (Dom → Alph)}
    {qStar ℓ : Inst → ℕ}
    (hZK : IsPerfectZK Rel P₀ qStar)
    (hLoc : IsLocallyComputable Rel ℓ P₀ P) :
    IsPerfectZK Rel P (fun x => qStar x / ℓ x) := by
  obtain ⟨f, hf, hP⟩ := hLoc
  intro Rand Vstar hq
  let A : Inst → AdaptiveVerifier Rand Dom₀ Alph₀ := fun x => composedAdversary (f x) (Vstar x)
  have hAq : ∀ x, (A x).IsQueryBounded (qStar x) := by
    intro x
    rw [AdaptiveVerifier.isQueryBounded_iff]
    intro r
    have hqA := (AdaptiveVerifier.isQueryBounded_iff _ _).mp
      (composedAdversary_isQueryBounded (f x) (Vstar x) (hq x) (hf x)) r
    exact hqA.mono (Nat.div_mul_le_self (qStar x) (ℓ x))
  obtain ⟨Sim₀, hSim₀⟩ := hZK Rand A hAq
  refine ⟨fun x => fullSimulator (f x) (Vstar x) (Sim₀ x), fun x w hRel => ?_⟩
  dsimp only
  rw [hSim₀ x w hRel, fullSimulator_realView_eq, ← hP x w hRel]

/-- `ℓ`-local computability preserves black-box perfect zero knowledge with query bound
`qStar / ℓ`. -/
theorem locallyComputable_implies_blackBoxPZK {Inst Wit : Type} {Rel : Inst → Wit → Prop}
    {P₀ : Inst → Wit → PMF (Dom₀ → Alph₀)} {P : Inst → Wit → PMF (Dom → Alph)}
    {qStar ℓ : Inst → ℕ}
    (hZK : IsBlackBoxPZK Rel P₀ qStar)
    (hLoc : IsLocallyComputable Rel ℓ P₀ P) :
    IsBlackBoxPZK Rel P (fun x => qStar x / ℓ x) := by
  obtain ⟨Sim₀, hSim₀⟩ := hZK
  obtain ⟨f, hf, hP⟩ := hLoc
  refine ⟨fun Rand Vstar x =>
      fullSimulator (f x) (Vstar x) (Sim₀ Rand (fun z => composedAdversary (f z) (Vstar z)) x), ?_⟩
  intro Rand Vstar hq x w hRel
  have hAq : ∀ z, (composedAdversary (f z) (Vstar z)).IsQueryBounded (qStar z) := by
    intro z
    rw [AdaptiveVerifier.isQueryBounded_iff]
    intro r
    have hqA := (AdaptiveVerifier.isQueryBounded_iff _ _).mp
      (composedAdversary_isQueryBounded (f z) (Vstar z) (hq z) (hf z)) r
    exact hqA.mono (Nat.div_mul_le_self (qStar z) (ℓ z))
  dsimp only
  rw [hSim₀ Rand (fun z => composedAdversary (f z) (Vstar z)) hAq x w hRel,
    fullSimulator_realView_eq, ← hP x w hRel]

/-- `ℓ`-local computability preserves perfect zero knowledge for PCPs of proximity when `1 ≤ ℓ`. -/
theorem locallyComputable_implies_zk_pcpp {Inst DomIn : Type}
    {Lang : Inst → (DomIn → Alph) → Prop}
    {P₀ : Inst → (DomIn → Alph) → PMF (Dom₀ → Alph)}
    {P : Inst → (DomIn → Alph) → PMF (Dom → Alph)}
    {qStar ℓ : Inst → ℕ} (hℓ : ∀ x, 1 ≤ ℓ x)
    (hZK : IsPerfectZKPCPP Lang P₀ qStar)
    (hLoc : IsLocallyComputable Lang ℓ P₀ P) :
    IsPerfectZKPCPP Lang P (fun x => qStar x / ℓ x) := by
  obtain ⟨f, hf, hP⟩ := hLoc
  let liftF : Inst → (DomIn ⊕ Dom) → OracleComp (fun _ : DomIn ⊕ Dom₀ => Alph) Alph :=
    fun x q => match q with
      | .inl i => OracleComp.query (Sum.inl i)
      | .inr α => OracleComp.substitute (fun j => OracleComp.query (Sum.inr j)) (f x α)
  have hlift_qb : ∀ x q, (liftF x q).IsQueryBounded (ℓ x) := by
    intro x q
    cases q with
    | inl i =>
        exact (OracleComp.IsCostBounded.query (spec := fun _ : DomIn ⊕ Dom₀ => Alph)
          (cost := fun _ => 1) (Sum.inl i)).mono (hℓ x)
    | inr α =>
        have hsub : ∀ {Out' : Type} (p : OracleComp (fun _ : Dom₀ => Alph) Out') {n : ℕ},
            p.IsQueryBounded n →
            (OracleComp.substitute
              (fun j => OracleComp.query (spec := fun _ : DomIn ⊕ Dom₀ => Alph)
                (Sum.inr j)) p).IsQueryBounded n := by
          intro Out' p n hp
          induction hp with
          | pure a k => exact OracleComp.IsCostBounded.pure a k
          | liftBind j cont k _ ih =>
              change (OracleComp.substitute
                (fun j' => OracleComp.query (spec := fun _ : DomIn ⊕ Dom₀ => Alph) (Sum.inr j'))
                (.liftBind j cont)).IsQueryBounded (k + 1)
              exact OracleComp.IsCostBounded.liftBind (Sum.inr j) _ k ih
        exact hsub (f x α) (hf x α)
  have hlift_eval : ∀ x (y : DomIn → Alph) (π₀ : Dom₀ → Alph),
      evalLocal (liftF x) (Sum.elim y π₀) = Sum.elim y (evalLocal (f x) π₀) := by
    intro x y π₀
    funext q
    cases q with
    | inl i =>
        simp only [evalLocal, liftF, evalDet_query, Sum.elim_inl]
    | inr α =>
        simp only [evalLocal, liftF, Sum.elim_inr]
        have hev : ∀ {Out' : Type} (p : OracleComp (fun _ : Dom₀ => Alph) Out'),
            evalDet (OracleComp.substitute
              (fun j => OracleComp.query (spec := fun _ : DomIn ⊕ Dom₀ => Alph) (Sum.inr j)) p)
              (Sum.elim y π₀) = evalDet p π₀ := by
          intro Out' p
          induction p with
          | pure a =>
              change evalDet (pure a) (Sum.elim y π₀) = evalDet (pure a) π₀
              rw [evalDet_pure, evalDet_pure]
          | liftBind j cont ih =>
              change evalDet (.liftBind (Sum.inr j) fun a =>
                OracleComp.substitute (fun j' => OracleComp.query (Sum.inr j')) (cont a))
                (Sum.elim y π₀) = evalDet (.liftBind j cont) π₀
              rw [evalDet_liftBind, evalDet_liftBind, Sum.elim_inr]
              exact ih (π₀ j)
        exact hev (f x α)
  intro Rand Vstar hq
  let A : Inst → AdaptiveVerifier Rand (DomIn ⊕ Dom₀) Alph :=
    fun x => composedAdversary (liftF x) (Vstar x)
  have hAq : ∀ x, (A x).IsQueryBounded (qStar x) := by
    intro x
    rw [AdaptiveVerifier.isQueryBounded_iff]
    intro r
    have hqA := (AdaptiveVerifier.isQueryBounded_iff _ _).mp
      (composedAdversary_isQueryBounded (liftF x) (Vstar x) (hq x) (hlift_qb x)) r
    exact hqA.mono (Nat.div_mul_le_self (qStar x) (ℓ x))
  obtain ⟨Sim₀, hSim₀⟩ := hZK Rand A hAq
  refine ⟨fun x y => fullSimulator (liftF x) (Vstar x) (Sim₀ x y), fun x y hLang => ?_⟩
  dsimp only
  rw [hSim₀ x y hLang, fullSimulator_realView_eq, PMF.map_comp, hP x y hLang, PMF.map_comp]
  refine AdaptiveVerifier.realView_congr (congrArg (PMF.map · (P₀ x y)) (funext fun π₀ => ?_))
  exact hlift_eval x y π₀

end LocallyComputable

section AlphabetReduction

/-- A binary error-correcting code `{0,1}^a → {0,1}^b` with positive relative distance. -/
@[ext]
structure BinaryECC (a b : ℕ) where
  /-- Encoding map `{0,1}^a → {0,1}^b`. -/
  encode : (Fin a → Bool) → (Fin b → Bool)
  /-- Relative minimum distance lower bound. -/
  relDist : ℝ
  /-- Positivity of the relative minimum distance. -/
  relDist_pos : 0 < relDist
  /-- Upper bound `relDist ≤ 1`. -/
  relDist_le_one : relDist ≤ 1
  /-- Distinct messages map to codewords at relative Hamming distance at least `relDist`. -/
  dist_le : ∀ x y, x ≠ y → relDist ≤ relHammingDist (encode x) (encode y)
  /-- Blocklength is at least the message length. -/
  len_ge : a ≤ b

/-- Nearest-message decoder for a `BinaryECC`. -/
noncomputable def nearestMessage {a b : ℕ} (E : BinaryECC a b) (y : Fin b → Bool) :
    Fin a → Bool := by
  classical
  have hne : (univ : Finset (Fin a → Bool)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  exact (Finset.exists_min_image univ (fun m => hammingDist y (E.encode m)) hne).choose

private theorem hammingDist_nearestMessage_le {a b : ℕ} (E : BinaryECC a b) (y : Fin b → Bool)
    (m : Fin a → Bool) :
    hammingDist y (E.encode (nearestMessage E y)) ≤ hammingDist y (E.encode m) := by
  classical
  have hne : (univ : Finset (Fin a → Bool)).Nonempty := ⟨fun _ => false, mem_univ _⟩
  exact (Finset.exists_min_image univ (fun m => hammingDist y (E.encode m)) hne).choose_spec.2
    m (mem_univ m)

/-- Local evaluator for binary-alphabet reduction: computes each bit of `(π_a, ECC ∘ π_a)` in one
query to `π_a`. -/
def alphabetReductionEval {Dom : Type} {a b : ℕ} (E : BinaryECC a b) :
    ((Dom × Fin a) ⊕ (Dom × Fin b)) → OracleComp (fun _ : Dom => (Fin a → Bool)) Bool
  | .inl (γ, j) => OracleComp.query γ >>= fun sym => pure (sym j)
  | .inr (γ, k) => OracleComp.query γ >>= fun sym => pure (E.encode sym k)

/-- `alphabetReductionEval` makes at most `1` query per output bit. -/
theorem alphabetReductionEval_isQueryBounded {Dom : Type} {a b : ℕ} (E : BinaryECC a b)
    (q : (Dom × Fin a) ⊕ (Dom × Fin b)) :
    (alphabetReductionEval E q).IsQueryBounded 1 := by
  cases q with
  | inl p =>
      exact OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) p.1 _ 0
        fun sym => OracleComp.IsCostBounded.pure (sym p.2) 0
  | inr p =>
      exact OracleComp.IsCostBounded.liftBind (cost := fun _ => 1) p.1 _ 0
        fun sym => OracleComp.IsCostBounded.pure (E.encode sym p.2) 0

/-- Alphabet-reduced boolean prover distribution. -/
noncomputable def alphabetReductionProver {Dom : Type} {a b : ℕ} (E : BinaryECC a b)
    (P_a : PMF (Dom → Fin a → Bool)) :
    PMF (((Dom × Fin a) ⊕ (Dom × Fin b)) → Bool) :=
  P_a.map (evalLocal (alphabetReductionEval E))

/-- Alphabet-reduced boolean verifier checking both the underlying decision predicate and codeword
consistency `E.encode (π_a(γ)) = τ(γ)` on all queried locations. -/
def alphabetReductionVerifier {R Q Dom : Type} [Fintype Q] {a b : ℕ}
    (V_a : NonAdaptiveVerifier R Q Dom (Fin a → Bool)) (E : BinaryECC a b) :
    NonAdaptiveVerifier R (Q × (Fin a ⊕ Fin b)) ((Dom × Fin a) ⊕ (Dom × Fin b)) Bool where
  query r p :=
    match p.2 with
    | .inl j => .inl (V_a.query r p.1, j)
    | .inr k => .inr (V_a.query r p.1, k)
  decide r v :=
    V_a.decide r (fun i j => v (i, .inl j)) &&
      decide (∀ i : Q, E.encode (fun j => v (i, .inl j)) = fun k => v (i, .inr k))

/-- Completeness of binary-alphabet reduction. -/
theorem alphabetReduction_complete {R Q Dom : Type} [Fintype Q] {a b : ℕ}
    (V_a : NonAdaptiveVerifier R Q Dom (Fin a → Bool)) (E : BinaryECC a b)
    (π_a : Dom → Fin a → Bool) (r : R) (hacc : V_a.accepts π_a r = true) :
    (alphabetReductionVerifier V_a E).accepts
      (evalLocal (alphabetReductionEval E) π_a) r = true := by
  classical
  have heval_inl : ∀ i j,
      (alphabetReductionVerifier V_a E).view (evalLocal (alphabetReductionEval E) π_a) r
        (i, .inl j) = π_a (V_a.query r i) j := fun i j => by
    simp only [NonAdaptiveVerifier.view_apply, alphabetReductionVerifier, evalLocal,
      alphabetReductionEval, evalDet_bind, evalDet_query, evalDet_pure]
  have heval_inr : ∀ i k,
      (alphabetReductionVerifier V_a E).view (evalLocal (alphabetReductionEval E) π_a) r
        (i, .inr k) = E.encode (π_a (V_a.query r i)) k := fun i k => by
    simp only [NonAdaptiveVerifier.view_apply, alphabetReductionVerifier, evalLocal,
      alphabetReductionEval, evalDet_bind, evalDet_query, evalDet_pure]
  rw [NonAdaptiveVerifier.accepts_eq_decide] at hacc ⊢
  change (V_a.decide r (fun i j =>
      (alphabetReductionVerifier V_a E).view (evalLocal (alphabetReductionEval E) π_a) r
        (i, .inl j)) &&
    decide (∀ i : Q, E.encode (fun j =>
      (alphabetReductionVerifier V_a E).view (evalLocal (alphabetReductionEval E) π_a) r
        (i, .inl j)) = fun k =>
      (alphabetReductionVerifier V_a E).view (evalLocal (alphabetReductionEval E) π_a) r
        (i, .inr k))) = true
  simp only [heval_inl, heval_inr, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, fun _ => trivial⟩
  have hEq : (fun i j => π_a (V_a.query r i) j) = V_a.view π_a r :=
    funext fun i => funext fun j => (V_a.view_apply π_a r i ▸ rfl)
  rw [hEq]
  exact hacc

/-- Pointwise robustness transfer of binary-alphabet reduction. -/
theorem alphabetReduction_pointwise_robust {R Q Dom : Type} [Fintype Q] {a b : ℕ} (hb : 0 < b)
    (V_a : NonAdaptiveVerifier R Q Dom (Fin a → Bool)) (E : BinaryECC a b)
    (πstar : ((Dom × Fin a) ⊕ (Dom × Fin b)) → Bool) :
    let w : Dom → Fin a → Bool := fun γ => nearestMessage E (fun k => πstar (.inr (γ, k)))
    ∀ r : R,
      (E.relDist * (b : ℝ) / (2 * ((a : ℝ) + (b : ℝ)))) *
          relHammingDistSet (V_a.view w r) (V_a.acceptingViews r) ≤
        relHammingDistSet ((alphabetReductionVerifier V_a E).view πstar r)
          ((alphabetReductionVerifier V_a E).acceptingViews r) := by
  classical
  intro w r
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
  set c : ℝ := E.relDist * (b : ℝ) / (2 * ((a : ℝ) + (b : ℝ)))
  have hc_nonneg : 0 ≤ c := by
    have := E.relDist_pos
    positivity
  have hc_le_one : c ≤ 1 := by
    rw [show c = E.relDist * (b : ℝ) / (2 * ((a : ℝ) + (b : ℝ))) from rfl,
      div_le_one (by positivity)]
    have h1 : E.relDist * (b : ℝ) ≤ 1 * (b : ℝ) :=
      mul_le_mul_of_nonneg_right E.relDist_le_one hb_pos.le
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hlhs_le_one : c * relHammingDistSet (V_a.view w r) (V_a.acceptingViews r) ≤ 1 := by
    calc c * relHammingDistSet (V_a.view w r) (V_a.acceptingViews r)
        ≤ 1 * 1 := mul_le_mul hc_le_one (relHammingDistSet_le_one _ _)
          (relHammingDistSet_nonneg _ _) (by norm_num)
      _ = 1 := one_mul 1
  rw [le_relHammingDistSet_iff hlhs_le_one]
  intro v' hv'
  let u' : Q → Fin a → Bool := fun i j => v' (i, .inl j)
  let t' : Q → Fin b → Bool := fun i k => v' (i, .inr k)
  have hv'_and : V_a.decide r u' = true ∧
      ∀ i : Q, E.encode (u' i) = t' i := by
    rw [NonAdaptiveVerifier.mem_acceptingViews_iff] at hv'
    simp only [alphabetReductionVerifier, Bool.and_eq_true, decide_eq_true_eq] at hv'
    exact hv'
  have hu'_acc : u' ∈ V_a.acceptingViews r :=
    (V_a.mem_acceptingViews_iff r u').mpr hv'_and.1
  have hblock : ∀ i : Q, w (V_a.query r i) ≠ u' i →
      E.relDist * (b : ℝ) / 2 ≤
        (hammingDist (fun k : Fin b => πstar (.inr (V_a.query r i, k))) (t' i) : ℝ) := by
    intro i hne
    have hdist : E.relDist ≤
        relHammingDist (E.encode (w (V_a.query r i))) (E.encode (u' i)) :=
      E.dist_le _ _ hne
    have htri := relHammingDist_triangle (E.encode (w (V_a.query r i)))
      (fun k => πstar (.inr (V_a.query r i, k))) (E.encode (u' i))
    have hmin : relHammingDist (fun k => πstar (.inr (V_a.query r i, k)))
        (E.encode (w (V_a.query r i))) ≤
        relHammingDist (fun k => πstar (.inr (V_a.query r i, k))) (E.encode (u' i)) := by
      rw [relHammingDist_eq, relHammingDist_eq]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hammingDist_nearestMessage_le E _ (u' i))) (Nat.cast_nonneg _)
    rw [relHammingDist_comm (E.encode (w (V_a.query r i)))
      (fun k => πstar (.inr (V_a.query r i, k)))] at htri
    have h2 : E.relDist ≤
        2 * relHammingDist (fun k => πstar (.inr (V_a.query r i, k))) (t' i) := by
      rw [← hv'_and.2 i]
      linarith
    rw [relHammingDist_eq, Fintype.card_fin] at h2
    have hmul := mul_le_mul_of_nonneg_right h2 hb_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hb_pos.ne'] at hmul
    linarith
  have hsum_bits :
      ∑ i : Q, (if w (V_a.query r i) ≠ u' i then E.relDist * (b : ℝ) / 2 else 0) ≤
        (hammingDist ((alphabetReductionVerifier V_a E).view πstar r) v' : ℝ) := by
    have hhd :
        (∑ i : Q, hammingDist (fun k : Fin b => πstar (.inr (V_a.query r i, k))) (t' i)) ≤
          hammingDist ((alphabetReductionVerifier V_a E).view πstar r) v' := by
      have hsub :
          (univ.biUnion fun i : Q =>
            (univ.filter fun k : Fin b => πstar (.inr (V_a.query r i, k)) ≠ t' i k).image
              fun k => ((i, Sum.inr k) : Q × (Fin a ⊕ Fin b))) ⊆
            univ.filter fun p : Q × (Fin a ⊕ Fin b) =>
              (alphabetReductionVerifier V_a E).view πstar r p ≠ v' p := by
        intro p hp
        simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_filter] at hp ⊢
        obtain ⟨i, k, hk, rfl⟩ := hp
        simpa only [NonAdaptiveVerifier.view_apply, alphabetReductionVerifier] using hk
      calc ∑ i : Q, hammingDist (fun k : Fin b => πstar (.inr (V_a.query r i, k))) (t' i)
          = ∑ i : Q, #((univ.filter fun k : Fin b =>
              πstar (.inr (V_a.query r i, k)) ≠ t' i k).image
              fun k => ((i, Sum.inr k) : Q × (Fin a ⊕ Fin b))) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.card_image_of_injective _ fun k₁ k₂ h =>
                Sum.inr.inj (Prod.mk.inj h).2]
              rfl
        _ = #(univ.biUnion fun i : Q =>
              (univ.filter fun k : Fin b =>
                πstar (.inr (V_a.query r i, k)) ≠ t' i k).image
                fun k => ((i, Sum.inr k) : Q × (Fin a ⊕ Fin b))) := by
              rw [Finset.card_biUnion]
              intro i _ j _ hij
              simp only [Function.onFun, Finset.disjoint_left]
              intro p hp1 hp2
              simp only [mem_image, mem_filter, mem_univ, true_and] at hp1 hp2
              obtain ⟨_, _, rfl⟩ := hp1
              obtain ⟨_, _, h⟩ := hp2
              exact hij (Prod.mk.inj h).1.symm
        _ ≤ hammingDist ((alphabetReductionVerifier V_a E).view πstar r) v' :=
              Finset.card_le_card hsub
    calc ∑ i : Q, (if w (V_a.query r i) ≠ u' i then E.relDist * (b : ℝ) / 2 else 0)
        ≤ ∑ i : Q, (hammingDist (fun k : Fin b => πstar (.inr (V_a.query r i, k))) (t' i) : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            split_ifs with hi
            · exact hblock i hi
            · exact Nat.cast_nonneg _
      _ ≤ (hammingDist ((alphabetReductionVerifier V_a E).view πstar r) v' : ℝ) := by
            exact_mod_cast hhd
  have hlhs_sum :
      ∑ i : Q, (if w (V_a.query r i) ≠ u' i then E.relDist * (b : ℝ) / 2 else 0) =
        (hammingDist (V_a.view w r) u' : ℝ) * (E.relDist * (b : ℝ) / 2) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 2
  rw [hlhs_sum] at hsum_bits
  by_cases hQ : Fintype.card Q = 0
  · have hQ_empty : IsEmpty Q := Fintype.card_eq_zero_iff.mp hQ
    have hview_eq : V_a.view w r = u' := funext fun i => hQ_empty.elim i
    have hzero : relHammingDistSet (V_a.view w r) (V_a.acceptingViews r) = 0 :=
      relHammingDistSet_eq_zero_of_mem (hview_eq ▸ hu'_acc)
    rw [hzero, mul_zero]
    exact relHammingDist_nonneg _ _
  · have hQ_pos : (0 : ℝ) < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hQ)
    have hcard_prod : (Fintype.card (Q × (Fin a ⊕ Fin b)) : ℝ) =
        (Fintype.card Q : ℝ) * ((a : ℝ) + (b : ℝ)) := by
      simp [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    have hstep1 : c * relHammingDist (V_a.view w r) u' ≤
        relHammingDist ((alphabetReductionVerifier V_a E).view πstar r) v' := by
      rw [relHammingDist_eq, relHammingDist_eq, hcard_prod]
      have hdiv := div_le_div_of_nonneg_right hsum_bits (mul_pos hQ_pos hab_pos).le
      refine le_trans ?_ hdiv
      have hEq : c * ((hammingDist (V_a.view w r) u' : ℝ) / (Fintype.card Q : ℝ)) =
          (hammingDist (V_a.view w r) u' : ℝ) * (E.relDist * (b : ℝ) / 2) /
            ((Fintype.card Q : ℝ) * ((a : ℝ) + (b : ℝ))) := by
        simp only [c]
        field_simp [hQ_pos.ne', hab_pos.ne']
      exact le_of_eq hEq
    exact (mul_le_mul_of_nonneg_left (relHammingDistSet_le_of_mem hu'_acc) hc_nonneg).trans hstep1

/-- Binary-alphabet reduction preserves robust-soundness error `s` while scaling robustness by at
least `E.relDist / 4`. -/
theorem alphabetReduction_robustSoundness {R Q Dom : Type} [Fintype R] [Fintype Q] {a b : ℕ}
    (hb : 0 < b) (V_a : NonAdaptiveVerifier R Q Dom (Fin a → Bool)) (E : BinaryECC a b)
    {s ρ : ℝ}
    (hsound : ∀ w : Dom → Fin a → Bool, V_a.HasRobustSoundness w s ρ) :
    ∀ πstar : ((Dom × Fin a) ⊕ (Dom × Fin b)) → Bool,
      (alphabetReductionVerifier V_a E).HasRobustSoundness πstar s ((E.relDist / 4) * ρ) := by
  classical
  intro πstar
  let w : Dom → Fin a → Bool := fun γ => nearestMessage E (fun k => πstar (.inr (γ, k)))
  have hpoint := alphabetReduction_pointwise_robust hb V_a E πstar
  have hscale : E.relDist / 4 ≤ E.relDist * (b : ℝ) / (2 * ((a : ℝ) + (b : ℝ))) := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hab_le : (a : ℝ) + (b : ℝ) ≤ 2 * (b : ℝ) := by
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr E.len_ge
      linarith
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hrel := E.relDist_pos.le
    nlinarith
  have hsub :
      (univ.filter fun r : R =>
        relHammingDistSet ((alphabetReductionVerifier V_a E).view πstar r)
          ((alphabetReductionVerifier V_a E).acceptingViews r) ≤ (E.relDist / 4) * ρ) ⊆
      (univ.filter fun r : R =>
        relHammingDistSet (V_a.view w r) (V_a.acceptingViews r) ≤ ρ) := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    have h1 := hpoint r
    have h2 : (E.relDist / 4) * relHammingDistSet (V_a.view w r) (V_a.acceptingViews r) ≤
        (E.relDist / 4) * ρ := by
      have h3 := mul_le_mul_of_nonneg_right hscale
        (relHammingDistSet_nonneg (V_a.view w r) (V_a.acceptingViews r))
      linarith
    have hpos : (0 : ℝ) < E.relDist / 4 := by linarith [E.relDist_pos]
    exact le_of_mul_le_mul_left h2 hpos
  rw [NonAdaptiveVerifier.hasRobustSoundness_iff, NonAdaptiveVerifier.robustAcceptProb_eq]
  have hs := (V_a.hasRobustSoundness_iff w s ρ).mp (hsound w)
  rw [NonAdaptiveVerifier.robustAcceptProb_eq] at hs
  refine le_trans ?_ hs
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card hsub

/-- Binary-alphabet reduction preserves perfect zero knowledge with the exact same query bound. -/
theorem alphabetReduction_perfectZK {Inst Wit Dom : Type} {Rel : Inst → Wit → Prop}
    {a b : ℕ} (E : BinaryECC a b) {P_a : Inst → Wit → PMF (Dom → Fin a → Bool)}
    {qStar : Inst → ℕ} (hZK : IsPerfectZK Rel P_a qStar) :
    IsPerfectZK Rel (fun x w => alphabetReductionProver E (P_a x w)) qStar := by
  have hLoc : IsLocallyComputable Rel (fun _ => 1) P_a
      (fun x w => alphabetReductionProver E (P_a x w)) :=
    ⟨fun _ => alphabetReductionEval E, fun _ => alphabetReductionEval_isQueryBounded E,
      fun _ _ _ => rfl⟩
  simpa only [Nat.div_one] using locallyComputable_implies_zk hZK hLoc

/-- Unconditional constant-rate, constant-distance `BinaryECC` built from `Cslib.Code.justesen`
over `Cslib.BinaryField (16 * s)` (`s ≥ 1`), with rate `≥ 1/4` and relative distance `≥ 1/128`. -/
noncomputable def justesenBinaryECC (s : ℕ) (hs : 1 ≤ s) :
    BinaryECC (16 * s * 2 ^ (16 * s - 1)) (32 * s * (2 ^ (16 * s) - 1)) := by
  classical
  have hw : 16 * s ≠ 0 := by omega
  let F := BinaryField (16 * s)
  let φ : F ≃+ BitString (16 * s) := BinaryField.equivBits hw
  let K : ℕ := 2 ^ (16 * s - 1)
  have hq : Fintype.card F = 2 ^ (16 * s) := BinaryField.card hw
  have hK_le : K ≤ Fintype.card F - 1 := by
    have hpow : 2 ^ (16 * s) = 2 * 2 ^ (16 * s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpos : 1 ≤ 2 ^ (16 * s - 1) := Nat.one_le_two_pow
    omega
  let eMsg : (Fin (16 * s * K) → Bool) ≃ (Fin K → F) :=
    (Equiv.arrowCongr (finProdFinEquiv.symm.trans (Equiv.prodComm _ _)) (Equiv.refl Bool)).trans
      ((Equiv.curry (Fin K) (Fin (16 * s)) Bool).trans
        (Equiv.piCongrRight fun _ => φ.toEquiv.symm))
  have hcard_out : Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) =
      32 * s * (2 ^ (16 * s) - 1) := by
    rw [Fintype.card_prod, Fintype.card_units, hq, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  let eOut : Fˣ × (Fin 2 × Fin (16 * s)) ≃ Fin (32 * s * (2 ^ (16 * s) - 1)) :=
    Fintype.equivFinOfCardEq hcard_out
  let rsEval : (Fin (16 * s * K) → Bool) → (Fˣ → F) := fun m u =>
    ∑ j : Fin K, eMsg m j * (u : F) ^ (j : ℕ)
  have hdeg_poly : ∀ v : Fin K → F,
      (∑ j : Fin K, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)).degree < (K : WithBot ℕ) := by
    intro v
    have hKpos : 1 ≤ K := Nat.one_le_two_pow
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sup_le fun j _ => ?_)
      (WithBot.coe_lt_coe.mpr (by omega : K - 1 < K))
    calc (Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)).degree
        ≤ (Polynomial.C (v j)).degree + (Polynomial.X ^ (j : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (j : ℕ) := by
          gcongr
          · exact Polynomial.degree_C_le
          · exact Polynomial.degree_X_pow_le _
      _ ≤ ((K - 1 : ℕ) : WithBot ℕ) := by
          rw [zero_add]
          exact WithBot.coe_le_coe.mpr (Nat.le_sub_one_of_lt j.isLt)
  have heval_poly : ∀ (v : Fin K → F) (u : Fˣ),
      Polynomial.eval (u : F) (∑ j : Fin K, Polynomial.C (v j) * Polynomial.X ^ (j : ℕ)) =
        ∑ j : Fin K, v j * (u : F) ^ (j : ℕ) := by
    intro v u
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.coe_evalRingHom]
  have hrs_mem : ∀ m, rsEval m ∈ reedSolomon (fun u : Fˣ => (u : F)) K := by
    intro m
    rw [mem_reedSolomon]
    refine ⟨∑ j : Fin K, Polynomial.C (eMsg m j) * Polynomial.X ^ (j : ℕ), hdeg_poly _, ?_⟩
    funext u
    exact heval_poly (eMsg m) u
  have hrs_inj : Function.Injective rsEval := by
    intro m₁ m₂ h
    let p₁ : Polynomial F := ∑ j : Fin K, Polynomial.C (eMsg m₁ j) * Polynomial.X ^ (j : ℕ)
    let p₂ : Polynomial F := ∑ j : Fin K, Polynomial.C (eMsg m₂ j) * Polynomial.X ^ (j : ℕ)
    have hsub_zero : p₁ - p₂ = 0 := by
      by_contra hne
      have hroots : ∀ u : Fˣ, (p₁ - p₂).IsRoot (u : F) := by
        intro u
        rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
        have hu := congrFun h u
        rw [heval_poly (eMsg m₁) u, heval_poly (eMsg m₂) u]
        exact hu
      have hcard_roots : Fintype.card Fˣ ≤ (p₁ - p₂).roots.card := by
        have hsub : (univ.image (fun u : Fˣ => (u : F))).val ⊆ (p₁ - p₂).roots := by
          intro x hx
          simp only [Finset.mem_val, Finset.mem_image, mem_univ, true_and] at hx
          obtain ⟨u, rfl⟩ := hx
          exact (Polynomial.mem_roots hne).mpr (hroots u)
        calc Fintype.card Fˣ
            = (univ.image (fun u : Fˣ => (u : F))).card := by
                rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ]
          _ = (univ.image (fun u : Fˣ => (u : F))).val.card := rfl
          _ ≤ (p₁ - p₂).roots.card := Multiset.card_le_card (Multiset.le_iff_subset (by
                exact (univ.image _).nodup) |>.mpr hsub)
      have hle_deg : (p₁ - p₂).roots.card ≤ (p₁ - p₂).natDegree := Polynomial.card_roots' _
      have hdeg_sub : ((p₁ - p₂).natDegree : WithBot ℕ) < K := by
        rw [← Polynomial.degree_eq_natDegree hne]
        exact (Polynomial.degree_sub_le p₁ p₂).trans_lt
          (max_lt (hdeg_poly (eMsg m₁)) (hdeg_poly (eMsg m₂)))
      have hnat : (p₁ - p₂).natDegree < K := by exact_mod_cast hdeg_sub
      rw [Fintype.card_units] at hcard_roots
      omega
    have hp_eq : p₁ = p₂ := sub_eq_zero.mp hsub_zero
    apply eMsg.injective
    funext j
    have hcoeff := congrArg (fun p : Polynomial F => p.coeff j) hp_eq
    have hsum_coeff : ∀ v : Fin K → F,
        (∑ x : Fin K, Polynomial.C (v x) * Polynomial.X ^ (x : ℕ)).coeff j = v j := by
      intro v
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        exact ite_eq_right (fun h => hxj (Fin.ext h.symm))
      · intro h
        exact absurd (mem_univ j) h
    simpa only [p₁, p₂, hsum_coeff] using hcoeff
  refine
    { encode := fun m i => justesen φ (rsEval m) (eOut.symm i)
      relDist := 1 / 128
      relDist_pos := by norm_num
      relDist_le_one := by norm_num
      dist_le := fun m₁ m₂ hne => ?_
      len_ge := ?_ }
  · have hjm₁ : justesen φ (rsEval m₁) ∈ justesenCode φ K := ⟨rsEval m₁, hrs_mem m₁, rfl⟩
    have hjm₂ : justesen φ (rsEval m₂) ∈ justesenCode φ K := ⟨rsEval m₂, hrs_mem m₂, rfl⟩
    have hjne : justesen φ (rsEval m₁) ≠ justesen φ (rsEval m₂) := fun h =>
      hne (hrs_inj (justesen_injective φ h))
    have hmin := card_le_mul_minDist_justesenCode hs φ
    have hdist_enat : minDist (justesenCode φ K) ≤
        hammingDist (justesen φ (rsEval m₁)) (justesen φ (rsEval m₂)) :=
      minDist_le_hammingDist hjm₁ hjm₂ hjne
    have hbound : Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) ≤
        128 * hammingDist (justesen φ (rsEval m₁)) (justesen φ (rsEval m₂)) := by
      have h1 : (Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) : ℕ∞) ≤
          128 * (hammingDist (justesen φ (rsEval m₁)) (justesen φ (rsEval m₂)) : ℕ∞) :=
        hmin.trans (by gcongr)
      exact_mod_cast h1
    have hhd_eq :
        hammingDist (fun i => justesen φ (rsEval m₁) (eOut.symm i))
          (fun i => justesen φ (rsEval m₂) (eOut.symm i)) =
          hammingDist (justesen φ (rsEval m₁)) (justesen φ (rsEval m₂)) := by
      simp only [hammingDist]
      exact Finset.card_bij (fun i _ => eOut.symm i)
        (fun i hi => by simpa using hi)
        (fun i₁ _ i₂ _ h => eOut.symm.injective h)
        (fun y hy => ⟨eOut y, by simpa using hy, by simp⟩)
    rw [relHammingDist_eq, hhd_eq, Fintype.card_fin, ← hcard_out]
    have hpos : (0 : ℝ) < Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) := by
      rw [hcard_out]
      have h2 : 2 ≤ 2 ^ (16 * s) :=
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (16 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos_nat : 0 < 32 * s * (2 ^ (16 * s) - 1) :=
        Nat.mul_pos (by omega) (by omega)
      exact Nat.cast_pos.mpr hpos_nat
    rw [div_le_div_iff₀ (by norm_num) hpos, one_mul]
    exact_mod_cast (hbound.trans_eq (mul_comm _ _))
  · have hpow : 2 ^ (16 * s) = 2 * 2 ^ (16 * s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hge2 : 2 ≤ 2 ^ (16 * s - 1) :=
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (16 * s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 2 ^ (16 * s - 1) ≤ 2 * (2 ^ (16 * s) - 1) := by omega
    calc 16 * s * 2 ^ (16 * s - 1)
        ≤ 16 * s * (2 * (2 ^ (16 * s) - 1)) := Nat.mul_le_mul_left _ hmul
      _ = 32 * s * (2 ^ (16 * s) - 1) := by ring

end AlphabetReduction

end CslibFrontier.PCP

end
