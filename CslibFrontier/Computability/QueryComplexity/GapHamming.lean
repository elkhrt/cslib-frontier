module

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.Minimax.LeCam
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Query Complexity Lower Bound for Gap-Hamming

This module formalizes the adaptive query complexity model and an unconditional linear lower
bound for the Gap-Hamming inner-product promise problem over `{-1, +1}^ℓ × {-1, +1}^ℓ`.

## Main definitions

* `CslibFrontier.Computability.QueryComplexity.SignElem`, `SignVec`, `signInnerProd`: the sign
  alphabet `{-1, +1}`, length-`ℓ` sign vectors, and their real inner product `⟨x, y⟩`.
* `CslibFrontier.Computability.QueryComplexity.IsGapHammingYes`, `IsGapHammingNo`: the `±√ℓ`
  inner-product promise regions.
* `CslibFrontier.Computability.QueryComplexity.GapHammingTree`: deterministic adaptive decision
  trees querying individual coordinates of `x` or `y`, with evaluation (`eval`), pathwise query
  count (`accesses`), worst-case depth (`depth`), hard-budget truncation (`truncate`), and
  two-party communication simulation (`toProtocol`).
* `CslibFrontier.Computability.QueryComplexity.SolvesQueryGapHamming`: randomized adaptive query
  algorithms succeeding with probability at least `2/3` on every promise instance.

## Main results

* `CslibFrontier.Computability.QueryComplexity.GapHammingTree.run_toProtocol` and
  `depth_toProtocol`: exact semantic and depth preservation of the communication simulation.
* `CslibFrontier.Computability.QueryComplexity.query_gap_hamming_lower_bound`: there exists a
  universal constant `δ ∈ (0, 1)` (`gapHammingDelta = 1 / 200000`) such that for every `ℓ : ℕ`,
  every randomized adaptive query algorithm solving the Gap-Hamming promise problem with error at
  most `1/3` makes at least `δ ℓ` expected coordinate accesses on some input pair `(x, y)`.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal unitInterval

/-! ## Sign vectors and the Gap-Hamming promise -/

/-- Element of the sign alphabet `{-1, +1} ⊆ ℤ`. -/
abbrev SignElem : Type :=
  { v : ℤ // v = -1 ∨ v = 1 }

/-- `-1` in `SignElem`. -/
def negSign : SignElem := ⟨-1, Or.inl rfl⟩

/-- `+1` in `SignElem`. -/
def posSign : SignElem := ⟨1, Or.inr rfl⟩

/-- Underlying integer value of `negSign`. -/
@[simp]
theorem val_negSign : (negSign : ℤ) = -1 := by rfl

/-- Underlying integer value of `posSign`. -/
@[simp]
theorem val_posSign : (posSign : ℤ) = 1 := by rfl

instance : Fintype SignElem where
  elems := {negSign, posSign}
  complete x := by
    rcases x with ⟨v, rfl | rfl⟩ <;> simp [negSign, posSign]

/-- Equivalence between `Bool` and `SignElem = {-1, +1}`. -/
def boolEquivSignElem : Bool ≃ SignElem where
  toFun b := if b then posSign else negSign
  invFun s := decide (s.1 = 1)
  left_inv b := by cases b <;> rfl
  right_inv s := by
    rcases s with ⟨v, rfl | rfl⟩ <;> rfl

/-- Vector in `{-1, +1}^ℓ`. -/
abbrev SignVec (ℓ : ℕ) : Type :=
  Fin ℓ → SignElem

/-- Real inner product `⟨x, y⟩ = ∑_{j=1}^ℓ x_j y_j` of two sign vectors. -/
def signInnerProd {ℓ : ℕ} (x y : SignVec ℓ) : ℝ :=
  ∑ j : Fin ℓ, ((x j : ℤ) * (y j : ℤ) : ℝ)

/-- Sum representation of `signInnerProd`. -/
theorem signInnerProd_eq_sum {ℓ : ℕ} (x y : SignVec ℓ) :
    signInnerProd x y = ∑ j : Fin ℓ, ((x j : ℤ) * (y j : ℤ) : ℝ) := by rfl

/-- Every coordinate product `(x j) * (y j)` has absolute value `1`, so `|⟨x, y⟩| ≤ ℓ`. -/
theorem abs_signInnerProd_le {ℓ : ℕ} (x y : SignVec ℓ) :
    |signInnerProd x y| ≤ ℓ := by
  calc |signInnerProd x y|
      ≤ ∑ j : Fin ℓ, |((x j : ℤ) * (y j : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _j : Fin ℓ, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases (x j).2 with hx | hx <;> rcases (y j).2 with hy | hy <;>
          simp [hx, hy]
    _ = ℓ := by simp

/-- Positive promise `⟨x, y⟩ ≥ √ℓ` of the Gap-Hamming problem. -/
def IsGapHammingYes {ℓ : ℕ} (x y : SignVec ℓ) : Prop :=
  Real.sqrt ℓ ≤ signInnerProd x y

/-- Characterization of `IsGapHammingYes`. -/
theorem isGapHammingYes_iff {ℓ : ℕ} {x y : SignVec ℓ} :
    IsGapHammingYes x y ↔ Real.sqrt ℓ ≤ signInnerProd x y := by rfl

/-- Negative promise `⟨x, y⟩ ≤ -√ℓ` of the Gap-Hamming problem. -/
def IsGapHammingNo {ℓ : ℕ} (x y : SignVec ℓ) : Prop :=
  signInnerProd x y ≤ -Real.sqrt ℓ

/-- Characterization of `IsGapHammingNo`. -/
theorem isGapHammingNo_iff {ℓ : ℕ} {x y : SignVec ℓ} :
    IsGapHammingNo x y ↔ signInnerProd x y ≤ -Real.sqrt ℓ := by rfl

/-! ## Adaptive coordinate-query trees -/

/-- Deterministic adaptive decision tree accessing one coordinate of `x` or `y` per internal
node. -/
inductive GapHammingTree (ℓ : ℕ) : Type
  /-- Output `true` (`⟨x, y⟩ ≥ √ℓ`) or `false` (`⟨x, y⟩ ≤ -√ℓ`). -/
  | leaf (ans : Bool) : GapHammingTree ℓ
  /-- Query `x_j ∈ {-1, +1}` and branch on `-1` vs `+1`. -/
  | queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) : GapHammingTree ℓ
  /-- Query `y_j ∈ {-1, +1}` and branch on `-1` vs `+1`. -/
  | queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) : GapHammingTree ℓ
  deriving DecidableEq

namespace GapHammingTree

variable {ℓ : ℕ}

instance : MeasurableSpace (GapHammingTree ℓ) := ⊤
instance : MeasurableSingletonClass (GapHammingTree ℓ) := ⟨fun _ ↦ trivial⟩

/-- Boolean output of `t` on input `(x, y) ∈ {-1, +1}^ℓ × {-1, +1}^ℓ`. -/
def eval : GapHammingTree ℓ → SignVec ℓ → SignVec ℓ → Bool
  | .leaf ans, _, _ => ans
  | .queryX j onNeg onPos, x, y =>
      if (x j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y
  | .queryY j onNeg onPos, x, y =>
      if (y j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y

@[simp]
theorem eval_leaf (ans : Bool) (x y : SignVec ℓ) :
    (leaf ans).eval x y = ans := by rfl

@[simp]
theorem eval_queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryX j onNeg onPos).eval x y =
      if (x j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y := by rfl

@[simp]
theorem eval_queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryY j onNeg onPos).eval x y =
      if (y j : ℤ) = 1 then onPos.eval x y else onNeg.eval x y := by rfl

/-- Exact number of coordinate accesses made by `t` on `(x, y)`. -/
def accesses : GapHammingTree ℓ → SignVec ℓ → SignVec ℓ → ℕ
  | .leaf _, _, _ => 0
  | .queryX j onNeg onPos, x, y =>
      1 + if (x j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y
  | .queryY j onNeg onPos, x, y =>
      1 + if (y j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y

@[simp]
theorem accesses_leaf (ans : Bool) (x y : SignVec ℓ) :
    (leaf ans).accesses x y = 0 := by rfl

@[simp]
theorem accesses_queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryX j onNeg onPos).accesses x y =
      1 + if (x j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y := by rfl

@[simp]
theorem accesses_queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) (x y : SignVec ℓ) :
    (queryY j onNeg onPos).accesses x y =
      1 + if (y j : ℤ) = 1 then onPos.accesses x y else onNeg.accesses x y := by rfl

/-- Worst-case query depth of `t`. -/
def depth : GapHammingTree ℓ → ℕ
  | .leaf _ => 0
  | .queryX _ onNeg onPos => 1 + max onNeg.depth onPos.depth
  | .queryY _ onNeg onPos => 1 + max onNeg.depth onPos.depth

@[simp]
theorem depth_leaf (ans : Bool) : (leaf (ℓ := ℓ) ans).depth = 0 := by rfl

@[simp]
theorem depth_queryX (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) :
    (queryX j onNeg onPos).depth = 1 + max onNeg.depth onPos.depth := by rfl

@[simp]
theorem depth_queryY (j : Fin ℓ) (onNeg onPos : GapHammingTree ℓ) :
    (queryY j onNeg onPos).depth = 1 + max onNeg.depth onPos.depth := by rfl

/-- Pathwise accesses never exceed worst-case `depth`. -/
theorem accesses_le_depth (t : GapHammingTree ℓ) (x y : SignVec ℓ) :
    t.accesses x y ≤ t.depth := by
  induction t with
  | leaf _ => simp [accesses, depth]
  | queryX j onNeg onPos ihN ihP =>
      simp only [accesses, depth]
      split_ifs
      · exact Nat.add_le_add_left (ihP.trans (le_max_right _ _)) 1
      · exact Nat.add_le_add_left (ihN.trans (le_max_left _ _)) 1
  | queryY j onNeg onPos ihN ihP =>
      simp only [accesses, depth]
      split_ifs
      · exact Nat.add_le_add_left (ihP.trans (le_max_right _ _)) 1
      · exact Nat.add_le_add_left (ihN.trans (le_max_left _ _)) 1

/-- Transform a deterministic query tree into a two-party communication protocol
(`Cslib.Communication.Protocol`) where Alice sends `x_j` on `queryX j` and Bob sends `y_j` on
`queryY j`. -/
def toProtocol :
    GapHammingTree ℓ → Cslib.Communication.Protocol (SignVec ℓ) (SignVec ℓ) Bool
  | .leaf ans => .output ans
  | .queryX j onNeg onPos =>
      .alice (fun x ↦ decide ((x j : ℤ) = 1)) onNeg.toProtocol onPos.toProtocol
  | .queryY j onNeg onPos =>
      .bob (fun y ↦ decide ((y j : ℤ) = 1)) onNeg.toProtocol onPos.toProtocol

/-- The simulated communication protocol computes the exact same boolean output as `t.eval`. -/
@[simp]
theorem run_toProtocol (t : GapHammingTree ℓ) (x y : SignVec ℓ) :
    t.toProtocol.run x y = t.eval x y := by
  induction t with
  | leaf ans => simp [toProtocol]
  | queryX j onNeg onPos ihN ihP =>
      simp only [toProtocol, Cslib.Communication.Protocol.run_alice, eval_queryX]
      by_cases h : (x j : ℤ) = 1 <;> simp [h, ihN, ihP]
  | queryY j onNeg onPos ihN ihP =>
      simp only [toProtocol, Cslib.Communication.Protocol.run_bob, eval_queryY]
      by_cases h : (y j : ℤ) = 1 <;> simp [h, ihN, ihP]

/-- Communication depth of `t.toProtocol` equals query depth `t.depth`. -/
@[simp]
theorem depth_toProtocol (t : GapHammingTree ℓ) :
    t.toProtocol.depth = t.depth := by
  induction t with
  | leaf _ => simp [toProtocol]
  | queryX _ onNeg onPos ihN ihP =>
      simp [toProtocol, Cslib.Communication.Protocol.depth_alice, ihN, ihP, Nat.add_comm]
  | queryY _ onNeg onPos ihN ihP =>
      simp [toProtocol, Cslib.Communication.Protocol.depth_bob, ihN, ihP, Nat.add_comm]

/-- Truncate a `GapHammingTree` to hard query budget `K`, outputting `false` if `K` is exceeded. -/
def truncate : ℕ → GapHammingTree ℓ → GapHammingTree ℓ
  | _, .leaf ans => .leaf ans
  | 0, .queryX _ _ _ => .leaf false
  | 0, .queryY _ _ _ => .leaf false
  | K + 1, .queryX j onNeg onPos => .queryX j (onNeg.truncate K) (onPos.truncate K)
  | K + 1, .queryY j onNeg onPos => .queryY j (onNeg.truncate K) (onPos.truncate K)

/-- `t.truncate K` has worst-case query depth at most `K`. -/
theorem depth_truncate_le :
    ∀ (K : ℕ) (t : GapHammingTree ℓ), (t.truncate K).depth ≤ K
  | _, .leaf _ => by simp [truncate]
  | 0, .queryX _ _ _ => by simp [truncate]
  | 0, .queryY _ _ _ => by simp [truncate]
  | K + 1, .queryX _ onNeg onPos => by
      simp only [truncate, depth_queryX, Nat.add_comm 1]
      exact Nat.add_le_add_right (max_le (depth_truncate_le K onNeg) (depth_truncate_le K onPos)) 1
  | K + 1, .queryY _ onNeg onPos => by
      simp only [truncate, depth_queryY, Nat.add_comm 1]
      exact Nat.add_le_add_right (max_le (depth_truncate_le K onNeg) (depth_truncate_le K onPos)) 1

/-- Any `GapHammingTree` of depth `0` evaluates to the same answer on all inputs. -/
theorem eval_eq_of_depth_eq_zero {t : GapHammingTree ℓ}
    (ht : t.depth = 0) (x₁ y₁ x₂ y₂ : SignVec ℓ) :
    t.eval x₁ y₁ = t.eval x₂ y₂ := by
  cases t with
  | leaf _ => simp
  | queryX _ _ _ => simp at ht
  | queryY _ _ _ => simp at ht

/-- `t.truncate K` agrees with `t` on `(x, y)` whenever `t.accesses x y ≤ K`. -/
theorem eval_truncate_of_accesses_le :
    ∀ {K : ℕ} {t : GapHammingTree ℓ} {x y : SignVec ℓ},
      t.accesses x y ≤ K → (t.truncate K).eval x y = t.eval x y
  | _, .leaf _, _, _, _ => by simp [truncate]
  | 0, .queryX _ _ _, _, _, h => by simp at h
  | 0, .queryY _ _ _, _, _, h => by simp at h
  | K + 1, .queryX j onNeg onPos, x, y, h => by
      simp only [truncate, eval_queryX, accesses_queryX] at h ⊢
      split_ifs at h ⊢
      · exact eval_truncate_of_accesses_le (by omega)
      · exact eval_truncate_of_accesses_le (by omega)
  | K + 1, .queryY j onNeg onPos, x, y, h => by
      simp only [truncate, eval_queryY, accesses_queryY] at h ⊢
      split_ifs at h ⊢
      · exact eval_truncate_of_accesses_le (by omega)
      · exact eval_truncate_of_accesses_le (by omega)

end GapHammingTree

/-- A randomized query algorithm `(P, S)` solves the Gap-Hamming promise problem on length `ℓ`
with bounded two-sided error `≤ 1/3` if `S` is measurable and outputs `true` with probability
at least `2/3` when `⟨x, y⟩ ≥ √ℓ` and `false` with probability at least `2/3` when
`⟨x, y⟩ ≤ -√ℓ`. -/
structure SolvesQueryGapHamming {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ℓ : ℕ}
    (S : Ω → GapHammingTree ℓ) : Prop where
  /-- Measurability of the randomized query tree selector. -/
  measurable_tree : Measurable S
  /-- Success probability `≥ 2/3` on every positive promise instance `⟨x, y⟩ ≥ √ℓ`. -/
  yes_prob : ∀ x y : SignVec ℓ, IsGapHammingYes x y →
    ENNReal.ofReal (2 / 3) ≤ P {ω | (S ω).eval x y = true}
  /-- Success probability `≥ 2/3` on every negative promise instance `⟨x, y⟩ ≤ -√ℓ`. -/
  no_prob : ∀ x y : SignVec ℓ, IsGapHammingNo x y →
    ENNReal.ofReal (2 / 3) ≤ P {ω | (S ω).eval x y = false}

/-! ## Information-theoretic lower bound via Le Cam's method -/

private def signVecOfBool {ℓ : ℕ} (y : Fin ℓ → Bool) : SignVec ℓ :=
  fun j ↦ if y j then posSign else negSign

private def allPosVec (ℓ : ℕ) : SignVec ℓ :=
  fun _ ↦ posSign

private def allNegVec (ℓ : ℕ) : SignVec ℓ :=
  fun _ ↦ negSign

private inductive YQueryTree (ℓ : ℕ) : Type
  | leaf (ans : Bool) : YQueryTree ℓ
  | query (j : Fin ℓ) (onF onT : YQueryTree ℓ) : YQueryTree ℓ

private def YQueryTree.eval {ℓ : ℕ} : YQueryTree ℓ → (Fin ℓ → Bool) → Bool
  | .leaf ans, _ => ans
  | .query j onF onT, y => if y j then onT.eval y else onF.eval y

private def YQueryTree.depth {ℓ : ℕ} : YQueryTree ℓ → ℕ
  | .leaf _ => 0
  | .query _ onF onT => 1 + max onF.depth onT.depth

private def restrictToAllPos {ℓ : ℕ} : GapHammingTree ℓ → YQueryTree ℓ
  | .leaf ans => .leaf ans
  | .queryX _ _ onPos => restrictToAllPos onPos
  | .queryY j onNeg onPos => .query j (restrictToAllPos onNeg) (restrictToAllPos onPos)

private theorem eval_restrictToAllPos {ℓ : ℕ} (t : GapHammingTree ℓ) (y : Fin ℓ → Bool) :
    (restrictToAllPos t).eval y = t.eval (allPosVec ℓ) (signVecOfBool y) := by
  induction t with
  | leaf _ => simp [restrictToAllPos, YQueryTree.eval]
  | queryX j onNeg onPos _ ihP =>
      simp [restrictToAllPos, allPosVec, ihP]
  | queryY j onNeg onPos ihN ihP =>
      simp only [restrictToAllPos, YQueryTree.eval, GapHammingTree.eval_queryY]
      cases h : y j <;> simp [signVecOfBool, h, ihN, ihP]

private theorem depth_restrictToAllPos_le {ℓ : ℕ} (t : GapHammingTree ℓ) :
    (restrictToAllPos t).depth ≤ t.depth := by
  induction t with
  | leaf _ => simp [restrictToAllPos, YQueryTree.depth]
  | queryX _ onNeg onPos _ ihP =>
      simp only [restrictToAllPos, GapHammingTree.depth_queryX]
      exact ihP.trans ((le_max_right onNeg.depth onPos.depth).trans (Nat.le_add_left _ 1))
  | queryY _ onNeg onPos ihN ihP =>
      simp only [restrictToAllPos, YQueryTree.depth, GapHammingTree.depth_queryY]
      exact Nat.add_le_add_left (max_le_max ihN ihP) 1

private def simCoins : {ℓ K : ℕ} → (Fin ℓ → Option Bool) → YQueryTree ℓ → (Fin K → Bool) → Bool
  | _, 0, _, _, _ => false
  | _, _ + 1, _, .leaf ans, _ => ans
  | _, _ + 1, seen, .query j onF onT, c =>
      match seen j with
      | some b =>
          simCoins seen (if b then onT else onF) (Fin.tail c)
      | none =>
          if c 0 then
            simCoins (Function.update seen j (some true)) onT (Fin.tail c)
          else
            simCoins (Function.update seen j (some false)) onF (Fin.tail c)

private noncomputable def condBoolPi {ℓ : ℕ} (q : PMF Bool) (seen : Fin ℓ → Option Bool) :
    PMF (Fin ℓ → Bool) :=
  Cslib.Probability.PMF.pi fun i ↦
    match seen i with
    | some b => PMF.pure b
    | none => q

private theorem map_tail_iid (q : PMF Bool) (K : ℕ) {α : Type*} (f : (Fin K → Bool) → α) :
    (Cslib.Probability.PMF.iid q (K + 1)).map (fun c : Fin (K + 1) → Bool ↦ f (Fin.tail c)) =
      (Cslib.Probability.PMF.iid q K).map f := by
  change (q.bind fun a ↦ (Cslib.Probability.PMF.iid q K).map
    (Fin.cons (α := fun _ ↦ Bool) a)).map
    (fun c : Fin (K + 1) → Bool ↦ f (Fin.tail c)) = _
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Fin.tail_cons, PMF.bind_const]

private theorem map_eval_condBoolPi_eq_iid :
    ∀ {ℓ K : ℕ} (q : PMF Bool) (seen : Fin ℓ → Option Bool) (t : YQueryTree ℓ),
      t.depth ≤ K →
      (condBoolPi q seen).map t.eval =
        (Cslib.Probability.PMF.iid q (K + 1)).map (simCoins (K := K + 1) seen t)
  | _, 0, q, seen, .leaf ans, _ => by
      change (condBoolPi q seen).map (Function.const _ ans) =
        (Cslib.Probability.PMF.iid q 1).map (Function.const _ ans)
      rw [PMF.map_const, PMF.map_const]
  | _, 0, _, _, .query _ _ _, h => by
      simp [YQueryTree.depth] at h
  | _, K + 1, q, seen, .leaf ans, _ => by
      change (condBoolPi q seen).map (Function.const _ ans) =
        (Cslib.Probability.PMF.iid q (K + 2)).map (Function.const _ ans)
      rw [PMF.map_const, PMF.map_const]
  | _, K + 1, q, seen, .query j onF onT, hdepth => by
      have hF : onF.depth ≤ K := by
        simp only [YQueryTree.depth] at hdepth; omega
      have hT : onT.depth ≤ K := by
        simp only [YQueryTree.depth] at hdepth; omega
      cases hseen : seen j with
      | some b =>
          have hbranch : ∀ y ∈ (condBoolPi q seen).support,
              (YQueryTree.query j onF onT).eval y = (if b then onT else onF).eval y := by
            intro y hy
            have hj := (Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j
            simp only [hseen, PMF.mem_support_pure_iff] at hj
            cases b <;> simp [YQueryTree.eval, hj]
          have hmap_eq : (condBoolPi q seen).map (YQueryTree.query j onF onT).eval =
              (condBoolPi q seen).map (if b then onT else onF).eval :=
            Cslib.Probability.PMF.map_congr_on_support _ _ _ hbranch
          have hih := map_eval_condBoolPi_eq_iid q seen (if b then onT else onF)
            (by cases b <;> assumption)
          rw [hmap_eq, hih]
          have hsim : simCoins (K := K + 2) seen (.query j onF onT) =
              fun c ↦ simCoins (K := K + 1) seen (if b then onT else onF) (Fin.tail c) := by
            ext c
            simp [simCoins, hseen]
          rw [hsim, map_tail_iid]
      | none =>
          let fam : Fin _ → PMF Bool := fun i ↦
            match seen i with
            | some b => PMF.pure b
            | none => q
          have hfam_j : fam j = q := by simp [fam, hseen]
          have hupd (b : Bool) :
              Cslib.Probability.PMF.pi (Function.update fam j (PMF.pure b)) =
                condBoolPi q (Function.update seen j (some b)) := by
            congr 1
            ext i
            by_cases hij : i = j
            · subst hij; simp
            · simp [fam, hij]
          have hsplit : (condBoolPi q seen).map (YQueryTree.query j onF onT).eval =
              q.bind fun b ↦
                (condBoolPi q (Function.update seen j (some b))).map
                  (if b then onT.eval else onF.eval) := by
            change (Cslib.Probability.PMF.pi fam).map _ = _
            rw [← Cslib.Probability.PMF.pi_bind_update fam j, hfam_j, PMF.map_bind]
            refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ ↦ ?_
            rw [hupd b]
            refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy ↦ ?_
            have hj := (Cslib.Probability.PMF.mem_support_pi_iff _ y).mp hy j
            simp only [Function.update_self, PMF.mem_support_pure_iff] at hj
            cases b <;> simp [YQueryTree.eval, hj]
          rw [hsplit]
          have hihT := map_eval_condBoolPi_eq_iid q (Function.update seen j (some true)) onT hT
          have hihF := map_eval_condBoolPi_eq_iid q (Function.update seen j (some false)) onF hF
          have hrhs : (Cslib.Probability.PMF.iid q (K + 2)).map
              (simCoins (K := K + 2) seen (.query j onF onT)) =
              q.bind fun b ↦
                if b then
                  (Cslib.Probability.PMF.iid q (K + 1)).map
                    (simCoins (K := K + 1) (Function.update seen j (some true)) onT)
                else
                  (Cslib.Probability.PMF.iid q (K + 1)).map
                    (simCoins (K := K + 1) (Function.update seen j (some false)) onF) := by
            change ((q.bind fun b ↦ (Cslib.Probability.PMF.iid q (K + 1)).map (Fin.cons b)).map
              (simCoins (K := K + 2) seen (.query j onF onT))) = _
            rw [PMF.map_bind]
            refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ ↦ ?_
            rw [PMF.map_comp]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              congr 1
              ext c
              simp [simCoins, hseen]
            · simp only [↓reduceIte]
              congr 1
              ext c
              simp [simCoins, hseen]
          rw [hrhs]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun b _ ↦ ?_
          cases b
          · simpa using hihF
          · simpa using hihT

private theorem centered_sq_sum_iid_coin_le {ℓ : ℕ} {η : ℝ}
    (p : I) (hp : (p : ℝ) = 1 / 2 + η) :
    ∑ y : Fin ℓ → Bool,
        (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin p) ℓ y).toReal *
          (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 ≤ (ℓ : ℝ) := by
  let q := Cslib.Probability.PMF.coin p
  let Z : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) - 2 * η
  have hmean_Z : ∑ b : Bool, (q b).toReal * Z b = 0 := by
    rw [Fintype.sum_bool]
    simp only [q, Z, Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, hp]
    ring
  have hvar_Z : ∑ b : Bool, (q b).toReal * (Z b) ^ 2 ≤ 1 := by
    rw [Fintype.sum_bool]
    simp only [q, Z, Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, hp]
    have hsq : 0 ≤ η ^ 2 := sq_nonneg η
    nlinarith
  have hsum_Z (y : Fin ℓ → Bool) :
      signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ) = ∑ j : Fin ℓ, Z (y j) := by
    rw [signInnerProd_eq_sum]
    have h1 : (∑ j : Fin ℓ,
        (((allPosVec ℓ j : ℤ) * (signVecOfBool y j : ℤ) : ℤ) : ℝ)) =
        ∑ j : Fin ℓ, if y j then (1 : ℝ) else -1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [allPosVec, signVecOfBool]
      cases y j <;> simp
    simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast at h1
    rw [h1]
    ring
  simp_rw [hsum_Z, Cslib.Probability.PMF.iid_eq_pi]
  let fam : Fin ℓ → PMF Bool := fun _ ↦ q
  have hexpand :
      (∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (∑ j : Fin ℓ, Z (y j)) ^ 2) =
        ∑ j : Fin ℓ, ∑ k : Fin ℓ,
          ∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k)) := by
    have hsq_sum (y : Fin ℓ → Bool) :
        (∑ j : Fin ℓ, Z (y j)) ^ 2 = ∑ j : Fin ℓ, ∑ k : Fin ℓ, Z (y j) * Z (y k) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
    simp_rw [hsq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexpand]
  have hpair (j k : Fin ℓ) :
      (∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k))) ≤
        if j = k then 1 else 0 := by
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, ← sq]
      rw [Cslib.Probability.PMF.sum_pi_mul_eval fam j (fun b ↦ (Z b) ^ 2)]
      exact hvar_Z
    · simp only [hjk, ↓reduceIte]
      have h0 : ∑ y : Fin ℓ → Bool,
          (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k)) = 0 := by
        have hbind := Cslib.Probability.PMF.pi_bind_update fam j
        have hrew : ∀ y, (Cslib.Probability.PMF.pi fam y).toReal =
            ∑ b : Bool, (q b).toReal *
              (Cslib.Probability.PMF.pi (Function.update fam j (PMF.pure b)) y).toReal := by
          intro y
          rw [← hbind, PMF.bind_apply, tsum_fintype,
            ENNReal.toReal_sum fun b _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
              (PMF.apply_ne_top _ _)]
          exact Finset.sum_congr rfl fun b _ ↦ ENNReal.toReal_mul
        simp_rw [hrew, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm_b (b : Bool) :
            (∑ x : Fin ℓ → Bool,
              (q b).toReal *
                (Cslib.Probability.PMF.pi (Function.update fam j (PMF.pure b)) x).toReal *
                  (Z (x j) * Z (x k))) =
              (q b).toReal * Z b * (∑ c : Bool, (q c).toReal * Z c) := by
          let fam' := Function.update fam j (PMF.pure b)
          have hxj (x : Fin ℓ → Bool) :
              (Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k)) =
                (Cslib.Probability.PMF.pi fam' x).toReal * (Z b * Z (x k)) := by
            by_cases hx : x ∈ (Cslib.Probability.PMF.pi fam').support
            · have hj_eq := (Cslib.Probability.PMF.mem_support_pi_iff fam' x).mp hx j
              simp only [fam', Function.update_self, PMF.mem_support_pure_iff] at hj_eq
              rw [hj_eq]
            · have hzero : Cslib.Probability.PMF.pi fam' x = 0 :=
                (PMF.apply_eq_zero_iff _ _).mpr hx
              simp [hzero]
          have h1 : (∑ x : Fin ℓ → Bool,
              (q b).toReal * (Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k))) =
              (q b).toReal * Z b *
                ∑ x : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam' x).toReal * Z (x k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            calc (q b).toReal * (Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k))
                = (q b).toReal *
                    ((Cslib.Probability.PMF.pi fam' x).toReal * (Z (x j) * Z (x k))) := by ring
              _ = (q b).toReal *
                    ((Cslib.Probability.PMF.pi fam' x).toReal * (Z b * Z (x k))) := by rw [hxj x]
              _ = (q b).toReal * Z b *
                    ((Cslib.Probability.PMF.pi fam' x).toReal * Z (x k)) := by ring
          rw [h1, Cslib.Probability.PMF.sum_pi_mul_eval fam' k Z]
          have hfk : fam' k = q := by
            dsimp [fam', fam]
            rw [Function.update_of_ne (Ne.symm hjk)]
          rw [hfk]
        simp_rw [hterm_b, hmean_Z, mul_zero, Finset.sum_const_zero]
      exact h0.le
  calc ∑ j : Fin ℓ, ∑ k : Fin ℓ,
          ∑ y : Fin ℓ → Bool, (Cslib.Probability.PMF.pi fam y).toReal * (Z (y j) * Z (y k))
      ≤ ∑ j : Fin ℓ, ∑ k : Fin ℓ, if j = k then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpair j k
    _ = (ℓ : ℝ) := by simp

private theorem prob_not_yes_iid_le {ℓ : ℕ} (hℓ : 324 ≤ ℓ) (pT : I)
    (hpT : (pT : ℝ) = 1 / 2 + 3 / Real.sqrt ℓ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ).toOuterMeasure
      {y | ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)}).toReal ≤ 1 / 25 := by
  classical
  set η : ℝ := 3 / Real.sqrt ℓ
  have hvar := centered_sq_sum_iid_coin_le (ℓ := ℓ) pT hpT
  have h2ηℓ : 2 * η * (ℓ : ℝ) = 6 * Real.sqrt ℓ := by
    dsimp [η]
    have hsq : Real.sqrt ℓ * Real.sqrt ℓ = (ℓ : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg ℓ)
    have hne : Real.sqrt ℓ ≠ 0 := by positivity
    field_simp
    nlinarith
  let μ := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hmarkov : (25 * (ℓ : ℝ)) *
      (∑ y : Fin ℓ → Bool,
        if ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      ∑ y : Fin ℓ → Bool, (μ y).toReal *
        (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)
    · simp only [hy, not_true_eq_false, ↓reduceIte, mul_zero]
      positivity
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      have hy' : ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) := hy
      rw [isGapHammingYes_iff] at hy'
      have hnot : signInnerProd (allPosVec ℓ) (signVecOfBool y) < Real.sqrt ℓ :=
        not_le.mp hy'
      have hdiff : signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ) ≤
          -5 * Real.sqrt ℓ := by linarith
      have hsq : 25 * (ℓ : ℝ) ≤
          (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
        have hsqrt_nn : 0 ≤ 5 * Real.sqrt ℓ := by positivity
        calc 25 * (ℓ : ℝ) = (5 * Real.sqrt ℓ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]; ring
          _ ≤ (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
              rw [sq_le_sq, abs_of_nonneg hsqrt_nn, abs_of_nonpos (by linarith)]
              linarith
      have hμ_nn : 0 ≤ (μ y).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hcomb := hmarkov.trans hvar
  have hdiv : (∑ y : Fin ℓ → Bool,
      if ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      (ℓ : ℝ) / (25 * (ℓ : ℝ)) :=
    (le_div_iff₀' (show (0 : ℝ) < 25 * ℓ by positivity)).mpr hcomb
  have hcancel : (ℓ : ℝ) / (25 * (ℓ : ℝ)) = 1 / 25 := by
    have : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
    field_simp
  refine le_trans (le_of_eq ?_) (hdiv.trans_eq hcancel)
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)
  · simp only [Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
  · simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl

private theorem prob_not_no_iid_le {ℓ : ℕ} (hℓ : 324 ≤ ℓ) (pF : I)
    (hpF : (pF : ℝ) = 1 / 2 - 3 / Real.sqrt ℓ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ).toOuterMeasure
      {y | ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)}).toReal ≤ 1 / 25 := by
  classical
  set η : ℝ := -(3 / Real.sqrt ℓ)
  have hpF' : (pF : ℝ) = 1 / 2 + η := by dsimp [η]; linarith
  have hvar := centered_sq_sum_iid_coin_le (ℓ := ℓ) pF hpF'
  have h2ηℓ : 2 * η * (ℓ : ℝ) = -6 * Real.sqrt ℓ := by
    dsimp [η]
    have hne : Real.sqrt ℓ ≠ 0 := by positivity
    field_simp
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg ℓ)]
  let μ := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hmarkov : (25 * (ℓ : ℝ)) *
      (∑ y : Fin ℓ → Bool,
        if ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      ∑ y : Fin ℓ → Bool, (μ y).toReal *
        (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)
    · simp only [hy, not_true_eq_false, ↓reduceIte, mul_zero]
      positivity
    · simp only [hy, not_false_eq_true, ↓reduceIte]
      have hy' : ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) := hy
      rw [isGapHammingNo_iff] at hy'
      have hnot : -Real.sqrt ℓ < signInnerProd (allPosVec ℓ) (signVecOfBool y) :=
        not_le.mp hy'
      have hdiff : 5 * Real.sqrt ℓ ≤
          signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ) := by linarith
      have hsq : 25 * (ℓ : ℝ) ≤
          (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 := by
        have hsqrt_nn : 0 ≤ 5 * Real.sqrt ℓ := by positivity
        calc 25 * (ℓ : ℝ) = (5 * Real.sqrt ℓ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]; ring
          _ ≤ (signInnerProd (allPosVec ℓ) (signVecOfBool y) - 2 * η * (ℓ : ℝ)) ^ 2 :=
              sq_le_sq' (by linarith) hdiff
      have hμ_nn : 0 ≤ (μ y).toReal := ENNReal.toReal_nonneg
      nlinarith
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hcomb := hmarkov.trans hvar
  have hdiv : (∑ y : Fin ℓ → Bool,
      if ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) then (μ y).toReal else 0) ≤
      (ℓ : ℝ) / (25 * (ℓ : ℝ)) :=
    (le_div_iff₀' (show (0 : ℝ) < 25 * ℓ by positivity)).mpr hcomb
  have hcancel : (ℓ : ℝ) / (25 * (ℓ : ℝ)) = 1 / 25 := by
    have : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
    field_simp
  refine le_trans (le_of_eq ?_) (hdiv.trans_eq hcancel)
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)
  · simp only [Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
  · simp only [Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl

private theorem abs_accept_diff_le_of_depth {ℓ K : ℕ} (hℓ : 324 ≤ ℓ)
    (pF pT : I) (hpF : (pF : ℝ) = 1 / 2 - 3 / Real.sqrt ℓ)
    (hpT : (pT : ℝ) = 1 / 2 + 3 / Real.sqrt ℓ)
    (t : GapHammingTree ℓ) (ht : t.depth ≤ K) :
    |((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal -
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal| ≤
      9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
  let ty := restrictToAllPos t
  have hty : ty.depth ≤ K := (depth_restrictToAllPos_le t).trans ht
  have hlaw (q : PMF Bool) :
      ((Cslib.Probability.PMF.iid q ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal =
      ((Cslib.Probability.PMF.iid q (K + 1)).toOuterMeasure
        {c | simCoins (K := K + 1) (fun _ ↦ none) ty c = true}).toReal := by
    have hcond : condBoolPi q (fun _ ↦ none) = Cslib.Probability.PMF.iid q ℓ :=
      (Cslib.Probability.PMF.iid_eq_pi q ℓ).symm
    have hmap := map_eval_condBoolPi_eq_iid q (fun _ ↦ none) ty hty
    rw [hcond] at hmap
    have h1 : ((Cslib.Probability.PMF.iid q ℓ).map ty.eval true).toReal =
        (((Cslib.Probability.PMF.iid q (K + 1)).map
          (simCoins (K := K + 1) (fun _ ↦ none) ty)) true).toReal :=
      congr_arg ENNReal.toReal (congr_fun (congr_arg DFunLike.coe hmap) true)
    have hL : ((Cslib.Probability.PMF.iid q ℓ).toOuterMeasure
        {y | t.eval (allPosVec ℓ) (signVecOfBool y) = true}) =
        (Cslib.Probability.PMF.iid q ℓ).map ty.eval true := by
      simp only [← eval_restrictToAllPos, ty, PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun y ↦ ?_
      cases hy : (restrictToAllPos t).eval y <;> simp [hy]
    have hR : ((Cslib.Probability.PMF.iid q (K + 1)).toOuterMeasure
        {c | simCoins (K := K + 1) (fun _ ↦ none) ty c = true}) =
        (Cslib.Probability.PMF.iid q (K + 1)).map
          (simCoins (K := K + 1) (fun _ ↦ none) ty) true := by
      simp only [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun c ↦ ?_
      cases hc : simCoins (K := K + 1) (fun _ ↦ none) ty c <;> simp [hc]
    rw [hL, hR]
    exact h1
  rw [hlaw (Cslib.Probability.PMF.coin pT), hlaw (Cslib.Probability.PMF.coin pF)]
  have htv := Cslib.Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) (K + 1))
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) (K + 1))
    {c | simCoins (K := K + 1) (fun _ ↦ none) ty c = true}
  set η : ℝ := 3 / Real.sqrt ℓ
  have hsqrt_ge : 18 ≤ Real.sqrt ℓ := by
    calc (18 : ℝ) = Real.sqrt (18 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 324 := by norm_num
      _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by exact_mod_cast hℓ)
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 6 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsupp : (Cslib.Probability.PMF.coin pT).support ⊆
      (Cslib.Probability.PMF.coin pF).support := fun b _ ↦
    Cslib.Probability.PMF.mem_support_coin_of_Ioo
      (by rw [hpF]; linarith) (by rw [hpF]; linarith) b
  let _ : MeasurableSpace Bool := ⊤
  have hpinsker := Cslib.Probability.PMF.dist_iid_le_sqrt_mul_klDiv_div_two hsupp (K + 1)
  have hkl : (InformationTheory.klDiv (Cslib.Probability.PMF.coin pT).toMeasure
      (Cslib.Probability.PMF.coin pF).toMeasure).toReal ≤ 18 * η ^ 2 := by
    simpa only [even_two.neg_pow] using
      Cslib.Probability.PMF.toReal_klDiv_coin_perturbed_le (δ := -η)
        (by rw [abs_neg, abs_of_pos hη_pos]; exact hη_le) pT pF
        (by rw [hpT]; dsimp [η]; ring) (by rw [hpF]; dsimp [η]; ring)
  calc _ ≤ dist
          (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) (K + 1))
          (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) (K + 1)) := htv
    _ ≤ Real.sqrt ((K + 1 : ℕ) *
          (InformationTheory.klDiv (Cslib.Probability.PMF.coin pT).toMeasure
            (Cslib.Probability.PMF.coin pF).toMeasure).toReal / 2) := hpinsker
    _ ≤ Real.sqrt ((K + 1 : ℕ) * (18 * η ^ 2) / 2) := by
          apply Real.sqrt_le_sqrt
          gcongr
    _ = 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
          have hinside : ((K + 1 : ℕ) : ℝ) * (18 * η ^ 2) / 2 =
              81 * (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
            dsimp [η]
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg ℓ)]
            ring
          have hsqrt81 : Real.sqrt 81 = (9 : ℝ) := by
            rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hinside, Real.sqrt_mul (by norm_num), hsqrt81]

/-- Explicit constant `δ = 1 / 200000 ∈ (0, 1)` for `query_gap_hamming_lower_bound`. -/
noncomputable def gapHammingDelta : ℝ := 1 / 200000

/-- `gapHammingDelta` lies strictly in `(0, 1)`. -/
theorem gapHammingDelta_mem_Ioo : 0 < gapHammingDelta ∧ gapHammingDelta < 1 := by
  unfold gapHammingDelta
  constructor <;> norm_num

/-- Randomized query complexity lower bound for the Gap-Hamming inner-product promise problem:
there exists a universal constant `δ ∈ (0, 1)` (`gapHammingDelta = 1 / 200000`) such that for
every `ℓ : ℕ` and every randomized adaptive algorithm `(P, S)` solving the promise problem with
error at most `1/3`, there exists an input `(x, y) ∈ {-1, +1}^ℓ × {-1, +1}^ℓ` on which the
expected number of coordinate accesses is at least `δ ℓ`. -/
theorem query_gap_hamming_lower_bound :
    ∃ δ : ℝ, (0 < δ ∧ δ < 1) ∧
      ∀ (ℓ : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (S : Ω → GapHammingTree ℓ),
        SolvesQueryGapHamming P S →
        ∃ x y : SignVec ℓ,
          ENNReal.ofReal (δ * (ℓ : ℝ)) ≤ ∫⁻ ω, ((S ω).accesses x y : ℝ≥0∞) ∂P := by
  refine ⟨gapHammingDelta, gapHammingDelta_mem_Ioo, ?_⟩
  intro ℓ Ω _ P _ S hS
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · refine ⟨allPosVec 0, allPosVec 0, ?_⟩
    simp
  by_contra hcontra
  push Not at hcontra
  set δ := gapHammingDelta
  have hδ_pos : 0 < δ := gapHammingDelta_mem_Ioo.1
  let K : ℕ := ⌊12 * δ * (ℓ : ℝ)⌋₊
  let SK : Ω → GapHammingTree ℓ := fun ω ↦ (S ω).truncate K
  have hSK_meas : Measurable SK :=
    (Measurable.of_discrete (f := GapHammingTree.truncate K)).comp hS.measurable_tree
  have htrunc_err (x y : SignVec ℓ) :
      P {ω | K + 1 ≤ (S ω).accesses x y} ≤ ENNReal.ofReal (1 / 12) := by
    have hmeas_acc : Measurable fun ω ↦ ((S ω).accesses x y : ℝ≥0∞) :=
      (Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦
        (t.accesses x y : ℝ≥0∞))).comp hS.measurable_tree
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hmeas_acc.aemeasurable ((K + 1 : ℕ) : ℝ≥0∞)
    have hset_eq : {ω | ((K + 1 : ℕ) : ℝ≥0∞) ≤ ((S ω).accesses x y : ℝ≥0∞)} =
        {ω | K + 1 ≤ (S ω).accesses x y} := by
      ext ω
      exact Nat.cast_le (α := ℝ≥0∞)
    rw [hset_eq] at hmarkov
    have hlt := hcontra x y
    have hfin_prod : ((K + 1 : ℕ) : ℝ≥0∞) * P {ω | K + 1 ≤ (S ω).accesses x y} ≤
        ENNReal.ofReal (δ * (ℓ : ℝ)) := hmarkov.trans hlt.le
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin_prod
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hK_gt : 12 * δ * (ℓ : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (12 * δ * (ℓ : ℝ))
    have hprob_nn : 0 ≤ (P {ω | K + 1 ≤ (S ω).accesses x y}).toReal := ENNReal.toReal_nonneg
    have h12 : 12 * (δ * (ℓ : ℝ)) * (P {ω | K + 1 ≤ (S ω).accesses x y}).toReal ≤
        δ * (ℓ : ℝ) := by nlinarith
    have hδℓ_pos : 0 < δ * (ℓ : ℝ) := by positivity
    have hprob_le : (P {ω | K + 1 ≤ (S ω).accesses x y}).toReal ≤ 1 / 12 := by nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal hprob_le
  have hyes_SK (x y : SignVec ℓ) (hyes : IsGapHammingYes x y) :
      (7 / 12 : ℝ) ≤ (P {ω | (SK ω).eval x y = true}).toReal := by
    have hsub : {ω | (S ω).eval x y = true} ⊆
        {ω | (SK ω).eval x y = true} ∪ {ω | K + 1 ≤ (S ω).accesses x y} := by
      intro ω hω
      by_cases hle : (S ω).accesses x y ≤ K
      · left
        change (SK ω).eval x y = true
        rw [GapHammingTree.eval_truncate_of_accesses_le hle]
        exact hω
      · right
        change K + 1 ≤ (S ω).accesses x y
        omega
    have hmeas_le := (hS.yes_prob x y hyes).trans
      ((measure_mono hsub).trans (measure_union_le _ _))
    have herr := htrunc_err x y
    have hsum_le : ENNReal.ofReal (2 / 3) ≤
        P {ω | (SK ω).eval x y = true} + ENNReal.ofReal (1 / 12) :=
      hmeas_le.trans (by gcongr)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,
      ENNReal.ofReal_ne_top⟩) hsum_le
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    linarith
  have hno_SK (x y : SignVec ℓ) (hno : IsGapHammingNo x y) :
      (P {ω | (SK ω).eval x y = true}).toReal ≤ 5 / 12 := by
    have hsub : {ω | (S ω).eval x y = false} ⊆
        {ω | (SK ω).eval x y = false} ∪ {ω | K + 1 ≤ (S ω).accesses x y} := by
      intro ω hω
      by_cases hle : (S ω).accesses x y ≤ K
      · left
        change (SK ω).eval x y = false
        rw [GapHammingTree.eval_truncate_of_accesses_le hle]
        exact hω
      · right
        change K + 1 ≤ (S ω).accesses x y
        omega
    have hmeas_le := (hS.no_prob x y hno).trans
      ((measure_mono hsub).trans (measure_union_le _ _))
    have herr := htrunc_err x y
    have hsum_le : ENNReal.ofReal (2 / 3) ≤
        P {ω | (SK ω).eval x y = false} + ENNReal.ofReal (1 / 12) :=
      hmeas_le.trans (by gcongr)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _,
      ENNReal.ofReal_ne_top⟩) hsum_le
    rw [ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_add (measure_ne_top P _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num)] at htr
    have hmeas_true : MeasurableSet {ω | (SK ω).eval x y = true} :=
      ((Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦ t.eval x y)).comp hSK_meas)
        (MeasurableSet.singleton true)
    have hcompl : {ω | (SK ω).eval x y = false} = {ω | (SK ω).eval x y = true}ᶜ := by
      ext ω; simp
    have hadd_one : (P {ω | (SK ω).eval x y = true}).toReal +
        (P {ω | (SK ω).eval x y = false}).toReal = 1 := by
      rw [hcompl, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        measure_add_measure_compl hmeas_true, measure_univ, ENNReal.toReal_one]
    linarith
  rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
  · have h1_le_ℓ : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ_pos
    have hsqrt_le : Real.sqrt ℓ ≤ ℓ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hyes_all : IsGapHammingYes (allPosVec ℓ) (allPosVec ℓ) := by
      rw [isGapHammingYes_iff, signInnerProd_eq_sum]
      have hsum : (∑ _j : Fin ℓ, ((posSign : ℤ) * (posSign : ℤ) : ℝ)) = ℓ := by simp
      dsimp only [allPosVec]
      rwa [hsum]
    have hno_all : IsGapHammingNo (allPosVec ℓ) (allNegVec ℓ) := by
      rw [isGapHammingNo_iff, signInnerProd_eq_sum]
      have hsum : (∑ _j : Fin ℓ, ((posSign : ℤ) * (negSign : ℤ) : ℝ)) = -(ℓ : ℝ) := by simp
      dsimp only [allPosVec, allNegVec]
      rw [hsum]
      exact neg_le_neg hsqrt_le
    have h712 := hyes_SK (allPosVec ℓ) (allPosVec ℓ) hyes_all
    have h512 := hno_SK (allPosVec ℓ) (allNegVec ℓ) hno_all
    have hsame : {ω | (SK ω).eval (allPosVec ℓ) (allPosVec ℓ) = true} =
        {ω | (SK ω).eval (allPosVec ℓ) (allNegVec ℓ) = true} := by
      ext ω
      have hd0 : (SK ω).depth = 0 :=
        Nat.eq_zero_of_le_zero (hK0 ▸ GapHammingTree.depth_truncate_le K (S ω))
      exact Iff.of_eq (congr_arg (· = true)
        (GapHammingTree.eval_eq_of_depth_eq_zero hd0 (allPosVec ℓ) (allPosVec ℓ)
          (allPosVec ℓ) (allNegVec ℓ)))
    rw [hsame] at h712
    linarith
  have hK_ge_one : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK_pos
  have hK_le : (K : ℝ) ≤ 12 * δ * (ℓ : ℝ) := Nat.floor_le (by positivity)
  have hℓ_ge : 324 ≤ ℓ := by
    have hℓ_r : (324 : ℝ) ≤ ℓ := by
      dsimp [δ, gapHammingDelta] at hK_le
      linarith
    exact_mod_cast hℓ_r
  have hsqrt_ge : 18 ≤ Real.sqrt ℓ := by
    calc (18 : ℝ) = Real.sqrt (18 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ = Real.sqrt 324 := by norm_num
      _ ≤ Real.sqrt ℓ := Real.sqrt_le_sqrt (by exact_mod_cast hℓ_ge)
  set η : ℝ := 3 / Real.sqrt ℓ
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 6 := by
    dsimp [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let pF : I := ⟨1 / 2 - η, ⟨by linarith, by linarith⟩⟩
  let pT : I := ⟨1 / 2 + η, ⟨by linarith, by linarith⟩⟩
  let μF := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pF) ℓ
  let μT := Cslib.Probability.PMF.iid (Cslib.Probability.PMF.coin pT) ℓ
  let indY (y : Fin ℓ → Bool) (ω : Ω) : ℝ :=
    if (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true then 1 else 0
  have hindY_int (y : Fin ℓ → Bool) : Integrable (indY y) P := by
    have hmeas : Measurable (indY y) :=
      (Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦
        if t.eval (allPosVec ℓ) (signVecOfBool y) = true then (1 : ℝ) else 0)).comp hSK_meas
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [indY]; split_ifs <;> norm_num
  have hint_indY (y : Fin ℓ → Bool) :
      ∫ ω, indY y ω ∂P = (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal := by
    have hmeas_ev : MeasurableSet {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true} :=
      ((Measurable.of_discrete (f := fun t : GapHammingTree ℓ ↦
        t.eval (allPosVec ℓ) (signVecOfBool y))).comp hSK_meas) (MeasurableSet.singleton true)
    have heq : indY y = {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}.indicator 1 := by
      ext ω; dsimp [indY]; by_cases h : (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true <;>
        simp [h]
    rw [heq, integral_indicator_one hmeas_ev, Measure.real]
  let accProb (μ : PMF (Fin ℓ → Bool)) (ω : Ω) : ℝ :=
    (μ.toOuterMeasure {y | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal
  have haccProb_eq (μ : PMF (Fin ℓ → Bool)) (ω : Ω) :
      accProb μ ω = ∑ y : Fin ℓ → Bool, (μ y).toReal * indY y ω := by
    dsimp only [accProb, indY]
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true <;> simp [hy]
  have haccProb_int (μ : PMF (Fin ℓ → Bool)) : Integrable (accProb μ) P := by
    rw [funext (haccProb_eq μ)]
    exact integrable_finsetSum _ fun y _ ↦ (hindY_int y).const_mul _
  have hint_accProb (μ : PMF (Fin ℓ → Bool)) :
      ∫ ω, accProb μ ω ∂P =
        ∑ y : Fin ℓ → Bool,
          (μ y).toReal * (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal := by
    rw [funext (haccProb_eq μ), integral_finsetSum _ fun y _ ↦ (hindY_int y).const_mul _]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_const_mul, hint_indY y]
  have hμT_ge : (14 / 25 : ℝ) ≤ ∫ ω, accProb μT ω ∂P := by
    classical
    rw [hint_accProb μT]
    have hbadT := prob_not_yes_iid_le hℓ_ge pT rfl
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hbadT
    have hsum1 : ∑ y : Fin ℓ → Bool, (μT y).toReal = 1 := Cslib.Probability.PMF.sum_toReal μT
    let badT : Set (Fin ℓ → Bool) := {y | ¬ IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)}
    have hbadT' : (∑ y : Fin ℓ → Bool, if y ∈ badT then (μT y).toReal else 0) ≤ 1 / 25 := by
      refine le_trans (le_of_eq ?_) hbadT
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y)
      · simp only [badT, Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
      · simp only [badT, Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl
    have hgood : (24 / 25 : ℝ) ≤ ∑ y : Fin ℓ → Bool, if y ∈ badT then 0 else (μT y).toReal := by
      have hsplit : (∑ y : Fin ℓ → Bool, (μT y).toReal) =
          (∑ y : Fin ℓ → Bool, if y ∈ badT then (μT y).toReal else 0) +
            ∑ y : Fin ℓ → Bool, if y ∈ badT then 0 else (μT y).toReal := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      linarith
    calc (14 / 25 : ℝ) = (7 / 12 : ℝ) * (24 / 25) := by norm_num
      _ ≤ (7 / 12 : ℝ) * ∑ y : Fin ℓ → Bool, if y ∈ badT then 0 else (μT y).toReal :=
          mul_le_mul_of_nonneg_left hgood (by norm_num)
      _ = ∑ y : Fin ℓ → Bool, (if y ∈ badT then 0 else (μT y).toReal * (7 / 12)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      _ ≤ ∑ y : Fin ℓ → Bool,
            (μT y).toReal *
              (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          split_ifs with hy
          · positivity
          · have hyes : IsGapHammingYes (allPosVec ℓ) (signVecOfBool y) := Classical.not_not.mp hy
            exact mul_le_mul_of_nonneg_left (hyes_SK _ _ hyes) ENNReal.toReal_nonneg
  have hμF_le : ∫ ω, accProb μF ω ∂P ≤ 11 / 25 := by
    classical
    rw [hint_accProb μF]
    have hbadF := prob_not_no_iid_le hℓ_ge pF rfl
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hbadF
    let badF : Set (Fin ℓ → Bool) := {y | ¬ IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)}
    have hbadF' : (∑ y : Fin ℓ → Bool, if y ∈ badF then (μF y).toReal else 0) ≤ 1 / 25 := by
      refine le_trans (le_of_eq ?_) hbadF
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y)
      · simp only [badF, Set.mem_ofPred_eq, hy, not_true_eq_false, ↓reduceIte]
      · simp only [badF, Set.mem_ofPred_eq, hy, not_false_eq_true, ↓reduceIte]; rfl
    have hsum1 : ∑ y : Fin ℓ → Bool, (μF y).toReal = 1 := Cslib.Probability.PMF.sum_toReal μF
    have hp_le1 (y : Fin ℓ → Bool) :
        (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal ≤ 1 := by
      have hle := measure_mono (μ := P) (Set.subset_univ
        {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true})
      exact (ENNReal.toReal_mono (measure_ne_top P _) hle).trans_eq (by simp)
    have hpoint (y : Fin ℓ → Bool) :
        (μF y).toReal * (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal ≤
          (if y ∈ badF then (μF y).toReal else 0) * (7 / 12) + (μF y).toReal * (5 / 12) := by
      split_ifs with hy
      · have hμ_nn : 0 ≤ (μF y).toReal := ENNReal.toReal_nonneg
        nlinarith [hp_le1 y]
      · have hno : IsGapHammingNo (allPosVec ℓ) (signVecOfBool y) := Classical.not_not.mp hy
        have hμ_nn : 0 ≤ (μF y).toReal := ENNReal.toReal_nonneg
        nlinarith [hno_SK _ _ hno]
    calc ∑ y : Fin ℓ → Bool,
            (μF y).toReal *
              (P {ω | (SK ω).eval (allPosVec ℓ) (signVecOfBool y) = true}).toReal
        ≤ ∑ y : Fin ℓ → Bool,
            ((if y ∈ badF then (μF y).toReal else 0) * (7 / 12) + (μF y).toReal * (5 / 12)) :=
          Finset.sum_le_sum fun y _ ↦ hpoint y
      _ = (∑ y : Fin ℓ → Bool, if y ∈ badF then (μF y).toReal else 0) * (7 / 12) +
            (∑ y : Fin ℓ → Bool, (μF y).toReal) * (5 / 12) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (1 / 25) * (7 / 12) + 1 * (5 / 12) := by linarith [hbadF', hsum1]
      _ ≤ 11 / 25 := by norm_num
  have hpoint_kl (ω : Ω) :
      accProb μT ω - accProb μF ω ≤ 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) :=
    (le_abs_self _).trans
      (abs_accept_diff_le_of_depth hℓ_ge pF pT rfl rfl (SK ω)
        (GapHammingTree.depth_truncate_le K (S ω)))
  have hint_diff : ∫ ω, accProb μT ω ∂P - ∫ ω, accProb μF ω ∂P ≤
      9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
    rw [← integral_sub (haccProb_int μT) (haccProb_int μF)]
    calc ∫ ω, (accProb μT ω - accProb μF ω) ∂P
        ≤ ∫ _ω, (9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ))) ∂P :=
          integral_mono (haccProb_int μT |>.sub (haccProb_int μF))
            (integrable_const _) hpoint_kl
      _ = 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by simp [integral_const]
  have hgap : (3 / 25 : ℝ) ≤ 9 * Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by
    linarith [hμT_ge, hμF_le, hint_diff]
  have hsqrt_lb : (1 / 75 : ℝ) ≤ Real.sqrt (((K + 1 : ℕ) : ℝ) / (ℓ : ℝ)) := by linarith
  have hsq_lb : (1 / 5625 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
    have h := mul_le_mul hsqrt_lb hsqrt_lb (by norm_num) (Real.sqrt_nonneg _)
    rwa [Real.mul_self_sqrt (by positivity), show (1 / 75 : ℝ) * (1 / 75) = 1 / 5625 by norm_num]
      at h
  have hℓ_ge_K : (ℓ : ℝ) ≤ 5625 * ((K + 1 : ℕ) : ℝ) := by
    have hℓ_pos' : (0 : ℝ) < ℓ := by positivity
    rw [le_div_iff₀ hℓ_pos'] at hsq_lb
    linarith
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 24 * δ * (ℓ : ℝ) := by
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; rfl
    rw [hcast]
    linarith
  have hℓ_pos_r : (0 : ℝ) < ℓ := by positivity
  dsimp [δ, gapHammingDelta] at hK1_le
  linarith

end CslibFrontier.Computability.QueryComplexity
