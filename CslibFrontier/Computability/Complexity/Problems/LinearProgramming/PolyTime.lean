module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Analysis.Convex.RoundedEllipsoid

/-!
# Khachiyan's Finite-Precision Ellipsoid Algorithm for Rational Linear Programming

This module proves unconditionally under standard Lean axioms that rational linear-programming
feasibility (`Cslib.Complexity.LPFeasibility`) belongs to `P`
(`Cslib.Complexity.P Cslib.Complexity.LPFeasibility.encSystem`).

## Main definitions

- `CslibFrontier.Computability.Complexity.Problems.LinearProgramming.khachiyanDecide`: an
  executable finite-precision central-cut ellipsoid decider for
  `List Cslib.Complexity.LinearInequality`, representing the center vector and symmetric shape
  matrix in fixed-point integer arithmetic scaled by `2 ^ p`.

## Main results

- `khachiyanDecide_eq_true_iff`: exact soundness and completeness,
  `khachiyanDecide C = true ↔ C ∈ Cslib.Complexity.LPFeasibility`.
- `computableInPolyTime_khachiyanDecide`: plain multi-tape Turing machine polynomial-time
  computability of `khachiyanDecide`.
- `lpFeasibility_mem_P`:
  `Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P Cslib.Complexity.LPFeasibility.encSystem`.
-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.LinearProgramming

open Finset Matrix MeasureTheory Cslib Cslib.Complexity CslibFrontier.Foundations.Analysis.Convex
open Turing.MultiTapeTM ComputableInPolyTime Mathlib.Tactic.Matrix
open scoped Nat MatrixOrder

/-! ### Part 1: Discrete integer fixed-point ellipsoid algorithm and exactness -/

section DiscreteEllipsoid

private abbrev KhParams := List LinearInequality × (ℕ × (ℤ × (ℤ × ℤ)))
private abbrev KhState := Bool × (List ℤ × List (List ℤ))

private def isZeroRow (c : LinearInequality) : Bool :=
  c.coeffs.all fun z ↦ decide (z = 0)

private def preCheckInfeas (C : List LinearInequality) : Bool :=
  C.any fun c ↦ isZeroRow c && decide (c.bound < 0)

private def nonzeroRows (C : List LinearInequality) : List LinearInequality :=
  C.filter fun c ↦ !isZeroRow c

private def unitVec (L j : ℕ) (val : ℤ) : List ℤ :=
  (List.range L).map fun k ↦ if decide (k = j) then val else 0

private def sepOracle (par : KhParams) (cInt : List ℤ) : Option (List ℤ) :=
  match par.1.find? fun c ↦
      decide (c.bound * par.2.2.1 + par.2.2.2.1 <
        ListMatrix.dotProduct par.2.1 c.coeffs cInt) with
  | some c => some ((List.range par.2.1).map fun j ↦ c.coeffs.getD j 0)
  | none =>
    match (List.range par.2.1).find? fun j ↦ decide (par.2.2.2.2 < cInt.getD j 0) with
    | some j => some (unitVec par.2.1 j 1)
    | none =>
      match (List.range par.2.1).find? fun j ↦ decide (par.2.2.2.2 < -(cInt.getD j 0)) with
      | some j => some (unitVec par.2.1 j (-1))
      | none => none

private def khStepU (L : ℕ) (mInt : List (List ℤ)) (a : List ℤ) : List ℤ :=
  (List.range L).map fun i ↦ ListMatrix.dotProduct L (mInt.getD i []) a

private def khStepQ (L : ℕ) (mInt : List (List ℤ)) (a : List ℤ) : ℤ :=
  ListMatrix.dotProduct L a (khStepU L mInt a)

private def khStepCNew (L : ℕ) (twoPowP : ℤ) (cInt : List ℤ) (mInt : List (List ℤ))
    (a : List ℤ) : List ℤ :=
  let u := khStepU L mInt a
  let q := ListMatrix.dotProduct L a u
  let s := Nat.sqrt (q.toNat * twoPowP.toNat)
  let denomC : ℤ := ((L : ℤ) + 1) * (s : ℤ)
  (List.range L).map fun i ↦ cInt.getD i 0 - (u.getD i 0 * twoPowP) / denomC

private def khStepMNew (L : ℕ) (mInt : List (List ℤ)) (a : List ℤ) : List (List ℤ) :=
  if decide (L ≤ 1) then
    tabulateTable L L fun i j ↦ (9 * rowEntry mInt i j) / 32
  else
    let u := khStepU L mInt a
    let q := ListMatrix.dotProduct L a u
    let nZ : ℤ := (L : ℤ)
    let numFac : ℤ := (4 * nZ * (nZ + 1) + 1) * (nZ * nZ)
    let denM : ℤ := 4 * nZ * ((nZ + 1) * (nZ + 1)) * (nZ * nZ - 1) * q
    tabulateTable L L fun i j ↦
      (numFac * ((nZ + 1) * q * rowEntry mInt i j - 2 * u.getD i 0 * u.getD j 0)) / denM

private def khStep (par : KhParams) (st : KhState) : KhState :=
  if st.1 then st
  else
    match sepOracle par st.2.1 with
    | none => (true, (st.2.1, st.2.2))
    | some a =>
      (false, (khStepCNew par.2.1 par.2.2.1 st.2.1 st.2.2 a, khStepMNew par.2.1 st.2.2 a))

private def mkKhParams (C : List LinearInequality) : KhParams :=
  let L := (LPFeasibility.encSystem C).length
  let twoPowP : ℤ := ((2 ^ paramP L : ℕ) : ℤ)
  let twoPowPSubD : ℤ := ((2 ^ (paramP L - paramKD L) : ℕ) : ℤ)
  let boxScaled : ℤ := (((2 ^ paramE L : ℕ) : ℤ) + 1) * twoPowP
  (nonzeroRows C, (L, (twoPowP, (twoPowPSubD, boxScaled))))

private def mkKhInitOf (L : ℕ) (diagVal : ℤ) : KhState :=
  (false, (List.replicate L (0 : ℤ),
    tabulateTable L L fun i j ↦ if decide (i = j) then diagVal else 0))

private def mkKhInit (C : List LinearInequality) : KhState :=
  let L := (LPFeasibility.encSystem C).length
  mkKhInitOf L ((2 ^ (2 * paramKR L + paramP L) : ℕ) : ℤ)

/-- **Khachiyan's ellipsoid decider** for `Cslib.Complexity.LPFeasibility`: runs `paramN L` steps
of the inflated fixed-point central-cut ellipsoid method on the perturbed polytope `P_ε(C', L)`. -/
def khachiyanDecide (C : List LinearInequality) : Bool :=
  if preCheckInfeas C then false
  else if (nonzeroRows C).isEmpty then true
  else
    let par := mkKhParams C
    let L := (LPFeasibility.encSystem C).length
    ((khStep par)^[paramN L] (mkKhInit C)).1

/-! #### Auxiliary decoding and arithmetic lemmas -/

private structure KhParamsGood (C : List LinearInequality) (par : KhParams) : Prop where
  rows_eq : par.1 = nonzeroRows C
  dim_eq : par.2.1 = (LPFeasibility.encSystem C).length
  twoPowP_eq : par.2.2.1 = ((2 ^ paramP par.2.1 : ℕ) : ℤ)
  twoPowPSubD_eq : par.2.2.2.1 = ((2 ^ (paramP par.2.1 - paramKD par.2.1) : ℕ) : ℤ)
  boxScaled_eq : par.2.2.2.2 = (((2 ^ paramE par.2.1 : ℕ) : ℤ) + 1) * par.2.2.1

private lemma mkKhParams_good (C : List LinearInequality) : KhParamsGood C (mkKhParams C) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma list_sum_map_range (L : ℕ) (f : ℕ → ℤ) :
    ((List.range L).map f).sum = ∑ j : Fin L, f j.1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private lemma listDotProduct_eq_sum_fin (L : ℕ) (a b : List ℤ) :
    ListMatrix.dotProduct L a b = ∑ j : Fin L, a.getD j.1 0 * b.getD j.1 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range, list_sum_map_range]

private lemma list_getD_map_range {α : Type*} (L : ℕ) (f : ℕ → α) (d : α) (j : ℕ) (hj : j < L) :
    ((List.range L).map f).getD j d = f j := by
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]

private noncomputable def vecOfInt (L p : ℕ) (cInt : List ℤ) : Fin L → ℝ :=
  fun j ↦ (cInt.getD j.1 0 : ℝ) / (2 : ℝ) ^ p

private noncomputable def matOfInt (L p : ℕ) (mInt : List (List ℤ)) : Matrix (Fin L) (Fin L) ℝ :=
  of fun i j ↦ (rowEntry mInt i.1 j.1 : ℝ) / (2 : ℝ) ^ p

private lemma matOfInt_isSymm (L p : ℕ) (mInt : List (List ℤ))
    (hsym : ∀ i < L, ∀ j < L, rowEntry mInt i j = rowEntry mInt j i) :
    (matOfInt L p mInt).IsSymm := by
  ext i j
  simp [matOfInt, hsym j.1 j.2 i.1 i.2]

private lemma nonzeroRows_equiv {C : List LinearInequality} (hpre : preCheckInfeas C = false) :
    C ∈ LPFeasibility ↔ nonzeroRows C ∈ LPFeasibility := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun c hc ↦ hx c (List.mem_filter.mp hc).1⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc ↦ ?_⟩
    by_cases hz : isZeroRow c = true
    · have hsum : ∑ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hmem : c.coeffs.getD j 0 ∈ c.coeffs := List.getD_mem 0 (Finset.mem_range.mp hj)
        have h0 : c.coeffs.getD j 0 = 0 := by
          simp only [isZeroRow, List.all_eq_true, decide_eq_true_eq] at hz
          exact hz _ hmem
        rw [h0, Int.cast_zero, zero_mul]
      rw [hsum]
      have hnb : ¬(c.bound < 0) := by
        simp only [preCheckInfeas, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hpre
        intro hlt
        exact hpre c hc ⟨hz, hlt⟩
      exact_mod_cast (not_lt.mp hnb)
    · exact hx c (List.mem_filter.mpr ⟨hc, by simp [hz]⟩)

private lemma notMem_of_preCheckInfeas {C : List LinearInequality}
    (hpre : preCheckInfeas C = true) : C ∉ LPFeasibility := by
  simp only [preCheckInfeas, List.any_eq_true, Bool.and_eq_true, isZeroRow, List.all_eq_true,
    decide_eq_true_eq] at hpre
  obtain ⟨c, hc, hcz, hlt⟩ := hpre
  rintro ⟨x, hx⟩
  have h1 := hx c hc
  have hsum : ∑ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h0 := hcz _ (List.getD_mem 0 (Finset.mem_range.mp hj))
    rw [h0, Int.cast_zero, zero_mul]
  rw [hsum] at h1
  have h0 : (0 : ℤ) ≤ c.bound := by exact_mod_cast h1
  omega

private lemma sepOracle_none_iff {C : List LinearInequality} {par : KhParams}
    (hpar : KhParamsGood C par) (cInt : List ℤ) :
    sepOracle par cInt = none ↔
      vecOfInt par.2.1 (paramP par.2.1) cInt ∈ perturbedPolytope par.1 par.2.1 := by
  set L := par.2.1
  set p := paramP L
  have hpD : paramKD L ≤ p := paramKD_le_paramP L
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2p_eq : (par.2.2.1 : ℝ) = (2 : ℝ) ^ p := by rw [hpar.twoPowP_eq]; push_cast; rfl
  have h2pD_eq : (par.2.2.2.1 : ℝ) / (2 : ℝ) ^ p = ((2 : ℝ) ^ paramKD L)⁻¹ := by
    rw [hpar.twoPowPSubD_eq]; exact twoPow_sub_div_eq_inv hpD
  have hbox_eq : (par.2.2.2.2 : ℝ) = (((2 : ℕ) ^ paramE L : ℝ) + 1) * (2 : ℝ) ^ p := by
    rw [hpar.boxScaled_eq]; push_cast; rw [h2p_eq]
  have hdot : ∀ c : LinearInequality,
      ((∑ j : Fin L, (c.coeffs.getD j.1 0 : ℝ) * vecOfInt L p cInt j) ≤
        (c.bound : ℝ) + ((2 : ℝ) ^ paramKD L)⁻¹ ↔
        ListMatrix.dotProduct L c.coeffs cInt ≤ c.bound * par.2.2.1 + par.2.2.2.1) := fun c ↦ by
    have hmul : (∑ j : Fin L, (c.coeffs.getD j.1 0 : ℝ) * vecOfInt L p cInt j) * (2 : ℝ) ^ p =
        ((ListMatrix.dotProduct L c.coeffs cInt : ℤ) : ℝ) := by
      rw [listDotProduct_eq_sum_fin, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [vecOfInt]; rw [mul_assoc, div_mul_cancel₀ _ h2p.ne']
    have hrhs : ((c.bound : ℝ) + ((2 : ℝ) ^ paramKD L)⁻¹) * (2 : ℝ) ^ p =
        ((c.bound * par.2.2.1 + par.2.2.2.1 : ℤ) : ℝ) := by
      rw [add_mul, ← h2pD_eq, div_mul_cancel₀ _ h2p.ne', Int.cast_add, Int.cast_mul, h2p_eq]
    rw [← mul_le_mul_iff_left₀ h2p, hmul, hrhs]
    exact_mod_cast Iff.rfl
  have hbox : ∀ j : Fin L,
      (|vecOfInt L p cInt j| ≤ ((2 : ℕ) ^ paramE L : ℝ) + 1 ↔
        cInt.getD j.1 0 ≤ par.2.2.2.2 ∧ -(cInt.getD j.1 0) ≤ par.2.2.2.2) := fun j ↦ by
    rw [vecOfInt, abs_div, abs_of_pos h2p, div_le_iff₀ h2p, abs_le, ← hbox_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h2, by exact_mod_cast neg_le.mp h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast neg_le.mp h2, by exact_mod_cast h1⟩
  unfold sepOracle
  constructor
  · intro hnone
    cases hf1 : par.1.find? (fun c ↦
        decide (c.bound * par.2.2.1 + par.2.2.2.1 <
          ListMatrix.dotProduct par.2.1 c.coeffs cInt)) with
    | some _ => rw [hf1] at hnone; simp at hnone
    | none =>
      rw [hf1] at hnone
      rw [List.find?_eq_none] at hf1
      cases hf2 : (List.range par.2.1).find? (fun j ↦ decide (par.2.2.2.2 < cInt.getD j 0)) with
      | some _ => rw [hf2] at hnone; simp at hnone
      | none =>
        rw [hf2] at hnone
        rw [List.find?_eq_none] at hf2
        cases hf3 : (List.range par.2.1).find?
            (fun j ↦ decide (par.2.2.2.2 < -(cInt.getD j 0))) with
        | some _ => rw [hf3] at hnone; simp at hnone
        | none =>
          rw [List.find?_eq_none] at hf3
          rw [mem_perturbedPolytope_iff]
          refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
          · have h1 := hf1 par.1[i.1] (List.getElem_mem i.2)
            simp only [decide_eq_true_eq, not_lt] at h1
            have h2 := (hdot par.1[i.1]).mpr h1
            simpa [mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using h2
          · have h2 := hf2 j.1 (List.mem_range.mpr j.2)
            have h3 := hf3 j.1 (List.mem_range.mpr j.2)
            simp only [decide_eq_true_eq, not_lt] at h2 h3
            exact (hbox j).mpr ⟨h2, h3⟩
  · intro hmem
    rw [mem_perturbedPolytope_iff] at hmem
    have hf1 : par.1.find? (fun c ↦
        decide (c.bound * par.2.2.1 + par.2.2.2.1 <
          ListMatrix.dotProduct par.2.1 c.coeffs cInt)) = none := by
      rw [List.find?_eq_none]
      intro c hc
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      simp only [decide_eq_true_eq, not_lt]
      exact (hdot _).mp (by
        simpa [mulVec, dotProduct, LPFeasibility.matrix, LPFeasibility.rhs] using hmem.1 ⟨i, hi⟩)
    have hf2 : (List.range par.2.1).find?
        (fun j ↦ decide (par.2.2.2.2 < cInt.getD j 0)) = none := by
      rw [List.find?_eq_none]
      intro j hj
      simp only [decide_eq_true_eq, not_lt]
      exact ((hbox ⟨j, List.mem_range.mp hj⟩).mp (hmem.2 ⟨j, List.mem_range.mp hj⟩)).1
    have hf3 : (List.range par.2.1).find?
        (fun j ↦ decide (par.2.2.2.2 < -(cInt.getD j 0))) = none := by
      rw [List.find?_eq_none]
      intro j hj
      simp only [decide_eq_true_eq, not_lt]
      exact ((hbox ⟨j, List.mem_range.mp hj⟩).mp (hmem.2 ⟨j, List.mem_range.mp hj⟩)).2
    rw [hf1, hf2, hf3]

private lemma sepOracle_some_spec {C : List LinearInequality} {par : KhParams}
    (hpar : KhParamsGood C par) {cInt a : List ℤ} (hs : sepOracle par cInt = some a) :
    let L := par.2.1
    let p := paramP L
    let aR : Fin L → ℝ := fun j ↦ (a.getD j.1 0 : ℝ)
    a.length = L ∧ (∃ j : Fin L, a.getD j.1 0 ≠ 0) ∧
      (∀ x ∈ perturbedPolytope par.1 L, aR ⬝ᵥ x < aR ⬝ᵥ vecOfInt L p cInt) := by
  set L := par.2.1
  set p := paramP L
  have hpD : paramKD L ≤ p := paramKD_le_paramP L
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2p_eq : (par.2.2.1 : ℝ) = (2 : ℝ) ^ p := by rw [hpar.twoPowP_eq]; push_cast; rfl
  have h2pD_eq : (par.2.2.2.1 : ℝ) / (2 : ℝ) ^ p = ((2 : ℝ) ^ paramKD L)⁻¹ := by
    rw [hpar.twoPowPSubD_eq]; exact twoPow_sub_div_eq_inv hpD
  have hbox_eq : (par.2.2.2.2 : ℝ) = (((2 : ℕ) ^ paramE L : ℝ) + 1) * (2 : ℝ) ^ p := by
    rw [hpar.boxScaled_eq]; push_cast; rw [h2p_eq]
  unfold sepOracle at hs
  cases hf1 : par.1.find? (fun c ↦
      decide (c.bound * par.2.2.1 + par.2.2.2.1 <
        ListMatrix.dotProduct par.2.1 c.coeffs cInt)) with
  | some c =>
    rw [hf1] at hs; injection hs with ha; subst ha
    have hc1 : c ∈ par.1 := List.mem_of_find?_eq_some hf1
    have hpred := List.find?_some hf1; simp only [decide_eq_true_eq] at hpred
    have hcC' : c ∈ nonzeroRows C := hpar.rows_eq ▸ hc1
    have hrow_c : c.coeffs.length ≤ L := by
      rw [show L = (LPFeasibility.encSystem C).length from hpar.dim_eq]
      exact coeffs_length_le_encSystem (List.mem_filter.mp hcC').1
    have hnz : ∃ j : Fin L, ((List.range L).map fun j ↦ c.coeffs.getD j 0).getD j.1 0 ≠ 0 := by
      have hnotz : isZeroRow c = false := by simpa using (List.mem_filter.mp hcC').2
      simp only [isZeroRow, List.all_eq_false, decide_eq_true_eq] at hnotz
      obtain ⟨z, hzmem, hzne⟩ := hnotz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzmem
      have hjL : j < L := hj.trans_le hrow_c
      refine ⟨⟨j, hjL⟩, ?_⟩
      rw [list_getD_map_range L _ 0 j hjL, List.getD_eq_getElem _ _ hj]
      exact hzne
    refine ⟨by simp [L], hnz, fun x hx ↦ ?_⟩
    rw [mem_perturbedPolytope_iff] at hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc1
    have hxi := hx.1 ⟨i, hi⟩
    have hax : (fun j : Fin L ↦
        ((((List.range L).map fun k ↦ par.1[i].coeffs.getD k 0).getD j.1 0 : ℤ) : ℝ)) ⬝ᵥ x ≤
        (par.1[i].bound : ℝ) + ((2 : ℝ) ^ paramKD L)⁻¹ := by
      have hsum_eq : (fun j : Fin L ↦
          ((((List.range L).map fun k ↦ par.1[i].coeffs.getD k 0).getD j.1 0 : ℤ) : ℝ)) ⬝ᵥ x =
          ((LPFeasibility.matrix par.1 L).map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨i, hi⟩ := by
        simp only [dotProduct, mulVec, map_apply, LPFeasibility.matrix, of_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [list_getD_map_range L _ 0 j.1 j.2]
      rw [hsum_eq]; exact hxi
    have hac : (par.1[i].bound : ℝ) + ((2 : ℝ) ^ paramKD L)⁻¹ <
        (fun j : Fin L ↦
          ((((List.range L).map fun k ↦ par.1[i].coeffs.getD k 0).getD j.1 0 : ℤ) : ℝ)) ⬝ᵥ
          vecOfInt L p cInt := by
      rw [← mul_lt_mul_iff_left₀ h2p]
      have hlhs : ((par.1[i].bound : ℝ) + ((2 : ℝ) ^ paramKD L)⁻¹) * (2 : ℝ) ^ p =
          ((par.1[i].bound * par.2.2.1 + par.2.2.2.1 : ℤ) : ℝ) := by
        rw [add_mul, ← h2pD_eq, div_mul_cancel₀ _ h2p.ne', Int.cast_add, Int.cast_mul, h2p_eq]
      have hrhs : ((fun j : Fin L ↦
          ((((List.range L).map fun k ↦ par.1[i].coeffs.getD k 0).getD j.1 0 : ℤ) : ℝ)) ⬝ᵥ
          vecOfInt L p cInt) * (2 : ℝ) ^ p =
          ((ListMatrix.dotProduct L par.1[i].coeffs cInt : ℤ) : ℝ) := by
        rw [listDotProduct_eq_sum_fin, dotProduct, Finset.sum_mul]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [list_getD_map_range L _ 0 j.1 j.2]
        simp only [vecOfInt]; rw [mul_assoc, div_mul_cancel₀ _ h2p.ne']
      rw [hlhs, hrhs]; exact_mod_cast hpred
    exact hax.trans_lt hac
  | none =>
    rw [hf1] at hs
    cases hf2 : (List.range par.2.1).find? (fun j ↦ decide (par.2.2.2.2 < cInt.getD j 0)) with
    | some j₀ =>
      rw [hf2] at hs; injection hs with ha; subst ha
      have hj₀ : j₀ < L := List.mem_range.mp (List.mem_of_find?_eq_some hf2)
      have hpred := List.find?_some hf2; simp only [decide_eq_true_eq] at hpred
      refine ⟨by simp [unitVec, L], ⟨⟨j₀, hj₀⟩, by
        rw [show par.2.1 = L from rfl, unitVec, list_getD_map_range L _ 0 j₀ hj₀]
        simp⟩, fun x hx ↦ ?_⟩
      rw [mem_perturbedPolytope_iff] at hx
      have hdot_u : ∀ v : Fin L → ℝ,
          (fun k : Fin L ↦ ((unitVec L j₀ 1).getD k.1 0 : ℝ)) ⬝ᵥ v = v ⟨j₀, hj₀⟩ := fun v ↦ by
        simp only [dotProduct]
        rw [Finset.sum_eq_single ⟨j₀, hj₀⟩]
        · rw [unitVec, list_getD_map_range L _ 0 j₀ hj₀]; simp
        · intro k _ hkne
          have hne : k.1 ≠ j₀ := fun h ↦ hkne (Fin.ext h)
          rw [unitVec, list_getD_map_range L _ 0 k.1 k.2]; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [show par.2.1 = L from rfl, hdot_u x, hdot_u (vecOfInt L p cInt)]
      have h1 : x ⟨j₀, hj₀⟩ ≤ ((2 : ℕ) ^ paramE L : ℝ) + 1 := (abs_le.mp (hx.2 ⟨j₀, hj₀⟩)).2
      have h2 : ((2 : ℕ) ^ paramE L : ℝ) + 1 < vecOfInt L p cInt ⟨j₀, hj₀⟩ := by
        rw [vecOfInt, lt_div_iff₀ h2p, ← hbox_eq]; exact_mod_cast hpred
      exact h1.trans_lt h2
    | none =>
      rw [hf2] at hs
      cases hf3 : (List.range par.2.1).find?
          (fun j ↦ decide (par.2.2.2.2 < -(cInt.getD j 0))) with
      | none => rw [hf3] at hs; simp at hs
      | some j₀ =>
        rw [hf3] at hs; injection hs with ha; subst ha
        have hj₀ : j₀ < L := List.mem_range.mp (List.mem_of_find?_eq_some hf3)
        have hpred := List.find?_some hf3; simp only [decide_eq_true_eq] at hpred
        refine ⟨by simp [unitVec, L], ⟨⟨j₀, hj₀⟩, by
          rw [show par.2.1 = L from rfl, unitVec, list_getD_map_range L _ 0 j₀ hj₀]
          simp⟩, fun x hx ↦ ?_⟩
        rw [mem_perturbedPolytope_iff] at hx
        have hdot_u : ∀ v : Fin L → ℝ,
            (fun k : Fin L ↦ ((unitVec L j₀ (-1)).getD k.1 0 : ℝ)) ⬝ᵥ v = -v ⟨j₀, hj₀⟩ :=
          fun v ↦ by
            simp only [dotProduct]
            rw [Finset.sum_eq_single ⟨j₀, hj₀⟩]
            · rw [unitVec, list_getD_map_range L _ 0 j₀ hj₀]; simp
            · intro k _ hkne
              have hne : k.1 ≠ j₀ := fun h ↦ hkne (Fin.ext h)
              rw [unitVec, list_getD_map_range L _ 0 k.1 k.2]; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [show par.2.1 = L from rfl, hdot_u x, hdot_u (vecOfInt L p cInt)]
        have h1 : -x ⟨j₀, hj₀⟩ ≤ ((2 : ℕ) ^ paramE L : ℝ) + 1 := by
          linarith only [(abs_le.mp (hx.2 ⟨j₀, hj₀⟩)).1]
        have h2 : ((2 : ℕ) ^ paramE L : ℝ) + 1 < -vecOfInt L p cInt ⟨j₀, hj₀⟩ := by
          rw [vecOfInt, ← neg_div, lt_div_iff₀ h2p, ← hbox_eq]; exact_mod_cast hpred
        exact h1.trans_lt h2

private def KhInvariant (par : KhParams) (k : ℕ) (st : KhState) : Prop :=
  let L := par.2.1
  let p := paramP L
  let A := matOfInt L p st.2.2
  let c := vecOfInt L p st.2.1
  let R : ℝ := (2 : ℝ) ^ paramKR L
  st.2.1.length = L ∧
    IsTableShape L L st.2.2 ∧
    (∀ i < L, ∀ j < L, rowEntry st.2.2 i j = rowEntry st.2.2 j i) ∧
    A.PosDef ∧
    (R ^ 2 * ((4 : ℝ) ^ k)⁻¹) • (1 : Matrix (Fin L) (Fin L) ℝ) ≤ A ∧
    A ≤ (R ^ 2 * (4 : ℝ) ^ k) • (1 : Matrix (Fin L) (Fin L) ℝ) ∧
    (∀ j : Fin L, |c j| ≤ (2 : ℝ) ^ (paramKR L + k + 1)) ∧
    (if st.1 then c ∈ perturbedPolytope par.1 L
     else perturbedPolytope par.1 L ⊆ ellipsoid A c ∧
       A.det ≤ Real.exp (-(k : ℝ) / (2 * ((L : ℝ) + 1))) * (R ^ 2) ^ L)

private lemma khInvariant_init {C : List LinearInequality} {par : KhParams}
    (_hpar : KhParamsGood C par) {diagVal : ℤ}
    (hdiag : diagVal = ((2 ^ (2 * paramKR par.2.1 + paramP par.2.1) : ℕ) : ℤ)) :
    KhInvariant par 0 (mkKhInitOf par.2.1 diagVal) := by
  dsimp only [KhInvariant]
  have hmat : matOfInt par.2.1 (paramP par.2.1) (mkKhInitOf par.2.1 diagVal).2.2 =
      (((2 : ℝ) ^ paramKR par.2.1) ^ 2) • (1 : Matrix (Fin par.2.1) (Fin par.2.1) ℝ) := by
    ext i j
    simp only [matOfInt, mkKhInitOf, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      rowEntry_tabulateTable_of_lt _ i.2 j.2]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte, decide_true, mul_one, hdiag]
      rw [pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        Int.cast_mul, Int.cast_pow, Int.cast_pow, Int.cast_ofNat,
        mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ paramP par.2.1 ≠ 0),
        mul_comm 2, pow_mul]
    · have hij : i.1 ≠ j.1 := fun he ↦ h (Fin.ext he)
      simp [h, hij]
  have hvec : vecOfInt par.2.1 (paramP par.2.1) (mkKhInitOf par.2.1 diagVal).2.1 = 0 := by
    ext j
    simp only [vecOfInt, mkKhInitOf, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ (by simp [j.2]), List.getElem_replicate]
    simp
  refine ⟨by simp [mkKhInitOf], isTableShape_tabulateTable par.2.1 par.2.1 _,
    fun i hi j hj ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [mkKhInitOf]
    rw [rowEntry_tabulateTable_of_lt _ hi hj, rowEntry_tabulateTable_of_lt _ hj hi]
    by_cases h : i = j <;> simp [h, eq_comm]
  · rw [hmat]; exact PosDef.sq_smul_one (by positivity)
  · rw [hmat]; simp
  · rw [hmat]; simp
  · intro j; rw [hvec]; simp only [Pi.zero_apply, abs_zero]; positivity
  · rw [hmat, hvec]
    simp only [mkKhInitOf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [ellipsoid_sq_smul_one (by positivity : (2 : ℝ) ^ paramKR par.2.1 ≠ 0)]
      exact perturbedPolytope_subset_ball par.1 par.2.1
    · rw [det_smul, det_one, mul_one, Fintype.card_fin]; simp

private lemma khInvariant_step {C : List LinearInequality} {par : KhParams}
    (hpar : KhParamsGood C par) (hLpos : 1 ≤ par.2.1)
    {k : ℕ} (hk : k < paramN par.2.1)
    {st : KhState} (hinv : KhInvariant par k st) :
    KhInvariant par (k + 1) (khStep par st) := by
  set L := par.2.1
  set p := paramP L
  set N := paramN L
  set R : ℝ := (2 : ℝ) ^ paramKR L
  obtain ⟨hclen, hmshape, hmsym, hApd, hAlo, hAhi, hcbound, hmain⟩ := hinv
  have h4lo : R ^ 2 * ((4 : ℝ) ^ (k + 1))⁻¹ ≤ R ^ 2 * ((4 : ℝ) ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
      (by positivity)
  have h4hi : R ^ 2 * (4 : ℝ) ^ k ≤ R ^ 2 * (4 : ℝ) ^ (k + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity)
  by_cases hfound : st.1 = true
  · have hstep_eq : khStep par st = st := by unfold khStep; exact ite_eq_left hfound
    rw [hstep_eq]
    refine ⟨hclen, hmshape, hmsym, hApd,
      (smul_le_smul_of_le_of_posSemidef PosSemidef.one h4lo).trans hAlo,
      hAhi.trans (smul_le_smul_of_le_of_posSemidef PosSemidef.one h4hi),
      fun j ↦ (hcbound j).trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
    simpa [hfound] using hmain
  · simp only [hfound, Bool.false_eq_true, ↓reduceIte] at hmain
    obtain ⟨hPsub, hdetk⟩ := hmain
    cases hsep : sepOracle par st.2.1 with
    | none =>
      have hstep_eq : khStep par st = (true, (st.2.1, st.2.2)) := by
        unfold khStep; rw [ite_eq_right hfound, hsep]
      rw [hstep_eq]
      have hcP := (sepOracle_none_iff hpar st.2.1).mp hsep
      refine ⟨hclen, hmshape, hmsym, hApd,
        (smul_le_smul_of_le_of_posSemidef PosSemidef.one h4lo).trans hAlo,
        hAhi.trans (smul_le_smul_of_le_of_posSemidef PosSemidef.one h4hi),
        fun j ↦ (hcbound j).trans (pow_le_pow_right₀ (by norm_num) (by omega)), ?_⟩
      simpa using hcP
    | some a =>
      have hsep_spec := sepOracle_some_spec hpar hsep
      obtain ⟨halen, ⟨jnz, hjnz⟩, hsep_lt⟩ := hsep_spec
      set A := matOfInt L p st.2.2
      set c := vecOfInt L p st.2.1
      set aR : Fin L → ℝ := fun j ↦ (a.getD j.1 0 : ℝ)
      have haR_ne : aR ≠ 0 := fun h0 ↦ hjnz (by
        have h := congrFun h0 jnz
        dsimp only [aR, Pi.zero_apply] at h; exact_mod_cast h)
      have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
      have h2p_eq : (par.2.2.1 : ℝ) = (2 : ℝ) ^ p := by rw [hpar.twoPowP_eq]; push_cast; rfl
      have h2p_toNat : par.2.2.1.toNat = 2 ^ p := by rw [hpar.twoPowP_eq, Int.toNat_natCast]
      have hmk_pos : 0 < R ^ 2 * ((4 : ℝ) ^ k)⁻¹ := by positivity
      have hstep_eq : khStep par st =
          (false, (khStepCNew L par.2.2.1 st.2.1 st.2.2 a, khStepMNew L st.2.2 a)) := by
        unfold khStep; rw [ite_eq_right hfound, hsep]
      rw [hstep_eq]
      set u := khStepU L st.2.2 a
      set q := ListMatrix.dotProduct L a u
      set s := Nat.sqrt (q.toNat * par.2.2.1.toNat)
      set nZ : ℤ := (L : ℤ)
      set denomC : ℤ := (nZ + 1) * (s : ℤ)
      have hu_eq : ∀ i : Fin L, (u.getD i.1 0 : ℝ) = (2 : ℝ) ^ p * (A *ᵥ aR) i := fun i ↦ by
        simp only [u, khStepU]
        rw [list_getD_map_range L _ 0 i.1 i.2, listDotProduct_eq_sum_fin]
        simp only [mulVec, dotProduct, A, matOfInt, of_apply, aR, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [rowEntry]
        rw [← mul_assoc, mul_div_cancel₀ _ h2p.ne']
      have hq_eq : (q : ℝ) = (2 : ℝ) ^ p * (aR ⬝ᵥ (A *ᵥ aR)) := by
        dsimp only [q]
        rw [listDotProduct_eq_sum_fin]
        simp only [dotProduct, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hu_eq i]; simp only [aR]; ring
      have haa_ge1 : (1 : ℝ) ≤ aR ⬝ᵥ aR := by
        have hz : (1 : ℤ) ≤ |a.getD jnz.1 0| := Int.one_le_abs hjnz
        have hr : (1 : ℝ) ≤ |aR jnz| := by dsimp only [aR]; exact_mod_cast hz
        have h1 : (1 : ℝ) ≤ aR jnz * aR jnz := by
          have hsq : (1 : ℝ) ^ 2 ≤ |aR jnz| ^ 2 := pow_le_pow_left₀ zero_le_one hr 2
          simpa [sq_abs, sq] using hsq
        have h2 := Finset.single_le_sum (f := fun j : Fin L ↦ aR j * aR j)
          (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ jnz)
        exact h1.trans h2
      have hqR_lo : R ^ 2 * ((4 : ℝ) ^ k)⁻¹ ≤ aR ⬝ᵥ (A *ᵥ aR) := by
        have h := quad_le_of_le hAlo aR
        simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h
        calc R ^ 2 * ((4 : ℝ) ^ k)⁻¹ = R ^ 2 * ((4 : ℝ) ^ k)⁻¹ * 1 := (mul_one _).symm
          _ ≤ R ^ 2 * ((4 : ℝ) ^ k)⁻¹ * (aR ⬝ᵥ aR) :=
              mul_le_mul_of_nonneg_left haa_ge1 hmk_pos.le
          _ ≤ aR ⬝ᵥ (A *ᵥ aR) := h
      have hkp : k ≤ p + paramKR L := le_paramP_add_paramKR hk
      have hq_pos : 0 < q := by
        have hposR : (0 : ℝ) < (q : ℝ) := by
          rw [hq_eq]; exact mul_pos h2p (hmk_pos.trans_le hqR_lo)
        exact_mod_cast hposR
      have hqtn : (q.toNat : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq_pos.le
      have hs_sq_le : (s : ℝ) ^ 2 ≤ (q : ℝ) * (2 : ℝ) ^ p := by
        have h1 : s * s ≤ q.toNat * 2 ^ p := by
          simpa only [s, h2p_toNat] using Nat.sqrt_le (q.toNat * 2 ^ p)
        have h2 : (s : ℝ) ^ 2 ≤ (q.toNat : ℝ) * (2 : ℝ) ^ p := by rw [sq]; exact_mod_cast h1
        rwa [hqtn] at h2
      have hs_lt_succ : (q : ℝ) * (2 : ℝ) ^ p < ((s : ℝ) + 1) ^ 2 := by
        have h1 : q.toNat * 2 ^ p < (s + 1) * (s + 1) := by
          simpa only [s, h2p_toNat] using Nat.lt_succ_sqrt (q.toNat * 2 ^ p)
        have h2 : (q.toNat : ℝ) * (2 : ℝ) ^ p < ((s : ℝ) + 1) ^ 2 := by rw [sq]; exact_mod_cast h1
        rwa [hqtn] at h2
      have hs_ge : (2 : ℕ) ^ (p + paramKR L - k) ≤ s := by
        have hgeR : ((2 : ℝ) ^ (p + paramKR L - k)) ^ 2 ≤ (q : ℝ) * (2 : ℝ) ^ p := by
          have hrew : (q : ℝ) * (2 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p * (aR ⬝ᵥ (A *ᵥ aR)) := by
            rw [hq_eq]; ring
          rw [hrew]
          have hpow : ((2 : ℝ) ^ (p + paramKR L - k)) ^ 2 =
              (2 : ℝ) ^ p * (2 : ℝ) ^ p * (R ^ 2 * ((4 : ℝ) ^ k)⁻¹) := by
            dsimp only [R]
            rw [four_pow_eq_two_pow k, ← pow_mul, ← pow_mul, ← div_eq_mul_inv, mul_div_assoc',
              eq_div_iff (by positivity : (2 : ℝ) ^ (2 * k) ≠ 0), ← pow_add, ← pow_add, ← pow_add]
            congr 1; omega
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hqR_lo (by positivity)
        have hgeN : (2 : ℕ) ^ (p + paramKR L - k) * (2 : ℕ) ^ (p + paramKR L - k) ≤
            q.toNat * 2 ^ p := by
          have : (((2 : ℕ) ^ (p + paramKR L - k) * (2 : ℕ) ^ (p + paramKR L - k) : ℕ) : ℝ) ≤
              ((q.toNat * 2 ^ p : ℕ) : ℝ) := by
            push_cast; rw [hqtn]; simpa [sq] using hgeR
          exact_mod_cast this
        simpa only [s, h2p_toNat] using Nat.le_sqrt.mpr hgeN
      have hs_pos : 0 < s := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hs_ge
      set cNew := khStepCNew L par.2.2.1 st.2.1 st.2.2 a
      set mNew := khStepMNew L st.2.2 a
      set A' := matOfInt L p mNew
      set c' := vecOfInt L p cNew
      set Aex := centralCutShape A aR
      set cex := centralCutCenter A c aR
      set nR : ℝ := (L : ℝ)
      set α : ℝ := 1 + 1 / (4 * nR * (nR + 1))
      set η : ℝ := 1 / (32 * nR * (nR + 1))
      have hb_bound : ∀ i : Fin L, |centralCutDir A aR i| ≤ R * (2 : ℝ) ^ k := fun i ↦ by
        have hle := quad_le_of_le (vecMulVec_centralCutDir_le hApd haR_ne) (Pi.single i 1)
        have hhi := quad_le_of_le hAhi (Pi.single i 1)
        have hlhs : Pi.single i (1 : ℝ) ⬝ᵥ
            (vecMulVec (centralCutDir A aR) (centralCutDir A aR) *ᵥ Pi.single i 1) =
            (centralCutDir A aR i) ^ 2 := by
          simp [vecMulVec_apply, sq]
        have hrhs : Pi.single i (1 : ℝ) ⬝ᵥ
            (((R ^ 2 * (4 : ℝ) ^ k) • (1 : Matrix (Fin L) (Fin L) ℝ)) *ᵥ Pi.single i 1) =
            (R * (2 : ℝ) ^ k) ^ 2 := by
          simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_single,
            Pi.single_eq_same, mul_one]
          have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
            rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [mul_pow, h4k]
        rw [hlhs] at hle; rw [hrhs] at hhi
        exact le_of_sq_le_sq (by simpa [sq_abs] using hle.trans hhi) (by positivity)
      have hmNew_shape : IsTableShape L L mNew := by
        dsimp only [mNew, khStepMNew]; split_ifs <;> exact isTableShape_tabulateTable L L _
      have hmNew_sym : ∀ i < L, ∀ j < L, rowEntry mNew i j = rowEntry mNew j i := by
        intro i hi j hj
        dsimp only [mNew, khStepMNew]
        split_ifs
        · simp [rowEntry_tabulateTable_of_lt _ hi hj, rowEntry_tabulateTable_of_lt _ hj hi,
            hmsym i hi j hj]
        · simp only [rowEntry_tabulateTable_of_lt _ hi hj, rowEntry_tabulateTable_of_lt _ hj hi]
          rw [hmsym i hi j hj,
            mul_right_comm 2 ((khStepU L st.2.2 a).getD i 0) ((khStepU L st.2.2 a).getD j 0)]
      have hA'_err : ∀ i j : Fin L, |A' i j - (α • Aex) i j| ≤ ((2 : ℝ) ^ p)⁻¹ := by
        intro i j
        dsimp only [A', matOfInt, of_apply, mNew, khStepMNew]
        split_ifs with hL1
        · have hLeq1 : L = 1 := by simp only [decide_eq_true_eq] at hL1; omega
          have hcard1 : Fintype.card (Fin L) = 1 := by simp [hLeq1]
          have hAex1 : (α • Aex) i j = (9 / 32 : ℝ) * A i j := by
            rw [Matrix.smul_apply, smul_eq_mul, show Aex = ((1 : ℝ) / 4) • A from
              centralCutShape_of_card_eq_one hApd haR_ne hcard1, Matrix.smul_apply, smul_eq_mul]
            have hn1 : nR = 1 := by simp [nR, hLeq1]
            simp only [α, hn1]; ring
          rw [hAex1, rowEntry_tabulateTable_of_lt _ i.2 j.2]
          have hdiv := abs_intDiv_sub_div_le_one (9 * rowEntry st.2.2 i.1 j.1)
            (by norm_num : (0 : ℤ) < 32)
          have hrew : ((9 * rowEntry st.2.2 i.1 j.1 / 32 : ℤ) : ℝ) / (2 : ℝ) ^ p -
              9 / 32 * A i j =
              (((9 * rowEntry st.2.2 i.1 j.1 / 32 : ℤ) : ℝ) -
                ((9 * rowEntry st.2.2 i.1 j.1 : ℤ) : ℝ) / (32 : ℤ)) / (2 : ℝ) ^ p := by
            simp only [A, matOfInt, of_apply]; push_cast; ring
          rw [hrew, abs_div, abs_of_pos h2p, div_le_iff₀ h2p, inv_mul_cancel₀ h2p.ne']
          exact hdiv
        · have hLge2 : 2 ≤ L := by simp only [decide_eq_true_eq] at hL1; omega
          have hcard2 : 2 ≤ Fintype.card (Fin L) := by simp [hLge2]
          have hn2 : (2 : ℝ) ≤ nR := Nat.ofNat_le_cast.mpr hLge2
          set numFac : ℤ := (4 * nZ * (nZ + 1) + 1) * (nZ * nZ)
          set denM : ℤ := 4 * nZ * ((nZ + 1) * (nZ + 1)) * (nZ * nZ - 1) * q
          have hdenM_pos : 0 < denM := by
            have hnZ2 : 2 ≤ nZ := by dsimp only [nZ]; exact_mod_cast hLge2
            have h1 : 0 < nZ * nZ - 1 := by nlinarith only [hnZ2]
            have h2 : 0 < 4 * nZ * ((nZ + 1) * (nZ + 1)) := by nlinarith only [hnZ2]
            exact mul_pos (mul_pos h2 h1) hq_pos
          set numIJ : ℤ := numFac * ((nZ + 1) * q * rowEntry st.2.2 i.1 j.1 -
              2 * u.getD i.1 0 * u.getD j.1 0)
          have hAex2 : (α • Aex) i j = ((numIJ : ℝ) / (denM : ℝ)) / (2 : ℝ) ^ p := by
            have hshape := centralCutShape_of_two_le_card A aR hcard2
            have hqposR : 0 < aR ⬝ᵥ (A *ᵥ aR) := hmk_pos.trans_le hqR_lo
            have hdir : vecMulVec (centralCutDir A aR) (centralCutDir A aR) i j =
                ((A *ᵥ aR) i * (A *ᵥ aR) j) / (aR ⬝ᵥ (A *ᵥ aR)) := by
              simp only [vecMulVec_apply, centralCutDir, Pi.smul_apply, smul_eq_mul]
              have hsq : (√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ =
                  (aR ⬝ᵥ (A *ᵥ aR))⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt hqposR.le]
              calc (√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (A *ᵥ aR) i *
                    ((√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (A *ᵥ aR) j)
                  = (A *ᵥ aR) i * (A *ᵥ aR) j *
                      ((√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹ * (√(aR ⬝ᵥ (A *ᵥ aR)))⁻¹) := by ring
                _ = ((A *ᵥ aR) i * (A *ᵥ aR) j) / (aR ⬝ᵥ (A *ᵥ aR)) := by
                    rw [hsq, div_eq_mul_inv]
            rw [Matrix.smul_apply, smul_eq_mul, show Aex = centralCutShape A aR from rfl, hshape,
              Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
              hdir]
            have hMij : (rowEntry st.2.2 i.1 j.1 : ℝ) = (2 : ℝ) ^ p * A i j := by
              simp only [A, matOfInt, of_apply]; rw [mul_div_cancel₀ _ h2p.ne']
            have hnnR : nR ^ 2 - 1 ≠ 0 := by nlinarith only [hn2]
            simp only [numIJ, numFac, denM, α, nZ, Fintype.card_fin]
            push_cast
            rw [hq_eq, hu_eq i, hu_eq j, hMij]
            simp only [show (L : ℝ) = nR from rfl]
            field_simp
          rw [hAex2, rowEntry_tabulateTable_of_lt _ i.2 j.2]
          have hdiv := abs_intDiv_sub_div_le_one numIJ hdenM_pos
          have hrew : ((numIJ / denM : ℤ) : ℝ) / (2 : ℝ) ^ p -
              ((numIJ : ℝ) / (denM : ℝ)) / (2 : ℝ) ^ p =
              (((numIJ / denM : ℤ) : ℝ) - (numIJ : ℝ) / (denM : ℝ)) / (2 : ℝ) ^ p := by ring
          rw [hrew, abs_div, abs_of_pos h2p, div_le_iff₀ h2p, inv_mul_cancel₀ h2p.ne']
          exact hdiv
      have hL_err_le : (L : ℝ) * ((2 : ℝ) ^ p)⁻¹ ≤ η * (α * (R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4)) :=
        paramP_matrix_err_le hLpos hk
      have hAex_lo : (R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4) • (1 : Matrix (Fin L) (Fin L) ℝ) ≤ Aex := by
        have h1 := (centralCutShape_loewner_bounds hApd haR_ne).1
        have h2 := smul_le_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hAlo
        rw [smul_smul] at h2
        convert h2.trans h1 using 2; ring
      have hE_sym : (A' - α • Aex).IsSymm :=
        (matOfInt_isSymm L p mNew hmNew_sym).sub
          ((hApd.centralCutShape haR_ne).isHermitian.isSymm.smul α)
      obtain ⟨hE_lo, hE_hi⟩ := le_of_symm_entry_le hE_sym (by positivity) hA'_err
      simp only [Fintype.card_fin] at hE_lo hE_hi
      have hηAex : ((L : ℝ) * ((2 : ℝ) ^ p)⁻¹) • (1 : Matrix (Fin L) (Fin L) ℝ) ≤
          η • (α • Aex) := by
        calc ((L : ℝ) * ((2 : ℝ) ^ p)⁻¹) • (1 : Matrix (Fin L) (Fin L) ℝ)
            ≤ (η * (α * (R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4))) • (1 : Matrix (Fin L) (Fin L) ℝ) :=
              smul_le_smul_of_le_of_posSemidef PosSemidef.one hL_err_le
          _ = η • (α • ((R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4) • (1 : Matrix (Fin L) (Fin L) ℝ))) := by
              simp only [smul_smul]
          _ ≤ η • (α • Aex) :=
              smul_le_smul_of_nonneg (by positivity)
                (smul_le_smul_of_nonneg (by positivity) hAex_lo)
      have hA'_lo_sand : (1 - η) • (α • Aex) ≤ A' := by
        rw [sub_smul, one_smul, posSemidef_sub_iff_le]
        have heq : A' - (α • Aex - η • (α • Aex)) =
            (A' - α • Aex - (-((L : ℝ) * ((2 : ℝ) ^ p)⁻¹)) • 1) +
            (η • (α • Aex) - ((L : ℝ) * ((2 : ℝ) ^ p)⁻¹) • 1) := by
          simp only [neg_smul]; abel
        rw [heq]; exact hE_lo.add hηAex
      have hA'_hi_sand : A' ≤ (1 + η) • (α • Aex) := by
        rw [add_smul, one_smul, posSemidef_sub_iff_le]
        have heq : α • Aex + η • (α • Aex) - A' =
            (((L : ℝ) * ((2 : ℝ) ^ p)⁻¹) • 1 - (A' - α • Aex)) +
            (η • (α • Aex) - ((L : ℝ) * ((2 : ℝ) ^ p)⁻¹) • 1) := by abel
        rw [heq]; exact hE_hi.add hηAex
      have hdenomC_pos : 0 < denomC :=
        mul_pos (by dsimp only [nZ]; omega) (by exact_mod_cast hs_pos)
      have hc'_err : ∀ i : Fin L, |c' i - cex i| ≤ (2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p := by
        intro i
        have hcNew_i : c' i = c i -
            (((u.getD i.1 0 * par.2.2.1) / denomC : ℤ) : ℝ) / (2 : ℝ) ^ p := by
          dsimp only [c', c, vecOfInt, cNew, khStepCNew]
          rw [list_getD_map_range L _ 0 i.1 i.2]
          push_cast; ring
        have hcex_i : cex i = c i - (u.getD i.1 0 : ℝ) / ((nR + 1) * √((q : ℝ) * (2 : ℝ) ^ p)) := by
          simp only [cex, centralCutCenter, centralCutDir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Fintype.card_fin]
          have hsqrt : √((q : ℝ) * (2 : ℝ) ^ p) = (2 : ℝ) ^ p * √(aR ⬝ᵥ (A *ᵥ aR)) := by
            rw [hq_eq, mul_comm ((2 : ℝ) ^ p), mul_assoc, ← sq,
              Real.sqrt_mul (hmk_pos.trans_le hqR_lo).le, Real.sqrt_sq h2p.le, mul_comm]
          rw [hu_eq i, hsqrt]
          have hspos : 0 < √(aR ⬝ᵥ (A *ᵥ aR)) := Real.sqrt_pos.mpr (hmk_pos.trans_le hqR_lo)
          simp only [show (L : ℝ) = nR from rfl]
          field_simp
        have hdiff : c' i - cex i =
            (((u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ))) -
              (((u.getD i.1 0 * par.2.2.1) / denomC : ℤ) : ℝ) / (2 : ℝ) ^ p) +
            ((u.getD i.1 0 : ℝ) / ((nR + 1) * √((q : ℝ) * (2 : ℝ) ^ p)) -
              (u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ))) := by
          rw [hcNew_i, hcex_i]; ring
        have hterm1 : |((u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ))) -
            (((u.getD i.1 0 * par.2.2.1) / denomC : ℤ) : ℝ) / (2 : ℝ) ^ p| ≤
            1 / (2 : ℝ) ^ p := by
          have hdiv := abs_intDiv_sub_div_le_one (u.getD i.1 0 * par.2.2.1) hdenomC_pos
          have hrew : ((u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ))) -
              (((u.getD i.1 0 * par.2.2.1) / denomC : ℤ) : ℝ) / (2 : ℝ) ^ p =
              -((((u.getD i.1 0 * par.2.2.1) / denomC : ℤ) : ℝ) -
                ((u.getD i.1 0 * par.2.2.1 : ℤ) : ℝ) / (denomC : ℝ)) / (2 : ℝ) ^ p := by
            simp only [denomC, nZ, nR]; push_cast; rw [h2p_eq]; field_simp; ring
          rw [hrew, abs_div, abs_neg, abs_of_pos h2p]
          exact div_le_div_of_nonneg_right hdiv h2p.le
        have hterm2 : |(u.getD i.1 0 : ℝ) / ((nR + 1) * √((q : ℝ) * (2 : ℝ) ^ p)) -
            (u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ))| ≤ (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ p := by
          have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
          have hsqR : 0 < √((q : ℝ) * (2 : ℝ) ^ p) :=
            Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hq_pos) h2p)
          have hs_le_sq : (s : ℝ) ≤ √((q : ℝ) * (2 : ℝ) ^ p) :=
            (Real.le_sqrt (by positivity) (by positivity)).mpr hs_sq_le
          have hsq_lt_s1 : √((q : ℝ) * (2 : ℝ) ^ p) < (s : ℝ) + 1 :=
            (Real.sqrt_lt' (by positivity)).mpr hs_lt_succ
          have hrew : (u.getD i.1 0 : ℝ) / ((nR + 1) * √((q : ℝ) * (2 : ℝ) ^ p)) -
              (u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ)) =
              -(((u.getD i.1 0 : ℝ) / √((q : ℝ) * (2 : ℝ) ^ p)) *
                ((√((q : ℝ) * (2 : ℝ) ^ p) - (s : ℝ)) / ((nR + 1) * (s : ℝ)))) := by
            field_simp; ring
          have hb_eq : (u.getD i.1 0 : ℝ) / √((q : ℝ) * (2 : ℝ) ^ p) = centralCutDir A aR i := by
            have hsqrt : √((q : ℝ) * (2 : ℝ) ^ p) = (2 : ℝ) ^ p * √(aR ⬝ᵥ (A *ᵥ aR)) := by
              rw [hq_eq, mul_comm ((2 : ℝ) ^ p), mul_assoc, ← sq,
                Real.sqrt_mul (hmk_pos.trans_le hqR_lo).le, Real.sqrt_sq h2p.le, mul_comm]
            rw [hu_eq i, hsqrt, centralCutDir, Pi.smul_apply, smul_eq_mul]
            field_simp
          rw [hrew, abs_neg, abs_mul, hb_eq,
            abs_of_nonneg (div_nonneg (sub_nonneg.mpr hs_le_sq) (by positivity))]
          have hfrac : (√((q : ℝ) * (2 : ℝ) ^ p) - (s : ℝ)) / ((nR + 1) * (s : ℝ)) ≤
            1 / (s : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hsR]
            have h1n : (1 : ℝ) ≤ nR + 1 := by
              have : (0 : ℝ) ≤ nR := by positivity
              linarith only [this]
            nlinarith only [hsq_lt_s1, hsR, h1n]
          have hs_geR : (2 : ℝ) ^ (p + paramKR L - k) ≤ (s : ℝ) := by exact_mod_cast hs_ge
          calc |centralCutDir A aR i| *
                ((√((q : ℝ) * (2 : ℝ) ^ p) - (s : ℝ)) / ((nR + 1) * (s : ℝ)))
              ≤ (R * (2 : ℝ) ^ k) * (1 / (s : ℝ)) :=
                mul_le_mul (hb_bound i) hfrac (by positivity) (by positivity)
            _ ≤ (R * (2 : ℝ) ^ k) * (1 / (2 : ℝ) ^ (p + paramKR L - k)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact one_div_le_one_div_of_le (by positivity) hs_geR
            _ = (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ p := by
                simp only [R, mul_one_div]
                rw [div_eq_div_iff (by positivity) h2p.ne', ← pow_add, ← pow_add, ← pow_add]
                congr 1; omega
        calc |c' i - cex i|
            ≤ |((u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ))) -
                (((u.getD i.1 0 * par.2.2.1) / denomC : ℤ) : ℝ) / (2 : ℝ) ^ p| +
              |(u.getD i.1 0 : ℝ) / ((nR + 1) * √((q : ℝ) * (2 : ℝ) ^ p)) -
                (u.getD i.1 0 : ℝ) / ((nR + 1) * (s : ℝ))| := by
              rw [hdiff]; exact abs_add_le _ _
          _ ≤ 1 / (2 : ℝ) ^ p + (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ p := add_le_add hterm1 hterm2
          _ ≤ (2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p := by
              rw [← add_div, pow_succ]
              refine div_le_div_of_nonneg_right ?_ h2p.le
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := one_le_pow₀ (by norm_num)
              linarith only [h1]
      have hcerr : (c' - cex) ⬝ᵥ (Aex⁻¹ *ᵥ (c' - cex)) ≤ η ^ 2 := by
        have hAex_inv : Aex⁻¹ ≤ (4 * (4 : ℝ) ^ k / R ^ 2) • (1 : Matrix (Fin L) (Fin L) ℝ) := by
          have h := inv_le_inv_of_le (PosDef.one.smul (by positivity :
            0 < R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4)) hAex_lo
          have hinv : ((R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4) • (1 : Matrix (Fin L) (Fin L) ℝ))⁻¹ =
              (4 * (4 : ℝ) ^ k / R ^ 2) • (1 : Matrix (Fin L) (Fin L) ℝ) := by
            refine inv_eq_left_inv ?_
            rw [smul_mul_smul_comm, Matrix.one_mul]
            have : (4 * (4 : ℝ) ^ k / R ^ 2) * (R ^ 2 * ((4 : ℝ) ^ k)⁻¹ / 4) = 1 := by
              have hRpos : 0 < R := by positivity
              field_simp
            rw [this, one_smul]
          rwa [hinv] at h
        have hquad := quad_le_of_le hAex_inv (c' - cex)
        simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hquad
        have hsum_sq : (c' - cex) ⬝ᵥ (c' - cex) ≤
            (L : ℝ) * ((2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p) ^ 2 := by
          calc ∑ i : Fin L, (c' i - cex i) * (c' i - cex i)
              ≤ ∑ _i : Fin L, ((2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have h : |c' i - cex i| ^ 2 ≤ ((2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (hc'_err i) 2
                simpa [sq_abs, sq] using h
            _ = (L : ℝ) * ((2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p) ^ 2 := by simp
        exact hquad.trans ((mul_le_mul_of_nonneg_left hsum_sq (by positivity)).trans
          (paramP_center_err_le hLpos hk))
      obtain ⟨hA'pd, hsub_ex, hdet_lt, hA'_loA, hA'_hiA⟩ :=
        rounded_centralCut_containment_and_det (A' := A') (c' := c') hApd haR_ne
          (by simpa only [Fintype.card_fin] using hA'_lo_sand)
          (by simpa only [Fintype.card_fin] using hA'_hi_sand)
          (by simpa only [Fintype.card_fin] using hcerr)
      have hA'_lo : (R ^ 2 * ((4 : ℝ) ^ (k + 1))⁻¹) • (1 : Matrix (Fin L) (Fin L) ℝ) ≤ A' := by
        have h1 := smul_le_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hAlo
        rw [smul_smul] at h1
        have heq : R ^ 2 * ((4 : ℝ) ^ (k + 1))⁻¹ =
            1 / 4 * (((2 : ℝ) ^ paramKR par.2.1) ^ 2 * ((4 : ℝ) ^ k)⁻¹) := by
          dsimp only [R, L]; rw [pow_succ]; field_simp; ring
        rw [heq]; exact h1.trans hA'_loA
      have hA'_hi : A' ≤ (R ^ 2 * (4 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin L) (Fin L) ℝ) := by
        have h1 := smul_le_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) hAhi
        rw [smul_smul] at h1
        have heq : R ^ 2 * (4 : ℝ) ^ (k + 1) =
            4 * (((2 : ℝ) ^ paramKR par.2.1) ^ 2 * (4 : ℝ) ^ k) := by
          dsimp only [R, L]; rw [pow_succ]; ring
        rw [heq]; exact hA'_hiA.trans h1
      have hc'_bound : ∀ j : Fin L, |c' j| ≤ (2 : ℝ) ^ (paramKR L + (k + 1) + 1) := fun j ↦ by
        have herr_le1 : (2 : ℝ) ^ (2 * k + 1) / (2 : ℝ) ^ p ≤ 1 := by
          rw [div_le_one h2p]
          exact pow_le_pow_right₀ (by norm_num) (two_mul_add_one_le_paramP hk)
        have hcex_diff : |cex j - c j| ≤ R * (2 : ℝ) ^ k := by
          have h1 : cex j - c j = -(((L : ℝ) + 1)⁻¹ * centralCutDir A aR j) := by
            simp [cex, centralCutCenter, Fintype.card_fin]
          rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((L : ℝ) + 1)⁻¹)]
          have h1L : (1 : ℝ) ≤ (L : ℝ) + 1 := by
            have : (0 : ℝ) ≤ (L : ℝ) := by positivity
            linarith only [this]
          calc ((L : ℝ) + 1)⁻¹ * |centralCutDir A aR j|
              ≤ 1 * (R * (2 : ℝ) ^ k) :=
                mul_le_mul (inv_le_one_of_one_le₀ h1L) (hb_bound j) (abs_nonneg _) zero_le_one
            _ = R * (2 : ℝ) ^ k := one_mul _
        have h1le : (1 : ℝ) ≤ R * (2 : ℝ) ^ k := by
          have hR1 : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
          have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith only [hR1, h2k]
        have hRk : R * (2 : ℝ) ^ k = (2 : ℝ) ^ (paramKR L + k) := by simp only [R, pow_add]
        calc |c' j| = |(c' j - cex j) + (cex j - c j) + c j| := by ring_nf
          _ ≤ |c' j - cex j| + |cex j - c j| + |c j| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ 1 + R * (2 : ℝ) ^ k + (2 : ℝ) ^ (paramKR L + k + 1) :=
              add_le_add (add_le_add ((hc'_err j).trans herr_le1) hcex_diff) (hcbound j)
          _ ≤ (2 : ℝ) ^ (paramKR L + k + 1) + (2 : ℝ) ^ (paramKR L + k + 1) := by
              rw [hRk] at h1le ⊢
              have hsucc : (2 : ℝ) ^ (paramKR L + k + 1) = (2 : ℝ) ^ (paramKR L + k) * 2 :=
                pow_succ _ _
              linarith only [h1le, hsucc]
          _ = (2 : ℝ) ^ (paramKR L + (k + 1) + 1) := by
              rw [show paramKR L + (k + 1) + 1 = (paramKR L + k + 1) + 1 by omega, pow_succ]
              ring
      have hPsub' : perturbedPolytope par.1 L ⊆ ellipsoid A' c' := fun x hx ↦
        hsub_ex (ellipsoid_inter_halfspace_subset hApd haR_ne c ⟨hPsub hx, (hsep_lt x hx).le⟩)
      have hdet' : A'.det ≤ Real.exp (-((k + 1 : ℕ) : ℝ) / (2 * ((L : ℝ) + 1))) * (R ^ 2) ^ L := by
        calc A'.det ≤ Real.exp (-1 / (2 * ((L : ℝ) + 1))) * A.det := by
              simpa [Fintype.card_fin] using hdet_lt.le
          _ ≤ Real.exp (-1 / (2 * ((L : ℝ) + 1))) *
                (Real.exp (-(k : ℝ) / (2 * ((L : ℝ) + 1))) * (R ^ 2) ^ L) :=
              mul_le_mul_of_nonneg_left hdetk (Real.exp_pos _).le
          _ = Real.exp (-((k + 1 : ℕ) : ℝ) / (2 * ((L : ℝ) + 1))) * (R ^ 2) ^ L := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      exact ⟨by simp [cNew, khStepCNew, L], hmNew_shape, hmNew_sym, hA'pd, hA'_lo, hA'_hi,
        hc'_bound,
        by dsimp only [L]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hPsub', hdet'⟩⟩

/-- **Exact soundness and completeness of Khachiyan's ellipsoid decider**:
`khachiyanDecide C = true ↔ C ∈ Cslib.Complexity.LPFeasibility`. -/
theorem khachiyanDecide_eq_true_iff (C : List LinearInequality) :
    khachiyanDecide C = true ↔ C ∈ LPFeasibility := by
  unfold khachiyanDecide
  by_cases hpre : preCheckInfeas C = true
  · rw [ite_eq_left hpre]
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h (notMem_of_preCheckInfeas hpre)⟩
  · have hpreF : preCheckInfeas C = false := Bool.eq_false_iff.mpr hpre
    rw [ite_eq_right hpre, nonzeroRows_equiv hpreF]
    by_cases hemp : (nonzeroRows C).isEmpty = true
    · rw [ite_eq_left hemp]
      have hnil : nonzeroRows C = [] := List.isEmpty_iff.mp hemp
      rw [hnil]
      exact ⟨fun _ ↦ ⟨0, fun _ hc ↦ by simp at hc⟩, fun _ ↦ rfl⟩
    · have hempF : (nonzeroRows C).isEmpty = false := Bool.eq_false_iff.mpr hemp
      rw [ite_eq_right hemp]
      set par := mkKhParams C
      have hpar : KhParamsGood C par := mkKhParams_good C
      set L := par.2.1
      have hLeq : L = (LPFeasibility.encSystem C).length := hpar.dim_eq
      set p := paramP L
      set N := paramN L
      set C' := par.1
      have hC'eq : C' = nonzeroRows C := hpar.rows_eq
      have hLpos : 1 ≤ L := by
        have hcl : 1 ≤ C.length := by
          cases C with
          | nil => simp [nonzeroRows] at hempF
          | cons _ _ => simp
        rw [hLeq]; exact hcl.trans (length_le_length_encList _ _)
      have hm : C'.length ≤ L := by
        rw [hC'eq, hLeq]
        exact (List.length_filter_le _ _).trans (length_le_length_encList _ _)
      have hrow : ∀ c ∈ C', c.coeffs.length ≤ L := fun c hc ↦ by
        rw [hC'eq] at hc; rw [hLeq]
        exact coeffs_length_le_encSystem (List.mem_filter.mp hc).1
      have hA : ∀ i j, |LPFeasibility.matrix C' L i j| ≤ ((2 ^ L : ℕ) : ℤ) := fun i j ↦ by
        simp only [LPFeasibility.matrix, of_apply]
        by_cases hj : (j : ℕ) < C'[i.1].coeffs.length
        · have hmem : C'[i.1] ∈ nonzeroRows C := hC'eq ▸ List.getElem_mem i.2
          have h1 := abs_entry_le_two_pow_len (List.mem_filter.mp hmem).1
            (Or.inl (List.getD_mem 0 hj))
          rwa [← hLeq] at h1
        · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity
      have hb : ∀ i, |LPFeasibility.rhs C' i| ≤ ((2 ^ L : ℕ) : ℤ) := fun i ↦ by
        have hmem : C'[i.1] ∈ nonzeroRows C := hC'eq ▸ List.getElem_mem i.2
        have h1 := abs_entry_le_two_pow_len (List.mem_filter.mp hmem).1 (Or.inr rfl)
        rwa [← hLeq] at h1
      have hinit_eq : mkKhInit C = mkKhInitOf L ((2 ^ (2 * paramKR L + paramP L) : ℕ) : ℤ) := rfl
      have htrace : ∀ k ≤ N, KhInvariant par k ((khStep par)^[k] (mkKhInit C)) := by
        intro k hk
        induction k with
        | zero =>
          rw [Function.iterate_zero_apply, hinit_eq]
          exact khInvariant_init hpar rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact khInvariant_step hpar hLpos (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))
      have hN := htrace N le_rfl
      obtain ⟨-, -, -, hApd, -, -, -, hmain⟩ := hN
      dsimp only
      rw [← hC'eq, ← hLeq]
      constructor
      · intro htrue
        rw [ite_eq_left htrue] at hmain
        by_contra hinfeas
        have hempP := perturbedPolytope_empty_of_notMem hm hrow hA hb hinfeas
        rw [hempP] at hmain
        exact hmain
      · intro hfeas
        by_contra hfalse
        rw [ite_eq_right hfalse] at hmain
        obtain ⟨hPsub, hdetN⟩ := hmain
        obtain ⟨z, hball⟩ := exists_ball_subset_perturbedPolytope hm hrow hA hb hfeas
        exact ellipsoid_volume_contradiction hLpos hApd (hball.trans hPsub) hdetN

end DiscreteEllipsoid

/-! ### Part 2: Polynomial-time Turing-machine certificate and `LPFeasibility ∈ P` -/

section PolyTimeProof

private abbrev encKhParams : KhParams ↪ List Bool :=
  encPair LPFeasibility.encSystem
    (encPair encUnary (encPair encIntBin (encPair encIntBin encIntBin)))

private abbrev encKhState : KhState ↪ List Bool :=
  encPair encBool (encPair (encList encIntBin) encIntTable)

private theorem listDotProduct_polyTime {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    {l w : α → List ℤ} (hn : ComputableInPolyTime n input encUnary)
    (hl : ComputableInPolyTime l input (encList encIntBin))
    (hw : ComputableInPolyTime w input (encList encIntBin)) :
    ComputableInPolyTime (fun a ↦ ListMatrix.dotProduct (n a) (l a) (w a)) input encIntBin :=
  listDotProduct.comp (hn.prod (hl.prod hw))

attribute [local fun_prop] listDotProduct_polyTime

attribute [local fun_prop] computableInPolyTime_paramE computableInPolyTime_paramKD
  computableInPolyTime_paramKR computableInPolyTime_paramKr computableInPolyTime_paramN
  computableInPolyTime_paramP

private theorem computableInPolyTime_isZeroRow :
    ComputableInPolyTime isZeroRow encLinearInequality encBool := by unfold isZeroRow; fun_prop

private theorem computableInPolyTime_preCheckInfeas :
    ComputableInPolyTime preCheckInfeas LPFeasibility.encSystem encBool := by
  unfold preCheckInfeas isZeroRow; apply anyWithInput id'; fun_prop

private theorem computableInPolyTime_nonzeroRows :
    ComputableInPolyTime nonzeroRows LPFeasibility.encSystem LPFeasibility.encSystem := by
  unfold nonzeroRows isZeroRow; apply filterWithInput id'; fun_prop

private theorem computableInPolyTime_unitVec :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℤ ↦ unitVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encIntBin) (encList encIntBin) := by
  unfold unitVec; apply mapWithInput (by fun_prop); fun_prop

attribute [local fun_prop] computableInPolyTime_isZeroRow computableInPolyTime_preCheckInfeas
  computableInPolyTime_nonzeroRows

private theorem computableInPolyTime_mkKhParams :
    ComputableInPolyTime mkKhParams LPFeasibility.encSystem encKhParams := by
  have hlen : ComputableInPolyTime (fun C : List LinearInequality ↦
      (LPFeasibility.encSystem C).length) LPFeasibility.encSystem encUnary :=
    encoding_length LPFeasibility.encSystem
  have hpow : ∀ {f : List LinearInequality → ℕ},
      ComputableInPolyTime f LPFeasibility.encSystem encUnary →
      ComputableInPolyTime (fun C ↦ ((2 ^ f C : ℕ) : ℤ)) LPFeasibility.encSystem encIntBin :=
    fun hf ↦ intBin_natCast.comp (binary_two_pow.comp hf)
  unfold mkKhParams
  refine computableInPolyTime_nonzeroRows.prod (hlen.prod ?_)
  have hP := hpow (computableInPolyTime_paramP.comp hlen)
  have hPD := hpow (unary_sub.comp ((computableInPolyTime_paramP.comp hlen).prod
    (computableInPolyTime_paramKD.comp hlen)))
  have hE := hpow (computableInPolyTime_paramE.comp hlen)
  exact hP.prod (hPD.prod (intBin_mul' (intBin_add' hE (const 1)) hP))

private theorem computableInPolyTime_mkKhInit :
    ComputableInPolyTime mkKhInit LPFeasibility.encSystem encKhState := by
  have hlen : ComputableInPolyTime (fun C : List LinearInequality ↦
      (LPFeasibility.encSystem C).length) LPFeasibility.encSystem encUnary :=
    encoding_length LPFeasibility.encSystem
  have hdiag : ComputableInPolyTime (fun C : List LinearInequality ↦
      ((2 ^ (2 * paramKR (LPFeasibility.encSystem C).length +
        paramP (LPFeasibility.encSystem C).length) : ℕ) : ℤ))
      LPFeasibility.encSystem encIntBin :=
    intBin_natCast.comp (binary_two_pow.comp
      (unary_add' (unary_mul' (const 2) (computableInPolyTime_paramKR.comp hlen))
        (computableInPolyTime_paramP.comp hlen)))
  unfold mkKhInit mkKhInitOf
  refine (const false).prod ((replicate hlen (const (0 : ℤ))).prod ?_)
  apply computableInPolyTime_tabulateTable hlen hlen
  have hctx : ComputableInPolyTime (fun p : TableIndex (List LinearInequality) ↦ p.ctx)
      (encPair (encPair LPFeasibility.encSystem encUnary) encUnary) LPFeasibility.encSystem := by
    fun_prop
  have hrow : ComputableInPolyTime (fun p : TableIndex (List LinearInequality) ↦ p.row)
      (encPair (encPair LPFeasibility.encSystem encUnary) encUnary) encUnary := by fun_prop
  have hcol : ComputableInPolyTime (fun p : TableIndex (List LinearInequality) ↦ p.col)
      (encPair (encPair LPFeasibility.encSystem encUnary) encUnary) encUnary := by fun_prop
  exact (unary_eq' hrow hcol).ite' (hdiag.comp hctx) (const (0 : ℤ))

private theorem computableInPolyTime_sepOracle :
    ComputableInPolyTime (fun p : KhParams × List ℤ ↦ sepOracle p.1 p.2)
      (encPair encKhParams (encList encIntBin)) (encOption (encList encIntBin)) := by
  have hf1 : ComputableInPolyTime (fun p : KhParams × List ℤ ↦ p.1.1.find? fun c ↦
        decide (c.bound * p.1.2.2.1 + p.1.2.2.2.1 < ListMatrix.dotProduct p.1.2.1 c.coeffs p.2))
      (encPair encKhParams (encList encIntBin)) (encOption encLinearInequality) := by
    apply findWithInput (by fun_prop); fun_prop
  have hf2 : ComputableInPolyTime (fun p : KhParams × List ℤ ↦
      (List.range p.1.2.1).find? fun j ↦ decide (p.1.2.2.2.2 < p.2.getD j 0))
      (encPair encKhParams (encList encIntBin)) (encOption encUnary) := by
    apply findWithInput (by fun_prop); fun_prop
  have hf3 : ComputableInPolyTime (fun p : KhParams × List ℤ ↦
      (List.range p.1.2.1).find? fun j ↦ decide (p.1.2.2.2.2 < -(p.2.getD j 0)))
      (encPair encKhParams (encList encIntBin)) (encOption encUnary) := by
    apply findWithInput (by fun_prop); fun_prop
  have hsome1 : ComputableInPolyTime (fun q : (KhParams × List ℤ) × LinearInequality ↦
      some ((List.range q.1.1.2.1).map fun j ↦ q.2.coeffs.getD j 0))
      (encPair (encPair encKhParams (encList encIntBin)) encLinearInequality)
      (encOption (encList encIntBin)) := by
    apply (optionSome (encList encIntBin)).comp; apply mapWithInput (by fun_prop); fun_prop
  have hL_q : ComputableInPolyTime (fun q : (KhParams × List ℤ) × ℕ ↦ q.1.1.2.1)
      (encPair (encPair encKhParams (encList encIntBin)) encUnary) encUnary := by fun_prop
  have hsome2 := (optionSome (encList encIntBin)).comp
    (computableInPolyTime_unitVec.comp ((hL_q.prod (snd _ _)).prod (const 1)))
  have hsome3 := (optionSome (encList encIntBin)).comp
    (computableInPolyTime_unitVec.comp ((hL_q.prod (snd _ _)).prod (const (-1))))
  have hbranch3 := optionElimWithInput
    (body := fun (p : KhParams × List ℤ) (j : ℕ) ↦ some (unitVec p.1.2.1 j (-1)))
    hf3 (const (encOut := encOption (encList encIntBin)) none) hsome3
  have hbranch2 := optionElimWithInput
    (body := fun (p : KhParams × List ℤ) (j : ℕ) ↦ some (unitVec p.1.2.1 j 1))
    hf2 hbranch3 hsome2
  have hbranch1 := optionElimWithInput
    (body := fun (p : KhParams × List ℤ) (c : LinearInequality) ↦
      some ((List.range p.1.2.1).map fun j ↦ c.coeffs.getD j 0))
    hf1 hbranch2 hsome1
  refine hbranch1.of_enc_eq fun p ↦ congrArg (encOption (encList encIntBin)) ?_
  unfold sepOracle
  cases p.1.1.find? _ <;> simp only [Option.elim]
  cases (List.range p.1.2.1).find? (fun j ↦ decide (p.1.2.2.2.2 < p.2.getD j 0))
  · cases (List.range p.1.2.1).find? (fun j ↦ decide (p.1.2.2.2.2 < -(p.2.getD j 0))) <;> rfl
  · rfl

private theorem computableInPolyTime_khStepU :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ ↦ khStepU p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntTable) (encList encIntBin)) (encList encIntBin) := by
  unfold khStepU
  apply mapWithInput (range.comp ((fst _ _).fst'))
  fun_prop

private theorem computableInPolyTime_khStepCNew :
    ComputableInPolyTime
      (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ ↦
        khStepCNew p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encUnary encIntBin) (encPair (encList encIntBin) encIntTable))
        (encList encIntBin))
      (encList encIntBin) := by
  let encIn := encPair
    (encPair (encPair encUnary encIntBin) (encPair (encList encIntBin) encIntTable))
    (encList encIntBin)
  have hL : ComputableInPolyTime (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ ↦
      p.1.1.1) encIn encUnary := ((fst _ _).fst').fst'
  have h2p : ComputableInPolyTime (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ ↦
      p.1.1.2) encIn encIntBin := ((fst _ _).fst').snd'
  have hcInt : ComputableInPolyTime (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ ↦
      p.1.2.1) encIn (encList encIntBin) := ((fst _ _).snd').fst'
  have hmInt : ComputableInPolyTime (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ ↦
      p.1.2.2) encIn encIntTable := ((fst _ _).snd').snd'
  have ha : ComputableInPolyTime (fun p : ((ℕ × ℤ) × (List ℤ × List (List ℤ))) × List ℤ ↦
      p.2) encIn (encList encIntBin) := snd _ _
  have hu := computableInPolyTime_khStepU.comp ((hL.prod hmInt).prod ha)
  have hq := listDotProduct_polyTime hL ha hu
  have hdenom := intBin_mul' (intBin_add' (intBin_natCast_unary.comp hL) (const 1))
    (intBin_natCast.comp
      (binary_sqrt' (binary_mul' (intBin_toNat.comp hq) (intBin_toNat.comp h2p))))
  unfold khStepCNew
  apply mapWithInput (range.comp hL)
  have hp := fst encIn encUnary
  have hi := snd encIn encUnary
  exact intBin_sub' (listGetDWithInput (hcInt.comp hp) hi 0)
    (intBin_div' (intBin_mul' (listGetDWithInput (hu.comp hp) hi 0) (h2p.comp hp)) (hdenom.comp hp))

private theorem computableInPolyTime_khStepMNew :
    ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ ↦ khStepMNew p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encIntTable) (encList encIntBin)) encIntTable := by
  let encIn := encPair (encPair encUnary encIntTable) (encList encIntBin)
  have hL : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ ↦ p.1.1)
      encIn encUnary := (fst _ _).fst'
  have hmInt : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ ↦ p.1.2)
      encIn encIntTable := (fst _ _).snd'
  have ha : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ ↦ p.2)
      encIn (encList encIntBin) := snd _ _
  have hu := computableInPolyTime_khStepU
  have hq := listDotProduct_polyTime hL ha hu
  have hm1 : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ ↦
      tabulateTable p.1.1 p.1.1 fun i j ↦ (9 * rowEntry p.1.2 i j) / 32) encIn encIntTable := by
    apply computableInPolyTime_tabulateTable hL hL
    let encT := encPair (encPair encIn encUnary) encUnary
    have hctx : ComputableInPolyTime (fun w : TableIndex ((ℕ × List (List ℤ)) × List ℤ) ↦ w.ctx)
        encT encIn := (fst _ _).fst'
    have hi : ComputableInPolyTime (fun w : TableIndex ((ℕ × List (List ℤ)) × List ℤ) ↦ w.row)
        encT encUnary := (fst _ _).snd'
    have hj : ComputableInPolyTime (fun w : TableIndex ((ℕ × List (List ℤ)) × List ℤ) ↦ w.col)
        encT encUnary := snd _ _
    exact intBin_div' (intBin_mul' (const 9)
      (computableInPolyTime_rowEntry (hmInt.comp hctx) hi hj)) (const 32)
  have hm2 : ComputableInPolyTime (fun p : (ℕ × List (List ℤ)) × List ℤ ↦
      let u := khStepU p.1.1 p.1.2 p.2
      let q := ListMatrix.dotProduct p.1.1 p.2 u
      let nZ : ℤ := (p.1.1 : ℤ)
      let numFac : ℤ := (4 * nZ * (nZ + 1) + 1) * (nZ * nZ)
      let denM : ℤ := 4 * nZ * ((nZ + 1) * (nZ + 1)) * (nZ * nZ - 1) * q
      tabulateTable p.1.1 p.1.1 fun i j ↦
        (numFac * ((nZ + 1) * q * rowEntry p.1.2 i j - 2 * u.getD i 0 * u.getD j 0)) / denM)
      encIn encIntTable := by
    apply computableInPolyTime_tabulateTable hL hL
    let encT := encPair (encPair encIn encUnary) encUnary
    have hctx : ComputableInPolyTime (fun w : TableIndex ((ℕ × List (List ℤ)) × List ℤ) ↦ w.ctx)
        encT encIn := (fst _ _).fst'
    have hi : ComputableInPolyTime (fun w : TableIndex ((ℕ × List (List ℤ)) × List ℤ) ↦ w.row)
        encT encUnary := (fst _ _).snd'
    have hj : ComputableInPolyTime (fun w : TableIndex ((ℕ × List (List ℤ)) × List ℤ) ↦ w.col)
        encT encUnary := snd _ _
    have hnZ := intBin_natCast_unary.comp (hL.comp hctx)
    have hq' := hq.comp hctx
    have hu_i := listGetDWithInput (hu.comp hctx) hi 0
    have hu_j := listGetDWithInput (hu.comp hctx) hj 0
    have hm_ij := computableInPolyTime_rowEntry (hmInt.comp hctx) hi hj
    have hnumFac := intBin_mul'
      (intBin_add' (intBin_mul' (intBin_mul' (const 4) hnZ) (intBin_add' hnZ (const 1))) (const 1))
      (intBin_mul' hnZ hnZ)
    have hdenM := intBin_mul'
      (intBin_mul' (intBin_mul' (intBin_mul' (const 4) hnZ)
          (intBin_mul' (intBin_add' hnZ (const 1)) (intBin_add' hnZ (const 1))))
        (intBin_sub' (intBin_mul' hnZ hnZ) (const 1))) hq'
    exact intBin_div' (intBin_mul' hnumFac (intBin_sub'
      (intBin_mul' (intBin_mul' (intBin_add' hnZ (const 1)) hq') hm_ij)
      (intBin_mul' (intBin_mul' (const 2) hu_i) hu_j))) hdenM
  unfold khStepMNew
  exact (unary_le.comp (hL.prod (const 1))).ite' hm1 hm2

private theorem computableInPolyTime_khStep :
    ComputableInPolyTime (fun p : KhParams × KhState ↦ khStep p.1 p.2)
      (encPair encKhParams encKhState) encKhState := by
  let encPS := encPair encKhParams encKhState
  let encPSA := encPair encPS (encList encIntBin)
  have hpar : ComputableInPolyTime (fun p : KhParams × KhState ↦ p.1) encPS encKhParams := fst _ _
  have hst : ComputableInPolyTime (fun p : KhParams × KhState ↦ p.2) encPS encKhState := snd _ _
  have hsep := computableInPolyTime_sepOracle.comp (hpar.prod (hst.snd'.fst'))
  have hps : ComputableInPolyTime (fun r : (KhParams × KhState) × List ℤ ↦ r.1) encPSA encPS :=
    fst _ _
  have ha : ComputableInPolyTime (fun r : (KhParams × KhState) × List ℤ ↦ r.2)
      encPSA (encList encIntBin) := snd _ _
  have hL := (hpar.comp hps).snd'.fst'
  have h2p := (hpar.comp hps).snd'.snd'.fst'
  have hcInt := (hst.comp hps).snd'.fst'
  have hmInt := (hst.comp hps).snd'.snd'
  have hcNew := computableInPolyTime_khStepCNew.comp
    (((hL.prod h2p).prod (hcInt.prod hmInt)).prod ha)
  have hmNew := computableInPolyTime_khStepMNew.comp ((hL.prod hmInt).prod ha)
  have hsome : ComputableInPolyTime (fun r : (KhParams × KhState) × List ℤ ↦
      ((false, (khStepCNew r.1.1.2.1 r.1.1.2.2.1 r.1.2.2.1 r.1.2.2.2 r.2,
        khStepMNew r.1.1.2.1 r.1.2.2.2 r.2)) : KhState)) encPSA encKhState :=
    (const (encOut := encBool) false).prod (hcNew.prod hmNew)
  have hnone := (const (encOut := encBool) true).prod hst.snd'
  have hfull := (hst.fst').ite' hst
    (optionElimWithInput (body := fun (p : KhParams × KhState) (a : List ℤ) ↦
      ((false, (khStepCNew p.1.2.1 p.1.2.2.1 p.2.2.1 p.2.2.2 a,
        khStepMNew p.1.2.1 p.2.2.2 a)) : KhState)) hsep hnone hsome)
  refine hfull.of_enc_eq fun p ↦ congrArg encKhState ?_
  unfold khStep
  by_cases h1 : p.2.1 = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, Function.comp_apply]
    cases sepOracle p.1 p.2.2.1 <;> rfl

private lemma length_encIntBin_le_of_abs_le {z : ℤ} {B : ℕ} (hz : |z| ≤ ((2 ^ B : ℕ) : ℤ)) :
    (encIntBin z).length ≤ B + 2 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ B := by grind
  have h2 : z.natAbs.size ≤ B + 1 :=
    Nat.size_le.mpr (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private lemma length_encList_intBin_le {l : List ℤ} {B : ℕ}
    (hl : ∀ z ∈ l, |z| ≤ ((2 ^ B : ℕ) : ℤ)) :
    (encList encIntBin l).length ≤ l.length * (2 * B + 5) := by
  refine (length_encList_le encIntBin l (b := B + 2) fun z hz ↦
    length_encIntBin_le_of_abs_le (hl z hz)).trans (le_of_eq ?_)
  ring

private lemma khState_encoding_length_le {par : KhParams} {k : ℕ}
    {st : KhState} (hk : k ≤ paramN par.2.1) (hinv : KhInvariant par k st) :
    let L := par.2.1
    let B := paramP L + 2 * paramKR L + 2 * paramN L + 1
    (encKhState st).length ≤
      4 + 2 * (L * (2 * B + 5)) + L * (2 * (L * (2 * B + 5)) + 1) := by
  set L := par.2.1
  set p := paramP L
  set N := paramN L
  set R : ℝ := (2 : ℝ) ^ paramKR L
  set B := p + 2 * paramKR L + 2 * N + 1
  obtain ⟨hclen, hmshape, -, hApd, -, hAhi, hcbound, -⟩ := hinv
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hc_abs : ∀ z ∈ st.2.1, |z| ≤ ((2 ^ B : ℕ) : ℤ) := fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hjL : j < L := by omega
    have h1 := hcbound ⟨j, hjL⟩
    dsimp only [vecOfInt] at h1
    rw [List.getD_eq_getElem _ _ hj, abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at h1
    have h2 : |(st.2.1[j] : ℝ)| ≤ (2 : ℝ) ^ B := by
      calc |(st.2.1[j] : ℝ)| ≤ (2 : ℝ) ^ (paramKR L + k + 1) * (2 : ℝ) ^ p := h1
        _ = (2 : ℝ) ^ (paramKR L + k + 1 + p) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) (by simp only [B]; omega)
    exact_mod_cast h2
  have hm_abs : ∀ row ∈ st.2.2, ∀ z ∈ row, |z| ≤ ((2 ^ B : ℕ) : ℤ) := fun row hrow z hz ↦ by
    obtain ⟨i, j, hi, hj, heq⟩ := exists_rowEntry_eq_of_mem hrow hz
    have hiL : i < L := by have := hmshape.1; omega
    have hjL : j < L := by have := hmshape.2 row hrow; omega
    have hdiag : ∀ t : Fin L, matOfInt L p st.2.2 t t ≤ R ^ 2 * (4 : ℝ) ^ k := fun t ↦ by
      have h := quad_le_of_le hAhi (Pi.single t 1)
      simpa [smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_single, Pi.single_eq_same] using h
    have hcs := hApd.star_dotProduct_mulVec_mul_le (Pi.single ⟨i, hiL⟩ 1) (Pi.single ⟨j, hjL⟩ 1)
    simp only [star_trivial, mulVec_single, op_smul_eq_smul, one_smul, single_dotProduct,
      col_apply, one_mul] at hcs
    have hij_sq : (matOfInt L p st.2.2 ⟨i, hiL⟩ ⟨j, hjL⟩) ^ 2 ≤ (R ^ 2 * (4 : ℝ) ^ k) ^ 2 := by
      have h1 : 0 ≤ matOfInt L p st.2.2 ⟨j, hjL⟩ ⟨j, hjL⟩ := by
        have := hApd.posSemidef.dotProduct_mulVec_nonneg (Pi.single ⟨j, hjL⟩ 1)
        simpa [mulVec_single, op_smul_eq_smul, one_smul, single_dotProduct, col_apply] using this
      have hprod := mul_le_mul (hdiag ⟨i, hiL⟩) (hdiag ⟨j, hjL⟩) h1 (by positivity)
      have hsq1 : (matOfInt L p st.2.2 ⟨i, hiL⟩ ⟨j, hjL⟩) ^ 2 =
          matOfInt L p st.2.2 ⟨i, hiL⟩ ⟨j, hjL⟩ * matOfInt L p st.2.2 ⟨i, hiL⟩ ⟨j, hjL⟩ := sq _
      have hsq2 : (R ^ 2 * (4 : ℝ) ^ k) ^ 2 =
          (R ^ 2 * (4 : ℝ) ^ k) * (R ^ 2 * (4 : ℝ) ^ k) := sq _
      linarith only [hcs, hprod, hsq1, hsq2]
    have hij : |matOfInt L p st.2.2 ⟨i, hiL⟩ ⟨j, hjL⟩| ≤ R ^ 2 * (4 : ℝ) ^ k :=
      le_of_sq_le_sq (by simpa [sq_abs] using hij_sq) (by positivity)
    dsimp only [matOfInt, of_apply] at hij
    rw [heq, abs_div, abs_of_pos h2p, div_le_iff₀ h2p] at hij
    have hzR : |(z : ℝ)| ≤ (2 : ℝ) ^ B := by
      calc |(z : ℝ)| ≤ R ^ 2 * (4 : ℝ) ^ k * (2 : ℝ) ^ p := hij
        _ = (2 : ℝ) ^ (2 * paramKR L + 2 * k + p) := by
            rw [four_pow_eq_two_pow k]
            simp only [R, ← pow_mul, mul_comm (paramKR L) 2, ← pow_add]
        _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) (by simp only [B]; omega)
    exact_mod_cast hzR
  have hc_enc : (encList encIntBin st.2.1).length ≤ L * (2 * B + 5) := by
    have := length_encList_intBin_le hc_abs; rwa [hclen] at this
  have hm_enc : (encIntTable st.2.2).length ≤ L * (2 * (L * (2 * B + 5)) + 1) := by
    have hrow_le : ∀ row ∈ st.2.2, (encList encIntBin row).length ≤ L * (2 * B + 5) :=
      fun row hrow ↦ by
        have := length_encList_intBin_le (hm_abs row hrow); rwa [hmshape.2 row hrow] at this
    have := length_encList_le (encList encIntBin) st.2.2 hrow_le
    rwa [hmshape.1] at this
  have hb_enc : (encBool st.1).length = 1 := by cases st.1 <;> rfl
  simp only [encKhState, length_encPair, hb_enc]
  dsimp only [B, p, N, L] at hc_enc hm_enc ⊢
  omega

/-- **Khachiyan's ellipsoid decider runs in polynomial time** on `LPFeasibility.encSystem`. -/
theorem computableInPolyTime_khachiyanDecide :
    ComputableInPolyTime khachiyanDecide LPFeasibility.encSystem encBool := by
  have hlen : ComputableInPolyTime (fun C : List LinearInequality ↦
      (LPFeasibility.encSystem C).length) LPFeasibility.encSystem encUnary :=
    encoding_length LPFeasibility.encSystem
  have hcount : ComputableInPolyTime (fun C : List LinearInequality ↦
      if preCheckInfeas C || (nonzeroRows C).isEmpty then 0
      else paramN (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary :=
    (bool_or' computableInPolyTime_preCheckInfeas
      ((listIsEmpty' encLinearInequality).comp computableInPolyTime_nonzeroRows)).ite'
      (const 0) (computableInPolyTime_paramN.comp hlen)
  have hB_poly : ComputableInPolyTime (fun C : List LinearInequality ↦
      paramP (LPFeasibility.encSystem C).length +
        2 * paramKR (LPFeasibility.encSystem C).length +
        2 * paramN (LPFeasibility.encSystem C).length + 1)
      LPFeasibility.encSystem encUnary :=
    unary_add' (unary_add' (unary_add' (computableInPolyTime_paramP.comp hlen)
      (unary_mul' (const 2) (computableInPolyTime_paramKR.comp hlen)))
      (unary_mul' (const 2) (computableInPolyTime_paramN.comp hlen))) (const 1)
  have hrow_poly : ComputableInPolyTime (fun C : List LinearInequality ↦
      (LPFeasibility.encSystem C).length *
        (2 * (paramP (LPFeasibility.encSystem C).length +
          2 * paramKR (LPFeasibility.encSystem C).length +
          2 * paramN (LPFeasibility.encSystem C).length + 1) + 5))
      LPFeasibility.encSystem encUnary :=
    unary_mul' hlen (unary_add' (unary_mul' (const 2) hB_poly) (const 5))
  have hsize_poly : ComputableInPolyTime (fun C : List LinearInequality ↦
      let L := (LPFeasibility.encSystem C).length
      let B := paramP L + 2 * paramKR L + 2 * paramN L + 1
      4 + 2 * (L * (2 * B + 5)) + L * (2 * (L * (2 * B + 5)) + 1))
      LPFeasibility.encSystem encUnary :=
    unary_add' (unary_add' (const 4) (unary_mul' (const 2) hrow_poly))
      (unary_mul' hlen (unary_add' (unary_mul' (const 2) hrow_poly) (const 1)))
  have hiter := (iterateWith_spec computableInPolyTime_mkKhParams hcount
    computableInPolyTime_mkKhInit computableInPolyTime_khStep
    (fun C k st ↦ (preCheckInfeas C = false ∧ (nonzeroRows C).isEmpty = false →
        KhInvariant (mkKhParams C) k st) ∧
      ((preCheckInfeas C || (nonzeroRows C).isEmpty) = true → st = mkKhInit C))
    (fun C ↦ ⟨fun _ ↦ khInvariant_init (mkKhParams_good C) rfl, fun _ ↦ rfl⟩)
    (fun C k st hk hinv ↦ by
      by_cases hskip : (preCheckInfeas C || (nonzeroRows C).isEmpty) = true
      · simp [hskip] at hk
      · have hskipF : preCheckInfeas C = false ∧ (nonzeroRows C).isEmpty = false := by
          cases h1 : preCheckInfeas C <;> cases h2 : (nonzeroRows C).isEmpty <;> simp_all
        simp only [hskipF.1, hskipF.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hk
        have hLpos : 1 ≤ (mkKhParams C).2.1 := by
          have hcl : 1 ≤ C.length := by
            cases C with
            | nil => simp [nonzeroRows] at hskipF
            | cons _ _ => simp
          exact hcl.trans (length_le_length_encList _ _)
        exact ⟨fun _ ↦ khInvariant_step (mkKhParams_good C) hLpos hk (hinv.1 hskipF),
          fun h ↦ absurd h hskip⟩)
    (size := fun C ↦
      let L := (LPFeasibility.encSystem C).length
      let B := paramP L + 2 * paramKR L + 2 * paramN L + 1
      (encKhState (mkKhInit C)).length +
        (4 + 2 * (L * (2 * B + 5)) + L * (2 * (L * (2 * B + 5)) + 1)))
    (computableInPolyTime_mkKhInit.polyBounded_length.add hsize_poly.polyBounded)
    (fun C k st hk hinv ↦ by
      by_cases hskip : (preCheckInfeas C || (nonzeroRows C).isEmpty) = true
      · rw [hinv.2 hskip]; exact Nat.le_add_right _ _
      · have hskipF : preCheckInfeas C = false ∧ (nonzeroRows C).isEmpty = false := by
          cases h1 : preCheckInfeas C <;> cases h2 : (nonzeroRows C).isEmpty <;> simp_all
        simp only [hskipF.1, hskipF.2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hk
        exact (khState_encoding_length_le hk (hinv.1 hskipF)).trans (Nat.le_add_left _ _))).1
  have hres : ComputableInPolyTime (fun C : List LinearInequality ↦
      if preCheckInfeas C then false
      else if (nonzeroRows C).isEmpty then true
      else ((khStep (mkKhParams C))^[
        if preCheckInfeas C || (nonzeroRows C).isEmpty then 0
        else paramN (LPFeasibility.encSystem C).length] (mkKhInit C)).1)
      LPFeasibility.encSystem encBool :=
    computableInPolyTime_preCheckInfeas.ite' (const false)
      (((listIsEmpty' encLinearInequality).comp computableInPolyTime_nonzeroRows).ite'
        (const true) (hiter.fst'))
  refine hres.of_enc_eq fun C ↦ congrArg encBool ?_
  unfold khachiyanDecide
  by_cases h1 : preCheckInfeas C = true
  · simp [h1]
  · by_cases h2 : (nonzeroRows C).isEmpty = true
    · simp [h1, h2]
    · have h1F : preCheckInfeas C = false := Bool.eq_false_iff.mpr h1
      have h2F : (nonzeroRows C).isEmpty = false := Bool.eq_false_iff.mpr h2
      simp [h1F, h2F]

/-- **Khachiyan's Theorem**: rational linear-programming feasibility is in `P`. -/
theorem lpFeasibility_mem_P : LPFeasibility ∈ P LPFeasibility.encSystem :=
  ⟨khachiyanDecide, computableInPolyTime_khachiyanDecide,
    fun C ↦ (khachiyanDecide_eq_true_iff C).symm⟩

end PolyTimeProof

end CslibFrontier.Computability.Complexity.Problems.LinearProgramming
