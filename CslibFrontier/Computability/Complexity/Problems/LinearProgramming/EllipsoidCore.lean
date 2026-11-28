/-
Copyright (c) 2026 CslibFrontier Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming.EllipsoidGeom
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Central-Cut Ellipsoid Algorithm and Correctness

This module defines the executable finite-precision central-cut ellipsoid decider
`ellipsoidDecide` (using fixed-point integers `cInt / 2^p`, `AInt / 2^p` and exact binary-search
square root `natSqrtBin`) and proves its exact soundness and completeness
(`ellipsoidDecide_eq_true_iff`). Polynomial-time complexity is proved in
`EllipsoidLP`.

## Main definitions

* `natSqrtBin`: exact binary-search integer square root `⌊√m⌋`.
* `ellipsoidDecide`: executable finite-precision ellipsoid decider for
  `Cslib.Complexity.LPFeasibility`.

## Main results

* `natSqrtBin_spec`: `(natSqrtBin m)^2 ≤ m < (natSqrtBin m + 1)^2`.
* `ellipsoidDecide_eq_true_iff`:
  `ellipsoidDecide C = true ↔ C ∈ LPFeasibility`.-/

public section

namespace CslibFrontier.Computability.Complexity.Problems.LinearProgramming

open Matrix Cslib Cslib.Complexity Turing.MultiTapeTM Mathlib.Tactic.Matrix

/-! ### Helper Arithmetic and Binary-Search Integer Square Root -/

private theorem getD_map_range_lp {α : Type*} {n i : ℕ} (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

private theorem abs_ediv_sub_div_le_one {num den : ℤ} (hden : 0 < den) :
    |((num.ediv den : ℤ) : ℝ) - (num : ℝ) / (den : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hmod0 : (0 : ℝ) ≤ (num.emod den : ℝ) := by exact_mod_cast Int.emod_nonneg num hden.ne'
  have hmod1 : (num.emod den : ℝ) < (den : ℝ) := by exact_mod_cast Int.emod_lt_of_pos num hden
  have hdiv : (num : ℝ) = (den : ℝ) * (num.ediv den : ℝ) + (num.emod den : ℝ) := by
    have h := Int.emod_def num den
    have hR : (num.emod den : ℝ) = (num : ℝ) - (den : ℝ) * (num.ediv den : ℝ) := by
      exact_mod_cast h
    linarith
  have hdiff : (num.ediv den : ℝ) - (num : ℝ) / (den : ℝ) = -(num.emod den : ℝ) / (den : ℝ) := by
    field_simp
    linarith
  rw [hdiff, abs_div, abs_neg, abs_of_nonneg hmod0, abs_of_pos hdenR, div_le_one hdenR]
  exact hmod1.le

/-! ### Finite-Precision Ellipsoid Parameters and Algorithm -/

/-- Exponent `E(n) = (3n + 3)(6n)` bounding basic-solution and Farkas denominators. -/
@[expose] def ellE (n : ℕ) : ℕ := (3 * n + 3) * (6 * n)

/-- Bounding-box exponent `W = 2^(E + 2)`. -/
@[expose] def ellWExp (n : ℕ) : ℕ := ellE n + 2

/-- Perturbation exponent `ε = 2^(-(E + n + 2))`. -/
@[expose] def ellEpsExp (n : ℕ) : ℕ := ellE n + n + 2

/-- Inner-ball exponent `r = 2^(-(E + 3n + 4))`. -/
@[expose] def ellRExp (n : ℕ) : ℕ := ellE n + 3 * n + 4

/-- Initial-ball exponent `R₀ = 2^(E + n + 3)`. -/
@[expose] def ellR0Exp (n : ℕ) : ℕ := ellE n + n + 3

/-- Volume-ratio exponent `K = R0Exp + rExp = 2E + 4n + 7`. -/
@[expose] def ellK (n : ℕ) : ℕ := 2 * ellE n + 4 * n + 7

/-- Iteration count `N = 3 n (n + 1) K`. -/
@[expose] def ellN (n : ℕ) : ℕ := 3 * n * (n + 1) * ellK n

/-- Fixed-point fractional precision `p = 3 N + 4 n + 20` (`Q = 2^p`). -/
@[expose] def ellPrec (n : ℕ) : ℕ := 3 * ellN n + 4 * n + 20

/-- Box separation check: returns `±e_j` if `|cInt[j]| > QtwoW`. -/
@[expose] def boxSep (n : ℕ) (QtwoW : ℤ) (cInt : List ℤ) : Option (List ℤ) :=
  (List.range n).foldl (fun acc j =>
    match acc with
    | some a => some a
    | none =>
      let v := cInt.getD j 0
      if QtwoW < v then some ((List.range n).map fun k => if k = j then (1 : ℤ) else 0)
      else if v < -QtwoW then some ((List.range n).map fun k => if k = j then (-1 : ℤ) else 0)
      else none) none

/-- Constraint separation check: returns a violated row `a` when
`2^epsExp (a ⬝ᵥ cInt) > Q(2^epsExp b + 1)`. -/
@[expose] def rowSep (C : List LinearInequality) (n : ℕ) (Q twoEps : ℤ) (cInt : List ℤ) :
    Option (List ℤ) :=
  C.foldl (fun acc c =>
    match acc with
    | some a => some a
    | none =>
      let dot := ListMatrix.dotProduct n c.coeffs cInt
      if Q * (twoEps * c.bound + 1) < twoEps * dot then
        some ((List.range n).map fun j => c.coeffs.getD j 0)
      else none) none

/-- Combined separation oracle for the perturbed polytope `P_ε`. -/
@[expose] def sepOracle (C : List LinearInequality) (n : ℕ) (Q twoEps QtwoW : ℤ)
    (cInt : List ℤ) : Option (List ℤ) :=
  match boxSep n QtwoW cInt with
  | some a => some a
  | none => rowSep C n Q twoEps cInt

/-- Fixed-point ellipsoid state `(found, (cInt, AInt))`. -/
abbrev EllState : Type := Bool × (List ℤ × List (List ℤ))

/-- Precomputed loop parameters `((C, n), (Q, (twoEps, QtwoW)))`. -/
abbrev EllParam : Type := (List LinearInequality × ℕ) × (ℤ × (ℤ × ℤ))

/-- One finite-precision central-cut ellipsoid update given a separating hyperplane `aList`. -/
@[expose] def ellUpdate (n : ℕ) (Q : ℤ) (cInt : List ℤ) (AInt : List (List ℤ))
    (aList : List ℤ) : List ℤ × List (List ℤ) :=
  let gInt : List ℤ := (List.range n).map fun i => ListMatrix.dotProduct n (AInt.getD i []) aList
  let sInt : ℤ := ListMatrix.dotProduct n aList gInt
  let rInt : ℤ := (natSqrtBin (Q * sInt).natAbs : ℤ)
  let cInt' : List ℤ := (List.range n).map fun i =>
    cInt.getD i 0 - (Q * gInt.getD i 0).ediv (((n + 1 : ℕ) : ℤ) * rInt)
  let DθZ : ℤ := ((16 * n * (n + 1) : ℕ) : ℤ)
  let nZ : ℤ := (n : ℤ)
  let den : ℤ := DθZ * (nZ ^ 2 - 1) * (nZ + 1) * sInt
  let AInt' : List (List ℤ) := (List.range n).map fun i =>
    (List.range n).map fun j =>
      ((DθZ + 3) * nZ ^ 2 *
        ((nZ + 1) * sInt * (AInt.getD i []).getD j 0 - 2 * gInt.getD i 0 * gInt.getD j 0)).ediv den
  (cInt', AInt')

/-- One iteration of the finite-precision ellipsoid loop. -/
@[expose] def ellStep (par : EllParam) (st : EllState) : EllState :=
  if st.1 then st
  else
    let C := par.1.1
    let n := par.1.2
    let Q := par.2.1
    let twoEps := par.2.2.1
    let QtwoW := par.2.2.2
    match sepOracle C n Q twoEps QtwoW st.2.1 with
    | none => (true, st.2)
    | some aList => (false, ellUpdate n Q st.2.1 st.2.2 aList)

/-- Initial fixed-point ellipsoid state `(false, (0, 2^(p + 2 R0Exp) · I_n))`. -/
@[expose] def ellInit (n : ℕ) (diagVal : ℤ) : EllState :=
  let c0 : List ℤ := (List.range n).map fun _ => (0 : ℤ)
  let A0 : List (List ℤ) := (List.range n).map fun i =>
    (List.range n).map fun j => if i = j then diagVal else 0
  (false, (c0, A0))

/-- Precheck detecting trivially infeasible zero-coefficient rows `0 ≤ b` with `b < 0`. -/
@[expose] def hasNegZeroRow (C : List LinearInequality) : Bool :=
  C.any fun c => c.coeffs.all (fun z => decide (z = 0)) && decide (c.bound < 0)

/-- Executable polynomial-time finite-precision ellipsoid decider for `LPFeasibility`. -/
@[expose] def ellipsoidDecide (C : List LinearInequality) : Bool :=
  if C.isEmpty then true
  else if hasNegZeroRow C then false
  else
    let n := (LPFeasibility.encSystem C).length
    let p := ellPrec n
    let Q : ℤ := ((2 ^ p : ℕ) : ℤ)
    let twoEps : ℤ := ((2 ^ ellEpsExp n : ℕ) : ℤ)
    let QtwoW : ℤ := ((2 ^ (p + ellWExp n) : ℕ) : ℤ)
    let diagVal : ℤ := ((2 ^ (p + 2 * ellR0Exp n) : ℕ) : ℤ)
    let par : EllParam := ((C, n), (Q, (twoEps, QtwoW)))
    ((ellStep par)^[ellN n] (ellInit n diagVal)).1

theorem ellE_eq (n : ℕ) : ellE n = (3 * n + 3) * (6 * n) := rfl
theorem ellR0Exp_eq (n : ℕ) : ellR0Exp n = ellE n + n + 3 := rfl
theorem ellK_eq (n : ℕ) : ellK n = 2 * ellE n + 4 * n + 7 := rfl
theorem ellN_eq (n : ℕ) : ellN n = 3 * n * (n + 1) * ellK n := rfl
theorem ellPrec_eq (n : ℕ) : ellPrec n = 3 * ellN n + 4 * n + 20 := rfl
theorem sepOracle_eq (C : List LinearInequality) (n : ℕ) (Q twoEps QtwoW : ℤ) (cInt : List ℤ) :
    sepOracle C n Q twoEps QtwoW cInt =
      match boxSep n QtwoW cInt with | some a => some a | none => rowSep C n Q twoEps cInt := rfl
theorem ellStep_eq (par : EllParam) (st : EllState) :
    ellStep par st = if st.1 then st else
      match sepOracle par.1.1 par.1.2 par.2.1 par.2.2.1 par.2.2.2 st.2.1 with
      | none => (true, st.2) | some a => (false, ellUpdate par.1.2 par.2.1 st.2.1 st.2.2 a) := rfl
theorem ellInit_eq (n : ℕ) (d : ℤ) :
    ellInit n d = (false, ((List.range n).map fun _ => (0 : ℤ),
      (List.range n).map fun i => (List.range n).map fun j => if i = j then d else 0)) := rfl
theorem hasNegZeroRow_eq (C : List LinearInequality) :
    hasNegZeroRow C = C.any fun c =>
      c.coeffs.all (fun z => decide (z = 0)) && decide (c.bound < 0) := rfl
theorem ellipsoidDecide_eq (C : List LinearInequality) :
    ellipsoidDecide C = if C.isEmpty then true else if hasNegZeroRow C then false else
      let n := (LPFeasibility.encSystem C).length
      let p := ellPrec n
      let par : EllParam := ((C, n), (((2 ^ p : ℕ) : ℤ),
        (((2 ^ ellEpsExp n : ℕ) : ℤ), ((2 ^ (p + ellWExp n) : ℕ) : ℤ))))
      ((ellStep par)^[ellN n] (ellInit n ((2 ^ (p + 2 * ellR0Exp n) : ℕ) : ℤ))).1 := rfl

/-! ### Correctness of Separation Oracle and Finite-Precision Ellipsoid Invariant -/

section Correctness

private theorem two_le_encSystem_length {C : List LinearInequality} (hC : C ≠ []) :
    2 ≤ (LPFeasibility.encSystem C).length := by
  cases C with
  | nil => exact absurd rfl hC
  | cons c cs =>
    rw [LPFeasibility.encSystem, length_encList, List.map_cons, List.sum_cons]
    have h3 : 1 ≤ (encIntBin c.bound).length := by rw [length_encIntBin]; omega
    have h4 := encLinearInequality_bound_length_le c
    omega

private theorem listDotProduct_eq_sum_fin (n : ℕ) (a b : List ℤ) :
    ListMatrix.dotProduct n a b = ∑ j : Fin n, a.getD j.val 0 * b.getD j.val 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Fin.sum_univ_castSucc, ih]
    rfl

/-- Fixed-point real vector `v / 2^p`. -/
@[expose] noncomputable def realVec (n p : ℕ) (v : List ℤ) : Fin n → ℝ :=
  fun j => (v.getD j.val 0 : ℝ) / (2 : ℝ) ^ p

/-- Fixed-point real matrix `M / 2^p`. -/
@[expose] noncomputable def realMat (n p : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ((M.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p

theorem realVec_apply (n p : ℕ) (v : List ℤ) (j : Fin n) :
    realVec n p v j = (v.getD j.val 0 : ℝ) / (2 : ℝ) ^ p := rfl
theorem realMat_apply (n p : ℕ) (M : List (List ℤ)) (i j : Fin n) :
    realMat n p M i j = ((M.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ p := rfl

private theorem dotProduct_self_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- A `foldl` whose step keeps `some b` unchanged preserves `some b`. -/
theorem foldl_some_stays {α β : Type*} (f : Option β → α → Option β)
    (hf : ∀ b a, f (some b) a = some b) (l : List α) (b : β) :
    l.foldl f (some b) = some b := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, hf, ih]

private theorem boxSep_none_iff (n : ℕ) (QtwoW : ℤ) (cInt : List ℤ) :
    boxSep n QtwoW cInt = none ↔
      ∀ j < n, -QtwoW ≤ cInt.getD j 0 ∧ cInt.getD j 0 ≤ QtwoW := by
  unfold boxSep
  set step : Option (List ℤ) → ℕ → Option (List ℤ) := fun acc j =>
    match acc with
    | some a => some a
    | none =>
      let v := cInt.getD j 0
      if QtwoW < v then some ((List.range n).map fun k => if k = j then (1 : ℤ) else 0)
      else if v < -QtwoW then some ((List.range n).map fun k => if k = j then (-1 : ℤ) else 0)
      else none
  suffices h : ∀ l : List ℕ, l.foldl step none = none ↔
      ∀ j ∈ l, -QtwoW ≤ cInt.getD j 0 ∧ cInt.getD j 0 ≤ QtwoW by
    simpa [List.mem_range] using h (List.range n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    dsimp only [step]
    split_ifs with h1 h2
    · rw [foldl_some_stays step (fun _ _ => rfl)]; constructor
      · intro h; cases h
      · intro h; omega
    · rw [foldl_some_stays step (fun _ _ => rfl)]; constructor
      · intro h; cases h
      · intro h; omega
    · rw [ih]; constructor
      · intro hxs; exact ⟨⟨by omega, by omega⟩, hxs⟩
      · intro h; exact h.2

private theorem boxSep_some_spec {n : ℕ} {QtwoW : ℤ} {cInt aList : List ℤ}
    (h : boxSep n QtwoW cInt = some aList) :
    aList.length = n ∧ (∀ j, |aList.getD j 0| ≤ 1) ∧
    ∃ j : Fin n,
      (QtwoW < cInt.getD j.val 0 ∧ ∀ k : Fin n, aList.getD k.val 0 = if k = j then 1 else 0) ∨
      (cInt.getD j.val 0 < -QtwoW ∧ ∀ k : Fin n, aList.getD k.val 0 = if k = j then -1 else 0) := by
  unfold boxSep at h
  set step : Option (List ℤ) → ℕ → Option (List ℤ) := fun acc j =>
    match acc with
    | some a => some a
    | none =>
      let v := cInt.getD j 0
      if QtwoW < v then some ((List.range n).map fun k => if k = j then (1 : ℤ) else 0)
      else if v < -QtwoW then some ((List.range n).map fun k => if k = j then (-1 : ℤ) else 0)
      else none
  have hgen : ∀ l : List ℕ, (∀ j ∈ l, j < n) → l.foldl step none = some aList →
      aList.length = n ∧ (∀ j, |aList.getD j 0| ≤ 1) ∧
      ∃ j : Fin n,
        (QtwoW < cInt.getD j.val 0 ∧ ∀ k : Fin n, aList.getD k.val 0 = if k = j then 1 else 0) ∨
        (cInt.getD j.val 0 < -QtwoW ∧
          ∀ k : Fin n, aList.getD k.val 0 = if k = j then -1 else 0) := by
    intro l
    induction l with
    | nil => intro _ heq; cases heq
    | cons x xs ih =>
      intro hlt heq
      simp only [List.foldl_cons] at heq
      have hxlt : x < n := hlt x (List.mem_cons_self ..)
      dsimp only [step] at heq
      split_ifs at heq with h1 h2
      · rw [foldl_some_stays step (fun _ _ => rfl)] at heq
        injection heq with ha
        subst ha
        refine ⟨by simp, fun j => ?_, ⟨x, hxlt⟩, Or.inl ⟨h1, fun k => ?_⟩⟩
        · by_cases hj : j < n
          · rw [getD_map_range_lp _ 0 hj]; split_ifs <;> norm_num
          · rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num
        · rw [getD_map_range_lp _ 0 k.isLt]
          by_cases hkx : k = ⟨x, hxlt⟩
          · subst hkx; simp
          · have hne : k.val ≠ x := fun hv => hkx (Fin.ext hv)
            simp [hkx, hne]
      · rw [foldl_some_stays step (fun _ _ => rfl)] at heq
        injection heq with ha
        subst ha
        refine ⟨by simp, fun j => ?_, ⟨x, hxlt⟩, Or.inr ⟨h2, fun k => ?_⟩⟩
        · by_cases hj : j < n
          · rw [getD_map_range_lp _ 0 hj]; split_ifs <;> norm_num
          · rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num
        · rw [getD_map_range_lp _ 0 k.isLt]
          by_cases hkx : k = ⟨x, hxlt⟩
          · subst hkx; simp
          · have hne : k.val ≠ x := fun hv => hkx (Fin.ext hv)
            simp [hkx, hne]
      · exact ih (fun j hj => hlt j (List.mem_cons_of_mem _ hj)) heq
  exact hgen (List.range n) (fun j hj => List.mem_range.mp hj) h

private theorem rowSep_none_iff (C : List LinearInequality) (n : ℕ) (Q twoEps : ℤ)
    (cInt : List ℤ) :
    rowSep C n Q twoEps cInt = none ↔
      ∀ c ∈ C, twoEps * ListMatrix.dotProduct n c.coeffs cInt ≤ Q * (twoEps * c.bound + 1) := by
  unfold rowSep
  set step : Option (List ℤ) → LinearInequality → Option (List ℤ) := fun acc c =>
    match acc with
    | some a => some a
    | none =>
      let dot := ListMatrix.dotProduct n c.coeffs cInt
      if Q * (twoEps * c.bound + 1) < twoEps * dot then
        some ((List.range n).map fun j => c.coeffs.getD j 0)
      else none
  induction C with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    dsimp only [step]
    split_ifs with h1
    · rw [foldl_some_stays step (fun _ _ => rfl)]; constructor
      · intro h; cases h
      · intro h; omega
    · rw [ih]; constructor
      · intro hcs; exact ⟨by omega, hcs⟩
      · intro h; exact h.2

private theorem rowSep_some_spec {C : List LinearInequality} {n : ℕ} {Q twoEps : ℤ}
    {cInt aList : List ℤ} (h : rowSep C n Q twoEps cInt = some aList) :
    aList.length = n ∧
    ∃ c ∈ C, Q * (twoEps * c.bound + 1) < twoEps * ListMatrix.dotProduct n c.coeffs cInt ∧
      ∀ j : Fin n, aList.getD j.val 0 = c.coeffs.getD j.val 0 := by
  unfold rowSep at h
  set step : Option (List ℤ) → LinearInequality → Option (List ℤ) := fun acc c =>
    match acc with
    | some a => some a
    | none =>
      let dot := ListMatrix.dotProduct n c.coeffs cInt
      if Q * (twoEps * c.bound + 1) < twoEps * dot then
        some ((List.range n).map fun j => c.coeffs.getD j 0)
      else none
  induction C with
  | nil => cases h
  | cons c cs ih =>
    simp only [List.foldl_cons] at h
    dsimp only [step] at h
    split_ifs at h with h1
    · rw [foldl_some_stays step (fun _ _ => rfl)] at h
      injection h with ha
      subst ha
      exact ⟨by simp, c, List.mem_cons_self .., h1, fun j => getD_map_range_lp _ 0 j.isLt⟩
    · obtain ⟨hlen, c', hc', hviol, heq⟩ := ih h
      exact ⟨hlen, c', List.mem_cons_of_mem _ hc', hviol, heq⟩

/-- Invariant maintained across all iterations `0 ≤ t ≤ ellN n` of the finite-precision ellipsoid
algorithm on a nonempty, zero-row-checked system `C`. -/
structure EllInv (C : List LinearInequality) (n : ℕ) (t : ℕ) (st : EllState) : Prop where
  /-- Length of fixed-point center list. -/
  c_len : st.2.1.length = n
  /-- Row count of fixed-point shape matrix. -/
  A_len : st.2.2.length = n
  /-- Column count of each row of fixed-point shape matrix. -/
  A_row_len : ∀ i < n, (st.2.2.getD i []).length = n
  /-- Exact symmetry of fixed-point shape matrix. -/
  A_symm : ∀ i < n, ∀ j < n, (st.2.2.getD i []).getD j 0 = (st.2.2.getD j []).getD i 0
  /-- Lower Loewner eigenvalue bound `μ_t I ≤ A`. -/
  A_lo : ∀ x : Fin n → ℝ,
    ((2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ))) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (realMat n (ellPrec n) st.2.2 *ᵥ x)
  /-- Upper Loewner eigenvalue bound `A ≤ U_t I`. -/
  A_hi : ∀ x : Fin n → ℝ,
    x ⬝ᵥ (realMat n (ellPrec n) st.2.2 *ᵥ x) ≤
      ((2 : ℝ) ^ (2 * ellR0Exp n + t)) * (x ⬝ᵥ x)
  /-- Entrywise bound `|c_j| ≤ 2 U_t`. -/
  c_bound : ∀ j : Fin n, |realVec n (ellPrec n) st.2.1 j| ≤ 2 * (2 : ℝ) ^ (2 * ellR0Exp n + t)
  /-- Exponentially decaying determinant bound when not yet found. -/
  det_le : st.1 = false → (realMat n (ellPrec n) st.2.2).det ≤
    Real.exp (-(3 * (t : ℝ)) / (4 * ((n : ℝ) + 1))) * (((2 : ℝ) ^ ellR0Exp n) ^ 2) ^ n
  /-- Feasibility soundness once `found = true`. -/
  found_sound : st.1 = true → C ∈ LPFeasibility
  /-- Perturbed polytope containment while `found = false`. -/
  not_found_contains : st.1 = false →
    perturbedPolytope C n ((2 : ℝ) ^ (-(ellEpsExp n : ℤ))) ((2 : ℝ) ^ ellWExp n) ⊆
      ellipsoid (realMat n (ellPrec n) st.2.2) (realVec n (ellPrec n) st.2.1)

private theorem realMat_transpose_eq {n p : ℕ} {AInt : List (List ℤ)}
    (hsym : ∀ i < n, ∀ j < n, (AInt.getD i []).getD j 0 = (AInt.getD j []).getD i 0) :
    (realMat n p AInt)ᵀ = realMat n p AInt := by
  ext i j
  simp only [Matrix.transpose_apply, realMat, Matrix.of_apply, hsym j.val j.isLt i.val i.isLt]

/-- Entrywise magnitude bound `|A i j| ≤ U_t` for any `EllInv` state. -/
theorem ellInv_abs_entry_le {C : List LinearInequality} {n t : ℕ} {st : EllState}
    (hinv : EllInv C n t st) (i j : Fin n) :
    |realMat n (ellPrec n) st.2.2 i j| ≤ (2 : ℝ) ^ (2 * ellR0Exp n + t) := by
  set A := realMat n (ellPrec n) st.2.2
  have hAT : Aᵀ = A := realMat_transpose_eq hinv.A_symm
  have hpd : A.PosDef := posDef_of_lower_bound hAT (by positivity) hinv.A_lo
  have hcs := hpd.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hei : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℝ)) = A i i := by
    simp [Matrix.mulVec_single]
  have hej : (Pi.single j (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) = A j j := by
    simp [Matrix.mulVec_single]
  have heij : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) = A i j := by
    simp [Matrix.mulVec_single]
  have hcs' : (A i j) ^ 2 ≤ A i i * A j j := by
    simpa only [star_trivial, hei, hej, heij, sq] using hcs
  have hUi : A i i ≤ (2 : ℝ) ^ (2 * ellR0Exp n + t) := by
    have h := hinv.A_hi (Pi.single i (1 : ℝ))
    simpa [hei, dotProduct_single] using h
  have hUj : A j j ≤ (2 : ℝ) ^ (2 * ellR0Exp n + t) := by
    have h := hinv.A_hi (Pi.single j (1 : ℝ))
    simpa [hej, dotProduct_single] using h
  have hAj_nn : 0 ≤ A j j := by
    have h := hinv.A_lo (Pi.single j (1 : ℝ))
    have : 0 ≤ (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ)) *
        ((Pi.single j (1 : ℝ)) ⬝ᵥ (Pi.single j (1 : ℝ))) := by
      simp only [dotProduct_single, Pi.single_eq_same, mul_one]; positivity
    linarith [hej ▸ h]
  have hU_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ellR0Exp n + t) := by positivity
  have hsq : |A i j| ^ 2 ≤ ((2 : ℝ) ^ (2 * ellR0Exp n + t)) ^ 2 := by
    rw [sq_abs]
    calc (A i j) ^ 2 ≤ A i i * A j j := hcs'
      _ ≤ (2 : ℝ) ^ (2 * ellR0Exp n + t) * (2 : ℝ) ^ (2 * ellR0Exp n + t) :=
        mul_le_mul hUi hUj hAj_nn hU_nn
      _ = ((2 : ℝ) ^ (2 * ellR0Exp n + t)) ^ 2 := (sq _).symm
  nlinarith [abs_nonneg (A i j)]

/-- Initial state satisfies `EllInv C n 0`. -/
theorem ellInv_zero {C : List LinearInequality} (hC : C ≠ []) :
    let n := (LPFeasibility.encSystem C).length
    EllInv C n 0 (ellInit n ((2 ^ (ellPrec n + 2 * ellR0Exp n) : ℕ) : ℤ)) := by
  intro n
  have hn2 : 2 ≤ n := two_le_encSystem_length hC
  set p := ellPrec n
  set R0 := ellR0Exp n
  set diagVal : ℤ := ((2 ^ (p + 2 * R0) : ℕ) : ℤ)
  have hAmat : realMat n p (ellInit n diagVal).2.2 =
      (((2 : ℝ) ^ R0) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [realMat, ellInit, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [getD_map_range_lp _ [] i.isLt, getD_map_range_lp _ 0 j.isLt]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, diagVal, mul_one]
      push_cast
      rw [pow_add, mul_div_cancel_left₀ _ (by positivity), ← pow_mul, mul_comm 2 R0]
    · have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
      simp [hij, hne]
  have hcvec : realVec n p (ellInit n diagVal).2.1 = 0 := by
    ext j
    simp only [realVec, ellInit, Pi.zero_apply]
    rw [getD_map_range_lp _ 0 j.isLt]
    simp
  refine ⟨by simp [ellInit], by simp [ellInit], fun i hi => by
      dsimp only [ellInit]; rw [getD_map_range_lp _ [] hi]; simp,
    fun i hi j hj => by
      dsimp only [ellInit]
      rw [getD_map_range_lp _ [] hi, getD_map_range_lp _ 0 hj,
        getD_map_range_lp _ [] hj, getD_map_range_lp _ 0 hi]
      split_ifs <;> omega,
    fun x => ?_, fun x => ?_, fun j => ?_, ?_, fun h => by simp [ellInit] at h, fun _ => ?_⟩
  · rw [hAmat]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Nat.cast_zero,
      mul_zero, sub_zero]
    have heq : (2 : ℝ) ^ (2 * (R0 : ℤ)) = ((2 : ℝ) ^ R0) ^ 2 := by
      rw [show (2 * (R0 : ℤ)) = ((2 * R0 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul']
    rw [heq]
  · rw [hAmat]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, add_zero]
    rw [← pow_mul, mul_comm R0 2]
  · rw [hcvec]; simp only [Pi.zero_apply, abs_zero]; positivity
  · intro _; rw [hAmat, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    simp only [Nat.cast_zero, mul_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
    exact le_rfl
  · rw [hAmat, hcvec, ellipsoid_sq_smul_one (by positivity)]
    refine perturbedPolytope_subset_ball ?_
    have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      have : n ≤ 2 ^ (2 * n) := (Nat.le_mul_of_pos_left n (by omega)).trans Nat.lt_two_pow_self.le
      exact_mod_cast this
    calc (n : ℝ) * ((2 : ℝ) ^ ellWExp n) ^ 2
        ≤ (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (ellE n + 2)) ^ 2 :=
          mul_le_mul_of_nonneg_right hn_le (by positivity)
      _ = (2 : ℝ) ^ (2 * ellE n + 2 * n + 4) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (2 * ellE n + 2 * n + 6) := by
          exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℝ) ^ R0) ^ 2 := by
          rw [← pow_mul]; congr 1; dsimp only [R0, ellR0Exp]; ring

private theorem sepOracle_none_mem_LP {C : List LinearInequality}
    (_hC : C ≠ []) {cInt : List ℤ}
    (hnone : sepOracle C (LPFeasibility.encSystem C).length
      ((2 ^ ellPrec (LPFeasibility.encSystem C).length : ℕ) : ℤ)
      ((2 ^ ellEpsExp (LPFeasibility.encSystem C).length : ℕ) : ℤ)
      ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
        ellWExp (LPFeasibility.encSystem C).length) : ℕ) : ℤ) cInt = none) :
    C ∈ LPFeasibility := by
  set n := (LPFeasibility.encSystem C).length
  set p := ellPrec n
  unfold sepOracle at hnone
  cases hbox : boxSep n ((2 ^ (p + ellWExp n) : ℕ) : ℤ) cInt with
  | some a => rw [hbox] at hnone; cases hnone
  | none =>
    rw [hbox] at hnone
    have hbox' := (boxSep_none_iff ..).mp hbox
    have hrow' := (rowSep_none_iff ..).mp hnone
    by_contra hnot
    have hempty := perturbedPolytope_empty_of_notMem (C := C) (n := n)
      (fun c hc => coeffs_length_le_encLength hc) le_rfl hnot (W := (2 : ℝ) ^ ellWExp n)
      (ε := (2 : ℝ) ^ (-(ellEpsExp n : ℤ))) (zpow_nonneg (by norm_num) _) ?_
    · have hmem : realVec n p cInt ∈ perturbedPolytope C n ((2 : ℝ) ^ (-(ellEpsExp n : ℤ)))
          ((2 : ℝ) ^ ellWExp n) := by
        refine ⟨fun i => ?_, fun j => ?_⟩
        · have hc := hrow' C[i.val] (List.getElem_mem i.isLt)
          have hdot : ListMatrix.dotProduct n C[i.val].coeffs cInt =
              ∑ j : Fin n, LPFeasibility.matrix C n i j * cInt.getD j.val 0 := by
            rw [listDotProduct_eq_sum_fin]; rfl
          rw [hdot] at hc
          have hcR : (2 : ℝ) ^ ellEpsExp n *
              (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (cInt.getD j.val 0 : ℝ)) ≤
              (2 : ℝ) ^ p * ((2 : ℝ) ^ ellEpsExp n * (LPFeasibility.rhs C i : ℝ) + 1) := by
            have h := (Int.cast_le (R := ℝ)).mpr hc
            dsimp only [LPFeasibility.rhs]
            push_cast at h
            exact h
          have hmv : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ realVec n p cInt) i =
              (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (cInt.getD j.val 0 : ℝ)) /
                (2 : ℝ) ^ p := by
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, realVec, Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hmv, _root_.zpow_neg, zpow_natCast]
          have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          have h2e : (0 : ℝ) < (2 : ℝ) ^ ellEpsExp n := by positivity
          rw [div_le_iff₀ h2p]
          have hmul : (2 : ℝ) ^ ellEpsExp n *
              (((LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ ellEpsExp n)⁻¹) * (2 : ℝ) ^ p) =
              (2 : ℝ) ^ p * ((2 : ℝ) ^ ellEpsExp n * (LPFeasibility.rhs C i : ℝ) + 1) := by
            field_simp
          have hlt := le_of_mul_le_mul_left (hcR.trans_eq hmul.symm) h2e
          linarith
        · obtain ⟨hlo, hhi⟩ := hbox' j.val j.isLt
          have hloR : -((2 : ℝ) ^ p * (2 : ℝ) ^ ellWExp n) ≤ (cInt.getD j.val 0 : ℝ) := by
            have h := (Int.cast_le (R := ℝ)).mpr hlo
            push_cast [pow_add] at h
            exact h
          have hhiR : (cInt.getD j.val 0 : ℝ) ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ ellWExp n := by
            have h := (Int.cast_le (R := ℝ)).mpr hhi
            push_cast [pow_add] at h
            exact h
          dsimp only [realVec]
          rw [abs_le]
          have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
          exact ⟨(le_div_iff₀ h2p).mpr (by linarith), (div_le_iff₀ h2p).mpr (by linarith)⟩
      rw [hempty] at hmem
      exact hmem
    · rw [_root_.zpow_neg, zpow_natCast]
      have hsub : ellEpsExp n = ellE n + n + 2 := rfl
      rw [hsub, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ (ellE n + n + 2) = 4 * (2 : ℝ) ^ (ellE n + n) := by
        rw [pow_add]; ring
      rw [hpow]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (ellE n + n) := by positivity
      have heq : (4 * (2 : ℝ) ^ (ellE n + n))⁻¹ * (2 : ℝ) ^ (ellE n + n) = 1 / 4 := by
        field_simp
      rw [show (3 * n + 3) * (6 * n) + n = ellE n + n from rfl, heq]
      norm_num

private theorem sepOracle_some_spec {C : List LinearInequality} (_hC : C ≠ [])
    (hzero : hasNegZeroRow C = false) {cInt aList : List ℤ}
    (hsome : sepOracle C (LPFeasibility.encSystem C).length
      ((2 ^ ellPrec (LPFeasibility.encSystem C).length : ℕ) : ℤ)
      ((2 ^ ellEpsExp (LPFeasibility.encSystem C).length : ℕ) : ℤ)
      ((2 ^ (ellPrec (LPFeasibility.encSystem C).length +
        ellWExp (LPFeasibility.encSystem C).length) : ℕ) : ℤ) cInt = some aList) :
    let n := (LPFeasibility.encSystem C).length
    let a : Fin n → ℝ := fun j => (aList.getD j.val 0 : ℝ)
    aList.length = n ∧ a ≠ 0 ∧ (1 : ℝ) ≤ a ⬝ᵥ a ∧
    (∀ x ∈ perturbedPolytope C n ((2 : ℝ) ^ (-(ellEpsExp n : ℤ))) ((2 : ℝ) ^ ellWExp n),
      a ⬝ᵥ x ≤ a ⬝ᵥ realVec n (ellPrec n) cInt) := by
  intro n a
  set p := ellPrec n
  have hQpos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2ePos : (0 : ℝ) < (2 : ℝ) ^ ellEpsExp n := by positivity
  have hint_norm : a ≠ 0 → (1 : ℝ) ≤ a ⬝ᵥ a := fun ha => by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, a j ≠ 0 := Function.ne_iff.mp ha
    have hjZ : aList.getD j.val 0 ≠ 0 := by intro h0; apply hj; dsimp only [a]; rw [h0]; simp
    have hsq1 : (1 : ℝ) ≤ a j * a j := by
      have h1 : (1 : ℤ) ≤ aList.getD j.val 0 * aList.getD j.val 0 := by
        have hpos : 0 < aList.getD j.val 0 * aList.getD j.val 0 := mul_self_pos.mpr hjZ
        omega
      dsimp only [a]
      exact_mod_cast h1
    exact hsq1.trans (Finset.single_le_sum (fun k _ => mul_self_nonneg (a k)) (Finset.mem_univ j))
  unfold sepOracle at hsome
  cases hbox : boxSep n ((2 ^ (p + ellWExp n) : ℕ) : ℤ) cInt with
  | some a' =>
    rw [hbox] at hsome
    injection hsome with ha_eq
    subst ha_eq
    obtain ⟨hlen, -, j, hpos | hneg⟩ := boxSep_some_spec hbox
    · obtain ⟨hgt, ha_eq⟩ := hpos
      have ha_ne : a ≠ 0 := by
        intro h0
        have := congrFun h0 j
        dsimp only [a] at this
        rw [ha_eq j] at this
        simp at this
      refine ⟨hlen, ha_ne, hint_norm ha_ne, fun x ⟨_, hW⟩ => ?_⟩
      have hax : a ⬝ᵥ x = x j := by
        simp only [dotProduct, a, ha_eq]
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
      have hac : a ⬝ᵥ realVec n p cInt = realVec n p cInt j := by
        simp only [dotProduct, a, ha_eq]
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
      rw [hax, hac]
      have hgtR : (2 : ℝ) ^ p * (2 : ℝ) ^ ellWExp n < (cInt.getD j.val 0 : ℝ) := by
        have h := (Int.cast_lt (R := ℝ)).mpr hgt
        rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_add] at h
        exact h
      have hcj : (2 : ℝ) ^ ellWExp n < realVec n p cInt j := by
        dsimp only [realVec]; rw [lt_div_iff₀ hQpos]; linarith
      linarith [(abs_le.mp (hW j)).2]
    · obtain ⟨hlt, ha_eq⟩ := hneg
      have ha_ne : a ≠ 0 := by
        intro h0
        have := congrFun h0 j
        dsimp only [a] at this
        rw [ha_eq j] at this
        simp at this
      refine ⟨hlen, ha_ne, hint_norm ha_ne, fun x ⟨_, hW⟩ => ?_⟩
      have hax : a ⬝ᵥ x = -x j := by
        simp only [dotProduct, a, ha_eq]
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
      have hac : a ⬝ᵥ realVec n p cInt = -realVec n p cInt j := by
        simp only [dotProduct, a, ha_eq]
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp
      rw [hax, hac]
      have hltR : (cInt.getD j.val 0 : ℝ) < -((2 : ℝ) ^ p * (2 : ℝ) ^ ellWExp n) := by
        have h := (Int.cast_lt (R := ℝ)).mpr hlt
        rw [Int.cast_neg, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_add] at h
        exact h
      have hcj : (2 : ℝ) ^ ellWExp n < -realVec n p cInt j := by
        dsimp only [realVec]; rw [← neg_div, lt_div_iff₀ hQpos]; linarith
      linarith [(abs_le.mp (hW j)).1]
  | none =>
    rw [hbox] at hsome
    obtain ⟨hlen, c_row, hc_mem, hviol, ha_eq⟩ := rowSep_some_spec hsome
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc_mem
    have ha_ne : a ≠ 0 := by
      intro h0
      have hall0 : C[i].coeffs.all (fun z => decide (z = 0)) = true := by
        rw [List.all_eq_true]
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
        have hj_lt : j < n := hj.trans_le (coeffs_length_le_encLength (List.getElem_mem hi))
        have hzj : a ⟨j, hj_lt⟩ = 0 := congrFun h0 ⟨j, hj_lt⟩
        simp only [a, ha_eq ⟨j, hj_lt⟩, Int.cast_eq_zero, List.getD_eq_getElem _ _ hj] at hzj
        simp [hzj]
      have hneg : decide (C[i].bound < 0) = false := by
        by_contra hnb
        have htr : decide (C[i].bound < 0) = true := Bool.eq_true_of_not_eq_false hnb
        have hany : hasNegZeroRow C = true := by
          unfold hasNegZeroRow
          rw [List.any_eq_true]
          exact ⟨C[i], List.getElem_mem hi, by simp [hall0, htr]⟩
        rw [hzero] at hany; cases hany
      have hb0 : 0 ≤ C[i].bound := by
        have : ¬(C[i].bound < 0) := by simpa using hneg
        omega
      have hdot0 : ListMatrix.dotProduct n C[i].coeffs cInt = 0 := by
        rw [listDotProduct_eq_sum_fin]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hzj : a j = 0 := congrFun h0 j
        simp only [a, ha_eq j, Int.cast_eq_zero] at hzj
        rw [hzj, zero_mul]
      rw [hdot0, mul_zero] at hviol
      have hQ1 : (0 : ℤ) < ((2 ^ p : ℕ) : ℤ) := by positivity
      have h2e1 : (0 : ℤ) < ((2 ^ ellEpsExp n : ℕ) : ℤ) := by positivity
      have hpos2 : (0 : ℤ) < ((2 ^ ellEpsExp n : ℕ) : ℤ) * C[i].bound + 1 := by
        have := mul_nonneg h2e1.le hb0; omega
      have hpos : (0 : ℤ) < ((2 ^ p : ℕ) : ℤ) * (((2 ^ ellEpsExp n : ℕ) : ℤ) * C[i].bound + 1) :=
        mul_pos hQ1 hpos2
      dsimp only [n] at hpos
      omega
    refine ⟨hlen, ha_ne, hint_norm ha_ne, fun x ⟨hx, _⟩ => ?_⟩
    have hax : a ⬝ᵥ x = ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨i, hi⟩ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix,
        Matrix.of_apply, a, ha_eq]
    have hdot : ListMatrix.dotProduct n C[i].coeffs cInt =
        ∑ j : Fin n, aList.getD j.val 0 * cInt.getD j.val 0 := by
      rw [listDotProduct_eq_sum_fin]
      exact Finset.sum_congr rfl fun j _ => by rw [ha_eq j]
    rw [hdot] at hviol
    have hviolR : (2 : ℝ) ^ p * ((2 : ℝ) ^ ellEpsExp n * (C[i].bound : ℝ) + 1) <
        (2 : ℝ) ^ ellEpsExp n *
          (∑ j : Fin n, (aList.getD j.val 0 : ℝ) * (cInt.getD j.val 0 : ℝ)) := by
      have h := (Int.cast_lt (R := ℝ)).mpr hviol
      push_cast at h
      exact h
    have hac : a ⬝ᵥ realVec n p cInt =
        (∑ j : Fin n, (aList.getD j.val 0 : ℝ) * (cInt.getD j.val 0 : ℝ)) / (2 : ℝ) ^ p := by
      simp only [dotProduct, a, realVec, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hlt_c : (C[i].bound : ℝ) + (2 : ℝ) ^ (-(ellEpsExp n : ℤ)) < a ⬝ᵥ realVec n p cInt := by
      rw [hac, _root_.zpow_neg, zpow_natCast, lt_div_iff₀ hQpos]
      have hmul : ((C[i].bound : ℝ) + ((2 : ℝ) ^ ellEpsExp n)⁻¹) * (2 : ℝ) ^ p *
          (2 : ℝ) ^ ellEpsExp n =
          (2 : ℝ) ^ p * ((2 : ℝ) ^ ellEpsExp n * (C[i].bound : ℝ) + 1) := by field_simp
      have hlt2 : ((C[i].bound : ℝ) + ((2 : ℝ) ^ ellEpsExp n)⁻¹) * (2 : ℝ) ^ p *
          (2 : ℝ) ^ ellEpsExp n <
          (∑ j : Fin n, (aList.getD j.val 0 : ℝ) * (cInt.getD j.val 0 : ℝ)) *
            (2 : ℝ) ^ ellEpsExp n := by linarith
      exact lt_of_mul_lt_mul_right hlt2 h2ePos.le
    have hxi := hx ⟨i, hi⟩
    rw [← hax] at hxi
    exact hxi.trans hlt_c.le

private theorem ell_center_coord_err {n p : ℕ} {Q gInti rInt : ℤ} {ci gi s U μ : ℝ}
    (hQpos : 0 < (2 : ℝ) ^ p) (hQ_cast : (Q : ℝ) = (2 : ℝ) ^ p)
    (hg_eq : (gInti : ℝ) / (2 : ℝ) ^ p = gi) (hs_pos : 0 < s) (hμ_pos : 0 < μ)
    (hs_ge_μ : μ ≤ s) (hμ_le_U : μ ≤ U) (hr_posZ : 0 < rInt)
    (hr_le_sqrt : (rInt : ℝ) ≤ (2 : ℝ) ^ p * √s)
    (hsqrt_lt_r1 : (2 : ℝ) ^ p * √s < (rInt : ℝ) + 1)
    (h2r_ge : (2 : ℝ) ^ p * √s ≤ 2 * (rInt : ℝ)) (hgi_bd : |gi| ≤ √U * √s) :
    |(ci - (((Q * gInti).ediv (((n + 1 : ℕ) : ℤ) * rInt) : ℤ) : ℝ) / (2 : ℝ) ^ p) -
      (ci - gi / (((n : ℝ) + 1) * √s))| ≤ 3 * √(U / μ) / (2 : ℝ) ^ p := by
  have hr_pos : (0 : ℝ) < (rInt : ℝ) := by exact_mod_cast hr_posZ
  have hden_r_pos : (0 : ℤ) < (((n + 1 : ℕ) : ℤ) * rInt) := mul_pos (by positivity) hr_posZ
  have hgi_eq : (gInti : ℝ) = (2 : ℝ) ^ p * gi := by rw [← hg_eq, mul_div_cancel₀ _ hQpos.ne']
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hsq_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hround : |(((Q * gInti).ediv (((n + 1 : ℕ) : ℤ) * rInt) : ℤ) : ℝ) / (2 : ℝ) ^ p -
      (2 : ℝ) ^ p * gi / (((n : ℝ) + 1) * (rInt : ℝ))| ≤ 1 / (2 : ℝ) ^ p := by
    have hn1_cast : ((((n + 1 : ℕ) : ℤ) * rInt : ℤ) : ℝ) = ((n : ℝ) + 1) * (rInt : ℝ) := by
      push_cast; rfl
    have heq : (2 : ℝ) ^ p * gi / (((n : ℝ) + 1) * (rInt : ℝ)) =
        ((Q * gInti : ℤ) : ℝ) / ((((n + 1 : ℕ) : ℤ) * rInt : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      rw [Int.cast_mul, hQ_cast, hgi_eq, hn1_cast, div_div,
        div_eq_div_iff (mul_pos hn1_pos hr_pos).ne'
          (mul_pos (mul_pos hn1_pos hr_pos) hQpos).ne']
      ring
    rw [heq, ← sub_div, abs_div, abs_of_pos hQpos]
    exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one hden_r_pos) hQpos.le
  have hsqrt_err : |(2 : ℝ) ^ p * gi / (((n : ℝ) + 1) * (rInt : ℝ)) -
      gi / (((n : ℝ) + 1) * √s)| ≤ 2 * √(U / μ) / (2 : ℝ) ^ p := by
    have hden_posR : (0 : ℝ) < ((n : ℝ) + 1) * (rInt : ℝ) * √s :=
      mul_pos (mul_pos hn1_pos hr_pos) hsq_pos
    have hdiff : (2 : ℝ) ^ p * gi / (((n : ℝ) + 1) * (rInt : ℝ)) -
        gi / (((n : ℝ) + 1) * √s) =
        gi * ((2 : ℝ) ^ p * √s - (rInt : ℝ)) / (((n : ℝ) + 1) * (rInt : ℝ) * √s) := by
      rw [div_sub_div _ _ (mul_pos hn1_pos hr_pos).ne' (mul_pos hn1_pos hsq_pos).ne',
        div_eq_div_iff (mul_ne_zero (mul_pos hn1_pos hr_pos).ne' (mul_pos hn1_pos hsq_pos).ne')
          hden_posR.ne']
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr_le_sqrt), abs_of_pos hden_posR]
    have hnum : |gi| * ((2 : ℝ) ^ p * √s - (rInt : ℝ)) ≤ √U * √s :=
      (mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ p * √s - (rInt : ℝ) ≤ 1 by linarith)
        (abs_nonneg _)).trans (by rw [mul_one]; exact hgi_bd)
    have hden_ge : (1 : ℝ) * ((2 : ℝ) ^ p * √s / 2) * √s ≤ ((n : ℝ) + 1) * (rInt : ℝ) * √s :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hn1 (by linarith) (by positivity) (by positivity)) hsq_pos.le
    have hden_lo : (0 : ℝ) < (1 : ℝ) * ((2 : ℝ) ^ p * √s / 2) * √s := by positivity
    calc |gi| * ((2 : ℝ) ^ p * √s - (rInt : ℝ)) / (((n : ℝ) + 1) * (rInt : ℝ) * √s)
        ≤ (√U * √s) / (((n : ℝ) + 1) * (rInt : ℝ) * √s) :=
          div_le_div_of_nonneg_right hnum hden_posR.le
      _ ≤ (√U * √s) / ((1 : ℝ) * ((2 : ℝ) ^ p * √s / 2) * √s) :=
          div_le_div_of_nonneg_left (by positivity) hden_lo hden_ge
      _ = 2 * (√U / √s) / (2 : ℝ) ^ p := by field_simp
      _ ≤ 2 * (√U / √μ) / (2 : ℝ) ^ p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.sqrt_nonneg U) (Real.sqrt_pos.mpr hμ_pos)
              (Real.sqrt_le_sqrt hs_ge_μ)) (by norm_num)) hQpos.le
      _ = 2 * √(U / μ) / (2 : ℝ) ^ p := by rw [Real.sqrt_div (by linarith)]
  have h1_le_sqrt : (1 : ℝ) ≤ √(U / μ) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg (by linarith) hμ_pos.le), one_pow,
      le_div_iff₀ hμ_pos, one_mul]
    exact hμ_le_U
  have h1Q : 1 / (2 : ℝ) ^ p ≤ √(U / μ) / (2 : ℝ) ^ p :=
    div_le_div_of_nonneg_right h1_le_sqrt hQpos.le
  set x := (((Q * gInti).ediv (((n + 1 : ℕ) : ℤ) * rInt) : ℤ) : ℝ) / (2 : ℝ) ^ p
  set y := (2 : ℝ) ^ p * gi / (((n : ℝ) + 1) * (rInt : ℝ))
  set z := gi / (((n : ℝ) + 1) * √s)
  have htri : |(ci - x) - (ci - z)| ≤ |x - y| + |y - z| := by
    have : (ci - x) - (ci - z) = -((x - y) + (y - z)) := by ring
    rw [this, abs_neg]; exact abs_add_le _ _
  have h3eq : √(U / μ) / (2 : ℝ) ^ p + 2 * √(U / μ) / (2 : ℝ) ^ p =
      3 * √(U / μ) / (2 : ℝ) ^ p := by ring
  linarith

private theorem nat_succ_le_two_pow {m : ℕ} (hm : 2 ≤ m) : m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k _ ih => rw [pow_succ]; omega

private theorem ell_shape_tol_le {n t : ℕ} (hn2 : 2 ≤ n) (ht : t < ellN n) :
    (n : ℝ) * (1 / (2 : ℝ) ^ ellPrec n) ≤
      (1 / (((16 * n * (n + 1) : ℕ) : ℤ) : ℝ)) *
        (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) := by
  have hQpos : (0 : ℝ) < (2 : ℝ) ^ ellPrec n := by positivity
  have hLHS_nat : n * (16 * n * (n + 1)) ≤ 2 ^ (3 * n + 5) := by
    have hn_pow : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    have hn1_pow : n + 1 ≤ 2 ^ n := nat_succ_le_two_pow hn2
    calc n * (16 * n * (n + 1)) = 16 * (n * n * (n + 1)) := by ring
      _ ≤ 32 * (2 ^ n * 2 ^ n * 2 ^ n) :=
          Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul hn_pow hn_pow) hn1_pow)
      _ = 2 ^ (3 * n + 5) := by rw [← pow_add, ← pow_add]; ring_nf
  have hLHS_R : ((n * (16 * n * (n + 1)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((3 * n + 5 : ℕ) : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast hLHS_nat
  have hexp : ((3 * n + 5 : ℕ) : ℤ) ≤
      (ellPrec n : ℤ) + (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) := by
    dsimp only [ellPrec]; omega
  have h2 : (2 : ℝ) ^ ((3 * n + 5 : ℕ) : ℤ) ≤
      (2 : ℝ) ^ (ellPrec n : ℤ) * (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) hexp
  have h3 : (n : ℝ) * ((16 * n * (n + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ellPrec n * (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) := by
    have := hLHS_R.trans h2
    rw [Nat.cast_mul, zpow_natCast] at this
    exact this
  rw [mul_one_div, div_le_iff₀ hQpos, one_div_mul_eq_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), Int.cast_natCast]
  linarith

private theorem ell_center_sq_bound {n t : ℕ} (hn2 : 2 ≤ n) (ht : t < ellN n) :
    (n : ℝ) * (9 * (2 : ℝ) ^ (3 * t) / ((2 : ℝ) ^ ellPrec n) ^ 2) ≤
      (1 / (((16 * n * (n + 1) : ℕ) : ℤ) : ℝ)) ^ 2 *
        (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) / 2 := by
  have hn_pow : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have hn1_pow : n + 1 ≤ 2 ^ n := nat_succ_le_two_pow hn2
  have hcoef_nat : 9 * n * (2 * (16 * n * (n + 1)) ^ 2) ≤ 2 ^ (5 * n + 13) := by
    calc 9 * n * (2 * (16 * n * (n + 1)) ^ 2)
        = 4608 * (n * n * n * (n + 1) * (n + 1)) := by ring
      _ ≤ 8192 * (2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n * 2 ^ n) :=
          Nat.mul_le_mul (by norm_num)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hn_pow hn_pow)
              hn_pow) hn1_pow) hn1_pow)
      _ = 2 ^ (5 * n + 13) := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hcoef_R : (9 * (n : ℝ)) * (2 * ((16 * n * (n + 1) : ℕ) : ℝ) ^ 2) ≤
      (2 : ℝ) ^ ((5 * n + 13 : ℕ) : ℤ) := by
    rw [zpow_natCast]; exact_mod_cast hcoef_nat
  have hexp : ((5 * n + 13 : ℕ) : ℤ) + (3 * (t : ℤ)) ≤
      2 * (ellPrec n : ℤ) + (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) := by
    dsimp only [ellPrec]; omega
  have h2pow : (2 : ℝ) ^ ((5 * n + 13 : ℕ) : ℤ) * (2 : ℝ) ^ (3 * t) ≤
      ((2 : ℝ) ^ ellPrec n) ^ 2 * (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) := by
    have h1 : (2 : ℝ) ^ (((5 * n + 13 : ℕ) : ℤ) + 3 * (t : ℤ)) ≤
        (2 : ℝ) ^ (2 * (ellPrec n : ℤ) + (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ))) :=
      zpow_le_zpow_right₀ (by norm_num) hexp
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)] at h1
    have hz3 : (2 : ℝ) ^ (3 * (t : ℤ)) = (2 : ℝ) ^ (3 * t) := by
      rw [show (3 * (t : ℤ)) = ((3 * t : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hzp2 : (2 : ℝ) ^ (2 * (ellPrec n : ℤ)) = ((2 : ℝ) ^ ellPrec n) ^ 2 := by
      rw [show (2 * (ellPrec n : ℤ)) = ((2 * ellPrec n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        pow_mul']
    rwa [hz3, hzp2] at h1
  have hmain : (n : ℝ) * (9 * (2 : ℝ) ^ (3 * t)) * (2 * ((16 * n * (n + 1) : ℕ) : ℝ) ^ 2) ≤
      ((2 : ℝ) ^ ellPrec n) ^ 2 * (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) := by
    calc (n : ℝ) * (9 * (2 : ℝ) ^ (3 * t)) * (2 * ((16 * n * (n + 1) : ℕ) : ℝ) ^ 2)
        = (9 * (n : ℝ)) * (2 * ((16 * n * (n + 1) : ℕ) : ℝ) ^ 2) * (2 : ℝ) ^ (3 * t) := by ring
      _ ≤ (2 : ℝ) ^ ((5 * n + 13 : ℕ) : ℤ) * (2 : ℝ) ^ (3 * t) :=
          mul_le_mul_of_nonneg_right hcoef_R (by positivity)
      _ ≤ _ := h2pow
  rw [Int.cast_natCast, mul_div_assoc, one_div, inv_pow, inv_mul_eq_div, div_div,
    ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private theorem ell_center_err_le_one {n t : ℕ} (ht : t < ellN n) :
    3 * √((2 : ℝ) ^ (3 * t)) / (2 : ℝ) ^ ellPrec n ≤ 1 := by
  have hQpos : (0 : ℝ) < (2 : ℝ) ^ ellPrec n := by positivity
  rw [div_le_one hQpos]
  have hsq_le : (3 * √((2 : ℝ) ^ (3 * t))) ^ 2 ≤ ((2 : ℝ) ^ ellPrec n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul]
    calc (3 : ℝ) ^ 2 * (2 : ℝ) ^ (3 * t)
        ≤ (2 : ℝ) ^ 4 * (2 : ℝ) ^ (3 * t) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ (3 * t + 4) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ (ellPrec n * 2) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [ellPrec]; omega)
  nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ (3 * t))]

private theorem ell_shape_entry_err {n p : ℕ} {DθZ sInt AijInt giInt gjInt : ℤ}
    {Aij gi gj s : ℝ} (hn2 : 2 ≤ n) (hQpos : 0 < (2 : ℝ) ^ p) (hDθ_pos : (0 : ℝ) < (DθZ : ℝ))
    (hs_pos : 0 < s) (hgi_eq : (giInt : ℝ) / (2 : ℝ) ^ p = gi)
    (hgj_eq : (gjInt : ℝ) / (2 : ℝ) ^ p = gj) (hs_eq : (sInt : ℝ) / (2 : ℝ) ^ p = s)
    (hAij_eq : (AijInt : ℝ) / (2 : ℝ) ^ p = Aij)
    (hden_pos : 0 < DθZ * ((n : ℤ) ^ 2 - 1) * ((n : ℤ) + 1) * sInt) :
    |((((DθZ + 3) * (n : ℤ) ^ 2 *
        (((n : ℤ) + 1) * sInt * AijInt - 2 * giInt * gjInt)).ediv
        (DθZ * ((n : ℤ) ^ 2 - 1) * ((n : ℤ) + 1) * sInt) : ℤ) : ℝ) / (2 : ℝ) ^ p -
      (1 + 3 * (1 / (DθZ : ℝ))) *
        (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (Aij - 2 / ((n : ℝ) + 1) * (gi * gj / s)))| ≤
      1 / (2 : ℝ) ^ p := by
  set num : ℤ := (DθZ + 3) * (n : ℤ) ^ 2 * (((n : ℤ) + 1) * sInt * AijInt - 2 * giInt * gjInt)
  set den : ℤ := DθZ * ((n : ℤ) ^ 2 - 1) * ((n : ℤ) + 1) * sInt
  have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn2m_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hD_ne : (DθZ : ℝ) ≠ 0 := hDθ_pos.ne'
  have hgi : (giInt : ℝ) = (2 : ℝ) ^ p * gi := by rw [← hgi_eq, mul_div_cancel₀ _ hQpos.ne']
  have hgj : (gjInt : ℝ) = (2 : ℝ) ^ p * gj := by rw [← hgj_eq, mul_div_cancel₀ _ hQpos.ne']
  have hsi : (sInt : ℝ) = (2 : ℝ) ^ p * s := by rw [← hs_eq, mul_div_cancel₀ _ hQpos.ne']
  have hAij : (AijInt : ℝ) = (2 : ℝ) ^ p * Aij := by rw [← hAij_eq, mul_div_cancel₀ _ hQpos.ne']
  have htarget : (num : ℝ) / (den : ℝ) / (2 : ℝ) ^ p =
      (1 + 3 * (1 / (DθZ : ℝ))) *
        (((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (Aij - 2 / ((n : ℝ) + 1) * (gi * gj / s))) := by
    dsimp only [num, den]
    push_cast
    rw [hgi, hgj, hsi, hAij]
    field_simp
  rw [← htarget, ← sub_div, abs_div, abs_of_pos hQpos]
  exact div_le_div_of_nonneg_right (abs_ediv_sub_div_le_one hden_pos) hQpos.le

/-- One finite-precision ellipsoid step preserves `EllInv`. -/
theorem ellInv_step {C : List LinearInequality} (hC : C ≠ [])
    (hzero : hasNegZeroRow C = false) {t : ℕ} (ht : t < ellN (LPFeasibility.encSystem C).length)
    {st : EllState} (hinv : EllInv C (LPFeasibility.encSystem C).length t st) :
    let n := (LPFeasibility.encSystem C).length
    let p := ellPrec n
    let par : EllParam := ((C, n),
      (((2 ^ p : ℕ) : ℤ), (((2 ^ ellEpsExp n : ℕ) : ℤ), ((2 ^ (p + ellWExp n) : ℕ) : ℤ))))
    EllInv C n (t + 1) (ellStep par st) := by
  intro n p par
  have hn2 : 2 ≤ n := two_le_encSystem_length hC
  have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hQpos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  set Q : ℤ := ((2 ^ p : ℕ) : ℤ)
  set twoEps : ℤ := ((2 ^ ellEpsExp n : ℕ) : ℤ)
  set QtwoW : ℤ := ((2 ^ (p + ellWExp n) : ℕ) : ℤ)
  set cInt := st.2.1
  set AInt := st.2.2
  set A := realMat n p AInt
  set c := realVec n p cInt
  have hμ_step : (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ)) ≤
      (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hU_step : (2 : ℝ) ^ (2 * ellR0Exp n + t) ≤ (2 : ℝ) ^ (2 * ellR0Exp n + (t + 1)) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  dsimp only [ellStep]
  by_cases hfound : st.1 = true
  · simp only [hfound, ↓reduceIte]
    refine ⟨hinv.c_len, hinv.A_len, hinv.A_row_len, hinv.A_symm,
      fun x => (mul_le_mul_of_nonneg_right hμ_step (dotProduct_self_nonneg x)).trans (hinv.A_lo x),
      fun x => (hinv.A_hi x).trans (mul_le_mul_of_nonneg_right hU_step (dotProduct_self_nonneg x)),
      fun j => (hinv.c_bound j).trans (by linarith),
      (fun hf => by rw [hfound] at hf; cases hf),
      hinv.found_sound,
      (fun hf => by rw [hfound] at hf; cases hf)⟩
  · have hfalse : st.1 = false := Bool.eq_false_iff.mpr hfound
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    cases hsep_eq : sepOracle C n Q twoEps QtwoW cInt with
    | none =>
      have hmem : C ∈ LPFeasibility := sepOracle_none_mem_LP hC hsep_eq
      refine ⟨hinv.c_len, hinv.A_len, hinv.A_row_len, hinv.A_symm,
        fun x => (mul_le_mul_of_nonneg_right hμ_step (dotProduct_self_nonneg x)).trans
          (hinv.A_lo x),
        fun x => (hinv.A_hi x).trans
          (mul_le_mul_of_nonneg_right hU_step (dotProduct_self_nonneg x)),
        fun j => (hinv.c_bound j).trans (by linarith),
        (fun hf => by cases hf),
        fun _ => hmem,
        (fun hf => by cases hf)⟩
    | some aList =>
      obtain ⟨ha_len, ha_ne, ha_norm, hsep_cut⟩ := sepOracle_some_spec hC hzero hsep_eq
      set a : Fin n → ℝ := fun j => (aList.getD j.val 0 : ℝ)
      set μ : ℝ := (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ))
      set μs : ℝ := (2 : ℝ) ^ (2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ))
      set U : ℝ := (2 : ℝ) ^ (2 * ellR0Exp n + t)
      have hμ_pos : 0 < μ := by positivity
      have hμs_pos : 0 < μs := by positivity
      have hμs_eq : μs = μ / 4 := by
        dsimp only [μs, μ]
        have heq : 2 * (ellR0Exp n : ℤ) - 2 * ((t + 1 : ℕ) : ℤ) =
            (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ)) - 2 := by push_cast; ring
        rw [heq, zpow_sub₀ (by norm_num)]
        norm_num
      have hAT : Aᵀ = A := realMat_transpose_eq hinv.A_symm
      have hA_pd : A.PosDef := posDef_of_lower_bound hAT hμ_pos hinv.A_lo
      set gInt : List ℤ :=
        (List.range n).map fun i => ListMatrix.dotProduct n (AInt.getD i []) aList
      set sInt : ℤ := ListMatrix.dotProduct n aList gInt
      set rInt : ℤ := (natSqrtBin (Q * sInt).natAbs : ℤ)
      set DθZ : ℤ := ((16 * n * (n + 1) : ℕ) : ℤ)
      set nZ : ℤ := (n : ℤ)
      set den : ℤ := DθZ * (nZ ^ 2 - 1) * (nZ + 1) * sInt
      set cInt' : List ℤ := (List.range n).map fun i =>
        cInt.getD i 0 - (Q * gInt.getD i 0).ediv (((n + 1 : ℕ) : ℤ) * rInt)
      set AInt' : List (List ℤ) := (List.range n).map fun i =>
        (List.range n).map fun j =>
          ((DθZ + 3) * nZ ^ 2 *
            ((nZ + 1) * sInt * (AInt.getD i []).getD j 0 -
              2 * gInt.getD i 0 * gInt.getD j 0)).ediv den
      set g : Fin n → ℝ := A *ᵥ a
      set s : ℝ := a ⬝ᵥ g
      have hg_eq : ∀ i : Fin n, (gInt.getD i.val 0 : ℝ) / (2 : ℝ) ^ p = g i := fun i => by
        dsimp only [gInt]
        rw [getD_map_range_lp _ 0 i.isLt, listDotProduct_eq_sum_fin]
        simp only [g, Matrix.mulVec, dotProduct, A, realMat, Matrix.of_apply, a, Int.cast_sum,
          Int.cast_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hs_eq : (sInt : ℝ) / (2 : ℝ) ^ p = s := by
        dsimp only [sInt]
        rw [listDotProduct_eq_sum_fin]
        simp only [s, dotProduct, a, Int.cast_sum, Int.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hg_eq i]; ring
      have hs_ge_μ : μ ≤ s := by
        calc μ = μ * 1 := (mul_one _).symm
          _ ≤ μ * (a ⬝ᵥ a) := mul_le_mul_of_nonneg_left ha_norm hμ_pos.le
          _ ≤ a ⬝ᵥ (A *ᵥ a) := hinv.A_lo a
      have hs_pos : 0 < s := lt_of_lt_of_le hμ_pos hs_ge_μ
      have hsInt_ge : (16 : ℝ) ≤ (sInt : ℝ) := by
        have h1 : (2 : ℝ) ^ (p : ℤ) * μ ≤ (sInt : ℝ) := by
          have : (sInt : ℝ) = (2 : ℝ) ^ p * s := by rw [← hs_eq]; field_simp
          rw [this, zpow_natCast]
          exact mul_le_mul_of_nonneg_left hs_ge_μ hQpos.le
        have hexp : (4 : ℤ) ≤ (p : ℤ) + (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ)) := by
          have ht' : t < ellN n := ht
          dsimp only [p, ellPrec]; omega
        have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ ((p : ℤ) + (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ))) := by
          calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) := by norm_num
            _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) hexp
        rw [zpow_add₀ (by norm_num)] at h2
        exact h2.trans h1
      have hsInt_pos : 0 < sInt := by
        have : (0 : ℝ) < (sInt : ℝ) := by linarith
        exact_mod_cast this
      have hden_pos : 0 < den := by
        have hD : 0 < DθZ := by dsimp only [DθZ]; positivity
        have hn2m : 0 < nZ ^ 2 - 1 := by dsimp only [nZ]; nlinarith
        have hn1 : 0 < nZ + 1 := by dsimp only [nZ]; omega
        dsimp only [den]; positivity
      have hQs_pos : 0 < Q * sInt := mul_pos (by dsimp only [Q]; positivity) hsInt_pos
      have hQs_nat : ((Q * sInt).natAbs : ℝ) = (2 : ℝ) ^ p * (sInt : ℝ) := by
        have h1 : ((Q * sInt).natAbs : ℤ) = Q * sInt := Int.natAbs_of_nonneg hQs_pos.le
        have h2 : (((Q * sInt).natAbs : ℤ) : ℝ) = ((Q * sInt : ℤ) : ℝ) := by exact_mod_cast h1
        rw [Int.cast_natCast, Int.cast_mul] at h2
        rw [h2]
        dsimp only [Q]
        rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
      have hr_spec := natSqrtBin_spec (Q * sInt).natAbs
      have hr_ge2 : 2 ≤ rInt := by
        have hQs16 : 16 ≤ (Q * sInt).natAbs := by
          have h1 : (16 : ℝ) ≤ ((Q * sInt).natAbs : ℝ) := by
            rw [hQs_nat]
            have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ p := one_le_pow₀ (by norm_num)
            nlinarith
          exact_mod_cast h1
        have : 2 ≤ natSqrtBin (Q * sInt).natAbs := by
          by_contra hlt
          have hle1 : natSqrtBin (Q * sInt).natAbs ≤ 1 := by omega
          have : (natSqrtBin (Q * sInt).natAbs + 1) ^ 2 ≤ 4 := by nlinarith
          omega
        dsimp only [rInt]
        exact_mod_cast this
      have hr_pos : (0 : ℝ) < (rInt : ℝ) := by exact_mod_cast (by omega : 0 < rInt)
      set θ : ℝ := 1 / (DθZ : ℝ)
      have hDθ_pos : (0 : ℝ) < (DθZ : ℝ) := by dsimp only [DθZ]; positivity
      have hθ_pos : 0 < θ := div_pos one_pos hDθ_pos
      have hθ_le : θ ≤ 1 / 96 := by
        dsimp only [θ, DθZ]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 96 ≤ 16 * n * (n + 1) := by nlinarith
        exact_mod_cast (by linarith : 1 * 96 ≤ 1 * (16 * n * (n + 1)))
      have hθ_le1 : θ ≤ 1 := hθ_le.trans (by norm_num)
      -- 1. Shape matrix perturbation bound: `|A' i j - (1 + 3 θ) * centralCutShape A a i j| ≤ 1 /
      -- Q`.
      set A' : Matrix (Fin n) (Fin n) ℝ := realMat n p AInt'
      set As : Matrix (Fin n) (Fin n) ℝ := centralCutShape A a
      have hA'_symm : ∀ i < n, ∀ j < n,
          (AInt'.getD i []).getD j 0 = (AInt'.getD j []).getD i 0 := fun i hi j hj => by
        have hget : ∀ u < n, ∀ v < n, (AInt'.getD u []).getD v 0 =
            ((DθZ + 3) * nZ ^ 2 *
              ((nZ + 1) * sInt * (AInt.getD u []).getD v 0 -
                2 * gInt.getD u 0 * gInt.getD v 0)).ediv den := fun u hu v hv => by
          dsimp only [AInt']
          rw [getD_map_range_lp _ [] hu, getD_map_range_lp _ 0 hv]
        rw [hget i hi j hj, hget j hj i hi, hinv.A_symm i hi j hj]
        congr 1; ring
      have hA'_T : A'ᵀ = A' := realMat_transpose_eq hA'_symm
      have hA'_err : ∀ i j : Fin n, |A' i j - (1 + 3 * θ) * As i j| ≤ 1 / (2 : ℝ) ^ p := by
        intro i j
        have hAs_ij : As i j =
            ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (A i j - 2 / ((n : ℝ) + 1) * (g i * g j / s)) := by
          dsimp only [As]
          rw [centralCutShape_of_two_le_card A a (by simpa using hn2)]
          simp only [Fintype.card_fin, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
            centralCutDir, Pi.smul_apply, smul_eq_mul, g, s]
          have hsqne : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          field_simp
          rw [Real.sq_sqrt hs_pos.le]
        have hA'_ij : A' i j = ((((DθZ + 3) * nZ ^ 2 *
            ((nZ + 1) * sInt * (AInt.getD i.val []).getD j.val 0 -
              2 * gInt.getD i.val 0 * gInt.getD j.val 0)).ediv den : ℤ) : ℝ) / (2 : ℝ) ^ p := by
          simp only [A', realMat, Matrix.of_apply, AInt']
          rw [getD_map_range_lp _ [] i.isLt, getD_map_range_lp _ 0 j.isLt]
        rw [hA'_ij, hAs_ij]
        exact ell_shape_entry_err hn2 hQpos hDθ_pos hs_pos (hg_eq i) (hg_eq j) hs_eq rfl hden_pos
      -- Bound `n / 2^p ≤ θ * μs`.
      have hshape_tol : (n : ℝ) * (1 / (2 : ℝ) ^ p) ≤ θ * μs := ell_shape_tol_le hn2 ht
      have hAs_lo : ∀ x : Fin n → ℝ, μs * (x ⬝ᵥ x) ≤ x ⬝ᵥ (As *ᵥ x) := by
        rw [hμs_eq]
        exact centralCutShape_lower_bound hA_pd ha_ne hμ_pos hinv.A_lo
      have hA'_dom : ∀ x : Fin n → ℝ, (1 + 2 * θ) * (x ⬝ᵥ (As *ᵥ x)) ≤ x ⬝ᵥ (A' *ᵥ x) := by
        intro x
        have herr := abs_dotProduct_mulVec_le_card_mul (E := A' - (1 + 3 * θ) • As)
          (δ := 1 / (2 : ℝ) ^ p) (by positivity)
          (fun i j => by
            simpa [Matrix.sub_apply, Matrix.smul_apply] using hA'_err i j) x
        simp only [Fintype.card_fin, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul] at herr
        have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
        have h1 : (n : ℝ) * (1 / (2 : ℝ) ^ p) * (x ⬝ᵥ x) ≤ θ * (x ⬝ᵥ (As *ᵥ x)) :=
          calc (n : ℝ) * (1 / (2 : ℝ) ^ p) * (x ⬝ᵥ x)
              ≤ (θ * μs) * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hshape_tol hxx
            _ = θ * (μs * (x ⬝ᵥ x)) := by ring
            _ ≤ θ * (x ⬝ᵥ (As *ᵥ x)) := mul_le_mul_of_nonneg_left (hAs_lo x) hθ_pos.le
        linarith [(abs_le.mp herr).1]
      have hA'_up : ∀ x : Fin n → ℝ, x ⬝ᵥ (A' *ᵥ x) ≤ (1 + 4 * θ) * (x ⬝ᵥ (As *ᵥ x)) := by
        intro x
        have herr := abs_dotProduct_mulVec_le_card_mul (E := A' - (1 + 3 * θ) • As)
          (δ := 1 / (2 : ℝ) ^ p) (by positivity)
          (fun i j => by
            simpa [Matrix.sub_apply, Matrix.smul_apply] using hA'_err i j) x
        simp only [Fintype.card_fin, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul] at herr
        have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
        have h1 : (n : ℝ) * (1 / (2 : ℝ) ^ p) * (x ⬝ᵥ x) ≤ θ * (x ⬝ᵥ (As *ᵥ x)) :=
          calc (n : ℝ) * (1 / (2 : ℝ) ^ p) * (x ⬝ᵥ x)
              ≤ (θ * μs) * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hshape_tol hxx
            _ = θ * (μs * (x ⬝ᵥ x)) := by ring
            _ ≤ θ * (x ⬝ᵥ (As *ᵥ x)) := mul_le_mul_of_nonneg_left (hAs_lo x) hθ_pos.le
        linarith [(abs_le.mp herr).2]
      have hA'_lo : ∀ x : Fin n → ℝ, μs * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A' *ᵥ x) := fun x => by
        have h1 := hAs_lo x
        have h2 := hA'_dom x
        have h3 : 0 ≤ x ⬝ᵥ (As *ᵥ x) := (mul_nonneg hμs_pos.le (dotProduct_self_nonneg x)).trans h1
        nlinarith
      have hA'_pd : A'.PosDef := posDef_of_lower_bound hA'_T hμs_pos hA'_lo
      have hA'_hi : ∀ x : Fin n → ℝ,
          x ⬝ᵥ (A' *ᵥ x) ≤ (2 : ℝ) ^ (2 * ellR0Exp n + (t + 1)) * (x ⬝ᵥ x) := fun x => by
        have hAs_up := centralCutShape_upper_bound hA_pd ha_ne x
        have hAx_hi := hinv.A_hi x
        have hU2 : (2 : ℝ) ^ (2 * ellR0Exp n + (t + 1)) = 2 * U := by
          dsimp only [U]; rw [← add_assoc, pow_succ]; ring
        rw [hU2]
        have hxx : 0 ≤ x ⬝ᵥ x := dotProduct_self_nonneg x
        have hAs_le : x ⬝ᵥ (As *ᵥ x) ≤ (4 / 3) * (U * (x ⬝ᵥ x)) :=
          hAs_up.trans (mul_le_mul_of_nonneg_left hAx_hi (by norm_num))
        have h14 : (1 + 4 * θ) * (4 / 3) ≤ 2 := by linarith
        have hA'1 := hA'_up x
        have h14_nn : 0 ≤ 1 + 4 * θ := by positivity
        have hUxx : 0 ≤ U * (x ⬝ᵥ x) := mul_nonneg (by positivity) hxx
        nlinarith
      -- 2. Center perturbation bound.
      set c' : Fin n → ℝ := realVec n p cInt'
      set cs : Fin n → ℝ := centralCutCenter A c a
      have hg_bound : ∀ i : Fin n, |g i| ≤ √U * √s := fun i => by
        have hcs := hA_pd.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) a
        have hei : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℝ)) = A i i := by
          simp [Matrix.mulVec_single]
        have hgi : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ a) = g i := by
          simp [g]
        have hsq : (g i) ^ 2 ≤ A i i * s := by
          simpa only [star_trivial, hei, hgi, s, g, sq] using hcs
        have hUi : A i i ≤ U := by
          have := hinv.A_hi (Pi.single i (1 : ℝ))
          simpa [hei, dotProduct_single, U] using this
        have hsq2 : |g i| ^ 2 ≤ (√U * √s) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs_pos.le]
          exact hsq.trans (mul_le_mul_of_nonneg_right hUi hs_pos.le)
        nlinarith [abs_nonneg (g i), mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg s)]
      have hsqrt_Qs : √((Q * sInt).natAbs : ℝ) = (2 : ℝ) ^ p * √s := by
        rw [hQs_nat, show (sInt : ℝ) = (2 : ℝ) ^ p * s by rw [← hs_eq]; field_simp,
          ← mul_assoc, ← sq, Real.sqrt_mul (by positivity), Real.sqrt_sq hQpos.le]
      have hr_le_sqrt : (rInt : ℝ) ≤ (2 : ℝ) ^ p * √s := by
        rw [← hsqrt_Qs]
        have h1 : ((rInt : ℝ)) ^ 2 ≤ ((Q * sInt).natAbs : ℝ) := by
          dsimp only [rInt]; rw [Int.cast_natCast]; exact_mod_cast hr_spec.1
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq hr_pos.le] at h2
      have hsqrt_lt_r1 : (2 : ℝ) ^ p * √s < (rInt : ℝ) + 1 := by
        rw [← hsqrt_Qs]
        have h1 : ((Q * sInt).natAbs : ℝ) < ((rInt : ℝ) + 1) ^ 2 := by
          dsimp only [rInt]; rw [Int.cast_natCast]; exact_mod_cast hr_spec.2
        have h2 := Real.sqrt_lt_sqrt (by positivity) h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have h2r_ge : (2 : ℝ) ^ p * √s ≤ 2 * (rInt : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (rInt : ℝ) := by exact_mod_cast (by omega : 1 ≤ rInt)
        linarith
      have hc'_coord_err : ∀ i : Fin n,
          |c' i - cs i| ≤ 3 * √(U / μ) / (2 : ℝ) ^ p := fun i => by
        have hc'_i : c' i = c i - (((Q * gInt.getD i.val 0).ediv
            (((n + 1 : ℕ) : ℤ) * rInt) : ℤ) : ℝ) / (2 : ℝ) ^ p := by
          simp only [c', realVec, cInt', c]
          rw [getD_map_range_lp _ 0 i.isLt]
          push_cast; ring
        have hcs_i : cs i = c i - g i / (((n : ℝ) + 1) * √s) := by
          simp only [cs, centralCutCenter, centralCutDir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Fintype.card_fin, g, s]
          have hsqne : √(a ⬝ᵥ A *ᵥ a) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          field_simp
        rw [hc'_i, hcs_i]
        have hQ_cast : (Q : ℝ) = (2 : ℝ) ^ p := by
          dsimp only [Q]; rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
        have hμ_le_U : μ ≤ U := by
          dsimp only [U, μ]; rw [← zpow_natCast]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        exact ell_center_coord_err hQpos hQ_cast (hg_eq i) hs_pos hμ_pos hs_ge_μ hμ_le_U
          (by omega) hr_le_sqrt hsqrt_lt_r1 h2r_ge (hg_bound i)
      have hUdivμ : U / μ = (2 : ℝ) ^ (3 * t) := by
        dsimp only [U, μ]
        rw [← zpow_natCast, ← zpow_sub₀ (by norm_num)]
        rw [show ((2 * ellR0Exp n + t : ℕ) : ℤ) - (2 * (ellR0Exp n : ℤ) - 2 * (t : ℤ)) =
            ((3 * t : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      have hc'_err : (cs - c') ⬝ᵥ (cs - c') ≤ θ ^ 2 * μs / 2 := by
        have hsum : (cs - c') ⬝ᵥ (cs - c') ≤ (n : ℝ) * (9 * (U / μ) / ((2 : ℝ) ^ p) ^ 2) := by
          calc (cs - c') ⬝ᵥ (cs - c')
              = ∑ i : Fin n, |c' i - cs i| ^ 2 := by
                simp only [dotProduct, Pi.sub_apply]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [sq_abs]; ring
            _ ≤ ∑ _i : Fin n, (3 * √(U / μ) / (2 : ℝ) ^ p) ^ 2 :=
                Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hc'_coord_err i) 2
            _ = (n : ℝ) * (9 * (U / μ) / ((2 : ℝ) ^ p) ^ 2) := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow, mul_pow,
                  Real.sq_sqrt (div_nonneg (by positivity) hμ_pos.le)]
                ring
        rw [hUdivμ] at hsum
        exact hsum.trans (ell_center_sq_bound hn2 ht)
      -- 3. Coordinate bound on `c'`: `|c' j| ≤ 2 * U_{t+1}`.
      have hc'_bound : ∀ j : Fin n, |c' j| ≤ 2 * (2 : ℝ) ^ (2 * ellR0Exp n + (t + 1)) := fun j => by
        have hstep_le : |cs j - c j| ≤ √U := by
          have hcs_j : cs j - c j = -(g j / (((n : ℝ) + 1) * √s)) := by
            simp only [cs, centralCutCenter, centralCutDir, Pi.sub_apply, Pi.smul_apply,
              smul_eq_mul, Fintype.card_fin, g, s, sub_sub_cancel_left]
            have hsqne : √(a ⬝ᵥ A *ᵥ a) ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
            field_simp
          rw [hcs_j, abs_neg, abs_div,
            abs_of_pos (mul_pos (Nat.cast_add_one_pos n) (Real.sqrt_pos.mpr hs_pos))]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
          have hsqne : √s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
          calc |g j| / (((n : ℝ) + 1) * √s)
              ≤ (√U * √s) / (((n : ℝ) + 1) * √s) :=
                div_le_div_of_nonneg_right (hg_bound j)
                  (mul_pos (Nat.cast_add_one_pos n) (Real.sqrt_pos.mpr hs_pos)).le
            _ ≤ (√U * √s) / (1 * √s) :=
                div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg U) (Real.sqrt_nonneg s))
                  (mul_pos one_pos (Real.sqrt_pos.mpr hs_pos))
                  (mul_le_mul_of_nonneg_right hn1 (Real.sqrt_nonneg s))
            _ = √U := by rw [one_mul, mul_div_cancel_right₀ _ hsqne]
        have herr_le1 : |c' j - cs j| ≤ 1 := by
          have h3 := ell_center_err_le_one ht
          rw [← hUdivμ] at h3
          exact (hc'_coord_err j).trans h3
        have hU1 : (1 : ℝ) ≤ U := one_le_pow₀ (by norm_num)
        have hsqrtU : √U ≤ U :=
          (Real.sqrt_le_left (zero_le_one.trans hU1)).mpr (le_self_pow₀ hU1 two_ne_zero)
        have hU2 : (2 : ℝ) ^ (2 * ellR0Exp n + (t + 1)) = 2 * U := by
          dsimp only [U]; rw [← add_assoc, pow_succ]; ring
        have htri : |c' j| ≤ |c j| + |cs j - c j| + |c' j - cs j| := by
          have h1 := abs_add_le (c j) (cs j - c j)
          have h2 := abs_add_le (cs j) (c' j - cs j)
          have heq1 : c j + (cs j - c j) = cs j := by ring
          have heq2 : cs j + (c' j - cs j) = c' j := by ring
          rw [heq1] at h1; rw [heq2] at h2; linarith only [h1, h2]
        rw [hU2]
        linarith only [htri, hinv.c_bound j, hstep_le, herr_le1, hsqrtU, hU1]
      -- 4. Determinant contraction and containment.
      have hdet_lt : A'.det <
          Real.exp (-3 / (4 * ((n : ℝ) + 1))) * A.det := by
        have h := det_perturbed_centralCut_lt hA_pd hA'_pd ha_ne hθ_pos.le (by
          simp only [Fintype.card_fin]
          dsimp only [θ, DθZ]
          rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
            Nat.cast_one]
          have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
          have heq : 4 * (n : ℝ) * (1 / (16 * (n : ℝ) * ((n : ℝ) + 1))) =
              1 / (4 * ((n : ℝ) + 1)) := by
            rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]; ring
          rw [heq]) hA'_up
        rwa [Fintype.card_fin] at h
      have hdet_new : A'.det ≤
          Real.exp (-(3 * ((t + 1 : ℕ) : ℝ)) / (4 * ((n : ℝ) + 1))) *
            (((2 : ℝ) ^ ellR0Exp n) ^ 2) ^ n := by
        have hdet_old := hinv.det_le hfalse
        have hexp_mul : Real.exp (-3 / (4 * ((n : ℝ) + 1))) *
            Real.exp (-(3 * (t : ℝ)) / (4 * ((n : ℝ) + 1))) =
            Real.exp (-(3 * ((t + 1 : ℕ) : ℝ)) / (4 * ((n : ℝ) + 1))) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc A'.det ≤ Real.exp (-3 / (4 * ((n : ℝ) + 1))) * A.det := hdet_lt.le
          _ ≤ Real.exp (-3 / (4 * ((n : ℝ) + 1))) *
              (Real.exp (-(3 * (t : ℝ)) / (4 * ((n : ℝ) + 1))) *
                (((2 : ℝ) ^ ellR0Exp n) ^ 2) ^ n) :=
              mul_le_mul_of_nonneg_left hdet_old (Real.exp_pos _).le
          _ = Real.exp (-(3 * ((t + 1 : ℕ) : ℝ)) / (4 * ((n : ℝ) + 1))) *
                (((2 : ℝ) ^ ellR0Exp n) ^ 2) ^ n := by rw [← mul_assoc, hexp_mul]
      have hcontain : perturbedPolytope C n ((2 : ℝ) ^ (-(ellEpsExp n : ℤ))) ((2 : ℝ) ^ ellWExp n) ⊆
          ellipsoid A' c' := by
        have hsub : perturbedPolytope C n ((2 : ℝ) ^ (-(ellEpsExp n : ℤ))) ((2 : ℝ) ^ ellWExp n) ⊆
            ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} :=
          fun x hx => ⟨hinv.not_found_contains hfalse hx, hsep_cut x hx⟩
        exact hsub.trans (ellipsoid_inter_halfspace_subset_perturbed hA_pd hA'_pd ha_ne hθ_pos
          hθ_le1 hμs_pos hAs_lo hA'_dom hc'_err)
      dsimp only
      rw [show ellUpdate par.1.2 par.2.1 st.2.1 st.2.2 aList = (cInt', AInt') from rfl]
      exact
        { c_len := by dsimp only [cInt']; rw [List.length_map, List.length_range]
          A_len := by dsimp only [AInt']; rw [List.length_map, List.length_range]
          A_row_len := fun i hi => by
            dsimp only [AInt']
            rw [getD_map_range_lp _ [] hi, List.length_map, List.length_range]
          A_symm := hA'_symm
          A_lo := hA'_lo
          A_hi := hA'_hi
          c_bound := hc'_bound
          det_le := fun _ => hdet_new
          found_sound := fun ht => by cases ht
          not_found_contains := fun _ => hcontain }

/-- Exact soundness and completeness of `ellipsoidDecide`. -/
theorem ellipsoidDecide_eq_true_iff (C : List LinearInequality) :
    ellipsoidDecide C = true ↔ C ∈ LPFeasibility := by
  unfold ellipsoidDecide
  by_cases hemp : C.isEmpty = true
  · simp only [hemp, ↓reduceIte, true_iff]
    have hnil : C = [] := List.isEmpty_iff.mp hemp
    subst hnil
    exact ⟨fun _ => 0, fun c hc => by cases hc⟩
  · have hC : C ≠ [] := by intro h; subst h; simp at hemp
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    by_cases hzero : hasNegZeroRow C = true
    · simp only [hzero, ↓reduceIte, Bool.false_eq_true, false_iff]
      intro ⟨x, hx⟩
      unfold hasNegZeroRow at hzero
      rw [List.any_eq_true] at hzero
      obtain ⟨c, hc, hcond⟩ := hzero
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      have h0 : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < c.coeffs.length := Finset.mem_range.mp hj
        rw [List.getD_eq_getElem _ _ hjlt, hcond.1 _ (List.getElem_mem hjlt), Int.cast_zero,
          zero_mul]
      have hle := hx c hc
      rw [h0] at hle
      have hlt : (c.bound : ℚ) < 0 := by exact_mod_cast hcond.2
      linarith
    · have hzeroF : hasNegZeroRow C = false := by cases h : hasNegZeroRow C <;> simp_all
      simp only [hzeroF, Bool.false_eq_true, ↓reduceIte]
      set n := (LPFeasibility.encSystem C).length
      set p := ellPrec n
      set par : EllParam := ((C, n),
        (((2 ^ p : ℕ) : ℤ), (((2 ^ ellEpsExp n : ℕ) : ℤ), ((2 ^ (p + ellWExp n) : ℕ) : ℤ))))
      set diagVal : ℤ := ((2 ^ (p + 2 * ellR0Exp n) : ℕ) : ℤ)
      have htrace : ∀ t ≤ ellN n, EllInv C n t ((ellStep par)^[t] (ellInit n diagVal)) := by
        intro t ht
        induction t with
        | zero => exact ellInv_zero hC
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          exact ellInv_step hC hzeroF
            (show t < ellN (LPFeasibility.encSystem C).length by dsimp only [n] at ht; omega)
            (ih (by omega))
      have hfinal := htrace (ellN n) le_rfl
      constructor
      · exact hfinal.found_sound
      · intro hmem
        by_contra hnf
        have hfalse : ((ellStep par)^[ellN n] (ellInit n diagVal)).1 = false :=
          Bool.eq_false_iff.mpr hnf
        have hn2 : 2 ≤ n := two_le_encSystem_length hC
        obtain ⟨z, hball⟩ := exists_ball_subset_perturbedPolytope_of_mem (C := C) (n := n)
          (fun c hc => coeffs_length_le_encLength hc) le_rfl hmem
          (r := (2 : ℝ) ^ (-(ellRExp n : ℤ))) (by positivity)
          (ε := (2 : ℝ) ^ (-(ellEpsExp n : ℤ))) (W := (2 : ℝ) ^ ellWExp n)
          (by
            have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
            calc (2 : ℝ) ^ (-(ellRExp n : ℤ)) * ((n : ℝ) * ((2 ^ n : ℕ) : ℝ))
                ≤ (2 : ℝ) ^ (-(ellRExp n : ℤ)) * ((2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
                  rw [Nat.cast_pow, Nat.cast_ofNat]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hn_pow (by positivity)) (by positivity)
              _ = (2 : ℝ) ^ (-(ellRExp n : ℤ) + (2 * n : ℕ)) := by
                  rw [← pow_add, ← two_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
              _ ≤ (2 : ℝ) ^ (-(ellEpsExp n : ℤ)) :=
                  zpow_le_zpow_right₀ (by norm_num) (by dsimp only [ellRExp, ellEpsExp]; omega))
          (by
            have hr1 : (2 : ℝ) ^ (-(ellRExp n : ℤ)) ≤ 1 := by
              rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by norm_num]
              exact zpow_le_zpow_right₀ (by norm_num) (by dsimp only [ellRExp]; omega)
            have hE2 : ((2 ^ ellE n : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (ellE n + 2) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
              have : (1 : ℝ) ≤ (2 : ℝ) ^ ellE n := one_le_pow₀ (by norm_num)
              linarith
            dsimp only [ellWExp, ellE] at hE2 ⊢
            linarith)
        have hA_pd : (realMat n p ((ellStep par)^[ellN n] (ellInit n diagVal)).2.2).PosDef :=
          posDef_of_lower_bound (realMat_transpose_eq hfinal.A_symm) (by positivity) hfinal.A_lo
        exact ellipsoid_volume_contradiction hA_pd (r := (2 : ℝ) ^ (-(ellRExp n : ℤ)))
          (R := (2 : ℝ) ^ ellR0Exp n) (by positivity) (by positivity) (K := ellK n)
          (N := ellN n) (by dsimp only [ellK]; omega)
          (hball.trans (hfinal.not_found_contains hfalse))
          (by simpa only [Fintype.card_fin] using hfinal.det_le hfalse)
          (by
            rw [← zpow_natCast, ← zpow_sub₀ (by norm_num), sub_neg_eq_add,
              show (ellR0Exp n : ℤ) + (ellRExp n : ℤ) = ((ellK n : ℕ) : ℤ) by
                dsimp only [ellR0Exp, ellRExp, ellK]; push_cast; ring, zpow_natCast])
          (by
            simp only [Fintype.card_fin]
            dsimp only [ellN]
            have hM : 8 * (n * (n + 1) * ellK n) ≤ 3 * (3 * (n * (n + 1) * ellK n)) := by omega
            have hL : 8 * n * (n + 1) * ellK n = 8 * (n * (n + 1) * ellK n) := by ring
            have hR : 3 * (3 * n * (n + 1) * ellK n) = 3 * (3 * (n * (n + 1) * ellK n)) := by ring
            omega)
          (by simp only [Fintype.card_fin]; omega)

end Correctness

end CslibFrontier.Computability.Complexity.Problems.LinearProgramming
