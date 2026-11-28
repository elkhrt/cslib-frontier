module


public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Dimension Polynomial-Time Fourier-Motzkin Linear Feasibility Solver

This module formalizes an exact rational Fourier-Motzkin elimination solver (`solveLP`) for
fixed-dimension linear inequality systems `A x ≤ b` over `ℚ`, together with binary vector/matrix
encodings (`encFinVec`, `encFinMat`), soundness (`solveLP_sound`), completeness
(`solveLP_complete`), and polynomial-time computability (`isPolyTime_solveLP`) in fixed dimension.

## Main definitions

* `CslibFrontier.Computability.MaxPCSP.encFinVec`, `CslibFrontier.Computability.MaxPCSP.encFinMat`
* `CslibFrontier.Computability.MaxPCSP.solveLP`

## Main results

* `CslibFrontier.Computability.MaxPCSP.solveLP_sound`
* `CslibFrontier.Computability.MaxPCSP.solveLP_complete`
* `CslibFrontier.Computability.MaxPCSP.isPolyTime_solveLP`
-/

public section

namespace CslibFrontier.Computability.MaxPCSP

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Constant-dimension rational Fourier–Motzkin linear inequality solver -/

section FourierMotzkinLP

/-- Binary encoding of fixed-size rational vectors `Fin n → ℚ`. -/
noncomputable def encFinVec (n : ℕ) : (Fin n → ℚ) ↪ List Bool :=
  ⟨fun v => encList encRat ((List.finRange n).map v), fun v₁ v₂ h => by
    have h' := (encList encRat).injective h
    funext i
    have hlen : i.val < ((List.finRange n).map v₁).length := by simp
    have hg : ((List.finRange n).map v₁)[i.val]'hlen =
        ((List.finRange n).map v₂)[i.val]'(h' ▸ hlen) := by
      congr 1
    simpa using hg⟩

/-- Binary encoding of fixed-size rational matrices `Fin m → Fin n → ℚ`. -/
noncomputable def encFinMat (m n : ℕ) : (Fin m → Fin n → ℚ) ↪ List Bool :=
  ⟨fun A => encList (encFinVec n) ((List.finRange m).map A), fun A₁ A₂ h => by
    have h' := (encList (encFinVec n)).injective h
    funext i
    have hlen : i.val < ((List.finRange m).map A₁).length := by simp
    have hg : ((List.finRange m).map A₁)[i.val]'hlen =
        ((List.finRange m).map A₂)[i.val]'(h' ▸ hlen) := by
      congr 1
    simpa using hg⟩

/-- Constructing a fixed-size rational vector coordinatewise is computable in polynomial time. -/
theorem isPolyTime_finVec_mk {Input : Type} {encIn : Input ↪ List Bool} {n : ℕ}
    {f : Fin n → Input → ℚ} (hf : ∀ i : Fin n, ComputableInPolyTime (f i) encIn encRat) :
    ComputableInPolyTime (fun x (i : Fin n) => f i x) encIn (encFinVec n) :=
  (ComputableInPolyTime.mapConst (List.finRange n) (fun i _ => hf i)).of_enc_eq fun _ => rfl

/-- Projecting a coordinate from a fixed-size rational vector is computable in polynomial time. -/
theorem isPolyTime_finVec_apply {n : ℕ} (i : Fin n) :
    ComputableInPolyTime (fun v : Fin n → ℚ => v i) (encFinVec n) encRat := by
  have hget := ComputableInPolyTime.listGetDWithInput (encA := encRat)
    (ComputableInPolyTime.of_eq (encIn := encFinVec n) (encOut := encList encRat) (fun _ => rfl))
    (.const i.val) (0 : ℚ)
  refine hget.of_enc_eq fun v => congrArg encRat ?_
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Constructing a fixed-size rational matrix entrywise is computable in polynomial time. -/
theorem isPolyTime_finMat_mk {Input : Type} {encIn : Input ↪ List Bool} {m n : ℕ}
    {f : Fin m → Fin n → Input → ℚ}
    (hf : ∀ i j, ComputableInPolyTime (f i j) encIn encRat) :
    ComputableInPolyTime (fun x (i : Fin m) (j : Fin n) => f i j x) encIn (encFinMat m n) :=
  (ComputableInPolyTime.mapConst (List.finRange m)
    (fun i _ => isPolyTime_finVec_mk (fun j => hf i j))).of_enc_eq fun _ => rfl

/-- Projecting an entry from a fixed-size rational matrix is computable in polynomial time. -/
theorem isPolyTime_finMat_apply {m n : ℕ} (i : Fin m) (j : Fin n) :
    ComputableInPolyTime (fun A : Fin m → Fin n → ℚ => A i j) (encFinMat m n) encRat := by
  have hrow : ComputableInPolyTime (fun A : Fin m → Fin n → ℚ => A i)
      (encFinMat m n) (encFinVec n) := by
    have hget := ComputableInPolyTime.listGetDWithInput (encA := encFinVec n)
      (ComputableInPolyTime.of_eq (encIn := encFinMat m n)
        (encOut := encList (encFinVec n)) (fun _ => rfl))
      (.const i.val) (fun _ => (0 : ℚ))
    refine hget.of_enc_eq fun A => congrArg (encFinVec n) ?_
    simp [List.getD_eq_getElem?_getD, i.isLt]
  exact (isPolyTime_finVec_apply j).comp hrow

/-- Exact rational dot product on `Fin n → ℚ`, computable in polynomial time for fixed `n`. -/
theorem isPolyTime_finDot {Input : Type} {encIn : Input ↪ List Bool} {n : ℕ}
    {u v : Input → Fin n → ℚ}
    (hu : ComputableInPolyTime u encIn (encFinVec n))
    (hv : ComputableInPolyTime v encIn (encFinVec n)) :
    ComputableInPolyTime (fun x => ∑ j : Fin n, u x j * v x j) encIn encRat := by
  induction n with
  | zero => exact .const 0
  | succ n ih =>
    have htail_u : ComputableInPolyTime (fun x (j : Fin n) => u x j.succ) encIn (encFinVec n) :=
      isPolyTime_finVec_mk fun j => (isPolyTime_finVec_apply j.succ).comp hu
    have htail_v : ComputableInPolyTime (fun x (j : Fin n) => v x j.succ) encIn (encFinVec n) :=
      isPolyTime_finVec_mk fun j => (isPolyTime_finVec_apply j.succ).comp hv
    have hhead := ComputableInPolyTime.rat_mul'
      ((isPolyTime_finVec_apply 0).comp hu) ((isPolyTime_finVec_apply 0).comp hv)
    refine (ComputableInPolyTime.rat_add' hhead (ih htail_u htail_v)).of_enc_eq fun x =>
      congrArg encRat ?_
    exact Fin.sum_univ_succ (fun j : Fin (n + 1) => u x j * v x j)

/-- Back-substitution step for Fourier–Motzkin elimination of variable `x_0`. -/
private def fmBackSub {m n : ℕ} (A : Fin m → Fin (n + 1) → ℚ) (b : Fin m → ℚ)
    (x' : Fin n → ℚ) : ℚ :=
  let evalBnd : Fin m → ℚ := fun i =>
    (b i - ∑ j : Fin n, A i j.succ * x' j) / A i 0
  let negList := (List.finRange m).filter (fun i => decide (A i 0 < 0))
  let posList := (List.finRange m).filter (fun i => decide (0 < A i 0))
  match negList with
  | i₀ :: rest =>
    rest.foldl (fun acc i => if acc ≤ evalBnd i then evalBnd i else acc) (evalBnd i₀)
  | [] =>
    match posList with
    | j₀ :: rest =>
      rest.foldl (fun acc j => if evalBnd j ≤ acc then evalBnd j else acc) (evalBnd j₀)
    | [] => 0

/-- Constant-dimension rational linear-inequality solver via Fourier–Motzkin elimination.
Given `(A, b)` over `ℚ`, returns `x : Fin n → ℚ` satisfying `A *ᵥ x ≤ b` whenever any solution
exists. -/
def solveLP : ∀ (m n : ℕ), (Fin m → Fin n → ℚ) → (Fin m → ℚ) → (Fin n → ℚ)
  | _, 0, _, _ => Fin.elim0
  | m, n + 1, A, b =>
    let pairIdx : Fin (m * m) → Fin m × Fin m := finProdFinEquiv.symm
    let A' : Fin (m * m) → Fin n → ℚ := fun p j =>
      let i := (pairIdx p).1
      let k := (pairIdx p).2
      if A i 0 = 0 then A i j.succ
      else if 0 < A i 0 ∧ A k 0 < 0 then A i 0 * A k j.succ - A k 0 * A i j.succ
      else 0
    let b' : Fin (m * m) → ℚ := fun p =>
      let i := (pairIdx p).1
      let k := (pairIdx p).2
      if A i 0 = 0 then b i
      else if 0 < A i 0 ∧ A k 0 < 0 then A i 0 * b k - A k 0 * b i
      else 0
    let x' := solveLP (m * m) n A' b'
    Fin.cons (fmBackSub A b x') x'

/-- Soundness and completeness of `solveLP`: whenever a rational solution exists, `solveLP` returns
one. -/
theorem solveLP_sound : ∀ (m n : ℕ) (A : Fin m → Fin n → ℚ) (b : Fin m → ℚ),
    (∃ x : Fin n → ℚ, ∀ i : Fin m, ∑ j : Fin n, A i j * x j ≤ b i) →
    ∀ i : Fin m, ∑ j : Fin n, A i j * solveLP m n A b j ≤ b i
  | m, 0, A, b, ⟨_, hx⟩, i => by simpa [solveLP] using hx i
  | m, n + 1, A, b, ⟨x, hx⟩, i => by
    let pairIdx : Fin (m * m) → Fin m × Fin m := finProdFinEquiv.symm
    let A' : Fin (m * m) → Fin n → ℚ := fun p j =>
      let r := (pairIdx p).1
      let k := (pairIdx p).2
      if A r 0 = 0 then A r j.succ
      else if 0 < A r 0 ∧ A k 0 < 0 then A r 0 * A k j.succ - A k 0 * A r j.succ
      else 0
    let b' : Fin (m * m) → ℚ := fun p =>
      let r := (pairIdx p).1
      let k := (pairIdx p).2
      if A r 0 = 0 then b r
      else if 0 < A r 0 ∧ A k 0 < 0 then A r 0 * b k - A k 0 * b r
      else 0
    -- Verify `x ∘ Fin.succ` solves the projected system `(A', b')`.
    have hproj_ex : ∃ y : Fin n → ℚ, ∀ p : Fin (m * m), ∑ j : Fin n, A' p j * y j ≤ b' p := by
      refine ⟨fun j => x j.succ, fun p => ?_⟩
      dsimp only [A', b']
      set r := (pairIdx p).1
      set k := (pairIdx p).2
      by_cases hr0 : A r 0 = 0
      · simp only [hr0, ↓reduceIte]
        have h := hx r
        rw [Fin.sum_univ_succ, hr0, zero_mul, zero_add] at h
        exact h
      · simp only [hr0, ↓reduceIte]
        by_cases hpos : 0 < A r 0 ∧ A k 0 < 0
        · simp only [hpos, and_self, ↓reduceIte]
          have hr := hx r
          have hk := hx k
          rw [Fin.sum_univ_succ] at hr hk
          have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ -A k 0 by linarith)
          have h2 := mul_le_mul_of_nonneg_left hk hpos.1.le
          have hsum : ∑ j : Fin n, (A r 0 * A k j.succ - A k 0 * A r j.succ) * x j.succ =
              A r 0 * (∑ j : Fin n, A k j.succ * x j.succ) +
                (-A k 0) * (∑ j : Fin n, A r j.succ * x j.succ) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
            ring
          rw [hsum]; linarith
        · simp [hpos]
    let x' := solveLP (m * m) n A' b'
    have hx' : ∀ p : Fin (m * m), ∑ j : Fin n, A' p j * x' j ≤ b' p :=
      solveLP_sound (m * m) n A' b' hproj_ex
    -- Extract the zero-row and pairwise lower-vs-upper inequalities for `x'`.
    have hzero_row : ∀ r : Fin m, A r 0 = 0 → ∑ j : Fin n, A r j.succ * x' j ≤ b r := by
      intro r hr0
      have h := hx' (finProdFinEquiv (r, r))
      have hpair : pairIdx (finProdFinEquiv (r, r)) = (r, r) :=
        Equiv.symm_apply_apply finProdFinEquiv (r, r)
      simp only [A', b', hpair, hr0, ↓reduceIte] at h
      exact h
    let evalBnd : Fin m → ℚ := fun r => (b r - ∑ j : Fin n, A r j.succ * x' j) / A r 0
    have hlow_le_up : ∀ r k : Fin m, 0 < A r 0 → A k 0 < 0 → evalBnd k ≤ evalBnd r := by
      intro r k hr hk
      have h := hx' (finProdFinEquiv (r, k))
      have hr0 : A r 0 ≠ 0 := hr.ne'
      have hk0 : A k 0 ≠ 0 := hk.ne
      simp only [A', b', pairIdx, Equiv.symm_apply_apply, hr0, ↓reduceIte, hr, hk, and_self] at h
      have hsum : ∑ j : Fin n, (A r 0 * A k j.succ - A k 0 * A r j.succ) * x' j =
          A r 0 * (∑ j : Fin n, A k j.succ * x' j) - A k 0 * (∑ j : Fin n, A r j.succ * x' j) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hsum] at h
      -- Multiply `evalBnd k ≤ evalBnd r` by `-A k 0 * A r 0 > 0`.
      dsimp only [evalBnd]
      have hmul : (b k - ∑ j : Fin n, A k j.succ * x' j) * A r 0 ≥
          (b r - ∑ j : Fin n, A r j.succ * x' j) * A k 0 := by linarith
      -- Direct sign-safe proof of `u / c_k ≤ v / c_r` when `c_k < 0 < c_r`:
      have hden : 0 < (-A k 0) * A r 0 := mul_pos (by linarith) hr
      rw [← sub_nonneg]
      have heq : (b r - ∑ j : Fin n, A r j.succ * x' j) / A r 0 -
          (b k - ∑ j : Fin n, A k j.succ * x' j) / A k 0 =
          ((b k - ∑ j : Fin n, A k j.succ * x' j) * A r 0 -
            (b r - ∑ j : Fin n, A r j.succ * x' j) * A k 0) / ((-A k 0) * A r 0) := by
        field_simp [hr0, hk0]
        ring
      rw [heq]
      exact div_nonneg (by linarith) hden.le
    -- Verify `fmBackSub A b x'` lies between all lower bounds and all upper bounds.
    have hfold_max : ∀ (l : List (Fin m)) (init : ℚ),
        init ≤ l.foldl (fun acc r => if acc ≤ evalBnd r then evalBnd r else acc) init ∧
        (∀ r ∈ l, evalBnd r ≤
          l.foldl (fun acc r => if acc ≤ evalBnd r then evalBnd r else acc) init) ∧
        (∀ U : ℚ, init ≤ U → (∀ r ∈ l, evalBnd r ≤ U) →
          l.foldl (fun acc r => if acc ≤ evalBnd r then evalBnd r else acc) init ≤ U) := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h, fun _ h _ => h⟩
      | cons r rs ih =>
        intro init
        have hstep := ih (if init ≤ evalBnd r then evalBnd r else init)
        refine ⟨?_, ?_, ?_⟩
        · have hle : init ≤ if init ≤ evalBnd r then evalBnd r else init := by
            split_ifs with h <;> [exact h; exact le_rfl]
          exact hle.trans hstep.1
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hmem
          · have hle : evalBnd s ≤ if init ≤ evalBnd s then evalBnd s else init := by
              split_ifs with h <;> [exact le_rfl; linarith]
            exact hle.trans hstep.1
          · exact hstep.2.1 s hmem
        · intro U hinit hls
          refine hstep.2.2 U ?_ (fun s hs => hls s (List.mem_cons_of_mem _ hs))
          split_ifs
          · exact hls r List.mem_cons_self
          · exact hinit
    have hfold_min : ∀ (l : List (Fin m)) (init : ℚ),
        l.foldl (fun acc r => if evalBnd r ≤ acc then evalBnd r else acc) init ≤ init ∧
        ∀ r ∈ l,
          l.foldl (fun acc r => if evalBnd r ≤ acc then evalBnd r else acc) init ≤ evalBnd r := by
      intro l
      induction l with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons r rs ih =>
        intro init
        have hstep := ih (if evalBnd r ≤ init then evalBnd r else init)
        refine ⟨?_, ?_⟩
        · have hle : (if evalBnd r ≤ init then evalBnd r else init) ≤ init := by
            split_ifs with h <;> [exact h; exact le_rfl]
          exact hstep.1.trans hle
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hmem
          · have hle : (if evalBnd s ≤ init then evalBnd s else init) ≤ evalBnd s := by
              split_ifs with h <;> [exact le_rfl; linarith]
            exact hstep.1.trans hle
          · exact hstep.2 s hmem
    -- Now check row `i` for `Fin.cons (fmBackSub A b x') x'`.
    change ∑ j : Fin (n + 1), A i j * (Fin.cons (α := fun _ => ℚ) (fmBackSub A b x') x' j) ≤ b i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (A i 0) 0 with hi_neg | hi_zero | hi_pos
    · -- `A i 0 < 0`: need `evalBnd i ≤ fmBackSub A b x'`.
      have hmem : i ∈ (List.finRange m).filter (fun r => decide (A r 0 < 0)) :=
        List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi_neg⟩
      have hge : evalBnd i ≤ fmBackSub A b x' := by
        unfold fmBackSub
        dsimp only
        generalize hnl : (List.finRange m).filter (fun r => decide (A r 0 < 0)) = nl at hmem ⊢
        cases nl with
        | nil => simp at hmem
        | cons i₀ rest =>
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact (hfold_max rest (evalBnd i)).1
          · exact (hfold_max rest (evalBnd i₀)).2.1 i hrest
      have hmul := mul_le_mul_of_nonpos_left hge hi_neg.le
      dsimp only [evalBnd] at hmul
      rw [mul_div_cancel₀ _ hi_neg.ne] at hmul
      linarith
    · -- `A i 0 = 0`: direct from `hzero_row`.
      rw [hi_zero, zero_mul, zero_add]
      exact hzero_row i hi_zero
    · -- `0 < A i 0`: need `fmBackSub A b x' ≤ evalBnd i`.
      have hle : fmBackSub A b x' ≤ evalBnd i := by
        unfold fmBackSub
        dsimp only
        generalize hnl : (List.finRange m).filter (fun r => decide (A r 0 < 0)) = nl
        cases nl with
        | cons i₀ rest =>
          have hmem_neg : ∀ r ∈ i₀ :: rest, A r 0 < 0 := fun r hr => by
            rw [← hnl] at hr
            exact of_decide_eq_true (List.mem_filter.mp hr).2
          exact (hfold_max rest (evalBnd i₀)).2.2 (evalBnd i)
            (hlow_le_up i i₀ hi_pos (hmem_neg i₀ List.mem_cons_self))
            (fun r hr => hlow_le_up i r hi_pos (hmem_neg r (List.mem_cons_of_mem _ hr)))
        | nil =>
          have hmem : i ∈ (List.finRange m).filter (fun r => decide (0 < A r 0)) :=
            List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi_pos⟩
          generalize hpl : (List.finRange m).filter (fun r => decide (0 < A r 0)) = pl at hmem ⊢
          cases pl with
          | nil => simp at hmem
          | cons j₀ rest =>
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact (hfold_min rest (evalBnd i)).1
            · exact (hfold_min rest (evalBnd j₀)).2 i hrest
      have hmul := mul_le_mul_of_nonneg_left hle hi_pos.le
      dsimp only [evalBnd] at hmul
      rw [mul_div_cancel₀ _ hi_pos.ne'] at hmul
      linarith

/-- Abstract polynomial-time filter-and-fold over a fixed finite list `l : List ι`, used to prove
`isPolyTime_solveLP` without unfolding concrete encodings or recursive calls during typechecking. -/
private theorem isPolyTime_filterFold {Input ι Val : Type} {encIn : Input ↪ List Bool}
    {encVal : Val ↪ List Bool} (defaultVal : Val)
    (l : List ι) (pred : ι → Input → Bool) (valFn : ι → Input → Val) (pick : Val → Val → Val)
    (hpred : ∀ r, ComputableInPolyTime (pred r) encIn encBool)
    (hval : ∀ r, ComputableInPolyTime (valFn r) encIn encVal)
    (hpick : ComputableInPolyTime (fun q : Val × Val => pick q.1 q.2)
      (encPair encVal encVal) encVal) :
    ∃ (has : Input → Bool) (val : Input → Val),
      ComputableInPolyTime has encIn encBool ∧
      ComputableInPolyTime val encIn encVal ∧
      ∀ p,
        match l.filter (fun r => pred r p) with
        | [] => has p = false
        | r₀ :: rest => has p = true ∧
            val p = rest.foldl (fun acc r => pick acc (valFn r p)) (valFn r₀ p) := by
  let step : ι → Input → Bool × Val → Bool × Val :=
    fun r p acc =>
      if pred r p then
        if acc.1 then (true, pick acc.2 (valFn r p)) else (true, valFn r p)
      else acc
  let run (ls : List ι) (p : Input) (init : Bool × Val) : Bool × Val :=
    ls.foldl (fun acc r => step r p acc) init
  have hrun_poly : ∀ (ls : List ι) {init : Input → Bool × Val},
      ComputableInPolyTime init encIn (encPair encBool encVal) →
      ComputableInPolyTime (fun p => run ls p (init p)) encIn (encPair encBool encVal) := by
    intro ls
    induction ls with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit
      have hfst : ComputableInPolyTime (fun p => (init p).1) encIn encBool := hinit.fst'
      have hsnd : ComputableInPolyTime (fun p => (init p).2) encIn encVal := hinit.snd'
      have htrue : ComputableInPolyTime (fun _ : Input => true) encIn encBool := .const true
      have hpicked : ComputableInPolyTime (fun p => pick (init p).2 (valFn r p)) encIn encVal :=
        hpick.comp' (hsnd.prod (hval r))
      have hbranch1 : ComputableInPolyTime
          (fun p => (true, pick (init p).2 (valFn r p))) encIn (encPair encBool encVal) :=
        htrue.prod hpicked
      have hbranch2 : ComputableInPolyTime
          (fun p => (true, valFn r p)) encIn (encPair encBool encVal) :=
        htrue.prod (hval r)
      have hstep : ComputableInPolyTime (fun p => step r p (init p))
          encIn (encPair encBool encVal) :=
        ComputableInPolyTime.ite (hpred r)
          (ComputableInPolyTime.ite hfst hbranch1 hbranch2)
          hinit
      exact ih hstep
  have hrun_spec : ∀ (ls : List ι) (p : Input) (b0 : Bool) (v0 : Val),
      (b0 = false →
        match ls.filter (fun r => pred r p) with
        | [] => (run ls p (b0, v0)).1 = false
        | r₀ :: rest => (run ls p (b0, v0)).1 = true ∧
            (run ls p (b0, v0)).2 = rest.foldl (fun acc r => pick acc (valFn r p)) (valFn r₀ p)) ∧
      (b0 = true →
        (run ls p (b0, v0)).1 = true ∧
        (run ls p (b0, v0)).2 =
          (ls.filter (fun r => pred r p)).foldl (fun acc r => pick acc (valFn r p)) v0) := by
    intro ls p
    induction ls with
    | nil => intro b0 v0; exact ⟨fun h => by simp [run, h], fun h => by simp [run, h]⟩
    | cons r rs ih =>
      intro b0 v0
      constructor
      · intro hb0
        subst hb0
        by_cases hr : pred r p = true
        · simp only [run, List.foldl_cons, step, hr, ↓reduceIte, Bool.false_eq_true,
            List.filter_cons]
          exact (ih true _).2 rfl
        · have hrf : pred r p = false := Bool.eq_false_iff.mpr hr
          simp only [run, List.foldl_cons, step, hrf, Bool.false_eq_true, ↓reduceIte,
            List.filter_cons]
          exact (ih false v0).1 rfl
      · intro hb0
        subst hb0
        by_cases hr : pred r p = true
        · simp only [run, List.foldl_cons, step, hr, ↓reduceIte, List.filter_cons]
          exact (ih true _).2 rfl
        · have hrf : pred r p = false := Bool.eq_false_iff.mpr hr
          simp only [run, List.foldl_cons, step, hrf, Bool.false_eq_true, ↓reduceIte,
            List.filter_cons]
          exact (ih true v0).2 rfl
  have hpoly := hrun_poly l (ComputableInPolyTime.const (false, defaultVal))
  exact ⟨fun p => (run l p (false, defaultVal)).1, fun p => (run l p (false, defaultVal)).2,
    hpoly.fst', hpoly.snd',
    fun p => (hrun_spec l p false defaultVal).1 rfl⟩

/-- Polynomial-time computability of `solveLP m n` for every fixed dimension `(m, n)`. -/
theorem isPolyTime_solveLP : ∀ (m n : ℕ),
    ComputableInPolyTime (fun p : (Fin m → Fin n → ℚ) × (Fin m → ℚ) => solveLP m n p.1 p.2)
      (encPair (encFinMat m n) (encFinVec m)) (encFinVec n)
  | m, 0 => by
    refine (ComputableInPolyTime.const (Fin.elim0 : Fin 0 → ℚ)).of_enc_eq fun _ =>
      congrArg (encFinVec 0) (by funext i; exact Fin.elim0 i)
  | m, n + 1 => by
    let encIn := encPair (encFinMat m (n + 1)) (encFinVec m)
    let pairIdx : Fin (m * m) → Fin m × Fin m := finProdFinEquiv.symm
    have hA' : ComputableInPolyTime
        (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) =>
          fun (idx : Fin (m * m)) (j : Fin n) =>
            let r := (pairIdx idx).1
            let k := (pairIdx idx).2
            if p.1 r 0 = 0 then p.1 r j.succ
            else if 0 < p.1 r 0 ∧ p.1 k 0 < 0 then
              p.1 r 0 * p.1 k j.succ - p.1 k 0 * p.1 r j.succ
            else 0)
        encIn (encFinMat (m * m) n) := by
      refine isPolyTime_finMat_mk fun idx j => ?_
      set r := (pairIdx idx).1
      set k := (pairIdx idx).2
      have hAr0 : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.1 r 0)
          encIn encRat := (isPolyTime_finMat_apply r 0).comp' (.fst _ _)
      have hAk0 : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.1 k 0)
          encIn encRat := (isPolyTime_finMat_apply k 0).comp' (.fst _ _)
      have hArj : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.1 r j.succ)
          encIn encRat := (isPolyTime_finMat_apply r j.succ).comp' (.fst _ _)
      have hAkj : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.1 k j.succ)
          encIn encRat := (isPolyTime_finMat_apply k j.succ).comp' (.fst _ _)
      have hcond2 : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) =>
            decide (0 < p.1 r 0 ∧ p.1 k 0 < 0)) encIn encBool :=
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.rat_lt' (.const 0) hAr0)
          (ComputableInPolyTime.rat_lt' hAk0 (.const 0))).of_enc_eq fun p =>
            congrArg encBool (by
              by_cases h1 : 0 < p.1 r 0 <;> by_cases h2 : p.1 k 0 < 0 <;> simp [h1, h2])
      exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.rat_isZero' hAr0) hArj
        (ComputableInPolyTime.ite_decide hcond2
          (ComputableInPolyTime.rat_sub'
            (ComputableInPolyTime.rat_mul' hAr0 hAkj)
            (ComputableInPolyTime.rat_mul' hAk0 hArj))
          (.const 0))
    have hb' : ComputableInPolyTime
        (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) =>
          fun idx : Fin (m * m) =>
            let r := (pairIdx idx).1
            let k := (pairIdx idx).2
            if p.1 r 0 = 0 then p.2 r
            else if 0 < p.1 r 0 ∧ p.1 k 0 < 0 then p.1 r 0 * p.2 k - p.1 k 0 * p.2 r
            else 0)
        encIn (encFinVec (m * m)) := by
      refine isPolyTime_finVec_mk fun idx => ?_
      set r := (pairIdx idx).1
      set k := (pairIdx idx).2
      have hAr0 : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.1 r 0)
          encIn encRat := (isPolyTime_finMat_apply r 0).comp' (.fst _ _)
      have hAk0 : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.1 k 0)
          encIn encRat := (isPolyTime_finMat_apply k 0).comp' (.fst _ _)
      have hbr : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.2 r)
          encIn encRat := (isPolyTime_finVec_apply r).comp' (.snd _ _)
      have hbk : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => p.2 k)
          encIn encRat := (isPolyTime_finVec_apply k).comp' (.snd _ _)
      have hcond2 : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) =>
            decide (0 < p.1 r 0 ∧ p.1 k 0 < 0)) encIn encBool :=
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.rat_lt' (.const 0) hAr0)
          (ComputableInPolyTime.rat_lt' hAk0 (.const 0))).of_enc_eq fun p =>
            congrArg encBool (by
              by_cases h1 : 0 < p.1 r 0 <;> by_cases h2 : p.1 k 0 < 0 <;> simp [h1, h2])
      exact ComputableInPolyTime.ite_decide (ComputableInPolyTime.rat_isZero' hAr0) hbr
        (ComputableInPolyTime.ite_decide hcond2
          (ComputableInPolyTime.rat_sub'
            (ComputableInPolyTime.rat_mul' hAr0 hbk)
            (ComputableInPolyTime.rat_mul' hAk0 hbr))
          (.const 0))
    have hx' : ComputableInPolyTime
        (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) =>
          solveLP (m * m) n
            (fun idx j =>
              let r := (pairIdx idx).1; let k := (pairIdx idx).2
              if p.1 r 0 = 0 then p.1 r j.succ
              else if 0 < p.1 r 0 ∧ p.1 k 0 < 0 then p.1 r 0 * p.1 k j.succ - p.1 k 0 * p.1 r j.succ
              else 0)
            (fun idx =>
              let r := (pairIdx idx).1; let k := (pairIdx idx).2
              if p.1 r 0 = 0 then p.2 r
              else if 0 < p.1 r 0 ∧ p.1 k 0 < 0 then p.1 r 0 * p.2 k - p.1 k 0 * p.2 r
              else 0))
        encIn (encFinVec n) :=
      (isPolyTime_solveLP (m * m) n).comp' (hA'.prod hb')
    -- `fmBackSub` is a fixed-size finite fold over `List.finRange m`.
    let x'Fun (p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ)) : Fin n → ℚ :=
      solveLP (m * m) n
        (fun idx j =>
          let r := (pairIdx idx).1; let k := (pairIdx idx).2
          if p.1 r 0 = 0 then p.1 r j.succ
          else if 0 < p.1 r 0 ∧ p.1 k 0 < 0 then p.1 r 0 * p.1 k j.succ - p.1 k 0 * p.1 r j.succ
          else 0)
        (fun idx =>
          let r := (pairIdx idx).1; let k := (pairIdx idx).2
          if p.1 r 0 = 0 then p.2 r
          else if 0 < p.1 r 0 ∧ p.1 k 0 < 0 then p.1 r 0 * p.2 k - p.1 k 0 * p.2 r
          else 0)
    have hevalBnd : ∀ r : Fin m, ComputableInPolyTime
        (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) =>
          (p.2 r - ∑ j : Fin n, p.1 r j.succ * x'Fun p j) / p.1 r 0)
        encIn encRat := by
      intro r
      have hrow : ComputableInPolyTime
          (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => fun j : Fin n => p.1 r j.succ)
          encIn (encFinVec n) :=
        isPolyTime_finVec_mk fun j => (isPolyTime_finMat_apply r j.succ).comp' (.fst _ _)
      exact ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_sub'
          ((isPolyTime_finVec_apply r).comp' (.snd _ _))
          (isPolyTime_finDot hrow hx'))
        ((isPolyTime_finMat_apply r 0).comp' (.fst _ _))
    -- Apply the abstract filter-and-fold helper to negative and positive pivots.
    obtain ⟨hasNeg, valNeg, hhasNeg, hvalNeg, hspecNeg⟩ := isPolyTime_filterFold (0 : ℚ)
      (List.finRange m)
      (fun r p => decide (p.1 r 0 < 0))
      (fun r p => (p.2 r - ∑ j : Fin n, p.1 r j.succ * x'Fun p j) / p.1 r 0)
      (fun a b => if a ≤ b then b else a)
      (fun r =>
        ComputableInPolyTime.rat_lt' ((isPolyTime_finMat_apply r 0).comp' (.fst _ _)) (.const 0))
      hevalBnd
      (ComputableInPolyTime.ite_decide ComputableInPolyTime.rat_le (.snd _ _) (.fst _ _))
    obtain ⟨hasPos, valPos, hhasPos, hvalPos, hspecPos⟩ := isPolyTime_filterFold (0 : ℚ)
      (List.finRange m)
      (fun r p => decide (0 < p.1 r 0))
      (fun r p => (p.2 r - ∑ j : Fin n, p.1 r j.succ * x'Fun p j) / p.1 r 0)
      (fun a b => if b ≤ a then b else a)
      (fun r =>
        ComputableInPolyTime.rat_lt' (.const 0) ((isPolyTime_finMat_apply r 0).comp' (.fst _ _)))
      hevalBnd
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.rat_le' (.snd _ _) (.fst _ _)) (.snd _ _) (.fst _ _))
    have hx0 : ComputableInPolyTime
        (fun p : (Fin m → Fin (n + 1) → ℚ) × (Fin m → ℚ) => fmBackSub p.1 p.2 (x'Fun p))
        encIn encRat := by
      refine (ComputableInPolyTime.ite hhasNeg hvalNeg
        (ComputableInPolyTime.ite hhasPos hvalPos (.const 0))).of_enc_eq fun p =>
          congrArg encRat ?_
      have hn := hspecNeg p
      have hp := hspecPos p
      unfold fmBackSub
      dsimp only
      cases h1 : (List.finRange m).filter (fun r => decide (p.1 r 0 < 0)) with
      | cons i₀ rest =>
        rw [h1] at hn
        simp [hn.1, hn.2]
      | nil =>
        rw [h1] at hn
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        cases h2 : (List.finRange m).filter (fun r => decide (0 < p.1 r 0)) with
        | cons j₀ rest =>
          rw [h2] at hp
          simp [hp.1, hp.2]
        | nil =>
          rw [h2] at hp
          simp [hp]
    refine isPolyTime_finVec_mk fun j => ?_
    refine Fin.cases ?_ ?_ j
    · exact hx0
    · intro k; exact (isPolyTime_finVec_apply k).comp' hx'

end FourierMotzkinLP


end CslibFrontier.Computability.MaxPCSP
