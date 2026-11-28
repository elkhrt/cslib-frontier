module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives

/-!
# Maximum Linear Equations (`GapMaxLin`) and Finite-Field Linear System Solving

This module defines dense inhomogeneous linear equation systems over rings and finite fields,
constant-width multi-tape Turing-machine encodings for finite fields and dense linear systems,
the `(c, s)`-gap promise problem `GapMaxLin` (distinguishing systems admitting an assignment that
satisfies at least a `c`-fraction of equations from systems where every assignment satisfies at
most an `s`-fraction), and a verified polynomial-time finite-field Gaussian elimination solver
establishing membership of perfect-completeness `GapMaxLin` (`c = 1`) in `PromiseP`.

## Main definitions

* `CslibFrontier.Computability.Complexity.LinearSystemInstance`: dense `m × n` linear system
  `(A, b)` over a coefficient type `R`.
* `CslibFrontier.Computability.Complexity.LinearSystemInstance.unsatCount`: Hamming weight
  `‖A *ᵥ x - b‖₀` of the residual vector of an assignment `x`.
* `CslibFrontier.Computability.Complexity.GapMaxLin`: the `(c, s)`-gap promise problem for maximum
  linear equations when `s ≤ c`.
* `CslibFrontier.Computability.Complexity.encFintypeFixed`: constant-width indicator encoding of
  elements of a finite type into `List Bool`.
* `CslibFrontier.Computability.Complexity.encLinearSystemInstance`: framed multi-tape Turing
  machine encoding of `LinearSystemInstance F`.
* `CslibFrontier.Computability.Complexity.linearSystemConsistent`: constructive polynomial-time
  solvability test deciding whether `∃ x, A *ᵥ x = b`.

## Main results

* `CslibFrontier.Computability.Complexity.disjoint_gapMaxLin_yes_no`: disjointness of YES and NO
  promise sets for `s ≤ c`.
* `CslibFrontier.Computability.Complexity.not_disjoint_gapMaxLin_of_lt`: sharpness of `s ≤ c` on
  nontrivial rings when `0 ≤ c < s ≤ 1`.
* `CslibFrontier.Computability.Complexity.exists_yes_and_no_gapMaxLin`: positive and negative
  instance separation for `0 < s ≤ c < 1` over any nontrivial ring.
* `CslibFrontier.Computability.Complexity.linearSystemConsistent_eq_true_iff`: exactness of
  finite-field Gaussian elimination consistency checking.
* `CslibFrontier.Computability.Complexity.computableInPolyTime_linearSystemConsistent`:
  polynomial-time computability of finite-field linear consistency checking on multi-tape Turing
  machines.
* `CslibFrontier.Computability.Complexity.gapMaxLin_perfect_mem_PromiseP`: membership of
  perfect-completeness `GapMaxLin F 1 s` in `PromiseP` for every `s < 1`.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### 1. Linear System Instances and the `(c, s)`-Gap Promise Problem -/

/-- A dense inhomogeneous linear system `A x = b` with `numEqs` equations and `numVars` variables
over a coefficient type `R`. -/
@[ext]
structure LinearSystemInstance (R : Type*) where
  /-- Number of equations (rows of `matrix` and length of `rhs`). -/
  numEqs : ℕ
  /-- Number of variables (columns of `matrix`). -/
  numVars : ℕ
  /-- Coefficient matrix `A ∈ R^{numEqs × numVars}`. -/
  matrix : Matrix (Fin numEqs) (Fin numVars) R
  /-- Right-hand side target vector `b ∈ R^{numEqs}`. -/
  rhs : Fin numEqs → R

namespace LinearSystemInstance

instance instInhabited {R : Type*} : Inhabited (LinearSystemInstance R) :=
  ⟨⟨0, 0, Matrix.of fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

instance instDecidableEq {R : Type*} [DecidableEq R] : DecidableEq (LinearSystemInstance R) :=
  fun x y =>
    if he : x.numEqs = y.numEqs then
      if hv : x.numVars = y.numVars then
        by
          cases x with | mk me xe Mx bx =>
          cases y with | mk my xy My by_ =>
          subst he; subst hv
          exact decidable_of_iff (Mx = My ∧ bx = by_)
            ⟨fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl,
             fun h => ⟨by injection h, by injection h⟩⟩
      else isFalse fun h => hv (congrArg numVars h)
    else isFalse fun h => he (congrArg numEqs h)

/-- Number of unsatisfied equations `‖A *ᵥ x - b‖₀` of an assignment `x` on a system `I`. -/
@[expose]
def unsatCount {R : Type*} [Ring R] [DecidableEq R]
    (I : LinearSystemInstance R) (x : Fin I.numVars → R) : ℕ :=
  hammingNorm (I.matrix *ᵥ x - I.rhs)

theorem unsatCount_eq_hammingNorm {R : Type*} [Ring R] [DecidableEq R]
    (I : LinearSystemInstance R) (x : Fin I.numVars → R) :
    I.unsatCount x = hammingNorm (I.matrix *ᵥ x - I.rhs) := rfl

@[simp]
theorem unsatCount_zero_iff {R : Type*} [Ring R] [DecidableEq R]
    (I : LinearSystemInstance R) (x : Fin I.numVars → R) :
    I.unsatCount x = 0 ↔ I.matrix *ᵥ x = I.rhs := by
  rw [unsatCount, hammingNorm_eq_zero, sub_eq_zero]

theorem unsatCount_le_numEqs {R : Type*} [Ring R] [DecidableEq R]
    (I : LinearSystemInstance R) (x : Fin I.numVars → R) :
    I.unsatCount x ≤ I.numEqs := by
  simpa [unsatCount] using hammingNorm_le_card_fintype (x := I.matrix *ᵥ x - I.rhs)

end LinearSystemInstance

/-- YES-instances of `(c, s)`-Gap-MAXLIN: linear systems admitting an assignment `x` that leaves at
most `(1 - c) · m` equations unsatisfied. -/
def gapMaxLinYes (R : Type*) [Ring R] [DecidableEq R] (c : ℝ) :
    Set (LinearSystemInstance R) :=
  {I | ∃ x : Fin I.numVars → R, (I.unsatCount x : ℝ) ≤ (1 - c) * I.numEqs}

/-- NO-instances of `(c, s)`-Gap-MAXLIN: linear systems in which every assignment `x` leaves
strictly more than `(1 - s) · m` equations unsatisfied. -/
def gapMaxLinNo (R : Type*) [Ring R] [DecidableEq R] (s : ℝ) :
    Set (LinearSystemInstance R) :=
  {I | ∀ x : Fin I.numVars → R, (1 - s) * I.numEqs < (I.unsatCount x : ℝ)}

/-- For `s ≤ c`, no linear system can be simultaneously a YES-instance for completeness `c` and a
NO-instance for soundness `s`. -/
theorem disjoint_gapMaxLin_yes_no (R : Type*) [Ring R] [DecidableEq R]
    {c s : ℝ} (hcs : s ≤ c) :
    Disjoint (gapMaxLinYes R c) (gapMaxLinNo R s) := by
  refine Set.disjoint_left.mpr fun I ⟨x, hyes⟩ hno => ?_
  have hlt := hno x
  have hm : (0 : ℝ) ≤ I.numEqs := Nat.cast_nonneg _
  have hle : (1 - c) * (I.numEqs : ℝ) ≤ (1 - s) * I.numEqs :=
    mul_le_mul_of_nonneg_right (by linarith) hm
  linarith

/-- The `(c, s)`-gap promise problem for maximum linear equations (`GapMaxLin`) over `R`. -/
def GapMaxLin (R : Type*) [Ring R] [DecidableEq R]
    (c s : ℝ) (hcs : s ≤ c) : PromiseProblem (LinearSystemInstance R) where
  yes := gapMaxLinYes R c
  no := gapMaxLinNo R s
  disjoint := disjoint_gapMaxLin_yes_no R hcs

theorem mem_yes_gapMaxLin_iff {R : Type*} [Ring R] [DecidableEq R]
    {c s : ℝ} {hcs : s ≤ c} {I : LinearSystemInstance R} :
    I ∈ (GapMaxLin R c s hcs).yes ↔
      ∃ x : Fin I.numVars → R, (I.unsatCount x : ℝ) ≤ (1 - c) * I.numEqs := Iff.rfl

theorem mem_no_gapMaxLin_iff {R : Type*} [Ring R] [DecidableEq R]
    {c s : ℝ} {hcs : s ≤ c} {I : LinearSystemInstance R} :
    I ∈ (GapMaxLin R c s hcs).no ↔
      ∀ x : Fin I.numVars → R, (1 - s) * I.numEqs < (I.unsatCount x : ℝ) := Iff.rfl

/-- Monotonicity of `GapMaxLin` in its completeness and soundness thresholds. -/
theorem gapMaxLin_subset_of_le (R : Type*) [Ring R] [DecidableEq R]
    {c₁ s₁ c₂ s₂ : ℝ} (hc : c₂ ≤ c₁) (hs : s₁ ≤ s₂) (h₁ : s₁ ≤ c₁) (h₂ : s₂ ≤ c₂) :
    (GapMaxLin R c₁ s₁ h₁).yes ⊆ (GapMaxLin R c₂ s₂ h₂).yes ∧
      (GapMaxLin R c₁ s₁ h₁).no ⊆ (GapMaxLin R c₂ s₂ h₂).no := by
  refine ⟨fun I ⟨x, hx⟩ => ⟨x, hx.trans ?_⟩, fun I hI x => lt_of_le_of_lt ?_ (hI x)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- **Sharpness of `s ≤ c`:** whenever `0 ≤ c ≤ 1` and `c < s`, there exists an explicit linear
system over any nontrivial ring lying in both `gapMaxLinYes R c` and `gapMaxLinNo R s`. -/
theorem not_disjoint_gapMaxLin_of_lt (R : Type*) [Ring R] [Nontrivial R] [DecidableEq R]
    {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcs : c < s) :
    ¬ Disjoint (gapMaxLinYes R c) (gapMaxLinNo R s) := by
  intro hdisj
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (s - c))
  set m : ℕ := max k 1
  have hm_ge : (1 : ℝ) / (s - c) < m := lt_of_lt_of_le hk (by exact_mod_cast le_max_left k 1)
  have hgap : (1 : ℝ) < (m : ℝ) * (s - c) := (div_lt_iff₀ (by linarith)).mp hm_ge
  let u : ℕ := ⌊(1 - c) * (m : ℝ)⌋₊
  have hu_le_m : u ≤ m := by
    refine Nat.floor_le_of_le ?_
    have : (1 - c) * (m : ℝ) ≤ 1 * m :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)
    simpa using this
  have hu_le : (u : ℝ) ≤ (1 - c) * m :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg m))
  have hu_gt : (1 - s) * (m : ℝ) < u := by
    have hlt1 : (1 - c) * (m : ℝ) - 1 < u := Nat.sub_one_lt_floor _
    linarith
  let b : Fin m → R := fun i => if i.val < u then 1 else 0
  let I : LinearSystemInstance R := ⟨m, 0, 0, b⟩
  have hunsat : ∀ x : Fin 0 → R, I.unsatCount x = u := by
    intro x
    have hmx : I.matrix *ᵥ x - I.rhs = -b := by ext i; simp [I]
    rw [LinearSystemInstance.unsatCount, hmx, hammingNorm]
    have hflt : (Finset.univ.filter fun i : Fin m => (-b) i ≠ 0) =
        Finset.univ.filter fun i : Fin m => i.val < u := by
      ext i; simp [b, neg_eq_zero]
    rw [hflt]
    have hemb : (Finset.univ.filter fun i : Fin m => i.val < u) =
        (Finset.univ : Finset (Fin u)).map ⟨fun j => ⟨j.val, j.isLt.trans_le hu_le_m⟩,
          fun _ _ h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi => ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
    rw [hemb, Finset.card_map, Finset.card_fin]
  have hyes : I ∈ gapMaxLinYes R c := ⟨Fin.elim0, by rw [hunsat]; exact hu_le⟩
  have hno : I ∈ gapMaxLinNo R s := fun x => by rw [hunsat]; exact hu_gt
  exact Set.disjoint_left.mp hdisj hyes hno

/-- Both promise sets of `GapMaxLin R c s` are inhabited on concrete positive-size systems whenever
`0 < s ≤ c < 1` over a nontrivial ring `R`. -/
theorem exists_yes_and_no_gapMaxLin (R : Type*) [Ring R] [Nontrivial R] [DecidableEq R]
    {c s : ℝ} (hs0 : 0 < s) (hcs : s ≤ c) (hc1 : c < 1) :
    (∃ I ∈ (GapMaxLin R c s hcs).yes, 1 ≤ I.numEqs ∧ 1 ≤ I.numVars) ∧
      (∃ J ∈ (GapMaxLin R c s hcs).no, 1 ≤ J.numEqs ∧ 1 ≤ J.numVars) := by
  let I : LinearSystemInstance R := ⟨1, 1, Matrix.of fun _ _ => 1, fun _ => 1⟩
  let J : LinearSystemInstance R := ⟨1, 1, Matrix.of fun _ _ => 0, fun _ => 1⟩
  refine ⟨⟨I, ?_, le_rfl, le_rfl⟩, ⟨J, ?_, le_rfl, le_rfl⟩⟩
  · refine ⟨fun _ => 1, ?_⟩
    have h0 : I.unsatCount (fun _ => 1) = 0 := by
      rw [LinearSystemInstance.unsatCount_zero_iff]
      ext i
      change (∑ _ : Fin 1, (1 : R) * 1) = 1
      simp
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  · intro x
    have h1 : J.unsatCount x = 1 := by
      rw [LinearSystemInstance.unsatCount]
      have hres : J.matrix *ᵥ x - J.rhs = fun _ => (-1 : R) := by
        ext i
        change (∑ j : Fin 1, (0 : R) * x j) - 1 = -1
        simp
      rw [hres, hammingNorm]
      have hne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      simp [hne]
    rw [h1]
    simp only [J, Nat.cast_one, mul_one]
    linarith

/-! ### 2. Constant-Width Finite-Type and Linear-System Encodings -/

/-- Constant-width indicator encoding of elements of a finite type `α` into `List Bool`. Every
element `a : α` is encoded as a bit list of exact length `Fintype.card α`. -/
noncomputable def encFintypeFixed (α : Type*) [Fintype α] [DecidableEq α] : α ↪ List Bool where
  toFun a := (Finset.univ : Finset α).toList.map fun y => decide (a = y)
  inj' a b h := by
    have hmem : b ∈ (Finset.univ : Finset α).toList := Finset.mem_toList.mpr (Finset.mem_univ b)
    have heq := (List.map_eq_map_iff.mp h) b hmem
    simpa using heq

@[simp]
theorem length_encFintypeFixed {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (encFintypeFixed α a).length = Fintype.card α := by
  change ((Finset.univ : Finset α).toList.map fun y => decide (a = y)).length = Fintype.card α
  simp

/-- Non-dependent raw tuple representation `(m, n, rows, rhs)` of a `LinearSystemInstance`. -/
abbrev RawLinearSystem (R : Type*) : Type _ := ℕ × (ℕ × (List (List R) × List R))

/-- Convert a `LinearSystemInstance R` into its raw tuple `(m, n, rows, rhs)`. -/
@[expose]
def LinearSystemInstance.toRaw {R : Type*} (I : LinearSystemInstance R) : RawLinearSystem R :=
  (I.numEqs, (I.numVars, (List.ofFn fun i => List.ofFn (I.matrix i), List.ofFn I.rhs)))

theorem LinearSystemInstance.toRaw_numEqs {R : Type*} (I : LinearSystemInstance R) :
    I.toRaw.1 = I.numEqs := rfl

theorem LinearSystemInstance.toRaw_numVars {R : Type*} (I : LinearSystemInstance R) :
    I.toRaw.2.1 = I.numVars := rfl

theorem LinearSystemInstance.toRaw_rows {R : Type*} (I : LinearSystemInstance R) :
    I.toRaw.2.2.1 = List.ofFn fun i => List.ofFn (I.matrix i) := rfl

theorem LinearSystemInstance.toRaw_rhs {R : Type*} (I : LinearSystemInstance R) :
    I.toRaw.2.2.2 = List.ofFn I.rhs := rfl

theorem LinearSystemInstance.toRaw_injective {R : Type*} :
    Function.Injective (LinearSystemInstance.toRaw (R := R)) := by
  intro I J h
  cases I with | mk mI nI AI bI =>
  cases J with | mk mJ nJ AJ bJ =>
  simp only [LinearSystemInstance.toRaw, Prod.mk.injEq] at h
  obtain ⟨hm, hn, hM, hb⟩ := h
  subst hm; subst hn
  have hb' : bI = bJ := List.ofFn_injective hb
  have hM' : AI = AJ := by
    have hrows := List.ofFn_injective hM
    ext i j
    have hi := congrFun hrows i
    exact congrFun (List.ofFn_injective hi) j
  subst hb'; subst hM'
  rfl

/-- Framed multi-tape Turing-machine encoding of `RawLinearSystem F` (unary dimensions and
constant-width field entries). -/
noncomputable abbrev encRawLinearSystem (F : Type*) [Fintype F] [DecidableEq F] :
    RawLinearSystem F ↪ List Bool :=
  encPair encUnary
    (encPair encUnary
      (encPair (encList (encList (encFintypeFixed F))) (encList (encFintypeFixed F))))

/-- Framed multi-tape Turing-machine encoding of `LinearSystemInstance F`. -/
@[expose]
noncomputable def encLinearSystemInstance (F : Type*) [Fintype F] [DecidableEq F] :
    LinearSystemInstance F ↪ List Bool where
  toFun I := encRawLinearSystem F I.toRaw
  inj' _ _ h := LinearSystemInstance.toRaw_injective ((encRawLinearSystem F).injective h)

@[simp]
theorem encLinearSystemInstance_apply {F : Type*} [Fintype F] [DecidableEq F]
    (I : LinearSystemInstance F) :
    encLinearSystemInstance F I = encRawLinearSystem F I.toRaw := rfl

theorem length_encRawLinearSystem {F : Type*} [Fintype F] [DecidableEq F]
    (r : RawLinearSystem F) :
    (encRawLinearSystem F r).length =
      2 * r.1 + 1 + (2 * r.2.1 + 1 +
        (2 * (encList (encList (encFintypeFixed F)) r.2.2.1).length + 1 +
          (encList (encFintypeFixed F) r.2.2.2).length)) := by
  simp [encRawLinearSystem, encUnary_apply]

theorem numEqs_le_length_encLinearSystemInstance {F : Type*} [Fintype F] [DecidableEq F]
    (I : LinearSystemInstance F) :
    I.numEqs ≤ (encLinearSystemInstance F I).length := by
  rw [encLinearSystemInstance_apply, length_encRawLinearSystem, LinearSystemInstance.toRaw_numEqs]
  omega

theorem numVars_le_length_encLinearSystemInstance {F : Type*} [Fintype F] [DecidableEq F]
    (I : LinearSystemInstance F) :
    I.numVars ≤ (encLinearSystemInstance F I).length := by
  rw [encLinearSystemInstance_apply, length_encRawLinearSystem, LinearSystemInstance.toRaw_numVars]
  omega

theorem computableInPolyTime_toRaw (F : Type*) [Fintype F] [DecidableEq F] :
    ComputableInPolyTime (LinearSystemInstance.toRaw (R := F))
      (encLinearSystemInstance F) (encRawLinearSystem F) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-! ### 3. Polynomial-Time Finite-Field Gaussian Elimination (`PromiseP` at `c = 1`) -/

private abbrev ElimRow (F : Type*) : Type _ := List F × F

private noncomputable abbrev encElimRow (F : Type*) [Fintype F] [DecidableEq F] :
    ElimRow F ↪ List Bool :=
  encPair (encList (encFintypeFixed F)) (encFintypeFixed F)

private def listDot {F : Type*} [Semiring F] : List F → List F → F
  | a :: as, x :: xs => a * x + listDot as xs
  | _, _ => 0

private def elimClear {F : Type*} [Field F] [DecidableEq F] (p e : ElimRow F) : ElimRow F :=
  let p₀ := p.1.headD 0
  let e₀ := e.1.headD 0
  if p₀ = 0 ∨ e₀ = 0 then
    (e.1.tail, e.2)
  else
    let scale := e₀ * p₀⁻¹
    (e.1.tail.zipWith (fun ec pc => ec - scale * pc) p.1.tail, e.2 - scale * p.2)

private def elimStep {F : Type*} [Field F] [DecidableEq F] (sys : List (ElimRow F)) :
    List (ElimRow F) :=
  let p := (sys.find? fun e => decide (e.1.headD 0 ≠ 0)).getD ([], 0)
  sys.map (elimClear p)

/-- Constructive Gaussian-elimination consistency test deciding whether `∃ x, I.matrix *ᵥ x = I.rhs`
over a field `F`. -/
def linearSystemConsistent {F : Type*} [Field F] [DecidableEq F]
    (I : LinearSystemInstance F) : Bool :=
  let sys : List (ElimRow F) :=
    List.ofFn fun i : Fin I.numEqs => (List.ofFn (I.matrix i), I.rhs i)
  ((elimStep^[I.numVars] sys).all fun e => decide (e.2 = 0))

private theorem listDot_cons {F : Type*} [Field F] (e : ElimRow F) (x₀ : F) (xs : List F) :
    listDot e.1 (x₀ :: xs) = e.1.headD 0 * x₀ + listDot e.1.tail xs := by
  cases e.1 <;> simp [listDot]

private theorem listDot_zipWith_sub_mul {F : Type*} [Field F] (s : F) :
    ∀ {u v : List F} (_ : u.length = v.length) (xs : List F),
      listDot (u.zipWith (fun ec pc => ec - s * pc) v) xs =
        listDot u xs - s * listDot v xs
  | [], [], _, _ => by simp [listDot]
  | _ :: _, _ :: _, _, [] => by simp [listDot]
  | _ :: _, _ :: _, hlen, _ :: xs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zipWith_cons_cons, listDot,
      listDot_zipWith_sub_mul s hlen xs]
    ring

private def SysWidth {F : Type*} (n : ℕ) (sys : List (ElimRow F)) : Prop :=
  ∀ e ∈ sys, e.1.length = n

private def SysSatisfiable {F : Type*} [Field F] (n : ℕ) (sys : List (ElimRow F)) : Prop :=
  ∃ xs : List F, xs.length = n ∧ ∀ e ∈ sys, listDot e.1 xs = e.2

private theorem elimClear_holds_iff {F : Type*} [Field F] [DecidableEq F]
    (p e : ElimRow F) (h : e.1.length = p.1.length)
    (x₀ : F) (xs : List F) (hp : p.1.headD 0 ≠ 0)
    (hpa : listDot p.1 (x₀ :: xs) = p.2) :
    listDot (elimClear p e).1 xs = (elimClear p e).2 ↔
      listDot e.1 (x₀ :: xs) = e.2 := by
  rw [listDot_cons] at hpa ⊢
  dsimp only [elimClear]
  by_cases he : e.1.headD 0 = 0
  · rw [ite_eq_left (Or.inr he), he, zero_mul, zero_add]
  · rw [ite_eq_right (not_or.mpr ⟨hp, he⟩)]
    dsimp only
    have htail : e.1.tail.length = p.1.tail.length := by
      simpa using congrArg (fun k => k - 1) h
    rw [listDot_zipWith_sub_mul _ htail xs]
    have hx₀ : p.1.headD 0 * x₀ = p.2 - listDot p.1.tail xs :=
      eq_sub_of_add_eq hpa
    have hex : e.1.headD 0 * x₀ =
        e.1.headD 0 * (p.1.headD 0)⁻¹ * (p.2 - listDot p.1.tail xs) := by
      calc e.1.headD 0 * x₀
          = e.1.headD 0 * ((p.1.headD 0)⁻¹ * (p.1.headD 0 * x₀)) := by
              rw [inv_mul_cancel_left₀ hp]
        _ = _ := by rw [hx₀]; ring
    rw [hex]
    constructor <;> intro hEq <;> linear_combination hEq

private theorem sysWidth_elimStep {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {sys : List (ElimRow F)} (hW : SysWidth (n + 1) sys) :
    SysWidth n (elimStep sys) := by
  intro e he
  unfold elimStep at he
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
  cases hfind : sys.find? (fun e => decide (e.1.headD 0 ≠ 0)) with
  | none =>
    simp only [Option.getD_none, elimClear, List.headD_nil, true_or, ↓reduceIte, List.length_tail]
    have := hW r hr
    omega
  | some p =>
    have hp_mem : p ∈ sys := List.mem_of_find?_eq_some hfind
    dsimp only [Option.getD, elimClear]
    split_ifs
    · simp [hW r hr]
    · simp [hW r hr, hW p hp_mem]

private theorem sysSatisfiable_elimStep_iff {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {sys : List (ElimRow F)} (hW : SysWidth (n + 1) sys) :
    SysSatisfiable n (elimStep sys) ↔ SysSatisfiable (n + 1) sys := by
  cases hfind : sys.find? (fun r => decide (r.1.headD 0 ≠ 0)) with
  | none =>
    have hz : ∀ r ∈ sys, r.1.headD 0 = 0 := by
      intro r hr
      have hfalse := List.find?_eq_none.mp hfind r hr
      simpa using hfalse
    have hstep : elimStep sys = sys.map (fun r => (r.1.tail, r.2)) := by
      unfold elimStep
      rw [hfind]
      dsimp only [Option.getD]
      refine List.map_congr_left fun r _ => ?_
      dsimp only [elimClear, List.headD_nil]
      exact ite_eq_left (Or.inl rfl)
    rw [hstep]
    constructor
    · rintro ⟨xs, hlen, hholds⟩
      refine ⟨0 :: xs, by simp [hlen], fun r hr => ?_⟩
      rw [listDot_cons, hz r hr, zero_mul, zero_add]
      exact hholds (r.1.tail, r.2) (List.mem_map_of_mem hr)
    · rintro ⟨ys, hlen, hholds⟩
      cases ys with
      | nil => simp at hlen
      | cons x₀ xs =>
        refine ⟨xs, by simpa using hlen, fun e he => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        have := hholds r hr
        rwa [listDot_cons, hz r hr, zero_mul, zero_add] at this
  | some p =>
    have hp_mem : p ∈ sys := List.mem_of_find?_eq_some hfind
    have hp_nz : p.1.headD 0 ≠ 0 := by
      simpa using List.find?_some hfind
    have hstep : elimStep sys = sys.map (elimClear p) := by
      unfold elimStep
      rw [hfind]
      rfl
    rw [hstep]
    constructor
    · rintro ⟨xs, hlen, hholds⟩
      let x₀ : F := (p.1.headD 0)⁻¹ * (p.2 - listDot p.1.tail xs)
      have hpa : listDot p.1 (x₀ :: xs) = p.2 := by
        rw [listDot_cons]
        dsimp only [x₀]
        rw [mul_inv_cancel_left₀ hp_nz]
        abel
      refine ⟨x₀ :: xs, by simp [hlen], fun r hr => ?_⟩
      exact (elimClear_holds_iff p r ((hW r hr).trans (hW p hp_mem).symm) x₀ xs hp_nz hpa).mp
        (hholds (elimClear p r) (List.mem_map_of_mem hr))
    · rintro ⟨ys, hlen, hholds⟩
      cases ys with
      | nil => simp at hlen
      | cons x₀ xs =>
        refine ⟨xs, by simpa using hlen, fun e he => ?_⟩
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
        exact (elimClear_holds_iff p r ((hW r hr).trans (hW p hp_mem).symm)
          x₀ xs hp_nz (hholds p hp_mem)).mpr (hholds r hr)

private theorem elim_all_zero_iff {F : Type*} [Field F] [DecidableEq F] :
    ∀ {n : ℕ} {sys : List (ElimRow F)}, SysWidth n sys →
      (((elimStep^[n] sys).all fun e => decide (e.2 = 0)) = true ↔ SysSatisfiable n sys)
  | 0, sys, hW => by
    simp only [Function.iterate_zero, id_eq, List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro hall
      refine ⟨[], rfl, fun e he => ?_⟩
      have hnil : e.1 = [] := List.eq_nil_of_length_eq_zero (hW e he)
      rw [hnil, hall e he]
      rfl
    · rintro ⟨xs, hxs0, hholds⟩ e he
      have hnil : e.1 = [] := List.eq_nil_of_length_eq_zero (hW e he)
      have hxs_nil : xs = [] := List.eq_nil_of_length_eq_zero hxs0
      subst hxs_nil
      have h := hholds e he
      rw [hnil] at h
      exact h.symm
  | n + 1, _, hW => by
    rw [Function.iterate_succ_apply, elim_all_zero_iff (sysWidth_elimStep hW),
      sysSatisfiable_elimStep_iff hW]

private theorem listDot_ofFn {F : Type*} [Field F] {n : ℕ} (a x : Fin n → F) :
    listDot (List.ofFn a) (List.ofFn x) = a ⬝ᵥ x := by
  induction n with
  | zero => simp [listDot, dotProduct]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, listDot, ih]
    simp only [dotProduct, Fin.sum_univ_succ]

/-- Exactness of `linearSystemConsistent`: returns `true` iff `I.matrix *ᵥ x = I.rhs` is
solvable. -/
theorem linearSystemConsistent_eq_true_iff {F : Type*} [Field F] [DecidableEq F]
    (I : LinearSystemInstance F) :
    linearSystemConsistent I = true ↔ ∃ x : Fin I.numVars → F, I.matrix *ᵥ x = I.rhs := by
  let sys : List (ElimRow F) :=
    List.ofFn fun i : Fin I.numEqs => (List.ofFn (I.matrix i), I.rhs i)
  have hW : SysWidth I.numVars sys := by
    intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    simp
  rw [linearSystemConsistent, elim_all_zero_iff hW]
  constructor
  · rintro ⟨xs, hlen, hholds⟩
    let x : Fin I.numVars → F := fun j => xs.getD j.val 0
    have hxs : List.ofFn x = xs := by
      refine List.ext_getElem (by simp [hlen]) fun j _ hj₂ => ?_
      simp [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₂]
    refine ⟨x, funext fun i => ?_⟩
    have hi := hholds (List.ofFn (I.matrix i), I.rhs i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [← hxs, listDot_ofFn] at hi
    exact hi
  · rintro ⟨x, hx⟩
    refine ⟨List.ofFn x, List.length_ofFn, fun e he => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rw [listDot_ofFn]
    exact congrFun hx i

private theorem length_encList_fintypeFixed {F : Type*} [Fintype F] [DecidableEq F] :
    ∀ l : List F,
      (encList (encFintypeFixed F) l).length = l.length * (2 * Fintype.card F + 1)
  | [] => by simp
  | _ :: as => by
    simp only [encList_cons, List.length_append, length_frame, length_encFintypeFixed,
      length_encList_fintypeFixed as, List.length_cons]
    ring

private theorem length_elimClear_le {F : Type*} [Field F] [DecidableEq F] (p e : ElimRow F) :
    (elimClear p e).1.length ≤ e.1.length := by
  dsimp only [elimClear]
  split_ifs <;> simp only [List.length_tail, List.length_zipWith]
  · exact Nat.sub_le _ _
  · exact (Nat.min_le_left _ _).trans (Nat.sub_le _ _)

private theorem length_encElimRow_le_of_coeffs_le {F : Type*} [Fintype F] [DecidableEq F]
    {r₁ r₂ : ElimRow F} (h : r₁.1.length ≤ r₂.1.length) :
    (encElimRow F r₁).length ≤ (encElimRow F r₂).length := by
  have hmul : r₁.1.length * (2 * Fintype.card F + 1) ≤
      r₂.1.length * (2 * Fintype.card F + 1) := Nat.mul_le_mul_right _ h
  simp only [encElimRow, length_encPair, length_encList_fintypeFixed, length_encFintypeFixed]
  omega

private theorem length_elimStep_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (sys : List (ElimRow F)) :
    (encList (encElimRow F) (elimStep sys)).length ≤
      (encList (encElimRow F) sys).length := by
  dsimp only [elimStep]
  generalize (sys.find? fun e => decide (e.1.headD 0 ≠ 0)).getD ([], 0) = p
  induction sys with
  | nil => rfl
  | cons e es ih =>
    have he := length_encElimRow_le_of_coeffs_le (length_elimClear_le p e)
    simp only [List.map_cons, encList_cons, List.length_append, length_frame]
    omega

private theorem zipWith_eq_map_zip {α β γ : Type*} (f : α → β → γ) :
    ∀ (u : List α) (v : List β), u.zipWith f v = (u.zip v).map fun p => f p.1 p.2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: us, _ :: vs => congrArg (_ :: ·) (zipWith_eq_map_zip f us vs)

private theorem computableInPolyTime_elimClear (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ComputableInPolyTime (fun q : ElimRow F × ElimRow F => elimClear q.1 q.2)
      (encPair (encElimRow F) (encElimRow F))
      (encElimRow F) := by
  let eF := encFintypeFixed F
  let eR := encElimRow F
  have hcoeffs : ComputableInPolyTime (Prod.fst : ElimRow F → List F) eR (encList eF) :=
    ComputableInPolyTime.fst (encList eF) eF
  have hrhs : ComputableInPolyTime (Prod.snd : ElimRow F → F) eR eF :=
    ComputableInPolyTime.snd (encList eF) eF
  have hhead : ComputableInPolyTime (fun r : ElimRow F => r.1.headD 0) eR eF :=
    ComputableInPolyTime.listHeadDWithInput hcoeffs (.const 0)
  have htail : ComputableInPolyTime (fun r : ElimRow F => r.1.tail) eR (encList eF) :=
    (ComputableInPolyTime.listTail eF).comp hcoeffs
  have hp₀ : ComputableInPolyTime (fun q : ElimRow F × ElimRow F => q.1.1.headD 0)
      (encPair eR eR) eF := hhead.comp (ComputableInPolyTime.fst eR eR)
  have he₀ : ComputableInPolyTime (fun q : ElimRow F × ElimRow F => q.2.1.headD 0)
      (encPair eR eR) eF := hhead.comp (ComputableInPolyTime.snd eR eR)
  have hcond : ComputableInPolyTime
      (fun q : ElimRow F × ElimRow F => decide (q.1.1.headD 0 = 0 ∨ q.2.1.headD 0 = 0))
      (encPair eR eR) encBool :=
    ComputableInPolyTime.decide_or
      (ComputableInPolyTime.decide_eq' hp₀ (.const 0))
      (ComputableInPolyTime.decide_eq' he₀ (.const 0))
  have hscale : ComputableInPolyTime
      (fun q : ElimRow F × ElimRow F => q.2.1.headD 0 * (q.1.1.headD 0)⁻¹)
      (encPair eR eR) eF :=
    (ComputableInPolyTime.of_finite (fun ab : F × F => ab.1 * ab.2⁻¹)).comp
      (he₀.prod hp₀)
  have hbranch1 : ComputableInPolyTime
      (fun q : ElimRow F × ElimRow F => ((q.2.1.tail, q.2.2) : ElimRow F))
      (encPair eR eR) eR :=
    (htail.comp (ComputableInPolyTime.snd eR eR)).prod
      (hrhs.comp (ComputableInPolyTime.snd eR eR))
  have hsubMul : ComputableInPolyTime
      (fun t : F × (F × F) => t.2.1 - t.1 * t.2.2)
      (encPair eF (encPair eF eF)) eF :=
    (ComputableInPolyTime.of_finite
      (fun p : (F × F) × F => p.2 - p.1.1 * p.1.2)).comp
      (((ComputableInPolyTime.fst eF (encPair eF eF)).prod
          ((ComputableInPolyTime.snd eF eF).comp
            (ComputableInPolyTime.snd eF (encPair eF eF)))).prod
        ((ComputableInPolyTime.fst eF eF).comp
          (ComputableInPolyTime.snd eF (encPair eF eF))))
  have hzipPair : ComputableInPolyTime
      (fun q : ElimRow F × ElimRow F => q.2.1.tail.zip q.1.1.tail)
      (encPair eR eR) (encList (encPair eF eF)) :=
    (ComputableInPolyTime.zip eF eF).comp
      ((htail.comp (ComputableInPolyTime.snd eR eR)).prod
        (htail.comp (ComputableInPolyTime.fst eR eR)))
  have hnewCoeffs : ComputableInPolyTime
      (fun q : ElimRow F × ElimRow F =>
        let s := q.2.1.headD 0 * (q.1.1.headD 0)⁻¹
        (q.2.1.tail.zip q.1.1.tail).map fun pair => pair.1 - s * pair.2)
      (encPair eR eR) (encList eF) :=
    ComputableInPolyTime.mapWithInput hzipPair
      (hsubMul.comp
        ((hscale.comp (ComputableInPolyTime.fst (encPair eR eR) (encPair eF eF))).prod
          (ComputableInPolyTime.snd (encPair eR eR) (encPair eF eF))))
  have hnewRhs : ComputableInPolyTime
      (fun q : ElimRow F × ElimRow F =>
        q.2.2 - (q.2.1.headD 0 * (q.1.1.headD 0)⁻¹) * q.1.2)
      (encPair eR eR) eF :=
    hsubMul.comp
      (hscale.prod
        ((hrhs.comp (ComputableInPolyTime.snd eR eR)).prod
          (hrhs.comp (ComputableInPolyTime.fst eR eR))))
  have hbranch2 : ComputableInPolyTime
      (fun q : ElimRow F × ElimRow F =>
        let s := q.2.1.headD 0 * (q.1.1.headD 0)⁻¹
        (((q.2.1.tail.zip q.1.1.tail).map fun pair => pair.1 - s * pair.2,
          q.2.2 - s * q.1.2) : ElimRow F))
      (encPair eR eR) eR :=
    hnewCoeffs.prod hnewRhs
  have hite := ComputableInPolyTime.ite' hcond hbranch1 hbranch2
  have heq : (fun q : ElimRow F × ElimRow F => elimClear q.1 q.2) =
      (fun q : ElimRow F × ElimRow F =>
        if decide (q.1.1.headD 0 = 0 ∨ q.2.1.headD 0 = 0) then
          (q.2.1.tail, q.2.2)
        else
          let s := q.2.1.headD 0 * (q.1.1.headD 0)⁻¹
          ((q.2.1.tail.zip q.1.1.tail).map fun pair => pair.1 - s * pair.2,
            q.2.2 - s * q.1.2)) := by
    funext q
    simp [elimClear, zipWith_eq_map_zip]
  rwa [heq]

private theorem computableInPolyTime_elimStep (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ComputableInPolyTime (elimStep (F := F))
      (encList (encElimRow F))
      (encList (encElimRow F)) := by
  let eF := encFintypeFixed F
  let eR := encElimRow F
  have htest : ComputableInPolyTime
      (fun r : ElimRow F => decide (r.1.headD 0 ≠ 0)) eR encBool :=
    ComputableInPolyTime.decide_ne
      (ComputableInPolyTime.listHeadDWithInput
        (ComputableInPolyTime.fst (encList eF) eF) (.const 0))
      (.const 0)
  have hpiv : ComputableInPolyTime
      (fun sys : List (ElimRow F) =>
        (sys.find? fun e => decide (e.1.headD 0 ≠ 0)).getD ([], 0))
      (encList eR) eR :=
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.findWithInput .id'
        (htest.comp (ComputableInPolyTime.snd (encList eR) eR)))
      (.const ([], 0))
  exact ComputableInPolyTime.mapWithInput .id'
    ((computableInPolyTime_elimClear F).comp
      ((hpiv.comp (ComputableInPolyTime.fst (encList eR) eR)).prod
        (ComputableInPolyTime.snd (encList eR) eR)))

/-- Polynomial-time computability of finite-field linear system consistency checking. -/
theorem computableInPolyTime_linearSystemConsistent
    (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    ComputableInPolyTime (linearSystemConsistent (F := F))
      (encLinearSystemInstance F) encBool := by
  let eF := encFintypeFixed F
  let eR := encElimRow F
  let eM := encList (encList eF)
  let eV := encList eF
  let eMV := encPair eM eV
  let eNMV := encPair encUnary eMV
  let rawToSys (raw : RawLinearSystem F) : List (ElimRow F) :=
    raw.2.2.1.zip raw.2.2.2
  have hsnd1 : ComputableInPolyTime Prod.snd (encRawLinearSystem F) eNMV :=
    ComputableInPolyTime.snd encUnary eNMV
  have hn : ComputableInPolyTime (fun raw : RawLinearSystem F => raw.2.1)
      (encRawLinearSystem F) encUnary :=
    (ComputableInPolyTime.fst encUnary eMV).comp hsnd1
  have hsnd2 : ComputableInPolyTime (fun raw : RawLinearSystem F => raw.2.2)
      (encRawLinearSystem F) eMV :=
    (ComputableInPolyTime.snd encUnary eMV).comp hsnd1
  have hrawSys : ComputableInPolyTime rawToSys (encRawLinearSystem F) (encList eR) := by
    have hrows : ComputableInPolyTime (fun raw : RawLinearSystem F => raw.2.2.1)
        (encRawLinearSystem F) eM :=
      (ComputableInPolyTime.fst eM eV).comp hsnd2
    have hrhs : ComputableInPolyTime (fun raw : RawLinearSystem F => raw.2.2.2)
        (encRawLinearSystem F) eV :=
      (ComputableInPolyTime.snd eM eV).comp hsnd2
    exact (ComputableInPolyTime.zip (encList eF) eF).comp
      (hrows.prod hrhs)
  have hloop : ComputableInPolyTime
      (fun raw : RawLinearSystem F => elimStep^[raw.2.1] (rawToSys raw))
      (encRawLinearSystem F) (encList eR) :=
    ComputableInPolyTime.iterate_of_bounded_growth hn hrawSys (computableInPolyTime_elimStep F)
      (growth := 0) (fun sys => by simpa using length_elimStep_le sys)
  have hall : ComputableInPolyTime
      (fun sys : List (ElimRow F) => sys.all fun e => decide (e.2 = 0))
      (encList eR) encBool :=
    ComputableInPolyTime.allWith
      ((ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd (encList eF) eF) (.const 0)).comp
        (ComputableInPolyTime.snd encBool eR))
      (.const true) .id'
  have hcomb := (hall.comp hloop).comp (computableInPolyTime_toRaw F)
  have heq : (linearSystemConsistent (F := F)) =
      fun I : LinearSystemInstance F =>
        (elimStep^[I.toRaw.2.1] (rawToSys I.toRaw)).all fun e => decide (e.2 = 0) := by
    funext I
    have hsys :
        (List.ofFn fun i : Fin I.numEqs =>
          ((List.ofFn (I.matrix i), I.rhs i) : ElimRow F)) = rawToSys I.toRaw := by
      refine List.ext_getElem (by simp [rawToSys, LinearSystemInstance.toRaw]) fun i _ _ => ?_
      simp [rawToSys, LinearSystemInstance.toRaw]
    simp only [linearSystemConsistent, hsys, LinearSystemInstance.toRaw]
  rwa [heq]

/-- **Perfect-completeness solvability (`c = 1`):** for every finite field `F` and every soundness
threshold `s < 1` (`hs : s ≤ 1`), `GapMaxLin F 1 s hs` belongs to `PromiseP` under
`encLinearSystemInstance F`. -/
theorem gapMaxLin_perfect_mem_PromiseP (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {s : ℝ} (hs : s < 1) :
    GapMaxLin F 1 s hs.le ∈ PromiseP (encLinearSystemInstance F) := by
  rw [mem_PromiseP_iff]
  refine ⟨linearSystemConsistent, computableInPolyTime_linearSystemConsistent F, ?_, ?_⟩
  · intro I ⟨x, hx⟩
    rw [sub_self, zero_mul] at hx
    have hz : I.unsatCount x = 0 := by
      have : (I.unsatCount x : ℝ) ≤ 0 := hx
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    exact (linearSystemConsistent_eq_true_iff I).mpr
      ⟨x, (LinearSystemInstance.unsatCount_zero_iff I x).mp hz⟩
  · intro I hno
    rw [Bool.eq_false_iff, ne_eq, linearSystemConsistent_eq_true_iff]
    rintro ⟨x, hx⟩
    have hz : I.unsatCount x = 0 := (LinearSystemInstance.unsatCount_zero_iff I x).mpr hx
    have hlt := hno x
    rw [hz, Nat.cast_zero] at hlt
    have : 0 ≤ (1 - s) * (I.numEqs : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith

end CslibFrontier.Computability.Complexity
