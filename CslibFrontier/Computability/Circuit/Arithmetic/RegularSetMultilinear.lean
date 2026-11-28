/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Circuit
public import CslibFrontier.Computability.Circuit.InnerSize
public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Fin

/-!
# Regular Set-Multilinear Arithmetic Circuits

This module defines regular set-multilinear arithmetic circuits with respect to a variable
partition `blk : Fin m → Fin d` and an ordering permutation `σ : Equiv.Perm (Fin d)`, and develops
their core semantic and structural theory:

* **Contiguous interval semantics**: Each wire carries a contiguous subinterval `RegInterval d`
  under `σ` (`wireInterval`), where constant gates have the empty interval, addition gates require
  matching child intervals, and multiplication gates concatenate adjacent intervals left-to-right.
* **Semantic soundness**: Every regular set-multilinear circuit computes a set-multilinear
  polynomial (`MvPolynomial.IsSetMultilinear`) on all `d` blocks
  (`IsRegularSetMultilinear.isSetMultilinear_polynomial`).
* **Abelianization injectivity on ordered set-multilinear words**: Two noncommutative polynomials
  supported solely on words with the same duplicate-free block sequence agree whenever their
  commutative images agree (`eq_of_lift_X_eq_of_word_blocks`), bridging commutative and
  noncommutative regular set-multilinear computation.
* **Order reversal**: Swapping the left and right operands of every multiplication gate preserves
  total size, inner size, and the computed commutative polynomial while reversing the ordering
  permutation (`reversal_regular_circuit`).
* **Degree lower bound on inner gates**: Every regular set-multilinear circuit of degree `d` has
  at least `d - 1` internal arithmetic gates (`sub_one_le_innerSize_of_regular`).

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear.rowBlock`: row partition of `n * n`
  matrix variables.
* `CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear.RegInterval`: contiguous subintervals
  of `Fin d`.
* `CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear.wireInterval`: bottom-up interval
  assignment on an arithmetic program.
* `CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear.IsRegularProgram`,
  `CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear.IsRegularSetMultilinear`,
  `CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear.RegularCircuit`: syntactic regularity
  predicates and bundled circuits.
* `CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear.reverseMulCircuit`: multiplication-gate
  operand reversal.

## Main results

* `IsRegularSetMultilinear.isSetMultilinear_polynomial`: semantic set-multilinearity of regular
  set-multilinear circuits.
* `eq_of_lift_X_eq_of_word_blocks`: abelianization injectivity on ordered set-multilinear
  noncommutative polynomials.
* `reversal_regular_circuit`: order reversal for regular set-multilinear circuits.
* `sub_one_le_innerSize_of_regular`: every degree-`d` regular set-multilinear circuit has at least
  `d - 1` inner gates.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Row-wise Variable Partition -/

/-- Row-wise partition of the `n * n` matrix variables in row-major order `finProdFinEquiv`:
variable `x_{i, j}` belongs to block `i`. -/
@[expose] def rowBlock (n : ℕ) (k : Fin (n * n)) : Fin n :=
  (finProdFinEquiv.symm k).1

/-- Evaluating `rowBlock` on `finProdFinEquiv (i, j)` recovers the row index `i`. -/
@[simp] theorem rowBlock_finProdFinEquiv (n : ℕ) (i j : Fin n) :
    rowBlock n (finProdFinEquiv (i, j)) = i := by
  simp [rowBlock]

/-! ### Contiguous Intervals in a Permutation Ordering -/

/-- A contiguous interval of positions in `{0, ..., d - 1}`: either empty (`empty`) or a nonempty
half-open range `[lo, hi)` with `lo < hi ≤ d`. -/
inductive RegInterval (d : ℕ) : Type
  /-- The empty interval (corresponding to field constants). -/
  | empty : RegInterval d
  /-- The nonempty contiguous interval `[lo, hi)`. -/
  | range (lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ d) : RegInterval d
  deriving DecidableEq

namespace RegInterval

variable {d : ℕ}

/-- The singleton interval `{p}` at position `p : Fin d`. -/
def singleton (p : Fin d) : RegInterval d :=
  .range p.val (p.val + 1) (Nat.lt_succ_self p.val) p.isLt

/-- The full interval covering all `d` positions `{0, ..., d - 1}` (empty when `d = 0`). -/
def full (d : ℕ) : RegInterval d :=
  if h : 0 < d then .range 0 d h le_rfl else .empty

/-- Concatenation of two adjacent intervals in left-to-right order. -/
def append? : RegInterval d → RegInterval d → Option (RegInterval d)
  | .empty, I => some I
  | I, .empty => some I
  | .range a b hab _, .range c e hce he =>
      if _ : b = c then some (.range a e (by omega) he) else none

/-- Reversing an interval inside `{0, ..., d - 1}` sends `[a, b)` to `[d - b, d - a)`. -/
def rev : RegInterval d → RegInterval d
  | .empty => .empty
  | .range a b hab hb => .range (d - b) (d - a) (by omega) (by omega)

/-- The ordered list of block indices in `I` under `(σ 0, σ 1, ..., σ (d - 1))`. -/
def toList (σ : Equiv.Perm (Fin d)) : RegInterval d → List (Fin d)
  | .empty => []
  | .range a b _ hb => List.ofFn fun i : Fin (b - a) ↦ σ ⟨a + i.val, by omega⟩

/-- The finite set of block indices belonging to `I` under `σ`. -/
def toFinset (σ : Equiv.Perm (Fin d)) (I : RegInterval d) : Finset (Fin d) :=
  (I.toList σ).toFinset

/-- Reversing the permutation ordering `(σ 0, ..., σ (d - 1))` to `(σ (d - 1), ..., σ 0)`. -/
def revPerm (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin d) :=
  Fin.revPerm.trans σ

@[simp] theorem revPerm_apply (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    revPerm σ i = σ i.rev := by
  rfl

@[simp] theorem revPerm_symm_apply (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (revPerm σ).symm i = (σ.symm i).rev := by
  rfl

@[simp] theorem append?_empty_left (I : RegInterval d) : append? .empty I = some I := by
  cases I <;> rfl

@[simp] theorem append?_empty_right (I : RegInterval d) : append? I .empty = some I := by
  cases I <;> rfl

/-- Definitional characterization of `RegInterval.singleton`. -/
theorem singleton_eq (p : Fin d) :
    singleton p = .range p.val (p.val + 1) (Nat.lt_succ_self p.val) p.isLt := by
  rfl

@[simp] theorem full_zero : full 0 = .empty := by
  simp [full]

/-- `RegInterval.full d = .range 0 d h le_rfl` for `0 < d`. -/
theorem full_of_pos {d : ℕ} (h : 0 < d) : full d = .range 0 d h le_rfl := by
  simp [full, h]

/-- Concatenation formula on two nonempty ranges. -/
theorem append?_range {a b c e : ℕ} (hab : a < b) (hb : b ≤ d) (hce : c < e) (he : e ≤ d) :
    (RegInterval.range a b hab hb).append? (.range c e hce he) =
      if _ : b = c then some (.range a e (by omega) he) else none := by
  rfl

/-- Reversal is involutive on `RegInterval d`. -/
@[simp] theorem rev_rev (I : RegInterval d) : I.rev.rev = I := by
  cases I with
  | empty => rfl
  | range a b hab hb =>
    simp only [rev]
    congr 1 <;> omega

/-- Reversal is injective on `RegInterval d`. -/
theorem rev_injective : Function.Injective (RegInterval.rev : RegInterval d → RegInterval d) :=
  Function.LeftInverse.injective rev_rev

@[simp] theorem rev_empty : (RegInterval.empty : RegInterval d).rev = .empty := by
  rfl

@[simp] theorem rev_singleton (p : Fin d) : (singleton p).rev = singleton p.rev := by
  simp only [singleton, rev, Fin.val_rev]
  congr 1; omega

@[simp] theorem rev_full (d : ℕ) : (full d).rev = full d := by
  unfold full
  split_ifs with h
  · simp only [rev, Nat.sub_self, Nat.sub_zero]
  · rfl

/-- Reversal swaps the order of interval concatenation. -/
theorem append?_rev {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I) :
    I₂.rev.append? I₁.rev = some I.rev := by
  cases I₁ with
  | empty =>
    simp only [append?_empty_left, Option.some.injEq] at h
    subst h
    simp
  | range a b hab hb =>
    cases I₂ with
    | empty =>
      simp only [append?_empty_right, Option.some.injEq] at h
      subst h
      simp
    | range c e hce he =>
      simp only [append?] at h
      split_ifs at h with hbc
      · obtain rfl := Option.some.inj h
        simp only [rev, append?]
        rw [dite_eq_left (by omega)]

/-- Exact `Option`-level commutation between reversal and concatenation. -/
theorem append?_rev_eq (I₁ I₂ : RegInterval d) :
    I₂.rev.append? I₁.rev = (I₁.append? I₂).map RegInterval.rev := by
  cases h : I₁.append? I₂ with
  | some I =>
    simp only [Option.map_some]
    exact append?_rev h
  | none =>
    simp only [Option.map_none]
    cases h' : I₂.rev.append? I₁.rev with
    | none => rfl
    | some J =>
      have hback := append?_rev h'
      rw [rev_rev, rev_rev, h] at hback
      nomatch hback

@[simp] theorem toList_empty (σ : Equiv.Perm (Fin d)) :
    (RegInterval.empty : RegInterval d).toList σ = [] := by
  rfl

@[simp] theorem toList_singleton (σ : Equiv.Perm (Fin d)) (p : Fin d) :
    (singleton p).toList σ = [σ p] := by
  simp only [singleton, toList]
  have h1 : p.val + 1 - p.val = 1 := by omega
  refine List.ext_getElem (by simp [h1]) fun i hi _ ↦ ?_
  have hi0 : i = 0 := by simp [h1] at hi; omega
  subst hi0
  simp

/-- The full interval lists all blocks in the `σ`-ordering `List.ofFn σ`. -/
theorem toList_full (σ : Equiv.Perm (Fin d)) :
    (full d).toList σ = List.ofFn σ := by
  unfold full
  split_ifs with h
  · refine List.ext_getElem (by simp [toList]) fun i hi _ ↦ ?_
    simp [toList]
  · have hd : d = 0 := by omega
    subst hd
    rfl

/-- Concatenating adjacent intervals concatenates their ordered block lists. -/
theorem toList_of_append? {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I)
    (σ : Equiv.Perm (Fin d)) :
    I.toList σ = I₁.toList σ ++ I₂.toList σ := by
  cases I₁ with
  | empty =>
    simp only [append?_empty_left, Option.some.injEq] at h
    subst h
    simp
  | range a b hab hb =>
    cases I₂ with
    | empty =>
      simp only [append?_empty_right, Option.some.injEq] at h
      subst h
      simp
    | range c e hce he =>
      simp only [append?] at h
      split_ifs at h with hbc
      · obtain rfl := Option.some.inj h
        subst hbc
        refine List.ext_getElem (by simp [toList]; omega) fun i hi _ ↦ ?_
        simp only [toList, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
        split_ifs with hilt
        · rfl
        · congr 1
          ext
          dsimp only
          omega

/-- The block list of any interval has no duplicate blocks. -/
theorem toList_nodup (σ : Equiv.Perm (Fin d)) (I : RegInterval d) :
    (I.toList σ).Nodup := by
  cases I with
  | empty => exact List.nodup_nil
  | range a b hab hb =>
    rw [toList, List.nodup_ofFn]
    intro i j hij
    have hval := congrArg Fin.val (σ.injective hij)
    ext
    dsimp only at hval
    omega

/-- Concatenating adjacent intervals produces disjoint block sets. -/
theorem disjoint_toFinset_of_append? {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I)
    (σ : Equiv.Perm (Fin d)) :
    Disjoint (I₁.toFinset σ) (I₂.toFinset σ) := by
  have hnodup := toList_nodup σ I
  rw [toList_of_append? h σ, List.nodup_append] at hnodup
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [toFinset, List.mem_toFinset] at hx₁ hx₂
  exact hnodup.2.2 x hx₁ x hx₂ rfl

/-- The block set of a concatenated interval is the union of the component block sets. -/
theorem toFinset_of_append? {I₁ I₂ I : RegInterval d} (h : I₁.append? I₂ = some I)
    (σ : Equiv.Perm (Fin d)) :
    I.toFinset σ = I₁.toFinset σ ∪ I₂.toFinset σ := by
  ext x
  simp only [toFinset, toList_of_append? h σ, List.mem_toFinset, List.mem_append,
    Finset.mem_union]

@[simp] theorem toFinset_empty (σ : Equiv.Perm (Fin d)) :
    (RegInterval.empty : RegInterval d).toFinset σ = ∅ := by
  rfl

@[simp] theorem toFinset_singleton (σ : Equiv.Perm (Fin d)) (p : Fin d) :
    (singleton p).toFinset σ = {σ p} := by
  simp [toFinset]

@[simp] theorem toFinset_full (σ : Equiv.Perm (Fin d)) :
    (full d).toFinset σ = Finset.univ := by
  ext x
  simp only [toFinset, toList_full, List.mem_toFinset, List.mem_ofFn, Finset.mem_univ, iff_true]
  exact ⟨σ.symm x, σ.apply_symm_apply x⟩

end RegInterval

/-! ### Regular Set-Multilinear Circuits -/

section RegularCircuits

variable {K : Type*} {m d g : ℕ}

/-- Interval-tracking interpretation on `arithSignature K`: constants receive the empty interval,
addition gates require equal child intervals, and multiplication gates concatenate adjacent
intervals in left-to-right order. -/
def regIntervalInterp (K : Type*) (d : ℕ) :
    Interpretation (arithSignature K) (Option (RegInterval d))
  | .const _, _ => some .empty
  | .add, x =>
      match x 0, x 1 with
      | some I₁, some I₂ => if I₁ = I₂ then some I₁ else none
      | _, _ => none
  | .mul, x =>
      match x 0, x 1 with
      | some I₁, some I₂ => I₁.append? I₂
      | _, _ => none

@[simp] theorem regIntervalInterp_const (K : Type*) (d : ℕ) (a : K)
    (x : Fin 0 → Option (RegInterval d)) :
    regIntervalInterp K d (.const a) x = some .empty := by
  rfl

@[simp] theorem regIntervalInterp_add (K : Type*) (d : ℕ)
    (x : Fin 2 → Option (RegInterval d)) :
    regIntervalInterp K d .add x =
      match x 0, x 1 with
      | some I₁, some I₂ => if I₁ = I₂ then some I₁ else none
      | _, _ => none := by
  rfl

@[simp] theorem regIntervalInterp_mul (K : Type*) (d : ℕ)
    (x : Fin 2 → Option (RegInterval d)) :
    regIntervalInterp K d .mul x =
      match x 0, x 1 with
      | some I₁, some I₂ => I₁.append? I₂
      | _, _ => none := by
  rfl

/-- Bottom-up interval assignment on an arithmetic program under block partition `blk` and ordering
`σ`. Returns `none` if a gate violates the regular set-multilinear discipline. -/
def wireInterval (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (w : Wire m g) : Option (RegInterval d) :=
  p.trace (regIntervalInterp K d) (fun k ↦ some (RegInterval.singleton (σ.symm (blk k)))) w

@[simp] theorem wireInterval_input (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (k : Fin m) :
    wireInterval blk σ p (.input k) = some (RegInterval.singleton (σ.symm (blk k))) := by
  rfl

@[simp] theorem wireInterval_gate_castSucc (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (line : Line (arithSignature K) m g) (w : Wire m g) :
    wireInterval blk σ (p.gate line) w.castSucc = wireInterval blk σ p w :=
  p.trace_gate_castSucc line _ _ w

/-- Evaluating `wireInterval` on the last gate applies `regIntervalInterp` to its child wires. -/
theorem wireInterval_gate_last (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (line : Line (arithSignature K) m g) :
    wireInterval blk σ (p.gate line) (.gate (Fin.last g)) =
      regIntervalInterp K d line.op (wireInterval blk σ p ∘ line.wires) := by
  change (p.gate line).eval _ _ (Fin.last g) = _
  rw [Program.eval_gate_last]
  rfl

/-- A straight-line arithmetic program is regular set-multilinear w.r.t. `(blk, σ)` if every
internal gate carries a valid contiguous `σ`-interval. -/
def IsRegularProgram (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) : Prop :=
  ∀ k : Fin g, (wireInterval blk σ p (.gate k)).isSome

/-- Construct `IsRegularProgram` from per-gate interval validity. -/
theorem isRegularProgram_of_forall {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {p : Program (arithSignature K) m g}
    (h : ∀ k : Fin g, (wireInterval blk σ p (.gate k)).isSome) :
    IsRegularProgram blk σ p :=
  h

/-- Every internal gate of a regular program carries a valid interval. -/
theorem IsRegularProgram.gate_isSome {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {p : Program (arithSignature K) m g} (hp : IsRegularProgram blk σ p) (k : Fin g) :
    (wireInterval blk σ p (.gate k)).isSome :=
  hp k

/-- An arithmetic circuit is regular set-multilinear w.r.t. `(blk, σ)` if every internal gate
carries a valid `σ`-interval and the output wire carries the full interval `[0, d)`. -/
structure IsRegularSetMultilinear (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (c : Circuit (arithSignature K) m 1) : Prop where
  /-- Every internal gate of `c.program` carries a valid `σ`-interval. -/
  program_regular : IsRegularProgram blk σ c.program
  /-- The output wire carries the full interval `[0, d)`. -/
  output_full : wireInterval blk σ c.program (c.outputs 0) = some (RegInterval.full d)

/-- A bundled regular set-multilinear circuit over `n × n` matrix variables partitioned by rows. -/
structure RegularCircuit (K : Type*) (n : ℕ) where
  /-- The ordering permutation `σ ∈ S_n`. -/
  perm : Equiv.Perm (Fin n)
  /-- The underlying arithmetic circuit on `n * n` variables. -/
  circuit : Circuit (arithSignature K) (n * n) 1
  /-- Regular set-multilinearity proof w.r.t. `(rowBlock n, perm)`. -/
  isRegular : IsRegularSetMultilinear (rowBlock n) perm circuit

end RegularCircuits

/-! ### Semantic Soundness and Abelianization Injectivity -/

section Soundness

variable {K : Type*} [CommSemiring K] {m d g : ℕ}

/-- Every wire with a valid `σ`-interval computes a set-multilinear polynomial on that interval's
block set. -/
theorem isSetMultilinear_of_wireInterval {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    (p : Program (arithSignature K) m g) (w : Wire m g) {I : RegInterval d}
    (hI : wireInterval blk σ p w = some I) :
    MvPolynomial.IsSetMultilinear blk (I.toFinset σ)
      (p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w) := by
  induction p generalizing I with
  | empty =>
    cases w with
    | input k =>
      simp only [wireInterval_input, Option.some.injEq] at hI
      subst hI
      simpa [Program.trace, RegInterval.toFinset_singleton] using
        MvPolynomial.isSetMultilinear_X blk k
    | gate k => exact k.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [wireInterval_gate_castSucc] at hI
      rw [Program.trace_gate_castSucc]
      exact ih w hI
    | last =>
      rw [wireInterval_gate_last] at hI
      change MvPolynomial.IsSetMultilinear blk (I.toFinset σ)
        ((p.gate line).eval _ _ (Fin.last _))
      rw [Program.eval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        simp only [regIntervalInterp, Option.some.injEq] at hI
        subst hI
        simpa [Line.eval, arithInterpretationWith] using MvPolynomial.isSetMultilinear_C blk a
      | add =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            split_ifs at hI with heq
            · obtain rfl := Option.some.inj hI
              subst heq
              exact (ih (wires 0) h0).add (ih (wires 1) h1)
      | mul =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            rw [RegInterval.toFinset_of_append? hI σ]
            exact (ih (wires 0) h0).mul (ih (wires 1) h1)
              (RegInterval.disjoint_toFinset_of_append? hI σ)

/-- Every regular set-multilinear circuit computes a set-multilinear polynomial on all `d`
blocks. -/
theorem IsRegularSetMultilinear.isSetMultilinear_polynomial {blk : Fin m → Fin d}
    {σ : Equiv.Perm (Fin d)} {c : Circuit (arithSignature K) m 1}
    (hc : IsRegularSetMultilinear blk σ c) :
    MvPolynomial.IsSetMultilinear blk Finset.univ (c.polynomial 0) := by
  have h := isSetMultilinear_of_wireInterval c.program (c.outputs 0) hc.2
  rwa [RegInterval.toFinset_full] at h

/-- Every wire with a valid `σ`-interval computes a noncommutative polynomial whose supported words
all have block sequence `I.toList σ`. -/
theorem noncomm_word_blocks_of_wireInterval {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    (p : Program (arithSignature K) m g) (w : Wire m g) {I : RegInterval d}
    (hI : wireInterval blk σ p w = some I) :
    ∀ word : FreeMonoid (Fin m),
      FreeAlgebra.coeff word
        (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) w) ≠ 0 →
        word.toList.map blk = I.toList σ := by
  induction p generalizing I with
  | empty =>
    cases w with
    | input k =>
      simp only [wireInterval_input, Option.some.injEq] at hI
      subst hI
      intro word hword
      rw [Program.trace_input, FreeAlgebra.coeff_ι] at hword
      have heq : word = FreeMonoid.of k := by
        by_contra hne
        exact hword (Finsupp.single_eq_of_ne hne)
      subst heq
      simp
    | gate k => exact k.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      rw [wireInterval_gate_castSucc] at hI
      rw [Program.trace_gate_castSucc]
      exact ih w hI
    | last =>
      rw [wireInterval_gate_last] at hI
      intro word hword
      change FreeAlgebra.coeff word ((p.gate line).eval _ _ (Fin.last _)) ≠ 0 at hword
      rw [Program.eval_gate_last] at hword
      rcases line with ⟨op, wires⟩
      cases op with
      | const a =>
        simp only [regIntervalInterp, Option.some.injEq] at hI
        subst hI
        change FreeAlgebra.coeff word (algebraMap K (FreeAlgebra K (Fin m)) a) ≠ 0 at hword
        rw [FreeAlgebra.coeff_algebraMap] at hword
        have heq : word = 1 := by
          by_contra hne
          exact hword (Finsupp.single_eq_of_ne hne)
        subst heq
        rfl
      | add =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            split_ifs at hI with heq
            · obtain rfl := Option.some.inj hI
              subst heq
              change FreeAlgebra.coeff word
                (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 0) +
                 p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 1))
                ≠ 0 at hword
              rw [map_add] at hword
              by_cases hleft : FreeAlgebra.coeff word
                  (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K)
                    (wires 0)) ≠ 0
              · exact ih _ h0 word hleft
              · push Not at hleft
                rw [hleft, zero_add] at hword
                exact ih _ h1 word hword
      | mul =>
        simp only [regIntervalInterp, Function.comp_apply] at hI
        cases h0 : wireInterval blk σ p (wires 0) with
        | none => simp [h0] at hI
        | some I₁ =>
          cases h1 : wireInterval blk σ p (wires 1) with
          | none => simp [h0, h1] at hI
          | some I₂ =>
            simp only [h0, h1] at hI
            change FreeAlgebra.coeff word
              (p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 0) *
               p.trace (arithInterpretationWith K (algebraMap K _)) (FreeAlgebra.ι K) (wires 1))
              ≠ 0 at hword
            rw [FreeAlgebra.coeff_mul] at hword
            obtain ⟨i, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hword
            have h1' := ih _ h0 _ (left_ne_zero_of_mul hne)
            have h2' := ih _ h1 _ (right_ne_zero_of_mul hne)
            rw [RegInterval.toList_of_append? hI σ, ← h1', ← h2', ← List.map_append]
            simp

private noncomputable def wordMonomial (w : FreeMonoid (Fin m)) : Fin m →₀ ℕ :=
  (w.toList.map fun v ↦ Finsupp.single v 1).sum

private theorem lift_X_freeMonoid_lift (w : FreeMonoid (Fin m)) :
    FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K)
        (FreeMonoid.lift (FreeAlgebra.ι K) w) =
      MvPolynomial.monomial (wordMonomial w) (1 : K) := by
  induction w with
  | one => simp [wordMonomial]
  | of x =>
    rw [FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply, MvPolynomial.X]
    congr 1
    simp [wordMonomial]
  | mul x y ihx ihy =>
    rw [map_mul, map_mul, ihx, ihy, MvPolynomial.monomial_mul_monomial, one_mul]
    congr 1
    simp [wordMonomial]

private theorem mem_toList_of_wordMonomial_pos {w : FreeMonoid (Fin m)} {v : Fin m}
    (h : 0 < wordMonomial w v) : v ∈ w.toList := by
  induction w with
  | one => simp [wordMonomial] at h
  | of x =>
    simp only [wordMonomial, FreeMonoid.toList_of, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at h
    by_cases hxv : x = v
    · subst hxv
      simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hxv)] at h
      omega
  | mul x y ihx ihy =>
    have hadd : wordMonomial (x * y) = wordMonomial x + wordMonomial y := by
      simp [wordMonomial]
    rw [hadd, Finsupp.add_apply] at h
    rw [FreeMonoid.toList_mul, List.mem_append]
    by_cases hx : 0 < wordMonomial x v
    · exact Or.inl (ihx hx)
    · exact Or.inr (ihy (by omega))

private theorem wordMonomial_pos_of_mem_toList {w : FreeMonoid (Fin m)} {v : Fin m}
    (hv : v ∈ w.toList) : 0 < wordMonomial w v := by
  induction w with
  | one => simp at hv
  | of x =>
    simp only [FreeMonoid.toList_of, List.mem_singleton] at hv
    subst hv
    simp [wordMonomial]
  | mul x y ihx ihy =>
    have hadd : wordMonomial (x * y) = wordMonomial x + wordMonomial y := by
      simp [wordMonomial]
    rw [hadd, Finsupp.add_apply]
    rw [FreeMonoid.toList_mul, List.mem_append] at hv
    rcases hv with hx | hy
    · have := ihx hx; omega
    · have := ihy hy; omega

private theorem word_eq_of_wordMonomial_eq {blk : Fin m → Fin d} {L : List (Fin d)}
    (hL : L.Nodup) {w₁ w₂ : FreeMonoid (Fin m)}
    (h1 : w₁.toList.map blk = L) (h2 : w₂.toList.map blk = L)
    (hm : wordMonomial w₁ = wordMonomial w₂) : w₁ = w₂ := by
  apply FreeMonoid.ext
  have hlen1 : w₁.toList.length = L.length := by rw [← h1, List.length_map]
  have hlen2 : w₂.toList.length = L.length := by rw [← h2, List.length_map]
  refine List.ext_getElem (hlen1.trans hlen2.symm) fun p hp₁ hp₂ ↦ ?_
  have hpos : 0 < wordMonomial w₂ (w₁.toList[p]) := by
    rw [← hm]
    exact wordMonomial_pos_of_mem_toList (List.getElem_mem hp₁)
  have hmem : w₁.toList[p] ∈ w₂.toList := mem_toList_of_wordMonomial_pos hpos
  obtain ⟨q, hq, hqw⟩ := List.getElem_of_mem hmem
  have hblk_eq : L[q]'(hlen2 ▸ hq) = L[p]'(hlen1 ▸ hp₁) := by
    have hq' : (w₂.toList.map blk)[q]'(by simp [hq]) = L[q]'(hlen2 ▸ hq) := by simp [h2]
    have hp' : (w₁.toList.map blk)[p]'(by simp [hp₁]) = L[p]'(hlen1 ▸ hp₁) := by simp [h1]
    rw [← hq', ← hp', List.getElem_map, List.getElem_map, hqw]
  have hpq : q = p := (List.Nodup.getElem_inj_iff hL).mp hblk_eq
  subst hpq
  exact hqw.symm

private theorem coeff_lift_X_wordMonomial {blk : Fin m → Fin d} {L : List (Fin d)}
    (hL : L.Nodup) {a : FreeAlgebra K (Fin m)}
    (ha : ∀ w, FreeAlgebra.coeff w a ≠ 0 → w.toList.map blk = L)
    {w : FreeMonoid (Fin m)} (hw : w.toList.map blk = L) :
    (FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K) a).coeff
        (wordMonomial w) = FreeAlgebra.coeff w a := by
  classical
  let b := FreeAlgebra.basisFreeMonoid K (Fin m)
  let r : FreeMonoid (Fin m) →₀ K := b.repr a
  have hexp : a = ∑ u ∈ r.support, r u • FreeMonoid.lift (FreeAlgebra.ι K) u := by
    have h : (Finsupp.linearCombination K b) (b.repr a) = a := b.linearCombination_repr a
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [FreeAlgebra.basisFreeMonoid_apply]
  have hcoeff : ∀ v : FreeMonoid (Fin m), FreeAlgebra.coeff v a = r v := by
    intro v
    conv_lhs => rw [hexp]
    rw [map_sum]
    by_cases hv : v ∈ r.support
    · rw [Finset.sum_eq_single v]
      · rw [map_smul, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro u _ huv
        rw [map_smul, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_of_ne (Ne.symm huv), smul_zero]
      · intro hnot
        exact (hnot hv).elim
    · rw [Finsupp.notMem_support_iff.mp hv]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
      rw [map_smul, FreeAlgebra.coeff_lift_ι, Finsupp.single_eq_of_ne (Ne.symm huv), smul_zero]
  conv_lhs => rw [hexp, map_sum]
  rw [MvPolynomial.coeff_sum, hcoeff w]
  by_cases hmem : w ∈ r.support
  · rw [Finset.sum_eq_single w]
    · rw [map_smul, lift_X_freeMonoid_lift, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro u hu huw
      rw [map_smul, lift_X_freeMonoid_lift, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
      have hu_ne : FreeAlgebra.coeff u a ≠ 0 := by
        rw [hcoeff u]
        exact Finsupp.mem_support_iff.mp hu
      have hne : wordMonomial u ≠ wordMonomial w := fun hm ↦
        huw (word_eq_of_wordMonomial_eq hL (ha u hu_ne) hw hm)
      rw [ite_eq_right hne, smul_zero]
    · intro hnot
      exact (hnot hmem).elim
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [map_smul, lift_X_freeMonoid_lift, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
    have hu_ne : FreeAlgebra.coeff u a ≠ 0 := by
      rw [hcoeff u]
      exact Finsupp.mem_support_iff.mp hu
    have hne : wordMonomial u ≠ wordMonomial w := fun hm ↦
      hmem (word_eq_of_wordMonomial_eq hL (ha u hu_ne) hw hm ▸ hu)
    rw [ite_eq_right hne, smul_zero]

/-- Abelianization injectivity on ordered set-multilinear words: two noncommutative polynomials
supported solely on words with the same duplicate-free block sequence `L` are equal whenever their
commutative images agree. -/
theorem eq_of_lift_X_eq_of_word_blocks {blk : Fin m → Fin d} {L : List (Fin d)} (hL : L.Nodup)
    {a b : FreeAlgebra K (Fin m)}
    (ha : ∀ w, FreeAlgebra.coeff w a ≠ 0 → w.toList.map blk = L)
    (hb : ∀ w, FreeAlgebra.coeff w b ≠ 0 → w.toList.map blk = L)
    (heq : FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K) a =
      FreeAlgebra.lift K (MvPolynomial.X : Fin m → MvPolynomial (Fin m) K) b) :
    a = b := by
  refine FreeAlgebra.ext_coeff fun w ↦ ?_
  by_cases hw : w.toList.map blk = L
  · rw [← coeff_lift_X_wordMonomial (K := K) hL ha hw,
      ← coeff_lift_X_wordMonomial (K := K) hL hb hw, heq]
  · have h1 : FreeAlgebra.coeff w a = 0 := by_contra fun h ↦ hw (ha w h)
    have h2 : FreeAlgebra.coeff w b = 0 := by_contra fun h ↦ hw (hb w h)
    rw [h1, h2]

end Soundness

/-! ### Reversal and Inner-Gate Degree Lower Bound -/

section StructureTheorems

variable {K : Type*} {m d g : ℕ}

/-- Swap the left and right child wires of a multiplication gate, leaving addition and constant
gates unchanged. -/
def reverseMulLine (line : Line (arithSignature K) m g) : Line (arithSignature K) m g :=
  match line with
  | ⟨.const a, wires⟩ => ⟨.const a, wires⟩
  | ⟨.add, wires⟩ => ⟨.add, wires⟩
  | ⟨.mul, wires⟩ => ⟨.mul, fun i ↦ wires i.rev⟩

/-- Reverse the child order of every multiplication gate in an arithmetic program. -/
def reverseMulProgram : {g : ℕ} → Program (arithSignature K) m g → Program (arithSignature K) m g
  | _, .empty => .empty
  | _, .gate p line => .gate (reverseMulProgram p) (reverseMulLine line)

/-- Reverse the child order of every multiplication gate in an arithmetic circuit. -/
def reverseMulCircuit (c : Circuit (arithSignature K) m 1) : Circuit (arithSignature K) m 1 where
  size := c.size
  program := reverseMulProgram c.program
  outputs := c.outputs

@[simp] theorem size_reverseMulCircuit (c : Circuit (arithSignature K) m 1) :
    (reverseMulCircuit c).size = c.size := by
  rfl

private theorem lines_reverseMulProgram_op (p : Program (arithSignature K) m g) (k : Fin g) :
    ((reverseMulProgram p).lines k).op = (p.lines k).op := by
  induction p with
  | empty => exact k.elim0
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [reverseMulProgram, Program.lines_gate_last, Line.mapWires_op]
      rcases line with ⟨op, wires⟩
      cases op <;> rfl
    · simp only [reverseMulProgram, Program.lines_gate_castSucc, Line.mapWires_op]
      exact ih j

@[simp] theorem innerSize_reverseMulCircuit (c : Circuit (arithSignature K) m 1) :
    (reverseMulCircuit c).innerSize = c.innerSize := by
  have h : (reverseMulProgram c.program).innerGates = c.program.innerGates := by
    ext k
    simp [Program.innerGates, lines_reverseMulProgram_op]
  simp [Circuit.innerSize, reverseMulCircuit, h]

private theorem trace_reverseMulProgram [CommSemiring K] (p : Program (arithSignature K) m g)
    (w : Wire m g) :
    (reverseMulProgram p).trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w =
      p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      simp only [reverseMulProgram, Program.trace_gate_castSucc]
      exact ih w
    | last =>
      change ((reverseMulProgram p).gate (reverseMulLine line)).eval _ _ (Fin.last _) =
        (p.gate line).eval _ _ (Fin.last _)
      rw [Program.eval_gate_last, Program.eval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a => rfl
      | add =>
        change (reverseMulProgram p).trace _ _ (wires 0) +
            (reverseMulProgram p).trace _ _ (wires 1) =
          p.trace _ _ (wires 0) + p.trace _ _ (wires 1)
        rw [ih, ih]
      | mul =>
        change (reverseMulProgram p).trace _ _ (wires (0 : Fin 2).rev) *
            (reverseMulProgram p).trace _ _ (wires (1 : Fin 2).rev) =
          p.trace _ _ (wires 0) * p.trace _ _ (wires 1)
        rw [ih, ih, show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl, mul_comm]

/-- Reversing multiplication gates preserves the commutative polynomial computed by a circuit. -/
@[simp] theorem polynomial_reverseMulCircuit [CommSemiring K]
    (c : Circuit (arithSignature K) m 1) :
    (reverseMulCircuit c).polynomial 0 = c.polynomial 0 :=
  trace_reverseMulProgram c.program (c.outputs 0)

private theorem wireInterval_reverseMulProgram (blk : Fin m → Fin d) (σ : Equiv.Perm (Fin d))
    (p : Program (arithSignature K) m g) (w : Wire m g) :
    wireInterval blk (RegInterval.revPerm σ) (reverseMulProgram p) w =
      (wireInterval blk σ p w).map RegInterval.rev := by
  induction p with
  | empty =>
    cases w with
    | input k => simp [reverseMulProgram, wireInterval_input]
    | gate k => exact k.elim0
  | gate p line ih =>
    induction w using Wire.lastCases with
    | castSucc w =>
      simp only [reverseMulProgram, wireInterval_gate_castSucc]
      exact ih w
    | last =>
      rw [reverseMulProgram, wireInterval_gate_last, wireInterval_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const a => simp [reverseMulLine]
      | add =>
        simp only [reverseMulLine, regIntervalInterp_add, Function.comp_apply, ih]
        cases wireInterval blk σ p (wires 0) with
        | none => rfl
        | some I₁ =>
          cases wireInterval blk σ p (wires 1) with
          | none => rfl
          | some I₂ =>
            simp only [Option.map_some]
            by_cases heq : I₁ = I₂
            · subst heq
              simp
            · have hne : I₁.rev ≠ I₂.rev := fun h ↦ heq (RegInterval.rev_injective h)
              simp [heq, hne]
      | mul =>
        simp only [reverseMulLine, regIntervalInterp_mul, Function.comp_apply, ih]
        rw [show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl]
        cases wireInterval blk σ p (wires 0) with
        | none =>
          cases wireInterval blk σ p (wires 1) <;> rfl
        | some I₁ =>
          cases wireInterval blk σ p (wires 1) with
          | none => rfl
          | some I₂ =>
            simp only [Option.map_some]
            exact RegInterval.append?_rev_eq I₁ I₂

/-- Reversing multiplication gates turns a regular set-multilinear circuit w.r.t. `σ` into one
w.r.t. `RegInterval.revPerm σ`. -/
theorem isRegularSetMultilinear_reverseMulCircuit {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {c : Circuit (arithSignature K) m 1} (hc : IsRegularSetMultilinear blk σ c) :
    IsRegularSetMultilinear blk (RegInterval.revPerm σ) (reverseMulCircuit c) := by
  refine ⟨isRegularProgram_of_forall fun k ↦ ?_, ?_⟩
  · change (wireInterval blk (RegInterval.revPerm σ) (reverseMulProgram c.program) (.gate k)).isSome
    rw [wireInterval_reverseMulProgram]
    cases h : wireInterval blk σ c.program (.gate k) with
    | none =>
      have := hc.1.gate_isSome k
      simp [h] at this
    | some I => simp
  · change wireInterval blk (RegInterval.revPerm σ) (reverseMulProgram c.program) (c.outputs 0) = _
    rw [wireInterval_reverseMulProgram, hc.2]
    simp

/-- Order-reversal transformation on bundled regular set-multilinear circuits: preserves the
computed commutative polynomial, total size, and inner size while reversing the ordering
permutation. -/
theorem reversal_regular_circuit [CommSemiring K] {n : ℕ} (C : RegularCircuit K n) :
    ∃ C_rev : RegularCircuit K n,
      C_rev.perm = RegInterval.revPerm C.perm ∧
      C_rev.circuit.polynomial 0 = C.circuit.polynomial 0 ∧
      C_rev.circuit.size = C.circuit.size ∧
      C_rev.circuit.innerSize = C.circuit.innerSize :=
  ⟨⟨RegInterval.revPerm C.perm, reverseMulCircuit C.circuit,
      isRegularSetMultilinear_reverseMulCircuit C.isRegular⟩,
    rfl, polynomial_reverseMulCircuit C.circuit, rfl, innerSize_reverseMulCircuit C.circuit⟩

/-- Every regular set-multilinear circuit of degree `d` has at least `d - 1` internal arithmetic
gates. -/
theorem sub_one_le_innerSize_of_regular {blk : Fin m → Fin d} {σ : Equiv.Perm (Fin d)}
    {c : Circuit (arithSignature K) m 1} (hc : IsRegularSetMultilinear blk σ c) :
    d - 1 ≤ c.innerSize := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hreg_min : ∀ {g : ℕ} (p : Program (arithSignature K) m g)
        (w : Wire m g) (a b : ℕ) (hab : a < b) (hb : b ≤ d),
        wireInterval blk σ p w = some (.range a b hab hb) →
        b - a - 1 ≤ (p.innerGates.filter fun k ↦
          match wireInterval blk σ p (.gate k) with
          | some (.range x y _ _) => a ≤ x ∧ y ≤ b
          | _ => False).card := by
      intro g p
      induction p with
      | empty =>
        intro w a b hab hb hw
        cases w with
        | input k =>
          simp only [wireInterval_input, RegInterval.singleton_eq, Option.some.injEq,
            RegInterval.range.injEq] at hw
          omega
        | gate k => exact k.elim0
      | @gate g p line ih =>
        intro w a b hab hb hw
        have hsub_cast : ∀ a' b',
            (p.innerGates.filter fun k ↦
              match wireInterval blk σ p (.gate k) with
              | some (.range x y _ _) => a' ≤ x ∧ y ≤ b'
              | _ => False).card ≤
            ((p.gate line).innerGates.filter fun k ↦
              match wireInterval blk σ (p.gate line) (.gate k) with
              | some (.range x y _ _) => a' ≤ x ∧ y ≤ b'
              | _ => False).card := by
          intro a' b'
          refine Finset.card_le_card_of_injOn Fin.castSucc (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h)
          simp only [Finset.mem_coe, Finset.mem_filter, Program.mem_innerGates,
            Program.lines_gate_castSucc, Line.mapWires_op, ← Wire.castSucc_gate,
            wireInterval_gate_castSucc] at hk ⊢
          exact hk
        induction w using Wire.lastCases with
        | castSucc w =>
          rw [wireInterval_gate_castSucc] at hw
          exact (ih w a b hab hb hw).trans (hsub_cast a b)
        | last =>
          have hlast_int := hw
          rw [wireInterval_gate_last] at hw
          rcases line with ⟨op, wires⟩
          cases op with
          | const _ =>
            rw [regIntervalInterp_const] at hw
            nomatch hw
          | add =>
            simp only [regIntervalInterp_add, Function.comp_apply] at hw
            cases h0 : wireInterval blk σ p (wires 0) with
            | none => simp [h0] at hw
            | some I₁ =>
              cases h1 : wireInterval blk σ p (wires 1) with
              | none => simp [h0, h1] at hw
              | some I₂ =>
                simp only [h0, h1] at hw
                split_ifs at hw with heq
                · obtain rfl := Option.some.inj hw
                  exact (ih (wires 0) a b hab hb h0).trans (hsub_cast a b)
          | mul =>
            simp only [regIntervalInterp_mul, Function.comp_apply] at hw
            cases h0 : wireInterval blk σ p (wires 0) with
            | none => simp [h0] at hw
            | some I₁ =>
              cases h1 : wireInterval blk σ p (wires 1) with
              | none => simp [h0, h1] at hw
              | some I₂ =>
                simp only [h0, h1] at hw
                cases I₁ with
                | empty =>
                  simp only [RegInterval.append?_empty_left, Option.some.injEq] at hw
                  subst hw
                  exact (ih (wires 1) a b hab hb h1).trans (hsub_cast a b)
                | range a₁ b₁ hab₁ hb₁ =>
                  cases I₂ with
                  | empty =>
                    simp only [RegInterval.append?_empty_right, Option.some.injEq] at hw
                    obtain ⟨ha, hb'⟩ := RegInterval.range.inj hw
                    subst a₁ b₁
                    exact (ih (wires 0) a b hab hb h0).trans (hsub_cast a b)
                  | range c₁ e₁ hce₁ he₁ =>
                    rw [RegInterval.append?_range] at hw
                    split_ifs at hw with hbc
                    · obtain hrg := Option.some.inj hw
                      obtain ⟨ha, he⟩ := RegInterval.range.inj hrg
                      subst a₁ e₁ c₁
                      set S₁ := p.innerGates.filter fun k ↦
                        match wireInterval blk σ p (.gate k) with
                        | some (.range x y _ _) => a ≤ x ∧ y ≤ b₁
                        | _ => False
                      set S₂ := p.innerGates.filter fun k ↦
                        match wireInterval blk σ p (.gate k) with
                        | some (.range x y _ _) => b₁ ≤ x ∧ y ≤ b
                        | _ => False
                      set S := (p.gate ⟨.mul, wires⟩).innerGates.filter fun k ↦
                        match wireInterval blk σ (p.gate ⟨.mul, wires⟩) (.gate k) with
                        | some (.range x y _ _) => a ≤ x ∧ y ≤ b
                        | _ => False
                      have hdisj : Disjoint S₁ S₂ := by
                        rw [Finset.disjoint_left]
                        intro k hk1 hk2
                        simp only [S₁, S₂, Finset.mem_filter] at hk1 hk2
                        cases hwk : wireInterval blk σ p (.gate k) with
                        | none => simp [hwk] at hk1
                        | some I =>
                          cases I with
                          | empty => simp [hwk] at hk1
                          | range x y hxy _ =>
                            simp only [hwk] at hk1 hk2
                            omega
                      have hsub_u : (S₁ ∪ S₂).map Fin.castSuccEmb ⊆ S := by
                        intro k hk
                        rw [Finset.mem_map] at hk
                        obtain ⟨j, hj, rfl⟩ := hk
                        simp only [S, Finset.mem_filter, Program.mem_innerGates,
                          Fin.castSuccEmb_apply, Program.lines_gate_castSucc, Line.mapWires_op,
                          ← Wire.castSucc_gate, wireInterval_gate_castSucc]
                        rcases Finset.mem_union.mp hj with hj1 | hj2
                        · simp only [S₁, Finset.mem_filter, Program.mem_innerGates] at hj1
                          refine ⟨hj1.1, ?_⟩
                          cases hwk : wireInterval blk σ p (.gate j) with
                          | none => simp [hwk] at hj1
                          | some I =>
                            cases I with
                            | empty => simp [hwk] at hj1
                            | range x y _ _ =>
                              simp only [hwk] at hj1 ⊢
                              omega
                        · simp only [S₂, Finset.mem_filter, Program.mem_innerGates] at hj2
                          refine ⟨hj2.1, ?_⟩
                          cases hwk : wireInterval blk σ p (.gate j) with
                          | none => simp [hwk] at hj2
                          | some I =>
                            cases I with
                            | empty => simp [hwk] at hj2
                            | range x y _ _ =>
                              simp only [hwk] at hj2 ⊢
                              omega
                      have hlast_mem : Fin.last g ∈ S := by
                        simp only [S, Finset.mem_filter, Program.mem_innerGates,
                          Program.lines_gate_last, Line.mapWires_op, hlast_int]
                        exact ⟨by simp, le_rfl, le_rfl⟩
                      have hlast_not : Fin.last g ∉ (S₁ ∪ S₂).map Fin.castSuccEmb := by simp
                      have hcard_le :
                          (insert (Fin.last g) ((S₁ ∪ S₂).map Fin.castSuccEmb)).card ≤ S.card :=
                        Finset.card_le_card (Finset.insert_subset hlast_mem hsub_u)
                      rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map,
                        Finset.card_union_of_disjoint hdisj] at hcard_le
                      have hle1 : b₁ - a - 1 ≤ S₁.card := ih (wires 0) a b₁ hab₁ hb₁ h0
                      have hle2 : b - b₁ - 1 ≤ S₂.card := ih (wires 1) b₁ b hce₁ he₁ h1
                      omega
    have h := hreg_min c.program (c.outputs 0) 0 d hd le_rfl (RegInterval.full_of_pos hd ▸ hc.2)
    exact (by omega : d - 1 ≤ d - 0 - 1).trans (h.trans (Finset.card_filter_le _ _))

end StructureTheorems

end CslibFrontier.Circuits.Arithmetic.RegularSetMultilinear
