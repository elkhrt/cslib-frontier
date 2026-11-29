/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Counting.Holant.Tractable
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Affine Holant signatures and exact quadratic Gauss-sum evaluation

This module formalizes the class of **affine Boolean signatures** (`𝒜`) over any commutative ring
`K` equipped with an imaginary unit `i : K` satisfying `i ^ 2 = -1` (such as `ℂ` with `Complex.I`
or Gaussian integers `ℤ[i]`), together with a provably exact polynomial-time evaluation algorithm
for arbitrary affine Holant signature grids.

A Boolean signature `f : Signature Bool K k` is **affine** (`IsAffineSig i f`) if its support is
an `𝔽₂`-affine subspace cut out by linear parity equations (`AffineConstraint k`) and on its
support `f x = scale * i ^ Q(x)` for a `ZMod 4`-valued quadratic phase (`QuadPhase k`):
```
Q(x) = const + ∑ j, lin j * x_j + 2 * ∑_{j < k} quad j k * x_j * x_k   (mod 4).
```

## Main definitions

* `Cslib.Complexity.Holant.AffineConstraint`: an `𝔽₂`-linear parity equation over `Fin n → Bool`.
* `Cslib.Complexity.Holant.QuadPhase`: a `ZMod 4`-valued quadratic phase on `Fin n → Bool`.
* `Cslib.Complexity.Holant.affineEval`, `Cslib.Complexity.Holant.IsAffineSig`: affine signatures
  over a ring with `i ^ 2 = -1`.
* `Cslib.Complexity.Holant.evalAffineSum`: computable exact evaluator for constrained `ZMod 4`
  quadratic Gauss sums over `𝔽₂`, using `𝔽₂` Gaussian elimination and pair-decoupling elimination.

## Main results

* `Cslib.Complexity.Holant.isAffineSig_eqSig`, `Cslib.Complexity.Holant.isAffineSig_diseqSig`,
  `Cslib.Complexity.Holant.isAffineSig_evenParitySig`,
  `Cslib.Complexity.Holant.isAffineSig_oddParitySig`: canonical signatures belonging to `𝒜`.
* `Cslib.Complexity.Holant.IsAffineSig.mul`,
  `Cslib.Complexity.Holant.IsAffineSig.tensorAct_bitFlip`,
  `Cslib.Complexity.Holant.IsAffineSig.tensorAct_diagPowI`: algebraic and holographic closure
  properties of `𝒜`.
* `Cslib.Complexity.Holant.isAffineSig_complex_norm_eq`: every nonzero entry of a complex affine
  signature has the same modulus.
* `Cslib.Complexity.Holant.evalAffineSum_eq`: exact correctness of the computable evaluator
  `evalAffineSum` against the `2 ^ n`-term exponential sum.
* `Cslib.Complexity.Holant.evalAffineSum_eq_zero_or_pow`: **Quadratic Gauss Sum Value Theorem
  over `𝔽₂`** — every constrained `ZMod 4` quadratic Gauss sum is either `0` or
  `(1 + i) ^ d * i ^ c` for some `d ≤ 2 * n` and `c : ZMod 4`.
* `Cslib.Complexity.Holant.SignatureGrid.holant_affine_eq_evalAffineSum`: exact tractable
  evaluation of any Holant signature grid composed of affine signatures.
-/

@[expose] public section

namespace Cslib.Complexity.Holant

open Matrix Finset

/-! ### `ZMod 2`, `ZMod 4`, and `i`-power arithmetic -/

/-- Embed `Bool` into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def bitZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

/-- Project `ZMod 2` back to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def boolOfZMod2 (z : ZMod 2) : Bool := decide (z = 1)

/-- Embed `Bool` into `ZMod 4` (`false ↦ 0`, `true ↦ 1`). -/
def bitZMod4 (b : Bool) : ZMod 4 := if b then 1 else 0

/-- Raise `i : K` to an exponent `q : ZMod 4` via `i ^ q.val`. -/
def powI {K : Type*} [Ring K] (i : K) (q : ZMod 4) : K := i ^ q.val

@[simp]
theorem bitZMod2_false : bitZMod2 false = 0 := rfl

@[simp]
theorem bitZMod2_true : bitZMod2 true = 1 := rfl

@[simp]
theorem bitZMod4_false : bitZMod4 false = 0 := rfl

@[simp]
theorem bitZMod4_true : bitZMod4 true = 1 := rfl

theorem bitZMod2_boolOfZMod2 (z : ZMod 2) : bitZMod2 (boolOfZMod2 z) = z := by
  fin_cases z <;> rfl

theorem boolOfZMod2_bitZMod2 (b : Bool) : boolOfZMod2 (bitZMod2 b) = b := by
  cases b <;> rfl

theorem bitZMod2_injective : Function.Injective bitZMod2 := fun a b hab => by
  cases a <;> cases b <;> first | rfl | exact absurd hab (by decide)

theorem bitZMod2_xor (a b : Bool) : bitZMod2 (xor a b) = bitZMod2 a + bitZMod2 b := by
  cases a <;> cases b <;> decide

theorem bitZMod2_and (a b : Bool) : bitZMod2 (a && b) = bitZMod2 a * bitZMod2 b := by
  cases a <;> cases b <;> decide

theorem bitZMod4_xor (a b : Bool) :
    bitZMod4 (xor a b) = bitZMod4 a + bitZMod4 b + 2 * bitZMod4 a * bitZMod4 b := by
  cases a <;> cases b <;> decide

theorem bitZMod4_and (a b : Bool) : bitZMod4 (a && b) = bitZMod4 a * bitZMod4 b := by
  cases a <;> cases b <;> decide

theorem two_mul_bitZMod4_xor (a b : Bool) :
    2 * bitZMod4 (xor a b) = 2 * bitZMod4 a + 2 * bitZMod4 b := by
  cases a <;> cases b <;> decide

theorem bitZMod4_mul_self (a : Bool) : bitZMod4 a * bitZMod4 a = bitZMod4 a := by
  cases a <;> decide

theorem two_mul_zmod4_eq (q : ZMod 4) :
    2 * q = 2 * bitZMod4 (decide (q = 1 ∨ q = 3)) := by
  fin_cases q <;> rfl

theorem two_mul_bitZMod4_boolOfZMod2_add (a b : ZMod 2) :
    2 * bitZMod4 (boolOfZMod2 (a + b)) =
      2 * bitZMod4 (boolOfZMod2 a) + 2 * bitZMod4 (boolOfZMod2 b) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem zmod4_cases (q : ZMod 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
  rcases q with ⟨v, hv⟩
  have hv' : v < 4 := hv
  match v, hv' with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))
  | n + 4, h => omega

@[simp]
theorem powI_zero {K : Type*} [Ring K] (i : K) : powI i 0 = 1 := by
  simp [powI]

@[simp]
theorem powI_one {K : Type*} [Ring K] (i : K) : powI i 1 = i := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  rw [powI, h1, pow_one]

theorem powI_two {K : Type*} [Ring K] {i : K} (hi : i ^ 2 = -1) : powI i 2 = -1 := by
  have h2 : (2 : ZMod 4).val = 2 := rfl
  rw [powI, h2, hi]

theorem powI_three {K : Type*} [Ring K] {i : K} (hi : i ^ 2 = -1) : powI i 3 = -i := by
  have h3 : (3 : ZMod 4).val = 3 := rfl
  rw [powI, h3, pow_succ, hi, neg_one_mul]

theorem powI_add {K : Type*} [Ring K] {i : K} (hi : i ^ 2 = -1) (a b : ZMod 4) :
    powI i (a + b) = powI i a * powI i b := by
  have hi4 : i ^ 4 = 1 := by
    calc i ^ 4 = (i ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (-1) ^ 2 := by rw [hi]
      _ = 1 := neg_one_sq
  have hdiv : a.val + b.val = 4 * ((a.val + b.val) / 4) + (a + b).val := by
    rw [ZMod.val_add]
    exact (Nat.div_add_mod (a.val + b.val) 4).symm
  calc powI i (a + b) = 1 * i ^ (a + b).val := (one_mul _).symm
    _ = (i ^ 4) ^ ((a.val + b.val) / 4) * i ^ (a + b).val := by rw [hi4, one_pow]
    _ = i ^ (4 * ((a.val + b.val) / 4) + (a + b).val) := by rw [← pow_mul, ← pow_add]
    _ = i ^ (a.val + b.val) := by rw [← hdiv]
    _ = powI i a * powI i b := pow_add i a.val b.val

/-- Non-dependent `Fin.cons` specialized to `Bool` vectors. -/
abbrev bcons {n : ℕ} (b : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  Fin.cons (α := fun _ => Bool) b x

/-- Parity sum of a Boolean vector `f : Fin n → Bool`. -/
def xorVec {n : ℕ} (f : Fin n → Bool) : Bool :=
  boolOfZMod2 (∑ j : Fin n, bitZMod2 (f j))

theorem bitZMod2_xorVec {n : ℕ} (f : Fin n → Bool) :
    bitZMod2 (xorVec f) = ∑ j : Fin n, bitZMod2 (f j) :=
  bitZMod2_boolOfZMod2 _

theorem xorVec_zero (f : Fin 0 → Bool) : xorVec f = false := by
  simp [xorVec, boolOfZMod2]

theorem xorVec_succ {n : ℕ} (f : Fin (n + 1) → Bool) :
    xorVec f = xor (f 0) (xorVec (fun j : Fin n => f j.succ)) := by
  apply bitZMod2_injective
  rw [bitZMod2_xorVec, bitZMod2_xor, bitZMod2_xorVec, Fin.sum_univ_succ]

/-- Helper for upper-triangular sums over `Fin (m + 1)`. -/
private theorem sum_lt_succ {M : Type*} [AddCommMonoid M] {m : ℕ}
    (g : Fin (m + 1) → Fin (m + 1) → M) :
    (∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => j < k), g j k) =
      (∑ k : Fin m, g 0 k.succ) +
        ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j < k), g j.succ k.succ := by
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => by simp [Fin.succ_pos]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
    have hnot0 : ¬ j.succ < (0 : Fin (m + 1)) := not_lt.mpr (Fin.zero_le _)
    simp only [hnot0, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k _ => by simp [Fin.succ_lt_succ_iff]

/-- `2 * bitZMod4 (xorVec f) = 2 * ∑ j, bitZMod4 (f j)` in `ZMod 4`. -/
theorem two_mul_bitZMod4_xorVec {n : ℕ} (f : Fin n → Bool) :
    2 * bitZMod4 (xorVec f) = 2 * ∑ j : Fin n, bitZMod4 (f j) := by
  induction n with
  | zero => simp [xorVec_zero]
  | succ m ih =>
    rw [xorVec_succ, two_mul_bitZMod4_xor, ih, Fin.sum_univ_succ, mul_add]

/-- Exact expansion of `bitZMod4 (xorVec f)` into linear and upper-triangular quadratic terms in
`ZMod 4`. -/
theorem bitZMod4_xorVec {n : ℕ} (f : Fin n → Bool) :
    bitZMod4 (xorVec f) =
      (∑ j : Fin n, bitZMod4 (f j)) +
        2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (f j) * bitZMod4 (f k) := by
  induction n with
  | zero => simp [xorVec_zero]
  | succ m ih =>
    rw [xorVec_succ, bitZMod4_xor]
    have hmul : 2 * bitZMod4 (f 0) * bitZMod4 (xorVec fun j : Fin m => f j.succ) =
        2 * ∑ k : Fin m, bitZMod4 (f 0) * bitZMod4 (f k.succ) := by
      calc 2 * bitZMod4 (f 0) * bitZMod4 (xorVec fun j : Fin m => f j.succ)
          = bitZMod4 (f 0) * (2 * bitZMod4 (xorVec fun j : Fin m => f j.succ)) := by ring
        _ = bitZMod4 (f 0) * (2 * ∑ k : Fin m, bitZMod4 (f k.succ)) := by
            rw [two_mul_bitZMod4_xorVec]
        _ = 2 * (bitZMod4 (f 0) * ∑ k : Fin m, bitZMod4 (f k.succ)) := by ring
        _ = 2 * ∑ k : Fin m, bitZMod4 (f 0) * bitZMod4 (f k.succ) := by rw [Finset.mul_sum]
    rw [hmul, ih, Fin.sum_univ_succ, sum_lt_succ]
    ring

/-! ### `𝔽₂`-affine constraints and `ZMod 4` quadratic phases -/

/-- An `𝔽₂`-affine parity equation `∑ j, coeff j * x_j = rhs (mod 2)` on `Fin n → Bool`. -/
structure AffineConstraint (n : ℕ) where
  /-- Linear coefficients in `𝔽₂`. -/
  coeff : Fin n → Bool
  /-- Constant right-hand side bit. -/
  rhs : Bool
  deriving DecidableEq

namespace AffineConstraint

/-- Satisfaction of an `𝔽₂`-affine constraint by `x : Fin n → Bool`. -/
def Holds {n : ℕ} (e : AffineConstraint n) (x : Fin n → Bool) : Prop :=
  (∑ j : Fin n, bitZMod2 (e.coeff j) * bitZMod2 (x j)) = bitZMod2 e.rhs

instance decidableHolds {n : ℕ} (e : AffineConstraint n) (x : Fin n → Bool) :
    Decidable (e.Holds x) :=
  inferInstanceAs (Decidable ((∑ j : Fin n, bitZMod2 (e.coeff j) * bitZMod2 (x j)) =
    bitZMod2 e.rhs))

/-- Permute the coordinates of an `𝔽₂`-affine constraint by `π : Equiv.Perm (Fin n)`. -/
def permute {n : ℕ} (π : Equiv.Perm (Fin n)) (e : AffineConstraint n) : AffineConstraint n where
  coeff j := e.coeff (π j)
  rhs := e.rhs

theorem holds_permute {n : ℕ} (π : Equiv.Perm (Fin n)) (e : AffineConstraint n)
    (x : Fin n → Bool) :
    (e.permute π).Holds x ↔ e.Holds (x ∘ π.symm) := by
  simp only [Holds, permute, Function.comp_apply]
  rw [Fintype.sum_equiv π _ (fun k => bitZMod2 (e.coeff k) * bitZMod2 (x (π.symm k)))
    (fun j => by simp)]

/-- Substitute `x 0 = r ⊕ ∑ j, c j * x' j` into an `𝔽₂`-affine constraint on `Fin (n + 1)`. -/
def substZero {n : ℕ} (r : Bool) (c : Fin n → Bool) (e : AffineConstraint (n + 1)) :
    AffineConstraint n where
  coeff j := xor (e.coeff j.succ) (e.coeff 0 && c j)
  rhs := xor e.rhs (e.coeff 0 && r)

theorem holds_substZero {n : ℕ} (r : Bool) (c : Fin n → Bool) (e : AffineConstraint (n + 1))
    (x : Fin n → Bool) :
    (e.substZero r c).Holds x ↔
      e.Holds (bcons (xor r (xorVec fun j => c j && x j)) x) := by
  simp only [Holds, substZero, bcons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    bitZMod2_xor, bitZMod2_and, bitZMod2_xorVec, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]
  have hadd : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  constructor <;> intro h
  · have h' := congrArg (· + bitZMod2 (e.coeff 0) * bitZMod2 r) h
    linear_combination h' + (hadd (bitZMod2 (e.coeff 0) * bitZMod2 r))
  · have h' := congrArg (· + bitZMod2 (e.coeff 0) * bitZMod2 r) h
    linear_combination h' - (hadd (bitZMod2 (e.coeff 0) * bitZMod2 r))

/-- When `e.coeff 0 = true`, `e.Holds (bcons u x)` holds iff
`u = xor e.rhs (xorVec fun j => e.coeff j.succ && x j)`. -/
theorem holds_cons_iff_eq {n : ℕ} {e : AffineConstraint (n + 1)} (h0 : e.coeff 0 = true)
    (u : Bool) (x : Fin n → Bool) :
    e.Holds (bcons u x) ↔ u = xor e.rhs (xorVec fun j => e.coeff j.succ && x j) := by
  simp only [Holds, bcons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h0, bitZMod2_true,
    one_mul]
  rw [← bitZMod2_injective.eq_iff, bitZMod2_xor, bitZMod2_xorVec]
  simp only [bitZMod2_and]
  have hadd := CharTwo.add_self_eq_zero (∑ j : Fin n, bitZMod2 (e.coeff j.succ) * bitZMod2 (x j))
  constructor <;> intro h
  · linear_combination h - hadd
  · linear_combination h + hadd

end AffineConstraint

/-- A `ZMod 4`-valued quadratic phase
`Q(x) = const + ∑ lin j * x_j + 2 * ∑_{j < k} quad j k * x_j * x_k`. -/
structure QuadPhase (n : ℕ) where
  /-- Constant phase in `ZMod 4`. -/
  const : ZMod 4
  /-- Linear phase coefficients in `ZMod 4`. -/
  lin : Fin n → ZMod 4
  /-- Upper-triangular quadratic coupling bits (only entries with `j < k` are evaluated). -/
  quad : Fin n → Fin n → Bool

namespace QuadPhase

/-- The zero quadratic phase. -/
def zero (n : ℕ) : QuadPhase n where
  const := 0
  lin _ := 0
  quad _ _ := false

/-- Symmetrized off-diagonal quadratic coupling of `Q`. -/
def quadSym {n : ℕ} (Q : QuadPhase n) (j k : Fin n) : Bool :=
  if j < k then Q.quad j k else if k < j then Q.quad k j else false

theorem quadSym_comm {n : ℕ} (Q : QuadPhase n) (j k : Fin n) :
    Q.quadSym j k = Q.quadSym k j := by
  simp only [quadSym]
  rcases lt_trichotomy j k with h | rfl | h
  · simp [h, not_lt.mpr (le_of_lt h)]
  · simp
  · simp [h, not_lt.mpr (le_of_lt h)]

theorem quadSym_of_lt {n : ℕ} (Q : QuadPhase n) {j k : Fin n} (h : j < k) :
    Q.quadSym j k = Q.quad j k := by
  simp [quadSym, h]

/-- Evaluate a `ZMod 4` quadratic phase on `x : Fin n → Bool`. -/
def eval {n : ℕ} (Q : QuadPhase n) (x : Fin n → Bool) : ZMod 4 :=
  Q.const + (∑ j : Fin n, Q.lin j * bitZMod4 (x j)) +
    2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
      bitZMod4 (Q.quad j k) * bitZMod4 (x j) * bitZMod4 (x k)

@[simp]
theorem eval_zero {n : ℕ} (x : Fin n → Bool) : (QuadPhase.zero n).eval x = 0 := by
  simp [eval, zero]

/-- Pointwise sum of two `ZMod 4` quadratic phases. -/
def add {n : ℕ} (Q₁ Q₂ : QuadPhase n) : QuadPhase n where
  const := Q₁.const + Q₂.const
  lin j := Q₁.lin j + Q₂.lin j
  quad j k := xor (Q₁.quad j k) (Q₂.quad j k)

theorem eval_add {n : ℕ} (Q₁ Q₂ : QuadPhase n) (x : Fin n → Bool) :
    (Q₁.add Q₂).eval x = Q₁.eval x + Q₂.eval x := by
  simp only [eval, add, add_mul, Finset.sum_add_distrib]
  have hq :
      2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (xor (Q₁.quad j k) (Q₂.quad j k)) * bitZMod4 (x j) * bitZMod4 (x k)) =
        2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (Q₁.quad j k) * bitZMod4 (x j) * bitZMod4 (x k)) +
        2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (Q₂.quad j k) * bitZMod4 (x j) * bitZMod4 (x k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h2 := two_mul_bitZMod4_xor (Q₁.quad j k) (Q₂.quad j k)
    linear_combination (bitZMod4 (x j) * bitZMod4 (x k)) * h2
  rw [hq]
  ring

/-- Permute the coordinates of a `ZMod 4` quadratic phase by `π : Equiv.Perm (Fin n)`. -/
def permute {n : ℕ} (π : Equiv.Perm (Fin n)) (Q : QuadPhase n) : QuadPhase n where
  const := Q.const
  lin j := Q.lin (π j)
  quad j k := Q.quadSym (π j) (π k)

theorem eval_permute {n : ℕ} (π : Equiv.Perm (Fin n)) (Q : QuadPhase n) (x : Fin n → Bool) :
    (Q.permute π).eval x = Q.eval (x ∘ π.symm) := by
  simp only [eval, permute, Function.comp_apply]
  have hlin : (∑ j : Fin n, Q.lin (π j) * bitZMod4 (x j)) =
      ∑ k : Fin n, Q.lin k * bitZMod4 (x (π.symm k)) :=
    Fintype.sum_equiv π _ _ fun j => by simp
  rw [hlin]
  congr 2
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hpairSum : ∀ (g : Fin n → Fin n → ZMod 4),
      (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), g j k) =
        ∑ p ∈ S, g p.1 p.2 := fun g => by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_filter]
  rw [hpairSum, hpairSum]
  let fwd : Fin n × Fin n → Fin n × Fin n := fun p =>
    if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1)
  let bwd : Fin n × Fin n → Fin n × Fin n := fun q =>
    if π.symm q.1 < π.symm q.2 then (π.symm q.1, π.symm q.2) else (π.symm q.2, π.symm q.1)
  refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : π p.1 ≠ π p.2 := π.injective.ne (ne_of_lt hlt)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [fwd]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  · intro q hq
    have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hne : π.symm q.1 ≠ π.symm q.2 := π.symm.injective.ne (ne_of_lt hlt)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [bwd]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    dsimp only [fwd, bwd]
    split_ifs with h₁ h₂ h₂
    · simp
    · simp only [Equiv.symm_apply_apply] at h₂; exact (h₂ hlt).elim
    · simp only [Equiv.symm_apply_apply] at h₂; exact (lt_asymm hlt h₂).elim
    · simp
  · intro q hq
    have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    dsimp only [fwd, bwd]
    split_ifs with h₁ h₂ h₂
    · simp
    · simp only [Equiv.apply_symm_apply] at h₂; exact (h₂ hlt).elim
    · simp only [Equiv.apply_symm_apply] at h₂; exact (lt_asymm hlt h₂).elim
    · simp
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : π p.1 ≠ π p.2 := π.injective.ne (ne_of_lt hlt)
    dsimp only [fwd]
    split_ifs with h
    · rw [Q.quadSym_of_lt h]
      simp
    · have hgt : π p.2 < π p.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
      rw [Q.quadSym_comm, Q.quadSym_of_lt hgt]
      simp only [Equiv.symm_apply_apply]
      ring

/-- Substitute `x 0 = r ⊕ ∑ j, c j * x' j` into a `ZMod 4` quadratic phase on `Fin (n + 1)`. -/
def substZero {n : ℕ} (r : Bool) (c : Fin n → Bool) (Q : QuadPhase (n + 1)) : QuadPhase n where
  const := Q.const + Q.lin 0 * bitZMod4 r
  lin j :=
    Q.lin j.succ +
      bitZMod4 (c j) * Q.lin 0 * (1 + 2 * bitZMod4 r) +
      2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 r +
      2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (c j)
  quad j k :=
    xor (xor (Q.quad j.succ k.succ) (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3) && c j && c k))
      (xor (Q.quad 0 j.succ && c k) (Q.quad 0 k.succ && c j))

/-- **Exact algebraic correctness of `QuadPhase.substZero`**: substituting an `𝔽₂`-affine
expression for coordinate `0` yields an equivalent `ZMod 4` quadratic phase on `Fin n`. -/
theorem eval_substZero {n : ℕ} (r : Bool) (c : Fin n → Bool) (Q : QuadPhase (n + 1))
    (x : Fin n → Bool) :
    (Q.substZero r c).eval x = Q.eval (bcons (xor r (xorVec fun j => c j && x j)) x) := by
  let t : Bool := xorVec fun j => c j && x j
  let y0 : Bool := xor r t
  have hQsplit :
      Q.eval (bcons y0 x) =
        Q.const + Q.lin 0 * bitZMod4 y0 + (∑ j : Fin n, Q.lin j.succ * bitZMod4 (x j)) +
          2 * (∑ j : Fin n, bitZMod4 (Q.quad 0 j.succ) * bitZMod4 y0 * bitZMod4 (x j)) +
          2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            bitZMod4 (Q.quad j.succ k.succ) * bitZMod4 (x j) * bitZMod4 (x k)) := by
    simp only [eval]
    rw [sum_lt_succ]
    simp only [bcons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  have hlin0 :
      Q.lin 0 * bitZMod4 y0 =
        Q.lin 0 * bitZMod4 r +
          (∑ j : Fin n, bitZMod4 (c j) * Q.lin 0 * (1 + 2 * bitZMod4 r) * bitZMod4 (x j)) +
          2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            bitZMod4 (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3) && c j && c k) *
              bitZMod4 (x j) * bitZMod4 (x k) := by
    have hy0 : bitZMod4 y0 = bitZMod4 r + (1 + 2 * bitZMod4 r) * bitZMod4 t := by
      simp only [y0, bitZMod4_xor]; ring
    have ht : bitZMod4 t =
        (∑ j : Fin n, bitZMod4 (c j) * bitZMod4 (x j)) +
          2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            bitZMod4 (c j) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k) := by
      have h := bitZMod4_xorVec (fun j => c j && x j)
      simp only [bitZMod4_and] at h
      simpa only [t] using h.trans (by
        congr 2
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring)
    have h2r : (1 + 2 * bitZMod4 r) * (2 : ZMod 4) = 2 := by cases r <;> decide
    have hfactor : Q.lin 0 * (1 + 2 * bitZMod4 r) * 2 =
        2 * bitZMod4 (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3)) := by
      rw [mul_assoc, h2r, mul_comm, two_mul_zmod4_eq]
    rw [hy0, ht]
    have h1 : Q.lin 0 * (1 + 2 * bitZMod4 r) * (∑ j : Fin n, bitZMod4 (c j) * bitZMod4 (x j)) =
        ∑ j : Fin n, bitZMod4 (c j) * Q.lin 0 * (1 + 2 * bitZMod4 r) * bitZMod4 (x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h2 : Q.lin 0 * (1 + 2 * bitZMod4 r) *
          (2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            bitZMod4 (c j) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k)) =
        2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3) && c j && c k) *
            bitZMod4 (x j) * bitZMod4 (x k) := by
      calc Q.lin 0 * (1 + 2 * bitZMod4 r) *
              (2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
                bitZMod4 (c j) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k))
          = (Q.lin 0 * (1 + 2 * bitZMod4 r) * 2) *
              ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
                bitZMod4 (c j) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k) := by ring
        _ = 2 * (bitZMod4 (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3)) *
              ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
                bitZMod4 (c j) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k)) := by
            rw [hfactor]; ring
        _ = _ := by
            congr 1
            simp only [Finset.mul_sum, bitZMod4_and]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    linear_combination h1 + h2
  have hcross :
      2 * (∑ j : Fin n, bitZMod4 (Q.quad 0 j.succ) * bitZMod4 y0 * bitZMod4 (x j)) =
        (∑ j : Fin n, 2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 r * bitZMod4 (x j)) +
        (∑ j : Fin n, 2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (c j) * bitZMod4 (x j)) +
        2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (xor (Q.quad 0 j.succ && c k) (Q.quad 0 k.succ && c j)) *
            bitZMod4 (x j) * bitZMod4 (x k) := by
    have h2y0 : 2 * bitZMod4 y0 =
        2 * bitZMod4 r + 2 * ∑ k : Fin n, bitZMod4 (c k) * bitZMod4 (x k) := by
      simp only [y0, t, two_mul_bitZMod4_xor, two_mul_bitZMod4_xorVec, bitZMod4_and]
    have h1 :
        2 * (∑ j : Fin n, bitZMod4 (Q.quad 0 j.succ) * bitZMod4 y0 * bitZMod4 (x j)) =
          (∑ j : Fin n, 2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 r * bitZMod4 (x j)) +
          2 * ∑ j : Fin n, ∑ k : Fin n,
            bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc 2 * (bitZMod4 (Q.quad 0 j.succ) * bitZMod4 y0 * bitZMod4 (x j))
          = bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (x j) * (2 * bitZMod4 y0) := by ring
        _ = bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (x j) *
              (2 * bitZMod4 r + 2 * ∑ k : Fin n, bitZMod4 (c k) * bitZMod4 (x k)) := by rw [h2y0]
        _ = 2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 r * bitZMod4 (x j) +
              2 * ∑ k : Fin n,
                bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k) := by
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
    let f : Fin n → Fin n → ZMod 4 := fun j k =>
      bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (c k) * bitZMod4 (x j) * bitZMod4 (x k)
    have htri : ∀ j : Fin n,
        (∑ k : Fin n, f j k) =
          f j j +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), f j k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), f j k) := by
      intro j
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun k : Fin n => j = k)]
      have hdiag : (∑ k ∈ Finset.univ.filter (fun k : Fin n => j = k), f j k) = f j j := by
        rw [Finset.sum_filter, Finset.sum_ite_eq Finset.univ j (f j)]
        simp
      rw [hdiag]
      have hne : (Finset.univ.filter (fun k : Fin n => ¬ j = k)) =
          (Finset.univ.filter (fun k : Fin n => j < k)) ∪
          (Finset.univ.filter (fun k : Fin n => k < j)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun h => lt_or_gt_of_ne h, fun h => h.elim ne_of_lt ne_of_gt⟩
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => j < k))
          (Finset.univ.filter (fun k : Fin n => k < j)) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 h2
        exact lt_asymm h1 h2
      rw [hne, Finset.sum_union hdisj, add_assoc]
    have hswap :
        (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), f j k) =
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), f k j := by
      simp only [Finset.sum_filter]
      exact Finset.sum_comm
    have hsplit :
        2 * (∑ j : Fin n, ∑ k : Fin n, f j k) =
          (∑ j : Fin n, 2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (c j) * bitZMod4 (x j)) +
          2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            bitZMod4 (xor (Q.quad 0 j.succ && c k) (Q.quad 0 k.succ && c j)) *
              bitZMod4 (x j) * bitZMod4 (x k) := by
      have htot : (∑ j : Fin n, ∑ k : Fin n, f j k) =
          (∑ j : Fin n, f j j) +
            ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), (f j k + f k j) := by
        simp_rw [htri]
        simp only [Finset.sum_add_distrib, hswap]
        rw [add_assoc]
      rw [htot, mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f]
        linear_combination (2 * bitZMod4 (Q.quad 0 j.succ) * bitZMod4 (c j)) *
          bitZMod4_mul_self (x j)
      · simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        dsimp only [f]
        have h2 := two_mul_bitZMod4_xor (Q.quad 0 j.succ && c k) (Q.quad 0 k.succ && c j)
        simp only [bitZMod4_and] at h2
        linear_combination -(bitZMod4 (x j) * bitZMod4 (x k)) * h2
    rw [h1, hsplit, add_assoc]
  rw [hQsplit, hlin0, hcross]
  simp only [eval, substZero, add_mul, Finset.sum_add_distrib]
  have hqcomb :
      2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (xor (xor (Q.quad j.succ k.succ)
              (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3) && c j && c k))
            (xor (Q.quad 0 j.succ && c k) (Q.quad 0 k.succ && c j))) *
            bitZMod4 (x j) * bitZMod4 (x k)) =
        2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (Q.quad j.succ k.succ) * bitZMod4 (x j) * bitZMod4 (x k)) +
        2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3) && c j && c k) *
            bitZMod4 (x j) * bitZMod4 (x k)) +
        2 * (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          bitZMod4 (xor (Q.quad 0 j.succ && c k) (Q.quad 0 k.succ && c j)) *
            bitZMod4 (x j) * bitZMod4 (x k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have h1 := two_mul_bitZMod4_xor
      (xor (Q.quad j.succ k.succ) (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3) && c j && c k))
      (xor (Q.quad 0 j.succ && c k) (Q.quad 0 k.succ && c j))
    have h2 := two_mul_bitZMod4_xor (Q.quad j.succ k.succ)
      (decide (Q.lin 0 = 1 ∨ Q.lin 0 = 3) && c j && c k)
    linear_combination (bitZMod4 (x j) * bitZMod4 (x k)) * (h1 + h2)
  rw [hqcomb]
  ring

/-- Drop coordinate `0` from `Q : QuadPhase (n + 1)` by pinning `x 0 = false`. -/
def restrictZero {n : ℕ} (Q : QuadPhase (n + 1)) : QuadPhase n where
  const := Q.const
  lin j := Q.lin j.succ
  quad j k := Q.quad j.succ k.succ

theorem eval_restrictZero {n : ℕ} (Q : QuadPhase (n + 1)) (x : Fin n → Bool) :
    Q.restrictZero.eval x = Q.eval (bcons false x) := by
  have h := Q.eval_substZero false (fun _ => false) x
  have hz : xor false (xorVec fun j : Fin n => false && x j) = false := by
    simp [xorVec, boolOfZMod2]
  rw [hz] at h
  rw [← h]
  simp [eval, restrictZero, substZero]

/-- Prepend a decoupled coordinate `0` with linear coefficient `a` to `Q : QuadPhase n`. -/
def consLin {n : ℕ} (a : ZMod 4) (Q : QuadPhase n) : QuadPhase (n + 1) where
  const := Q.const
  lin := Fin.cons a Q.lin
  quad j k :=
    Fin.cases (motive := fun _ => Bool) false
      (fun j' => Fin.cases (motive := fun _ => Bool) false (fun k' => Q.quad j' k') k) j

theorem eval_consLin {n : ℕ} (a : ZMod 4) (Q : QuadPhase n) (u : Bool) (x : Fin n → Bool) :
    (Q.consLin a).eval (bcons u x) = Q.eval x + a * bitZMod4 u := by
  simp only [eval]
  rw [sum_lt_succ]
  simp only [consLin, bcons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero,
    Fin.cases_succ, bitZMod4_false, zero_mul, Finset.sum_const_zero, zero_add]
  ring

end QuadPhase

/-! ### Affine signatures (`𝒜`) and closure properties -/

/-- Evaluation of an affine signature representation `(scale, eqs, Q)` over a ring `K` with
imaginary unit `i`. -/
def affineEval {K : Type*} [Ring K] {k : ℕ} (i scale : K) (eqs : List (AffineConstraint k))
    (Q : QuadPhase k) (x : Fin k → Bool) : K :=
  if ∀ e ∈ eqs, e.Holds x then scale * powI i (Q.eval x) else 0

/-- A Boolean signature `f : Signature Bool K k` is **affine** (`𝒜`, relative to `i : K`) if it
is supported on an `𝔽₂`-affine subspace and evaluates to `scale * i ^ Q(x)` for a `ZMod 4`
quadratic phase `Q`. -/
def IsAffineSig {K : Type*} [Ring K] {k : ℕ} (i : K) (f : Signature Bool K k) : Prop :=
  ∃ (scale : K) (eqs : List (AffineConstraint k)) (Q : QuadPhase k),
    ∀ x, f x = affineEval i scale eqs Q x

/-- The zero signature is affine. -/
theorem isAffineSig_zero {K : Type*} [Ring K] (i : K) (k : ℕ) :
    IsAffineSig i (fun _ : Fin k → Bool => (0 : K)) :=
  ⟨0, [], QuadPhase.zero k, fun _ => by simp [affineEval]⟩

/-- Helper evaluating a two-variable parity sum `bitZMod2 (x 0) + bitZMod2 (x j)`. -/
private theorem sum_pair_coeff {n : ℕ} {j : Fin (n + 1)} (hj : j ≠ 0) (x : Fin (n + 1) → Bool) :
    (∑ t : Fin (n + 1), bitZMod2 (decide (t = 0) ^^ decide (t = j)) * bitZMod2 (x t)) =
      bitZMod2 (x 0) + bitZMod2 (x j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
  have h0 : (decide ((0 : Fin (n + 1)) = 0) ^^ decide ((0 : Fin (n + 1)) = j)) = true := by
    simp [Ne.symm hj]
  rw [h0, bitZMod2_true, one_mul]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro t ht htj
    have ht0 : t ≠ 0 := Finset.ne_of_mem_erase ht
    simp [ht0, htj]
  · intro hmem
    exact (hmem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).elim

/-- Every equality signature `=_k` is affine. -/
theorem isAffineSig_eqSig {K : Type*} [Ring K] (i : K) (k : ℕ) :
    IsAffineSig i (eqSig (D := Bool) (K := K) k) := by
  cases k with
  | zero =>
    refine ⟨1, [], QuadPhase.zero 0, fun x => ?_⟩
    simp [eqSig, affineEval]
  | succ n =>
    refine ⟨1, List.ofFn (fun j : Fin (n + 1) =>
      ⟨fun t => decide (t = 0) ^^ decide (t = j), false⟩), QuadPhase.zero (n + 1), fun x => ?_⟩
    simp only [eqSig, affineEval, QuadPhase.eval_zero, powI_zero, mul_one]
    refine if_congr ⟨fun h e he => ?_, fun h a b => ?_⟩ rfl rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
      simp only [AffineConstraint.Holds, bitZMod2_false]
      by_cases hj : j = 0
      · subst hj; simp
      · rw [sum_pair_coeff hj x, h 0 j]
        exact CharTwo.add_self_eq_zero _
    · have hpair : ∀ j : Fin (n + 1), x 0 = x j := by
        intro j
        by_cases hj : j = 0
        · rw [hj]
        · have heq := h ⟨fun t => decide (t = 0) ^^ decide (t = j), false⟩
            (List.mem_ofFn.mpr ⟨j, rfl⟩)
          simp only [AffineConstraint.Holds, bitZMod2_false] at heq
          rw [sum_pair_coeff hj x] at heq
          cases h0 : x 0 <;> cases hxj : x j <;> simp_all
      exact (hpair a).symm.trans (hpair b)

/-- Binary disequality `≠_2` is affine. -/
theorem isAffineSig_diseqSig {K : Type*} [Ring K] (i : K) :
    IsAffineSig i (diseqSig (K := K)) := by
  refine ⟨1, [⟨fun _ => true, true⟩], QuadPhase.zero 2, fun x => ?_⟩
  simp only [diseqSig, affineEval, List.mem_singleton, forall_eq, AffineConstraint.Holds,
    bitZMod2_true, one_mul, Fin.sum_univ_two, QuadPhase.eval_zero, powI_zero, mul_one]
  refine if_congr ?_ rfl rfl
  cases x 0 <;> cases x 1 <;> decide

/-- Even parity `EVEN_k` is affine for every arity `k`. -/
theorem isAffineSig_evenParitySig {K : Type*} [Ring K] (i : K) (k : ℕ) :
    IsAffineSig i (evenParitySig (K := K) k) := by
  refine ⟨1, [⟨fun _ => true, false⟩], QuadPhase.zero k, fun x => ?_⟩
  simp only [evenParitySig, affineEval, List.mem_singleton, forall_eq, AffineConstraint.Holds,
    bitZMod2_true, one_mul, bitZMod2_false, QuadPhase.eval_zero, powI_zero, mul_one]
  have hsum : (∑ j : Fin k, bitZMod2 (x j)) = (hammingWeight x : ZMod 2) := by
    simp only [hammingWeight, bitZMod2, Finset.sum_boole]
  rw [hsum]
  refine if_congr ?_ rfl rfl
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Odd parity `ODD_k` is affine for every arity `k`. -/
theorem isAffineSig_oddParitySig {K : Type*} [Ring K] (i : K) (k : ℕ) :
    IsAffineSig i (oddParitySig (K := K) k) := by
  refine ⟨1, [⟨fun _ => true, true⟩], QuadPhase.zero k, fun x => ?_⟩
  simp only [oddParitySig, affineEval, List.mem_singleton, forall_eq, AffineConstraint.Holds,
    bitZMod2_true, one_mul, QuadPhase.eval_zero, powI_zero, mul_one]
  have hsum : (∑ j : Fin k, bitZMod2 (x j)) = (hammingWeight x : ZMod 2) := by
    simp only [hammingWeight, bitZMod2, Finset.sum_boole]
  rw [hsum]
  refine if_congr ?_ rfl rfl
  rw [Nat.odd_iff]
  constructor
  · intro h
    rw [← ZMod.natCast_mod, h]
    rfl
  · intro h
    have hval : (hammingWeight x : ZMod 2).val = 1 := by rw [h]; rfl
    simpa [ZMod.val_natCast] using hval

/-- Any unary signature `[c, c * i ^ a]` is affine. -/
theorem isAffineSig_unary_powI {K : Type*} [Ring K] (i c : K) (a : ZMod 4) :
    IsAffineSig i (unarySig c (c * powI i a)) := by
  refine ⟨c, [], ⟨0, fun _ => a, fun _ _ => false⟩, fun x => ?_⟩
  simp only [unarySig, affineEval, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte,
    QuadPhase.eval, Fin.sum_univ_one]
  cases x 0 <;> simp

/-- Affine signatures are closed under scalar multiplication. -/
theorem IsAffineSig.smul {K : Type*} [CommRing K] {i : K} {k : ℕ} {f : Signature Bool K k}
    (hf : IsAffineSig i f) (a : K) : IsAffineSig i (fun x => a * f x) := by
  obtain ⟨s, eqs, Q, h⟩ := hf
  refine ⟨a * s, eqs, Q, fun x => ?_⟩
  dsimp only
  rw [h x]
  simp only [affineEval]
  split_ifs <;> ring

/-- Affine signatures are closed under pointwise multiplication (when `i ^ 2 = -1`). -/
theorem IsAffineSig.mul {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1) {k : ℕ}
    {f g : Signature Bool K k} (hf : IsAffineSig i f) (hg : IsAffineSig i g) :
    IsAffineSig i (fun x => f x * g x) := by
  obtain ⟨s₁, eqs₁, Q₁, h₁⟩ := hf
  obtain ⟨s₂, eqs₂, Q₂, h₂⟩ := hg
  refine ⟨s₁ * s₂, eqs₁ ++ eqs₂, Q₁.add Q₂, fun x => ?_⟩
  dsimp only
  rw [h₁ x, h₂ x]
  simp only [affineEval, QuadPhase.eval_add, powI_add hi]
  by_cases hp : ∀ e ∈ eqs₁, e.Holds x
  · by_cases hq : ∀ e ∈ eqs₂, e.Holds x
    · have hpq : ∀ e ∈ eqs₁ ++ eqs₂, e.Holds x := fun e he =>
        (List.mem_append.mp he).elim (hp e) (hq e)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hq),
        ite_eq_left_of_eq_true _ _ (eq_true hpq)]
      ring
    · have hpq : ¬ ∀ e ∈ eqs₁ ++ eqs₂, e.Holds x := fun h =>
        hq fun e he => h e (List.mem_append.mpr (Or.inr he))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hpq),
        mul_zero]
  · have hpq : ¬ ∀ e ∈ eqs₁ ++ eqs₂, e.Holds x := fun h =>
      hp fun e he => h e (List.mem_append.mpr (Or.inl he))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hpq),
      zero_mul]

/-- Affine signatures are closed under diagonal phase transformations `diag(1, i ^ a)`. -/
theorem IsAffineSig.tensorAct_diagPowI {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1) {k : ℕ}
    {f : Signature Bool K k} (hf : IsAffineSig i f) (a : ZMod 4) :
    IsAffineSig i (Holant.tensorAct (Matrix.diagonal fun b => if b then powI i a else 1) f) := by
  rw [Holant.tensorAct_diagonal]
  have hdiag : IsAffineSig i (fun x : Fin k → Bool =>
      ∏ j : Fin k, if x j then powI i a else 1) := by
    refine ⟨1, [], ⟨0, fun _ => a, fun _ _ => false⟩, fun x => ?_⟩
    simp only [affineEval, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte, one_mul,
      QuadPhase.eval, zero_add, bitZMod4_false, zero_mul, Finset.sum_const_zero, mul_zero,
      add_zero]
    have hpow : ∀ (s : Finset (Fin k)),
        powI i (∑ j ∈ s, a * bitZMod4 (x j)) = ∏ j ∈ s, if x j then powI i a else 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        rw [Finset.sum_cons, powI_add hi, ih, Finset.prod_cons]
        congr 1
        cases x j <;> simp
    exact (hpow Finset.univ).symm
  exact hdiag.mul hi hf

/-- Affine signatures are closed under the bit-flip holographic transformation `X`. -/
theorem IsAffineSig.tensorAct_bitFlip {K : Type*} [CommRing K] {i : K} {k : ℕ}
    {f : Signature Bool K k} (hf : IsAffineSig i f) :
    IsAffineSig i (Holant.tensorAct bitFlipMatrix f) := by
  rw [Holant.tensorAct_bitFlip]
  obtain ⟨s, eqs, Q, h⟩ := hf
  let eqs' : List (AffineConstraint k) := eqs.map fun e =>
    ⟨e.coeff, xor e.rhs (boolOfZMod2 (∑ j : Fin k, bitZMod2 (e.coeff j)))⟩
  let Q' : QuadPhase k :=
    { const :=
        Q.const + (∑ j : Fin k, Q.lin j) +
          2 * ∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
            bitZMod4 (Q.quad j t)
      lin := fun j =>
        -Q.lin j + 2 * ∑ t : Fin k, bitZMod4 (Q.quadSym j t)
      quad := Q.quad }
  refine ⟨s, eqs', Q', fun x => ?_⟩
  dsimp only
  rw [h (fun j => !x j)]
  simp only [affineEval]
  have heqs : (∀ e ∈ eqs, e.Holds (fun j => !x j)) ↔ (∀ e ∈ eqs', e.Holds x) := by
    simp only [eqs', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun e _ => ?_
    simp only [AffineConstraint.Holds, bitZMod2_xor, bitZMod2_boolOfZMod2]
    have hnot :
        (∑ j : Fin k, bitZMod2 (e.coeff j) * bitZMod2 (!x j)) =
          (∑ j : Fin k, bitZMod2 (e.coeff j)) +
            ∑ j : Fin k, bitZMod2 (e.coeff j) * bitZMod2 (x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases e.coeff j <;> cases x j <;> decide
    rw [hnot]
    have hadd := CharTwo.add_self_eq_zero (∑ j : Fin k, bitZMod2 (e.coeff j))
    constructor <;> intro heq
    · linear_combination heq - hadd
    · linear_combination heq + hadd
  have hQ : Q.eval (fun j => !x j) = Q'.eval x := by
    have hnb : ∀ b : Bool, bitZMod4 (!b) = 1 - bitZMod4 b := fun b => by cases b <;> decide
    simp only [QuadPhase.eval, Q', hnb]
    have hlin : (∑ j : Fin k, Q.lin j * (1 - bitZMod4 (x j))) =
        (∑ j : Fin k, Q.lin j) + ∑ j : Fin k, (-Q.lin j) * bitZMod4 (x j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmid :
        (∑ j : Fin k, (2 * ∑ t : Fin k, bitZMod4 (Q.quadSym j t)) * bitZMod4 (x j)) =
          2 * ∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
            bitZMod4 (Q.quad j t) * (bitZMod4 (x j) + bitZMod4 (x t)) := by
      have hsplit : ∀ j : Fin k,
          (∑ t : Fin k, bitZMod4 (Q.quadSym j t)) =
            (∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t), bitZMod4 (Q.quad j t)) +
            (∑ t ∈ Finset.univ.filter (fun t : Fin k => t < j), bitZMod4 (Q.quad t j)) := by
        intro j
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t : Fin k => j < t)]
        congr 1
        · refine Finset.sum_congr rfl fun t ht => by
            rw [Q.quadSym_of_lt (Finset.mem_filter.mp ht).2]
        · rw [← Finset.sum_filter_add_sum_filter_not
            (s := Finset.univ.filter (fun t : Fin k => ¬ j < t)) (p := fun t : Fin k => t < j)]
          have h1 : (Finset.univ.filter (fun t : Fin k => ¬ j < t)).filter (fun t => t < j) =
              Finset.univ.filter (fun t : Fin k => t < j) := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => h.2, fun h => ⟨not_lt.mpr (le_of_lt h), h⟩⟩
          have h2 :
              (∑ t ∈ (Finset.univ.filter (fun t : Fin k => ¬ j < t)).filter (fun t => ¬ t < j),
                bitZMod4 (Q.quadSym j t)) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            have hnot1 : ¬ j < t := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
            have hnot2 : ¬ t < j := (Finset.mem_filter.mp ht).2
            simp [QuadPhase.quadSym, hnot1, hnot2]
          rw [h1, h2, add_zero]
          refine Finset.sum_congr rfl fun t ht => by
            rw [Q.quadSym_comm, Q.quadSym_of_lt (Finset.mem_filter.mp ht).2]
      simp_rw [hsplit]
      have hleft :
          (∑ j : Fin k, (2 * ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
              bitZMod4 (Q.quad j t)) * bitZMod4 (x j)) =
            2 * ∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
              bitZMod4 (Q.quad j t) * bitZMod4 (x j) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
      have hright :
          (∑ j : Fin k, (2 * ∑ t ∈ Finset.univ.filter (fun t : Fin k => t < j),
              bitZMod4 (Q.quad t j)) * bitZMod4 (x j)) =
            2 * ∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
              bitZMod4 (Q.quad j t) * bitZMod4 (x t) := by
        simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      simp_rw [mul_add, add_mul]
      rw [Finset.sum_add_distrib, hleft, hright, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
    have hquad :
        2 * (∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
            bitZMod4 (Q.quad j t) * (1 - bitZMod4 (x j)) * (1 - bitZMod4 (x t))) =
          2 * (∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
            bitZMod4 (Q.quad j t)) +
          2 * (∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
            bitZMod4 (Q.quad j t) * (bitZMod4 (x j) + bitZMod4 (x t))) +
          2 * (∑ j : Fin k, ∑ t ∈ Finset.univ.filter (fun t : Fin k => j < t),
            bitZMod4 (Q.quad j t) * bitZMod4 (x j) * bitZMod4 (x t)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
      have hfour : (4 : ZMod 4) = 0 := rfl
      linear_combination -(bitZMod4 (Q.quad j t) * (bitZMod4 (x j) + bitZMod4 (x t))) * hfour
    rw [hlin, hquad]
    simp only [add_mul, Finset.sum_add_distrib, hmid]
    ring
  rw [hQ]
  exact if_congr heqs rfl rfl

/-- Over `ℂ`, all nonzero entries of an affine signature have the same modulus. -/
theorem isAffineSig_complex_norm_eq {k : ℕ} {f : Signature Bool ℂ k}
    (hf : IsAffineSig Complex.I f) {x y : Fin k → Bool} (hx : f x ≠ 0) (hy : f y ≠ 0) :
    ‖f x‖ = ‖f y‖ := by
  obtain ⟨scale, eqs, Q, h⟩ := hf
  rw [h x] at hx ⊢
  rw [h y] at hy ⊢
  simp only [affineEval] at hx hy ⊢
  split_ifs at hx hy ⊢ with h1 h2
  · simp only [powI, Complex.norm_mul, Complex.norm_pow, Complex.norm_I, one_pow, mul_one]
  · exact (hy rfl).elim
  · exact (hx rfl).elim
  · exact (hx rfl).elim

/-! ### Exact computable Gauss-sum evaluation and value structure theorem -/

/-- Exact 4-term Gauss sum for an odd-odd coupled pair `(u, v)`. -/
private theorem sum_odd_odd_pair {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1)
    (t₁ t₂ : Bool) :
    (∑ u : Bool, ∑ v : Bool,
        powI i ((1 + 2 * bitZMod4 t₁) * bitZMod4 u +
          (1 + 2 * bitZMod4 t₂) * bitZMod4 v + 2 * bitZMod4 u * bitZMod4 v)) =
      if t₁ = t₂ then 2 * (1 + i) * powI i (3 * bitZMod4 t₁) else 0 := by
  have h1 : powI i 1 = i := powI_one i
  have h2 : powI i 2 = -1 := powI_two hi
  have h3 : powI i 3 = -i := powI_three hi
  have hexp : ∀ a b : ZMod 4,
      (∑ u : Bool, ∑ v : Bool,
        powI i (a * bitZMod4 u + b * bitZMod4 v + 2 * bitZMod4 u * bitZMod4 v)) =
      powI i (a + b + 2) + powI i a + powI i b + 1 := fun a b => by
    simp only [Fintype.sum_bool, bitZMod4_true, bitZMod4_false, mul_one, mul_zero, add_zero,
      zero_add, powI_zero]
    ring
  rw [hexp]
  cases t₁ <;> cases t₂
  · change powI i 0 + powI i 1 + powI i 1 + 1 = if true = true then 2 * (1 + i) * powI i 0 else 0
    simp only [↓reduceIte, powI_zero, h1]
    ring
  · change powI i 2 + powI i 1 + powI i 3 + 1 = if false = true then _ else 0
    simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3]
    ring
  · change powI i 2 + powI i 3 + powI i 1 + 1 = if true = false then _ else 0
    simp only [Bool.true_eq_false, ↓reduceIte, h1, h2, h3]
    ring
  · change powI i 0 + powI i 3 + powI i 3 + 1 = if true = true then 2 * (1 + i) * powI i 3 else 0
    simp only [↓reduceIte, powI_zero, h3]
    linear_combination 2 * hi

/-- Exact 2-term sum for an even-linear variable coupled to `v`. -/
private theorem sum_even_coupled {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1)
    (t v : Bool) :
    (∑ u : Bool, powI i ((2 * bitZMod4 t + 2 * bitZMod4 v) * bitZMod4 u)) =
      if v = t then 2 else 0 := by
  have h2 : powI i 2 = -1 := powI_two hi
  have h22 : (2 + 2 : ZMod 4) = 0 := rfl
  cases t <;> cases v <;>
    simp only [Fintype.sum_bool, bitZMod4_false, bitZMod4_true, mul_zero, mul_one, add_zero,
      zero_add, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, h22, powI_zero, h2] <;> ring

/-- Find the first coordinate where a Boolean vector is `true`, if any. -/
def findTrue {n : ℕ} (c : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? fun j => c j

theorem findTrue_some {n : ℕ} {c : Fin n → Bool} {j : Fin n} (h : findTrue c = some j) :
    c j = true := by
  simpa using List.find?_some h

theorem findTrue_none {n : ℕ} {c : Fin n → Bool} (h : findTrue c = none) (j : Fin n) :
    c j = false := by
  have := List.find?_eq_none.mp h j (List.mem_finRange j)
  cases hc : c j
  · rfl
  · exact (this hc).elim

/-- The exact exponential sum `∑ x, [∀ e ∈ eqs, e.Holds x] * i ^ Q(x)`. -/
def affineSum {K : Type*} [Ring K] (i : K) (n : ℕ) (eqs : List (AffineConstraint n))
    (Q : QuadPhase n) : K :=
  ∑ x : Fin n → Bool, if ∀ e ∈ eqs, e.Holds x then powI i (Q.eval x) else 0

/-- **Computable polynomial-time evaluator for constrained `ZMod 4` quadratic Gauss sums**:
eliminates `𝔽₂`-affine constraints by Gaussian elimination and then decouples the remaining
quadratic form variable-by-variable or pair-by-pair. -/
def evalAffineSum {K : Type*} [Ring K] (i : K) :
    (n : ℕ) → List (AffineConstraint n) → QuadPhase n → K
  | 0, eqs, Q =>
    if eqs.all (fun e => !e.rhs) then powI i Q.const else 0
  | m + 1, eqs, Q =>
    if eqs.any (fun e => (findTrue e.coeff).isNone && e.rhs) then
      0
    else
      match eqs.find? (fun e => (findTrue e.coeff).isSome) with
      | some e =>
        match findTrue e.coeff with
        | none => 0
        | some j0 =>
          let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j0
          let e' := e.permute π
          let c : Fin m → Bool := fun j => e'.coeff j.succ
          let eqs' := (eqs.map (AffineConstraint.permute π)).map
            (AffineConstraint.substZero e'.rhs c)
          let Q' := (Q.permute π).substZero e'.rhs c
          evalAffineSum i m eqs' Q'
      | none =>
        match m with
        | 0 =>
          (1 + powI i (Q.lin 0)) * powI i Q.const
        | k + 1 =>
          match findTrue (fun j : Fin (k + 1) => Q.quad 0 j.succ) with
          | none =>
            (1 + powI i (Q.lin 0)) * evalAffineSum i (k + 1) [] Q.restrictZero
          | some j0 =>
            let π : Equiv.Perm (Fin (k + 2)) := Equiv.swap 1 j0.succ
            let Q1 := Q.permute π
            if Q1.lin 0 = 0 ∨ Q1.lin 0 = 2 then
              let ε₁ : Bool := decide (Q1.lin 0 = 2)
              let c₁ : Fin k → Bool := fun j => Q1.quad 0 j.succ.succ
              2 * evalAffineSum i k [] (Q1.restrictZero.substZero ε₁ c₁)
            else if Q1.lin 1 = 0 ∨ Q1.lin 1 = 2 then
              let Q2 := Q1.permute (Equiv.swap 0 1)
              let ε₁ : Bool := decide (Q2.lin 0 = 2)
              let c₁ : Fin k → Bool := fun j => Q2.quad 0 j.succ.succ
              2 * evalAffineSum i k [] (Q2.restrictZero.substZero ε₁ c₁)
            else
              let ε₁ : Bool := decide (Q1.lin 0 = 3)
              let ε₂ : Bool := decide (Q1.lin 1 = 3)
              let c₁ : Fin k → Bool := fun j => Q1.quad 0 j.succ.succ
              let c₂ : Fin k → Bool := fun j => Q1.quad 1 j.succ.succ
              let newEq : AffineConstraint k :=
                ⟨fun j => xor (c₁ j) (c₂ j), xor ε₁ ε₂⟩
              let Qtail := Q1.restrictZero.restrictZero
              let Qnew := (Qtail.consLin 3).substZero ε₁ c₁
              2 * (1 + i) * evalAffineSum i k [newEq] Qnew
termination_by n => n

/-- Permuting coordinates leaves `affineSum` invariant. -/
private theorem affineSum_permute {K : Type*} [Ring K] (i : K) {n : ℕ}
    (π : Equiv.Perm (Fin n)) (eqs : List (AffineConstraint n)) (Q : QuadPhase n) :
    affineSum i n (eqs.map (AffineConstraint.permute π)) (Q.permute π) =
      affineSum i n eqs Q := by
  simp only [affineSum]
  refine Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl Bool)) _ _ fun x => ?_
  have hcomp : (Equiv.arrowCongr π (Equiv.refl Bool)) x = x ∘ π.symm := rfl
  rw [hcomp, QuadPhase.eval_permute]
  refine if_congr ?_ rfl rfl
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun e _ => e.holds_permute π x

/-- Helper splitting `Q.eval (bcons u (bcons v x))` on `Fin (k + 2)`. -/
private theorem eval_cons_cons {k : ℕ} (Q : QuadPhase (k + 2)) (u v : Bool) (x : Fin k → Bool) :
    Q.eval (bcons u (bcons v x)) =
      Q.restrictZero.restrictZero.eval x +
        (Q.lin 0 + 2 * bitZMod4 (xorVec fun j : Fin k => Q.quad 0 j.succ.succ && x j)) *
          bitZMod4 u +
        (Q.lin 1 + 2 * bitZMod4 (xorVec fun j : Fin k => Q.quad 1 j.succ.succ && x j)) *
          bitZMod4 v +
        2 * bitZMod4 (Q.quad 0 1) * bitZMod4 u * bitZMod4 v := by
  have h1 : Q.eval (bcons u (bcons v x)) =
      Q.restrictZero.eval (bcons v x) +
        Q.lin 0 * bitZMod4 u +
        2 * bitZMod4 (Q.quad 0 1) * bitZMod4 u * bitZMod4 v +
        2 * ∑ j : Fin k, bitZMod4 (Q.quad 0 j.succ.succ) * bitZMod4 u * bitZMod4 (x j) := by
    have hsplit := Q.eval_substZero u (fun _ => false) (bcons v x)
    have hu : xor u (xorVec fun j : Fin (k + 1) => false && bcons v x j) = u := by
      simp [xorVec, boolOfZMod2]
    rw [hu] at hsplit
    rw [← hsplit]
    simp only [QuadPhase.eval, QuadPhase.substZero, QuadPhase.restrictZero, bitZMod4_false,
      zero_mul, mul_zero, add_zero, Bool.and_false, Bool.xor_false, Fin.sum_univ_succ, bcons,
      Fin.cons_zero, Fin.cons_succ, add_mul, Finset.sum_add_distrib]
    have h01 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
    rw [h01, Finset.mul_sum]
    have hsum :
        (∑ j : Fin k, 2 * bitZMod4 (Q.quad 0 j.succ.succ) * bitZMod4 u * bitZMod4 (x j)) =
          ∑ j : Fin k, 2 * (bitZMod4 (Q.quad 0 j.succ.succ) * bitZMod4 u * bitZMod4 (x j)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    ring
  have h2 : Q.restrictZero.eval (bcons v x) =
      Q.restrictZero.restrictZero.eval x +
        Q.lin 1 * bitZMod4 v +
        2 * ∑ j : Fin k, bitZMod4 (Q.quad 1 j.succ.succ) * bitZMod4 v * bitZMod4 (x j) := by
    have hsplit := Q.restrictZero.eval_substZero v (fun _ => false) x
    have hv : xor v (xorVec fun j : Fin k => false && x j) = v := by
      simp [xorVec, boolOfZMod2]
    rw [hv] at hsplit
    rw [← hsplit]
    simp only [QuadPhase.eval, QuadPhase.substZero, QuadPhase.restrictZero, bitZMod4_false,
      zero_mul, mul_zero, add_zero, Bool.and_false, Bool.xor_false, add_mul, Finset.sum_add_distrib]
    have h01 : (0 : Fin (k + 1)).succ = (1 : Fin (k + 2)) := rfl
    rw [h01]
    have hsum :
        (∑ j : Fin k, 2 * bitZMod4 (Q.quad 1 j.succ.succ) * bitZMod4 v * bitZMod4 (x j)) =
          2 * ∑ j : Fin k, bitZMod4 (Q.quad 1 j.succ.succ) * bitZMod4 v * bitZMod4 (x j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    ring
  have hL1 :
      2 * (∑ j : Fin k, bitZMod4 (Q.quad 0 j.succ.succ) * bitZMod4 u * bitZMod4 (x j)) =
        (2 * bitZMod4 (xorVec fun j : Fin k => Q.quad 0 j.succ.succ && x j)) * bitZMod4 u := by
    rw [two_mul_bitZMod4_xorVec, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by simp only [bitZMod4_and]; ring
  have hL2 :
      2 * (∑ j : Fin k, bitZMod4 (Q.quad 1 j.succ.succ) * bitZMod4 v * bitZMod4 (x j)) =
        (2 * bitZMod4 (xorVec fun j : Fin k => Q.quad 1 j.succ.succ && x j)) * bitZMod4 v := by
    rw [two_mul_bitZMod4_xorVec, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by simp only [bitZMod4_and]; ring
  rw [h1, h2, hL1, hL2]
  ring

/-- **Exact correctness of `evalAffineSum`**: for any commutative ring `K` with `i ^ 2 = -1`,
any `n : ℕ`, any `𝔽₂`-affine system `eqs`, and any `ZMod 4` quadratic phase `Q`, the computable
polynomial-time elimination algorithm `evalAffineSum i n eqs Q` equals the `2 ^ n`-term sum
`affineSum i n eqs Q`. -/
theorem evalAffineSum_eq {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1) :
    ∀ (n : ℕ) (eqs : List (AffineConstraint n)) (Q : QuadPhase n),
      evalAffineSum i n eqs Q = affineSum i n eqs Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro eqs Q
    cases n with
    | zero =>
      simp only [evalAffineSum, affineSum]
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext j; exact j.elim0
      rw [huniv, Finset.sum_singleton]
      have hQ0 : Q.eval Fin.elim0 = Q.const := by simp [QuadPhase.eval]
      rw [hQ0]
      refine if_congr ?_ rfl rfl
      simp only [List.all_eq_true, Bool.not_eq_true']
      refine forall₂_congr fun e _ => ?_
      simp only [AffineConstraint.Holds, Finset.univ_eq_empty, Finset.sum_empty]
      cases e.rhs <;> decide
    | succ m =>
      unfold evalAffineSum
      by_cases hcontra : eqs.any (fun e => (findTrue e.coeff).isNone && e.rhs) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hcontra)]
        simp only [List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none] at hcontra
        obtain ⟨e, he, hnone, hrhs⟩ := hcontra
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        have hfail : ¬ ∀ d ∈ eqs, d.Holds x := by
          intro hall
          have hx := hall e he
          simp only [AffineConstraint.Holds, hrhs, bitZMod2_true] at hx
          have hzero : (∑ j : Fin (m + 1), bitZMod2 (e.coeff j) * bitZMod2 (x j)) = 0 :=
            Finset.sum_eq_zero fun j _ => by simp [findTrue_none hnone j]
          rw [hzero] at hx
          exact absurd hx (by decide)
        exact ite_eq_right_of_eq_false _ _ (eq_false hfail)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hcontra)]
        cases hsome : eqs.find? (fun e => (findTrue e.coeff).isSome) with
        | some e =>
          dsimp only
          have he_mem : e ∈ eqs := List.mem_of_find?_eq_some hsome
          have he_isSome : (findTrue e.coeff).isSome = true := by
            simpa using List.find?_some hsome
          cases hfind : findTrue e.coeff with
          | none =>
            simp [hfind] at he_isSome
          | some j0 =>
            dsimp only
            let π : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j0
            let e' := e.permute π
            let c : Fin m → Bool := fun j => e'.coeff j.succ
            let eqs' := (eqs.map (AffineConstraint.permute π)).map
              (AffineConstraint.substZero e'.rhs c)
            let Q' := (Q.permute π).substZero e'.rhs c
            rw [ih m (Nat.lt_succ_self m) eqs' Q']
            rw [← affineSum_permute i π eqs Q]
            have he'0 : e'.coeff 0 = true := by
              change e.coeff (Equiv.swap 0 j0 0) = true
              rw [Equiv.swap_apply_left]
              exact findTrue_some hfind
            have he'_mem : e' ∈ eqs.map (AffineConstraint.permute π) :=
              List.mem_map.mpr ⟨e, he_mem, rfl⟩
            simp only [affineSum]
            symm
            let eCons : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
              { toFun p := bcons p.1 p.2
                invFun y := (y 0, fun j => y j.succ)
                left_inv p := by ext <;> simp [bcons]
                right_inv y := by funext j; refine Fin.cases ?_ ?_ j <;> simp [bcons] }
            rw [Fintype.sum_equiv eCons.symm _ (fun p =>
              if ∀ d ∈ eqs.map (AffineConstraint.permute π), d.Holds (bcons p.1 p.2) then
                powI i ((Q.permute π).eval (bcons p.1 p.2)) else 0) (fun y => by
              have hy : bcons (y 0) (fun j => y j.succ) = y := by
                funext j; refine Fin.cases ?_ ?_ j <;> simp [bcons]
              change (if ∀ d ∈ eqs.map (AffineConstraint.permute π), d.Holds y then
                  powI i ((Q.permute π).eval y) else 0) = _
              rw [← hy]; rfl)]
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun x _ => ?_
            let u0 : Bool := xor e'.rhs (xorVec fun j => c j && x j)
            rw [Finset.sum_eq_single u0]
            · rw [QuadPhase.eval_substZero]
              refine if_congr ?_ rfl rfl
              simp only [eqs', List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
              exact forall₂_congr fun d _ => ((d.permute π).holds_substZero e'.rhs c x).symm
            · intro u _ hu
              have hfail : ¬ ∀ d ∈ eqs.map (AffineConstraint.permute π), d.Holds (bcons u x) := by
                intro hall
                have h := (AffineConstraint.holds_cons_iff_eq he'0 u x).mp (hall e' he'_mem)
                exact hu h
              exact ite_eq_right_of_eq_false _ _ (eq_false hfail)
            · intro hmem
              exact (hmem (Finset.mem_univ u0)).elim
        | none =>
          have hall_eqs : ∀ x : Fin (m + 1) → Bool, ∀ e ∈ eqs, e.Holds x := by
            intro x e he
            have hnone : findTrue e.coeff = none := by
              have hns := List.find?_eq_none.mp hsome e he
              cases hf : findTrue e.coeff
              · rfl
              · simp [hf] at hns
            have hrhs : e.rhs = false := by
              by_contra hne
              have ht : e.rhs = true := by cases h' : e.rhs <;> simp_all
              apply hcontra
              simp only [List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none]
              exact ⟨e, he, hnone, ht⟩
            simp only [AffineConstraint.Holds, hrhs, bitZMod2_false]
            exact Finset.sum_eq_zero fun j _ => by simp [findTrue_none hnone j]
          have hsimp_sum :
              affineSum i (m + 1) eqs Q = ∑ x : Fin (m + 1) → Bool, powI i (Q.eval x) := by
            simp only [affineSum]
            refine Finset.sum_congr rfl fun x _ => ite_eq_left_of_eq_true _ _ (eq_true (hall_eqs x))
          rw [hsimp_sum]
          cases m with
          | zero =>
            dsimp only
            let e1 : Bool ≃ (Fin 1 → Bool) :=
              { toFun b _ := b
                invFun x := x 0
                left_inv _ := rfl
                right_inv x := funext fun j => by fin_cases j; rfl }
            rw [Fintype.sum_equiv e1.symm _ (fun b => powI i (Q.eval (fun _ => b))) (fun x => by
              have hx : (fun _ : Fin 1 => x 0) = x := funext fun j => by fin_cases j; rfl
              change powI i (Q.eval x) = powI i (Q.eval (fun _ => x 0))
              rw [hx])]
            rw [Fintype.sum_bool, add_comm]
            have hF : Q.eval (fun _ => false) = Q.const := by simp [QuadPhase.eval]
            have hT : Q.eval (fun _ => true) = Q.const + Q.lin 0 := by
              simp [QuadPhase.eval, Finset.filter_singleton]
            rw [hF, hT, powI_add hi]
            ring
          | succ k =>
            dsimp only
            cases hq0 : findTrue (fun j : Fin (k + 1) => Q.quad 0 j.succ) with
            | none =>
              dsimp only
              rw [ih (k + 1) (Nat.lt_succ_self (k + 1)) [] Q.restrictZero]
              simp only [affineSum, List.not_mem_nil, IsEmpty.forall_iff, implies_true, ↓reduceIte]
              have hdec : ∀ (u : Bool) (x : Fin (k + 1) → Bool),
                  Q.eval (bcons u x) = Q.restrictZero.eval x + Q.lin 0 * bitZMod4 u := by
                intro u x
                have hsub := Q.eval_substZero u (fun _ => false) x
                have hu : xor u (xorVec fun j : Fin (k + 1) => false && x j) = u := by
                  simp [xorVec, boolOfZMod2]
                rw [hu] at hsub
                rw [← hsub]
                have hzero : ∀ j : Fin (k + 1), Q.quad 0 j.succ = false := findTrue_none hq0
                simp only [QuadPhase.eval, QuadPhase.substZero, QuadPhase.restrictZero,
                  bitZMod4_false, zero_mul, mul_zero, add_zero, Bool.and_false, Bool.xor_false,
                  hzero]
                ring
              let eCons : (Bool × (Fin (k + 1) → Bool)) ≃ (Fin (k + 2) → Bool) :=
                { toFun p := bcons p.1 p.2
                  invFun y := (y 0, fun j => y j.succ)
                  left_inv p := by ext <;> simp [bcons]
                  right_inv y := by funext j; refine Fin.cases ?_ ?_ j <;> simp [bcons] }
              symm
              rw [Fintype.sum_equiv eCons.symm _ (fun p => powI i (Q.eval (bcons p.1 p.2)))
                (fun y => by
                  have hy : bcons (y 0) (fun j => y j.succ) = y := by
                    funext j; refine Fin.cases ?_ ?_ j <;> simp [bcons]
                  change powI i (Q.eval y) = powI i (Q.eval (bcons (y 0) (fun j => y j.succ)))
                  rw [hy])]
              rw [Fintype.sum_prod_type_right]
              simp_rw [hdec, powI_add hi, Fintype.sum_bool]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by
                simp only [bitZMod4_true, bitZMod4_false, mul_one, mul_zero, powI_zero]
                ring
            | some j0 =>
              dsimp only
              let π : Equiv.Perm (Fin (k + 2)) := Equiv.swap 1 j0.succ
              let Q1 := Q.permute π
              have hQ1_quad01 : Q1.quad 0 1 = true := by
                have h0ne : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
                have h0ne' : (0 : Fin (k + 2)) ≠ j0.succ := (Fin.succ_pos j0).ne
                change Q.quadSym (π 0) (π 1) = true
                have hπ0 : π 0 = 0 := Equiv.swap_apply_of_ne_of_ne h0ne h0ne'
                have hπ1 : π 1 = j0.succ := Equiv.swap_apply_left 1 j0.succ
                rw [hπ0, hπ1, Q.quadSym_of_lt (Fin.succ_pos j0)]
                exact findTrue_some (c := fun j : Fin (k + 1) => Q.quad 0 j.succ) hq0
              have hperm1 : (∑ x : Fin (k + 2) → Bool, powI i (Q.eval x)) =
                  ∑ x : Fin (k + 2) → Bool, powI i (Q1.eval x) := by
                have h := affineSum_permute i π [] Q
                simpa [affineSum, Q1] using h.symm
              rw [hperm1]
              have heven_step : ∀ (R : QuadPhase (k + 2)), R.quad 0 1 = true →
                  (R.lin 0 = 0 ∨ R.lin 0 = 2) →
                  2 * evalAffineSum i k []
                      (R.restrictZero.substZero (decide (R.lin 0 = 2))
                        (fun j => R.quad 0 j.succ.succ)) =
                    ∑ x : Fin (k + 2) → Bool, powI i (R.eval x) := by
                intro R hR01 hReven
                let ε₁ : Bool := decide (R.lin 0 = 2)
                let c₁ : Fin k → Bool := fun j => R.quad 0 j.succ.succ
                rw [ih k (by omega) [] (R.restrictZero.substZero ε₁ c₁)]
                simp only [affineSum, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
                  ↓reduceIte]
                have hlin0_eq : R.lin 0 = 2 * bitZMod4 ε₁ := by
                  rcases hReven with h0 | h2
                  · simp only [ε₁, h0]; decide
                  · simp only [ε₁, h2]; decide
                let e2 : (Bool × Bool × (Fin k → Bool)) ≃ (Fin (k + 2) → Bool) :=
                  { toFun p := bcons p.1 (bcons p.2.1 p.2.2)
                    invFun y := (y 0, y 1, fun j => y j.succ.succ)
                    left_inv p := by rcases p with ⟨u, v, x⟩; simp [bcons]
                    right_inv y := by
                      funext j
                      refine Fin.cases ?_ (fun j' => Fin.cases ?_ ?_ j') j <;> simp [bcons] }
                symm
                rw [Fintype.sum_equiv e2.symm _
                  (fun p => powI i (R.eval (bcons p.1 (bcons p.2.1 p.2.2)))) (fun y => by
                    have hy : bcons (y 0) (bcons (y 1) (fun j => y j.succ.succ)) = y := by
                      funext j
                      refine Fin.cases ?_ (fun j' => Fin.cases ?_ ?_ j') j <;> simp [bcons]
                    change powI i (R.eval y) =
                      powI i (R.eval (bcons (y 0) (bcons (y 1) (fun j => y j.succ.succ))))
                    rw [hy])]
                rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                let t : Bool := xor ε₁ (xorVec fun j => c₁ j && x j)
                have hinner : ∀ v : Bool,
                    (∑ u : Bool, powI i (R.eval (bcons u (bcons v x)))) =
                      if v = t then 2 * powI i (R.restrictZero.eval (bcons v x)) else 0 := by
                  intro v
                  have hev : ∀ u : Bool,
                      R.eval (bcons u (bcons v x)) =
                        R.restrictZero.eval (bcons v x) +
                          (2 * bitZMod4 t + 2 * bitZMod4 v) * bitZMod4 u := by
                    intro u
                    have hcc := eval_cons_cons R u v x
                    have hcc0 := eval_cons_cons R false v x
                    rw [← R.eval_restrictZero (bcons v x)] at hcc0
                    simp only [bitZMod4_false, mul_zero, add_zero, hR01, bitZMod4_true, mul_one]
                      at hcc hcc0
                    rw [hcc, hcc0, hlin0_eq]
                    have ht2 : 2 * bitZMod4 t =
                        2 * bitZMod4 ε₁ +
                          2 * bitZMod4 (xorVec fun j => c₁ j && x j) :=
                      two_mul_bitZMod4_xor _ _
                    rw [ht2]
                    dsimp only [c₁]
                    ring
                  simp_rw [hev, powI_add hi, ← Finset.mul_sum, sum_even_coupled hi t v]
                  split_ifs <;> ring
                simp_rw [hinner]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                rw [QuadPhase.eval_substZero]
              by_cases h0even : Q1.lin 0 = 0 ∨ Q1.lin 0 = 2
              · rw [ite_eq_left_of_eq_true _ _ (eq_true h0even)]
                exact heven_step Q1 hQ1_quad01 h0even
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h0even)]
                by_cases h1even : Q1.lin 1 = 0 ∨ Q1.lin 1 = 2
                · rw [ite_eq_left_of_eq_true _ _ (eq_true h1even)]
                  let Q2 := Q1.permute (Equiv.swap 0 1)
                  have hperm2 : (∑ x : Fin (k + 2) → Bool, powI i (Q1.eval x)) =
                      ∑ x : Fin (k + 2) → Bool, powI i (Q2.eval x) := by
                    have h := affineSum_permute i (Equiv.swap 0 1) [] Q1
                    simpa [affineSum, Q2] using h.symm
                  rw [hperm2]
                  have hQ2_01 : Q2.quad 0 1 = true := by
                    change Q1.quadSym (Equiv.swap 0 1 0) (Equiv.swap 0 1 1) = true
                    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, Q1.quadSym_comm,
                      Q1.quadSym_of_lt (Fin.zero_lt_one)]
                    exact hQ1_quad01
                  have hQ2_lin0 : Q2.lin 0 = 0 ∨ Q2.lin 0 = 2 := by
                    simpa [Q2, QuadPhase.permute] using h1even
                  exact heven_step Q2 hQ2_01 hQ2_lin0
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h1even)]
                  let ε₁ : Bool := decide (Q1.lin 0 = 3)
                  let ε₂ : Bool := decide (Q1.lin 1 = 3)
                  let c₁ : Fin k → Bool := fun j => Q1.quad 0 j.succ.succ
                  let c₂ : Fin k → Bool := fun j => Q1.quad 1 j.succ.succ
                  let newEq : AffineConstraint k := ⟨fun j => xor (c₁ j) (c₂ j), xor ε₁ ε₂⟩
                  let Qtail := Q1.restrictZero.restrictZero
                  let Qnew := (Qtail.consLin 3).substZero ε₁ c₁
                  rw [ih k (by omega) [newEq] Qnew]
                  simp only [affineSum, List.mem_singleton, forall_eq]
                  have hlin0_odd : Q1.lin 0 = 1 + 2 * bitZMod4 ε₁ := by
                    rcases zmod4_cases (Q1.lin 0) with h | h | h | h
                    · exact (h0even (Or.inl h)).elim
                    · simp only [ε₁, h]; decide
                    · exact (h0even (Or.inr h)).elim
                    · simp only [ε₁, h]; decide
                  have hlin1_odd : Q1.lin 1 = 1 + 2 * bitZMod4 ε₂ := by
                    rcases zmod4_cases (Q1.lin 1) with h | h | h | h
                    · exact (h1even (Or.inl h)).elim
                    · simp only [ε₂, h]; decide
                    · exact (h1even (Or.inr h)).elim
                    · simp only [ε₂, h]; decide
                  let e2 : (Bool × Bool × (Fin k → Bool)) ≃ (Fin (k + 2) → Bool) :=
                    { toFun p := bcons p.1 (bcons p.2.1 p.2.2)
                      invFun y := (y 0, y 1, fun j => y j.succ.succ)
                      left_inv p := by rcases p with ⟨u, v, x⟩; simp [bcons]
                      right_inv y := by
                        funext j
                        refine Fin.cases ?_ (fun j' => Fin.cases ?_ ?_ j') j <;> simp [bcons] }
                  symm
                  rw [Fintype.sum_equiv e2.symm _
                    (fun p => powI i (Q1.eval (bcons p.1 (bcons p.2.1 p.2.2)))) (fun y => by
                      have hy : bcons (y 0) (bcons (y 1) (fun j => y j.succ.succ)) = y := by
                        funext j
                        refine Fin.cases ?_ (fun j' => Fin.cases ?_ ?_ j') j <;> simp [bcons]
                      change powI i (Q1.eval y) =
                        powI i (Q1.eval (bcons (y 0) (bcons (y 1) (fun j => y j.succ.succ))))
                      rw [hy])]
                  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  let t₁ : Bool := xor ε₁ (xorVec fun j => c₁ j && x j)
                  let t₂ : Bool := xor ε₂ (xorVec fun j => c₂ j && x j)
                  have hev : ∀ u v : Bool,
                      Q1.eval (bcons u (bcons v x)) =
                        Qtail.eval x +
                          ((1 + 2 * bitZMod4 t₁) * bitZMod4 u +
                            (1 + 2 * bitZMod4 t₂) * bitZMod4 v +
                            2 * bitZMod4 u * bitZMod4 v) := by
                    intro u v
                    rw [eval_cons_cons, hQ1_quad01, bitZMod4_true, mul_one, hlin0_odd, hlin1_odd]
                    have ht1 : 2 * bitZMod4 t₁ =
                        2 * bitZMod4 ε₁ + 2 * bitZMod4 (xorVec fun j => c₁ j && x j) :=
                      two_mul_bitZMod4_xor _ _
                    have ht2 : 2 * bitZMod4 t₂ =
                        2 * bitZMod4 ε₂ + 2 * bitZMod4 (xorVec fun j => c₂ j && x j) :=
                      two_mul_bitZMod4_xor _ _
                    rw [ht1, ht2]
                    dsimp only [Qtail, c₁, c₂]
                    ring
                  rw [Finset.sum_comm]
                  simp_rw [hev]
                  simp_rw [powI_add hi (Qtail.eval x)]
                  simp_rw [← Finset.mul_sum]
                  rw [sum_odd_odd_pair hi t₁ t₂]
                  have heq_iff : newEq.Holds x ↔ t₁ = t₂ := by
                    simp only [AffineConstraint.Holds, newEq, bitZMod2_xor]
                    have hlhs :
                        (∑ j : Fin k, (bitZMod2 (c₁ j) + bitZMod2 (c₂ j)) * bitZMod2 (x j)) =
                          bitZMod2 (xorVec fun j => c₁ j && x j) +
                            bitZMod2 (xorVec fun j => c₂ j && x j) := by
                      simp only [add_mul, Finset.sum_add_distrib, bitZMod2_xorVec, bitZMod2_and]
                    rw [hlhs, ← bitZMod2_injective.eq_iff]
                    simp only [t₁, t₂, bitZMod2_xor]
                    have hz2 : ∀ a₁ a₂ b₁ b₂ : ZMod 2, a₁ + a₂ = b₁ + b₂ ↔ b₁ + a₁ = b₂ + a₂ :=
                      fun a₁ a₂ b₁ b₂ => by
                        fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide
                    exact hz2 _ _ _ _
                  have hQnew : Qnew.eval x = Qtail.eval x + 3 * bitZMod4 t₁ := by
                    dsimp only [Qnew]
                    rw [QuadPhase.eval_substZero, QuadPhase.eval_consLin]
                  rw [hQnew, powI_add hi]
                  by_cases ht : t₁ = t₂
                  · have hhold : newEq.Holds x := heq_iff.mpr ht
                    rw [ite_eq_left_of_eq_true _ _ (eq_true ht),
                      ite_eq_left_of_eq_true _ _ (eq_true hhold)]
                    ring
                  · have hnot : ¬ newEq.Holds x := fun h => ht (heq_iff.mp h)
                    rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
                      ite_eq_right_of_eq_false _ _ (eq_false hnot)]
                    ring

/-- **Quadratic Gauss Sum Value Structure Theorem over `𝔽₂`**: over any commutative ring `K` with
`i ^ 2 = -1`, every constrained `ZMod 4` quadratic Gauss sum on `n` Boolean variables is either `0`
or of the form `(1 + i) ^ d * i ^ c` for some `d ≤ 2 * n` and `c : ZMod 4`. -/
theorem evalAffineSum_eq_zero_or_pow {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1) :
    ∀ (n : ℕ) (eqs : List (AffineConstraint n)) (Q : QuadPhase n),
      evalAffineSum i n eqs Q = 0 ∨
        ∃ (d : ℕ) (c : ZMod 4), d ≤ 2 * n ∧ evalAffineSum i n eqs Q = (1 + i) ^ d * powI i c := by
  have htwo : (2 : K) = (1 + i) ^ 2 * powI i 3 := by
    rw [powI_three hi]
    linear_combination (i + 2) * hi
  have hfactor1 : ∀ q : ZMod 4, (1 + powI i q) = 0 ∨
      ∃ (d : ℕ) (c : ZMod 4), d ≤ 2 ∧ (1 + powI i q) = (1 + i) ^ d * powI i c := by
    intro q
    rcases zmod4_cases q with rfl | rfl | rfl | rfl
    · right
      refine ⟨2, 3, le_rfl, ?_⟩
      simpa only [powI_zero, one_add_one_eq_two] using htwo
    · right
      exact ⟨1, 0, by omega, by simp⟩
    · left
      rw [powI_two hi]; ring
    · right
      refine ⟨1, 3, by omega, ?_⟩
      rw [powI_three hi, pow_one]
      linear_combination hi
  have hmul_form : ∀ {d₁ d₂ : ℕ} {c₁ c₂ : ZMod 4},
      ((1 + i) ^ d₁ * powI i c₁) * ((1 + i) ^ d₂ * powI i c₂) =
        (1 + i) ^ (d₁ + d₂) * powI i (c₁ + c₂) := fun {d₁ d₂ c₁ c₂} => by
    rw [pow_add, powI_add hi]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro eqs Q
    cases n with
    | zero =>
      simp only [evalAffineSum]
      split_ifs
      · right; exact ⟨0, Q.const, by omega, by simp⟩
      · left; rfl
    | succ m =>
      unfold evalAffineSum
      split_ifs with hcontra
      · left; rfl
      · cases hsome : eqs.find? (fun e => (findTrue e.coeff).isSome) with
        | some e =>
          dsimp only
          cases hfind : findTrue e.coeff with
          | none => left; rfl
          | some j0 =>
            dsimp only
            rcases ih m (Nat.lt_succ_self m) _ _ with h0 | ⟨d, c, hd, heq⟩
            · exact Or.inl h0
            · exact Or.inr ⟨d, c, by omega, heq⟩
        | none =>
          cases m with
          | zero =>
            dsimp only
            rcases hfactor1 (Q.lin 0) with h0 | ⟨d, c, hd, heq⟩
            · left; rw [h0, zero_mul]
            · right
              refine ⟨d, c + Q.const, hd, ?_⟩
              rw [heq, powI_add hi]; ring
          | succ k =>
            dsimp only
            cases hq0 : findTrue (fun j : Fin (k + 1) => Q.quad 0 j.succ) with
            | none =>
              dsimp only
              rcases hfactor1 (Q.lin 0) with h0 | ⟨d₁, c₁, hd₁, heq₁⟩
              · left; rw [h0, zero_mul]
              · rcases ih (k + 1) (Nat.lt_succ_self (k + 1)) _ _ with h0 | ⟨d₂, c₂, hd₂, heq₂⟩
                · left; rw [h0, mul_zero]
                · right
                  refine ⟨d₁ + d₂, c₁ + c₂, by omega, ?_⟩
                  rw [heq₁, heq₂, hmul_form]
            | some j0 =>
              dsimp only
              split_ifs
              · rcases ih k (by omega) _ _ with h0 | ⟨d, c, hd, heq⟩
                · left; rw [h0, mul_zero]
                · right
                  refine ⟨2 + d, 3 + c, by omega, ?_⟩
                  rw [heq, htwo, hmul_form]
              · rcases ih k (by omega) _ _ with h0 | ⟨d, c, hd, heq⟩
                · left; rw [h0, mul_zero]
                · right
                  refine ⟨2 + d, 3 + c, by omega, ?_⟩
                  rw [heq, htwo, hmul_form]
              · rcases ih k (by omega) _ _ with h0 | ⟨d, c, hd, heq⟩
                · left; rw [h0, mul_zero]
                · right
                  refine ⟨3 + d, 3 + c, by omega, ?_⟩
                  have h21i : 2 * (1 + i) = (1 + i) ^ 3 * powI i 3 := by
                    rw [htwo, pow_succ]; ring
                  rw [heq, h21i, hmul_form]

/-! ### Global affine Holant evaluation -/

/-- Pull an `𝔽₂`-affine constraint on `Fin k` back to `Fin m` along an incidence map
`f : Fin k → Fin m`. -/
def AffineConstraint.pullback {k m : ℕ} (f : Fin k → Fin m) (e : AffineConstraint k) :
    AffineConstraint m where
  coeff j := boolOfZMod2 (∑ t ∈ Finset.univ.filter (fun t : Fin k => f t = j), bitZMod2 (e.coeff t))
  rhs := e.rhs

theorem AffineConstraint.holds_pullback {k m : ℕ} (f : Fin k → Fin m) (e : AffineConstraint k)
    (x : Fin m → Bool) :
    (e.pullback f).Holds x ↔ e.Holds (x ∘ f) := by
  simp only [Holds, pullback, Function.comp_apply, bitZMod2_boolOfZMod2]
  have hsum :
      (∑ j : Fin m, (∑ t ∈ Finset.univ.filter (fun t : Fin k => f t = j), bitZMod2 (e.coeff t)) *
          bitZMod2 (x j)) =
        ∑ t : Fin k, bitZMod2 (e.coeff t) * bitZMod2 (x (f t)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
      (g := f) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hsum]

/-- Pull a `ZMod 4` quadratic phase on `Fin k` back to `Fin m` along `f : Fin k → Fin m`. -/
def QuadPhase.pullback {k m : ℕ} (f : Fin k → Fin m) (Q : QuadPhase k) : QuadPhase m where
  const := Q.const
  lin j :=
    (∑ t ∈ Finset.univ.filter (fun t : Fin k => f t = j), Q.lin t) +
      2 * ∑ a ∈ Finset.univ.filter (fun a : Fin k => f a = j),
        ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b ∧ f b = j), bitZMod4 (Q.quad a b)
  quad j₁ j₂ :=
    boolOfZMod2 (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
      if Q.quad a b && ((decide (f a = j₁) && decide (f b = j₂)) ||
          (decide (f a = j₂) && decide (f b = j₁))) then (1 : ZMod 2) else 0)

theorem QuadPhase.eval_pullback {k m : ℕ} (f : Fin k → Fin m) (Q : QuadPhase k)
    (x : Fin m → Bool) :
    (Q.pullback f).eval x = Q.eval (x ∘ f) := by
  simp only [eval, pullback, Function.comp_apply, add_mul, Finset.sum_add_distrib]
  have hlin :
      (∑ j : Fin m, (∑ t ∈ Finset.univ.filter (fun t : Fin k => f t = j), Q.lin t) *
          bitZMod4 (x j)) =
        ∑ t : Fin k, Q.lin t * bitZMod4 (x (f t)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
      (g := f) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  have h2sum : ∀ (s : Finset (Fin k)) (g : Fin k → ZMod 2),
      2 * bitZMod4 (boolOfZMod2 (∑ a ∈ s, g a)) =
        2 * ∑ a ∈ s, bitZMod4 (boolOfZMod2 (g a)) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp [boolOfZMod2]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, mul_add, two_mul_bitZMod4_boolOfZMod2_add, ih]
  have hdiag :
      (∑ j : Fin m, (2 * ∑ a ∈ Finset.univ.filter (fun a : Fin k => f a = j),
            ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b ∧ f b = j),
              bitZMod4 (Q.quad a b)) * bitZMod4 (x j)) =
        2 * ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
          if f a = f b then bitZMod4 (Q.quad a b) * bitZMod4 (x (f a)) * bitZMod4 (x (f b))
          else 0 := by
    have hfib :
        (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
            if f a = f b then bitZMod4 (Q.quad a b) * bitZMod4 (x (f a)) * bitZMod4 (x (f b))
            else 0) =
          ∑ j : Fin m, ∑ a ∈ Finset.univ.filter (fun a : Fin k => f a = j),
            ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b ∧ f b = j),
              bitZMod4 (Q.quad a b) * bitZMod4 (x j) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin m)))
        (g := f) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a ha => ?_
      have hfa : f a = j := (Finset.mem_filter.mp ha).2
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hlt : a < b
      · by_cases hfb : f b = j
        · simp only [hlt, hfa, hfb, and_self, ↓reduceIte, mul_assoc, bitZMod4_mul_self]
        · have hne : f a ≠ f b := by rw [hfa]; exact Ne.symm hfb
          simp [hlt, hfb, hne]
      · simp [hlt]
    rw [hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
  have hoff :
      2 * (∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin m => j₁ < j₂),
          bitZMod4 (boolOfZMod2 (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
              if Q.quad a b && ((decide (f a = j₁) && decide (f b = j₂)) ||
                  (decide (f a = j₂) && decide (f b = j₁))) then (1 : ZMod 2) else 0)) *
            bitZMod4 (x j₁) * bitZMod4 (x j₂)) =
        2 * ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
          if f a ≠ f b then bitZMod4 (Q.quad a b) * bitZMod4 (x (f a)) * bitZMod4 (x (f b))
          else 0 := by
    let P : Fin m → Fin m → Fin k → Fin k → ZMod 4 := fun j₁ j₂ a b =>
      if (Q.quad a b && ((decide (f a = j₁) && decide (f b = j₂)) ||
          (decide (f a = j₂) && decide (f b = j₁)))) = true then
        bitZMod4 (x j₁) * bitZMod4 (x j₂) else 0
    have hinner : ∀ j₁ j₂ : Fin m,
        2 * (bitZMod4 (boolOfZMod2 (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
            if Q.quad a b && ((decide (f a = j₁) && decide (f b = j₂)) ||
                (decide (f a = j₂) && decide (f b = j₁))) then (1 : ZMod 2) else 0)) *
          bitZMod4 (x j₁) * bitZMod4 (x j₂)) =
          2 * ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b), P j₁ j₂ a b := by
      intro j₁ j₂
      have hfactor :
          2 * (bitZMod4 (boolOfZMod2 (∑ a : Fin k,
              ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
                if Q.quad a b && ((decide (f a = j₁) && decide (f b = j₂)) ||
                    (decide (f a = j₂) && decide (f b = j₁))) then (1 : ZMod 2) else 0)) *
            bitZMod4 (x j₁) * bitZMod4 (x j₂)) =
            (2 * bitZMod4 (boolOfZMod2 (∑ a : Fin k,
              ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
                if Q.quad a b && ((decide (f a = j₁) && decide (f b = j₂)) ||
                    (decide (f a = j₂) && decide (f b = j₁))) then (1 : ZMod 2) else 0))) *
            (bitZMod4 (x j₁) * bitZMod4 (x j₂)) := by ring
      rw [hfactor, h2sum]
      simp_rw [Finset.mul_sum, h2sum]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [P]
      split_ifs <;> simp [boolOfZMod2]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hinner]
    simp_rw [← Finset.mul_sum]
    congr 1
    -- Reorder sums via product finsets `S_m` and `S_k`.
    let Sm : Finset (Fin m × Fin m) := Finset.univ.filter fun q => q.1 < q.2
    let Sk : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.1 < p.2
    have hLm : ∀ g : Fin m → Fin m → ZMod 4,
        (∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin m => j₁ < j₂), g j₁ j₂) =
          ∑ q ∈ Sm, g q.1 q.2 := fun g => by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j₁ _ => by rw [Finset.sum_filter]
    have hLk : ∀ g : Fin k → Fin k → ZMod 4,
        (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b), g a b) =
          ∑ p ∈ Sk, g p.1 p.2 := fun g => by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_filter]
    simp_rw [hLk, hLm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hne : f p.1 ≠ f p.2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hne)]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Finset.sum_eq_single (f p.1, f p.2)]
        · dsimp only [P]
          cases Q.quad p.1 p.2 <;> simp
        · intro q hq hqne
          have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          dsimp only [P]
          have h1 : ¬ (f p.1 = q.1 ∧ f p.2 = q.2) := fun h =>
            hqne (Prod.ext h.1.symm h.2.symm)
          have h2 : ¬ (f p.1 = q.2 ∧ f p.2 = q.1) := fun h => by
            have : f p.2 < f p.1 := by rw [h.1, h.2]; exact hqlt
            exact lt_asymm hlt this
          cases Q.quad p.1 p.2 <;> simp [h1, h2]
        · intro hmem
          exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).elim
      · rw [Finset.sum_eq_single (f p.2, f p.1)]
        · dsimp only [P]
          cases Q.quad p.1 p.2 <;> simp [mul_comm]
        · intro q hq hqne
          have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
          dsimp only [P]
          have h1 : ¬ (f p.1 = q.1 ∧ f p.2 = q.2) := fun h => by
            have : f p.1 < f p.2 := by rw [h.1, h.2]; exact hqlt
            exact lt_asymm hgt this
          have h2 : ¬ (f p.1 = q.2 ∧ f p.2 = q.1) := fun h =>
            hqne (Prod.ext h.2.symm h.1.symm)
          cases Q.quad p.1 p.2 <;> simp [h1, h2]
        · intro hmem
          exact (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).elim
    · push Not at hne
      simp only [ne_eq, hne, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqne : q.1 ≠ q.2 := ne_of_lt (Finset.mem_filter.mp hq).2
      dsimp only [P]
      have hnot : ¬ (f p.2 = q.1 ∧ f p.2 = q.2 ∨ f p.2 = q.2 ∧ f p.2 = q.1) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hqne (h1.symm.trans h2)
        · exact hqne (h2.symm.trans h1)
      simp [hne, hnot]
  have hquad :
      (∑ j : Fin m, (2 * ∑ a ∈ Finset.univ.filter (fun a : Fin k => f a = j),
            ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b ∧ f b = j),
              bitZMod4 (Q.quad a b)) * bitZMod4 (x j)) +
        2 * (∑ j₁ : Fin m, ∑ j₂ ∈ Finset.univ.filter (fun j₂ : Fin m => j₁ < j₂),
          bitZMod4 (boolOfZMod2 (∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
              if Q.quad a b && ((decide (f a = j₁) && decide (f b = j₂)) ||
                  (decide (f a = j₂) && decide (f b = j₁))) then (1 : ZMod 2) else 0)) *
            bitZMod4 (x j₁) * bitZMod4 (x j₂)) =
        2 * ∑ a : Fin k, ∑ b ∈ Finset.univ.filter (fun b : Fin k => a < b),
          bitZMod4 (Q.quad a b) * bitZMod4 (x (f a)) * bitZMod4 (x (f b)) := by
    rw [hdiag, hoff, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases heq : f a = f b <;> simp [heq]
  rw [hlin]
  linear_combination hquad

/-- **Tractable evaluation of arbitrary affine Holant signature grids**: given a `SignatureGrid`
over `Bool` with edges indexed by `eIdx : E ≃ Fin m` whose vertex signatures are affine
(`IsAffineSig`), the exponential `2 ^ m`-term Holant partition function equals the product of
vertex scales times the computable Gauss-sum evaluator `evalAffineSum`. -/
theorem SignatureGrid.holant_affine_eq_evalAffineSum {K V E : Type*} [CommRing K] {i : K}
    (hi : i ^ 2 = -1) [Fintype V] [Fintype E] [DecidableEq E] {m : ℕ}
    (eIdx : E ≃ Fin m) (Ω : SignatureGrid Bool K V E)
    (scale : V → K)
    (eqs : (v : V) → List (AffineConstraint (Ω.arity v)))
    (Q : (v : V) → QuadPhase (Ω.arity v))
    (haff : ∀ v x, Ω.sig v x = affineEval i (scale v) (eqs v) (Q v) x) :
    let vList : List V := Finset.univ.toList
    let globalEqs : List (AffineConstraint m) :=
      vList.flatMap fun v => (eqs v).map (AffineConstraint.pullback (eIdx ∘ Ω.incident v))
    let globalQ : QuadPhase m :=
      vList.foldl (fun acc v => acc.add ((Q v).pullback (eIdx ∘ Ω.incident v))) (QuadPhase.zero m)
    Ω.holant = (∏ v : V, scale v) * evalAffineSum i m globalEqs globalQ := by
  classical
  intro vList globalEqs globalQ
  rw [evalAffineSum_eq hi]
  simp only [holant, assignmentWeight, affineSum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr eIdx (Equiv.refl Bool)) _ _ fun σ => ?_
  have hcomp : ∀ v j, ((Equiv.arrowCongr eIdx (Equiv.refl Bool)) σ) (eIdx (Ω.incident v j)) =
      σ (Ω.incident v j) := fun v j => by
    change σ (eIdx.symm (eIdx (Ω.incident v j))) = σ (Ω.incident v j)
    rw [eIdx.symm_apply_apply]
  let x : Fin m → Bool := (Equiv.arrowCongr eIdx (Equiv.refl Bool)) σ
  have hQfold : ∀ (l : List V) (acc : QuadPhase m),
      (l.foldl (fun a v => a.add ((Q v).pullback (eIdx ∘ Ω.incident v))) acc).eval x =
        acc.eval x + (l.map fun v => (Q v).eval (fun j => σ (Ω.incident v j))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons v vs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, QuadPhase.eval_add,
        QuadPhase.eval_pullback]
      have hfun : x ∘ (eIdx ∘ Ω.incident v) = fun j => σ (Ω.incident v j) :=
        funext fun j => hcomp v j
      rw [hfun]
      ring
  have hQglob : globalQ.eval x = ∑ v : V, (Q v).eval (fun j => σ (Ω.incident v j)) := by
    have h := hQfold vList (QuadPhase.zero m)
    simp only [QuadPhase.eval_zero, zero_add] at h
    rw [h]
    simp [vList]
  have heqs_iff : (∀ c ∈ globalEqs, c.Holds x) ↔
      ∀ v : V, ∀ c ∈ eqs v, c.Holds (fun j => σ (Ω.incident v j)) := by
    simp only [globalEqs, vList, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_map]
    constructor
    · intro h v c hc
      have hc' := h _ ⟨v, c, hc, rfl⟩
      rw [AffineConstraint.holds_pullback] at hc'
      have hfun : x ∘ (eIdx ∘ Ω.incident v) = fun j => σ (Ω.incident v j) :=
        funext fun j => hcomp v j
      rwa [hfun] at hc'
    · rintro h _ ⟨v, c, hc, rfl⟩
      rw [AffineConstraint.holds_pullback]
      have hfun : x ∘ (eIdx ∘ Ω.incident v) = fun j => σ (Ω.incident v j) :=
        funext fun j => hcomp v j
      rw [hfun]
      exact h v c hc
  by_cases hsat : ∀ c ∈ globalEqs, c.Holds x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsat)]
    have hvsat := heqs_iff.mp hsat
    have hprod :
        (∏ v : V, Ω.sig v (fun j => σ (Ω.incident v j))) =
          (∏ v : V, scale v) * ∏ v : V, powI i ((Q v).eval (fun j => σ (Ω.incident v j))) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [haff v]
      exact ite_eq_left_of_eq_true _ _ (eq_true (hvsat v))
    rw [hprod, hQglob]
    congr 1
    have hpowSum : ∀ (s : Finset V) (g : V → ZMod 4),
        (∏ v ∈ s, powI i (g v)) = powI i (∑ v ∈ s, g v) := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons v s hv ih =>
        rw [Finset.prod_cons, Finset.sum_cons, powI_add hi, ih]
    exact hpowSum Finset.univ _
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsat), mul_zero]
    have hfail : ¬ ∀ v : V, ∀ c ∈ eqs v, c.Holds (fun j => σ (Ω.incident v j)) :=
      fun h => hsat (heqs_iff.mpr h)
    push Not at hfail
    obtain ⟨v, c, hc, hnc⟩ := hfail
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [haff v]
    exact ite_eq_right_of_eq_false _ _ (eq_false fun hall => hnc (hall c hc))

end Cslib.Complexity.Holant
