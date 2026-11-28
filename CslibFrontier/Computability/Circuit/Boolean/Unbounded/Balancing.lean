module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Probability.Resilience
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Depth-Preserving Balancing of Unbounded-Fan-In Boolean Circuits

Provides a generic balancing transformation for unbounded-fan-in Boolean circuits under the uniform
distribution:

- Big-endian binary encoding `bitsToNat` / `natToBits` (`finTwoPowEquiv`) and its lexicographic
  prefix characterization (`bitsToNat_lt_iff`).
- Exact depth-`2` post-layer (`balancedPostLayer`) and depth-`(d + 2)` balancing circuit
  (`balancedCircuit`) combining a nearly balanced depth-`d` circuit `C₁` and a biased depth-`d`
  circuit `C₂` into an exactly balanced (`𝔼 = 1 / 2`) circuit on `n + n` inputs.
- Exact counting identity (`card_eval_balancedCircuit_eq`), coalition-influence upper bound
  (`coalitionInfluence_balancedCircuit_le`), and existence of an exact balancing pair
  (`exists_exact_balanced_circuit`).
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.Unbounded

open Finset
open Cslib.BitString
open Cslib.Circuits
open Cslib.Circuits.Boolean
open Cslib.Probability.PMF
open scoped BigOperators

/-- Big-endian natural value of a bitstring `x : Fin n → Bool`. -/
@[expose] def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (x i).toNat * 2 ^ (n - 1 - i.val)

/-- Big-endian bitstring of length `n` representing `k mod 2^n`. -/
@[expose] def natToBits (n k : ℕ) (i : Fin n) : Bool :=
  k.testBit (n - 1 - i.val)

/-- Recursive step for `bitsToNat` on `Fin (n + 1) → Bool`. -/
theorem bitsToNat_succ {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitsToNat x = (x 0).toNat * 2 ^ n + bitsToNat (fun i : Fin n => x i.succ) := by
  simp only [bitsToNat, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel,
    Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have : n - (i.val + 1) = n - 1 - i.val := by omega
  rw [this]

/-- `bitsToNat x < 2 ^ n` for every `x : Fin n → Bool`. -/
theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    rw [bitsToNat_succ, pow_succ']
    have htail := ih (fun i => x i.succ)
    cases x 0 <;> simp <;> omega

/-- `bitsToNat (natToBits n k) = k` whenever `k < 2 ^ n`. -/
theorem bitsToNat_natToBits {n k : ℕ} (hk : k < 2 ^ n) : bitsToNat (natToBits n k) = k := by
  induction n generalizing k with
  | zero => simp at hk; simp [bitsToNat, hk]
  | succ n ih =>
    rw [bitsToNat_succ]
    have hmod_lt : k % 2 ^ n < 2 ^ n := Nat.mod_lt k (by positivity)
    have htail : (fun i : Fin n => natToBits (n + 1) k i.succ) = natToBits n (k % 2 ^ n) := by
      funext i
      simp only [natToBits, Fin.val_succ]
      have hidx : n + 1 - 1 - (i.val + 1) = n - 1 - i.val := by omega
      rw [hidx, Nat.testBit_mod_two_pow]
      have hlt : n - 1 - i.val < n := by omega
      simp [hlt]
    rw [htail, ih hmod_lt]
    simp only [natToBits, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    have hbit : (k.testBit n).toNat = k / 2 ^ n := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv_lt : k / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ'] using hk
      match h : k / 2 ^ n with
      | 0 => simp
      | 1 => simp
      | _ + 2 => omega
    rw [hbit, mul_comm]
    exact Nat.div_add_mod k (2 ^ n)

/-- `natToBits n (bitsToNat x) = x` for every `x : Fin n → Bool`. -/
theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) : natToBits n (bitsToNat x) = x := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    rw [bitsToNat_succ]
    have htail_lt : bitsToNat (fun j : Fin n => x j.succ) < 2 ^ n := bitsToNat_lt _
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp only [natToBits, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel,
        Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : ((x 0).toNat * 2 ^ n + bitsToNat (fun j : Fin n => x j.succ)) / 2 ^ n =
          (x 0).toNat := by
        rw [mul_comm (x 0).toNat (2 ^ n), Nat.mul_add_div (by positivity : 0 < 2 ^ n),
          Nat.div_eq_of_lt htail_lt, add_zero]
      rw [hdiv]
      cases x 0 <;> decide
    · simp only [natToBits, Fin.val_succ]
      have hidx : n + 1 - 1 - (i'.val + 1) = n - 1 - i'.val := by omega
      rw [hidx]
      have hmod : ((x 0).toNat * 2 ^ n + bitsToNat (fun j : Fin n => x j.succ)) % 2 ^ n =
          bitsToNat (fun j : Fin n => x j.succ) := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt htail_lt]
      have hlt : n - 1 - i'.val < n := by omega
      have htb := Nat.testBit_mod_two_pow
        ((x 0).toNat * 2 ^ n + bitsToNat (fun j : Fin n => x j.succ)) n (n - 1 - i'.val)
      simp only [hlt, decide_true, Bool.true_and, hmod] at htb
      rw [← htb]
      exact congrFun (ih (fun j => x j.succ)) i'

/-- Computable equivalence `(Fin n → Bool) ≃ Fin (2 ^ n)` given by big-endian binary encoding. -/
@[expose] def finTwoPowEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitsToNat x, bitsToNat_lt x⟩
  invFun k := natToBits n k.val
  left_inv x := natToBits_bitsToNat x
  right_inv k := Fin.ext (bitsToNat_natToBits k.isLt)

/-- Lexicographic prefix characterization of `bitsToNat x < k` for `k < 2 ^ n`. -/
theorem bitsToNat_lt_iff {n k : ℕ} (hk : k < 2 ^ n) (x : Fin n → Bool) :
    bitsToNat x < k ↔
      ∃ i : Fin n, natToBits n k i = true ∧
        (∀ j : Fin n, j.val < i.val → x j = natToBits n k j) ∧ x i = false := by
  induction n generalizing k with
  | zero => simp at hk; simp [bitsToNat, hk]
  | succ n ih =>
    rw [bitsToNat_succ]
    have hdiv_lt : k / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hk
    have hmod_lt : k % 2 ^ n < 2 ^ n := Nat.mod_lt k (by positivity)
    have hbit0 : (natToBits (n + 1) k 0).toNat = k / 2 ^ n := by
      simp only [natToBits, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel,
        Nat.testBit, Nat.shiftRight_eq_div_pow]
      match h : k / 2 ^ n with
      | 0 => simp
      | 1 => simp
      | _ + 2 => omega
    have htail_bits : (fun j : Fin n => natToBits (n + 1) k j.succ) = natToBits n (k % 2 ^ n) := by
      funext j
      simp only [natToBits, Fin.val_succ]
      have hidx : n + 1 - 1 - (j.val + 1) = n - 1 - j.val := by omega
      rw [hidx, Nat.testBit_mod_two_pow]
      have hlt : n - 1 - j.val < n := by omega
      simp [hlt]
    have hkd : k = (natToBits (n + 1) k 0).toNat * 2 ^ n + k % 2 ^ n := by
      rw [hbit0, mul_comm]; exact (Nat.div_add_mod k (2 ^ n)).symm
    have htail_lt := bitsToNat_lt (fun j : Fin n => x j.succ)
    constructor
    · intro hlt
      cases hx0 : x 0 <;> cases hk0 : natToBits (n + 1) k 0
      · rw [hk0] at hkd; rw [hx0] at hlt
        simp only [Bool.toNat_false, zero_mul, zero_add] at hkd hlt
        obtain ⟨i', hi1, hi2, hi3⟩ := (ih hmod_lt (fun j : Fin n => x j.succ)).mp (by omega)
        refine ⟨i'.succ, by simpa only [← htail_bits] using hi1, fun j hj => ?_, hi3⟩
        cases j using Fin.cases with
        | zero => rw [hx0, hk0]
        | succ j' =>
          simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hj
          simpa only [← htail_bits] using hi2 j' hj
      · exact ⟨0, hk0, fun j hj => by simp at hj, hx0⟩
      · rw [hk0] at hkd; rw [hx0] at hlt
        simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add] at hkd hlt
        omega
      · rw [hk0] at hkd; rw [hx0] at hlt
        simp only [Bool.toNat_true, one_mul] at hkd hlt
        obtain ⟨i', hi1, hi2, hi3⟩ := (ih hmod_lt (fun j : Fin n => x j.succ)).mp (by omega)
        refine ⟨i'.succ, by simpa only [← htail_bits] using hi1, fun j hj => ?_, hi3⟩
        cases j using Fin.cases with
        | zero => rw [hx0, hk0]
        | succ j' =>
          simp only [Fin.val_succ, Nat.add_lt_add_iff_right] at hj
          simpa only [← htail_bits] using hi2 j' hj
    · rintro ⟨i, hi1, hi2, hi3⟩
      refine Fin.cases ?_ (fun i' => ?_) i hi1 hi2 hi3
      · intro hk0 _ hx0
        rw [hk0] at hkd; rw [hx0] at *
        simp only [Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add] at hkd ⊢
        omega
      · intro hki hagree hxi
        have hx0_eq : x 0 = natToBits (n + 1) k 0 := hagree 0 (by simp)
        have htail_lt' : bitsToNat (fun j : Fin n => x j.succ) < k % 2 ^ n := by
          rw [ih hmod_lt]
          refine ⟨i', by simpa only [← htail_bits] using hki,
            fun j' hj' => by simpa only [← htail_bits] using hagree j'.succ (by simp [hj']), hxi⟩
        rw [hx0_eq]; omega

private def inputWire {n : ℕ} (i : Fin n) : Circuit Unbounded.signature n 1 :=
  Circuit.wiring Unbounded.signature fun _ => i

private def notCircuit {n : ℕ} (c : Circuit Unbounded.signature n 1) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not (fun _ => 0)).comp c

private def litCircuit {n : ℕ} (i : Fin n) (b : Bool) : Circuit Unbounded.signature n 1 :=
  if b then inputWire i else notCircuit (inputWire i)

private def andAllCircuit {n m : ℕ} (cs : Fin m → Circuit Unbounded.signature n 1) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and m) (id : Fin m → Fin m)).comp
    (Circuit.pi cs)

private def orAllCircuit {n m : ℕ} (cs : Fin m → Circuit Unbounded.signature n 1) :
    Circuit Unbounded.signature n 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or m) (id : Fin m → Fin m)).comp
    (Circuit.pi cs)

private theorem eval_litCircuit {n : ℕ} (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    (litCircuit i b).eval Unbounded.interpretation x 0 = decide (x i = b) := by
  cases b <;> simp [litCircuit, inputWire, notCircuit, Unbounded.interpretation_not]

private theorem depthWith_litCircuit_eq_zero {n : ℕ} (i : Fin n) (b : Bool) :
    (litCircuit i b).depthWith Unbounded.andOrCost = 0 := by
  have hw0 : (inputWire i).depthWith Unbounded.andOrCost = 0 :=
    Circuit.depthWith_wiring (σ := Unbounded.signature) Unbounded.andOrCost _
  cases b
  · have h := Circuit.depthWith_comp_le Unbounded.andOrCost
      (Circuit.oneGate (σ := Unbounded.signature) Unbounded.Op.not (fun _ => 0)) (inputWire i)
    simp only [litCircuit, Bool.false_eq_true, ↓reduceIte, notCircuit, Circuit.depthWith_oneGate,
      Unbounded.andOrCost_not, hw0, add_zero] at h ⊢
    exact Nat.eq_zero_of_le_zero h
  · simpa [litCircuit] using hw0

private theorem depthWith_andAllCircuit_le {n m D : ℕ}
    (cs : Fin m → Circuit Unbounded.signature n 1)
    (h : ∀ j, (cs j).depthWith Unbounded.andOrCost ≤ D) :
    (andAllCircuit cs).depthWith Unbounded.andOrCost ≤ D + 1 := by
  have hcomp := Circuit.depthWith_comp_le Unbounded.andOrCost
    (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.and m) (id : Fin m → Fin m))
    (Circuit.pi cs)
  have hpi := Circuit.depthWith_pi_le Unbounded.andOrCost cs h
  simp only [Circuit.depthWith_oneGate, Unbounded.andOrCost_and] at hcomp
  unfold andAllCircuit; omega

private theorem depthWith_orAllCircuit_le {n m D : ℕ}
    (cs : Fin m → Circuit Unbounded.signature n 1)
    (h : ∀ j, (cs j).depthWith Unbounded.andOrCost ≤ D) :
    (orAllCircuit cs).depthWith Unbounded.andOrCost ≤ D + 1 := by
  have hcomp := Circuit.depthWith_comp_le Unbounded.andOrCost
    (Circuit.oneGate (σ := Unbounded.signature) (Unbounded.Op.or m) (id : Fin m → Fin m))
    (Circuit.pi cs)
  have hpi := Circuit.depthWith_pi_le Unbounded.andOrCost cs h
  simp only [Circuit.depthWith_oneGate, Unbounded.andOrCost_or] at hcomp
  unfold orAllCircuit; omega

/-- Depth-`2` post-layer on wires `(x, y, c₁, c₂)` computing
`(c₁ ∧ c₂) ∨ ((bitsToNat x < q ∨ (bitsToNat x = q ∧ bitsToNat y < m)) ∧ ¬c₂)`. -/
def balancedPostLayer (n q m : ℕ) : Circuit Unbounded.signature (n + n + 2) 1 :=
  let wireX : Fin n → Fin (n + n + 2) := fun i => ⟨i.val, by omega⟩
  let wireY : Fin n → Fin (n + n + 2) := fun i => ⟨n + i.val, by omega⟩
  let wireC1 : Fin (n + n + 2) := ⟨n + n, by omega⟩
  let wireC2 : Fin (n + n + 2) := ⟨n + n + 1, by omega⟩
  let branch0 : Circuit Unbounded.signature (n + n + 2) 1 :=
    andAllCircuit (m := 2) (Fin.cases (inputWire wireC1) (fun _ => inputWire wireC2))
  let branch1 : Fin n → Circuit Unbounded.signature (n + n + 2) 1 := fun i =>
    if natToBits n q i then
      andAllCircuit (m := i.val + 2) fun t =>
        if ht : t.val < i.val then
          litCircuit (wireX ⟨t.val, by omega⟩) (natToBits n q ⟨t.val, by omega⟩)
        else if t.val = i.val then
          litCircuit (wireX i) false
        else
          litCircuit wireC2 false
    else
      andAllCircuit (m := 2) (Fin.cases (litCircuit wireC2 true) (fun _ => litCircuit wireC2 false))
  let branch2 : Fin n → Circuit Unbounded.signature (n + n + 2) 1 := fun i =>
    if natToBits n m i then
      andAllCircuit (m := n + i.val + 2) fun t =>
        if ht1 : t.val < n then
          litCircuit (wireX ⟨t.val, ht1⟩) (natToBits n q ⟨t.val, ht1⟩)
        else if ht2 : t.val < n + i.val then
          litCircuit (wireY ⟨t.val - n, by omega⟩) (natToBits n m ⟨t.val - n, by omega⟩)
        else if t.val = n + i.val then
          litCircuit (wireY i) false
        else
          litCircuit wireC2 false
    else
      andAllCircuit (m := 2) (Fin.cases (litCircuit wireC2 true) (fun _ => litCircuit wireC2 false))
  orAllCircuit (m := 1 + n + n) fun idx =>
    if h0 : idx.val = 0 then branch0
    else if h1 : idx.val < 1 + n then branch1 ⟨idx.val - 1, by omega⟩
    else branch2 ⟨idx.val - 1 - n, by omega⟩

private def balancedPreLayer {n : ℕ} (C₁ C₂ : Circuit Unbounded.signature n 1) :
    Circuit Unbounded.signature (n + n) (n + n + 2) :=
  let liftLeft := C₁.comp (Circuit.wiring Unbounded.signature fun i : Fin n => Fin.castAdd n i)
  let liftRight := C₂.comp (Circuit.wiring Unbounded.signature fun i : Fin n => Fin.natAdd n i)
  ((Circuit.wiring Unbounded.signature (id : Fin (n + n) → Fin (n + n))).append liftLeft).append
    liftRight

/-- Exact depth-`(d + 2)` balancing circuit combining `C₁` and `C₂` with lexicographic prefix
cutoffs `(q, m)`. -/
def balancedCircuit {n : ℕ} (C₁ C₂ : Circuit Unbounded.signature n 1) (q m : ℕ) :
    Circuit Unbounded.signature (n + n) 1 :=
  (balancedPostLayer n q m).comp (balancedPreLayer C₁ C₂)

/-- `balancedCircuit C₁ C₂ q m` has `andOrCost`-depth at most `d + 2`. -/
theorem depthWith_balancedCircuit_le {n d : ℕ} (C₁ C₂ : Circuit Unbounded.signature n 1)
    (h1 : C₁.depthWith Unbounded.andOrCost ≤ d) (h2 : C₂.depthWith Unbounded.andOrCost ≤ d)
    (q m : ℕ) :
    (balancedCircuit C₁ C₂ q m).depthWith Unbounded.andOrCost ≤ d + 2 := by
  have hw0 : ∀ {a b : ℕ} (f : Fin b → Fin a),
      (Circuit.wiring Unbounded.signature f).depthWith Unbounded.andOrCost = 0 := fun f =>
    Circuit.depthWith_wiring (σ := Unbounded.signature) Unbounded.andOrCost f
  have hpre : (balancedPreLayer C₁ C₂).depthWith Unbounded.andOrCost ≤ d := by
    unfold balancedPreLayer
    refine (Circuit.depthWith_append_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans
      (max_le ?_ ?_)
    · refine (Circuit.depthWith_append_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans
        (max_le ?_ ?_)
      · rw [hw0]; exact Nat.zero_le d
      · exact (Circuit.depthWith_comp_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans
          (by rw [hw0]; omega)
    · exact (Circuit.depthWith_comp_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans
        (by rw [hw0]; omega)
  have hpost : (balancedPostLayer n q m).depthWith Unbounded.andOrCost ≤ 2 := by
    unfold balancedPostLayer
    refine depthWith_orAllCircuit_le _ fun idx => ?_
    split_ifs
    · exact depthWith_andAllCircuit_le _ fun j =>
        Fin.cases (hw0 _).le (fun _ => (hw0 _).le) j
    · dsimp only; split_ifs
      · exact depthWith_andAllCircuit_le _ fun t => by
          split_ifs <;> exact (depthWith_litCircuit_eq_zero _ _).le
      · exact depthWith_andAllCircuit_le _ fun j => by
          cases j using Fin.cases with
          | zero => simp only [Fin.cases_zero]; exact (depthWith_litCircuit_eq_zero _ _).le
          | succ _ => simp only [Fin.cases_succ]; exact (depthWith_litCircuit_eq_zero _ _).le
    · dsimp only; split_ifs
      · exact depthWith_andAllCircuit_le _ fun t => by
          split_ifs <;> exact (depthWith_litCircuit_eq_zero _ _).le
      · exact depthWith_andAllCircuit_le _ fun j => by
          cases j using Fin.cases with
          | zero => simp only [Fin.cases_zero]; exact (depthWith_litCircuit_eq_zero _ _).le
          | succ _ => simp only [Fin.cases_succ]; exact (depthWith_litCircuit_eq_zero _ _).le
  have hcomp := Circuit.depthWith_comp_le Unbounded.andOrCost (balancedPostLayer n q m)
    (balancedPreLayer C₁ C₂)
  unfold balancedCircuit; omega

/-- Evaluation of `balancedCircuit C₁ C₂ q m` on split inputs `xy : Fin (n + n) → Bool`. -/
theorem eval_balancedCircuit {n q m : ℕ} (hq : q < 2 ^ n) (hm : m < 2 ^ n)
    (C₁ C₂ : Circuit Unbounded.signature n 1) (xy : Fin (n + n) → Bool) :
    let x : Fin n → Bool := fun i => xy (Fin.castAdd n i)
    let y : Fin n → Bool := fun i => xy (Fin.natAdd n i)
    let c1 : Bool := C₁.eval Unbounded.interpretation x 0
    let c2 : Bool := C₂.eval Unbounded.interpretation y 0
    (balancedCircuit C₁ C₂ q m).eval Unbounded.interpretation xy 0 =
      ((c1 && c2) || ((decide (bitsToNat x < q) ||
        (decide (bitsToNat x = q) && decide (bitsToNat y < m))) && !c2)) := by
  intro x y c1 c2
  have hpost : ∀ z : Fin (n + n + 2) → Bool,
      let x' : Fin n → Bool := fun i => z ⟨i.val, by omega⟩
      let y' : Fin n → Bool := fun i => z ⟨n + i.val, by omega⟩
      let c1' : Bool := z ⟨n + n, by omega⟩
      let c2' : Bool := z ⟨n + n + 1, by omega⟩
      (balancedPostLayer n q m).eval Unbounded.interpretation z 0 =
        ((c1' && c2') || ((decide (bitsToNat x' < q) ||
          (decide (bitsToNat x' = q) && decide (bitsToNat y' < m))) && !c2')) := by
    intro z x' y' c1' c2'
    apply Bool.eq_iff_iff.mpr
    simp only [balancedPostLayer, orAllCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
      Circuit.eval_pi, Unbounded.interpretation_or, id_eq, decide_eq_true_eq, Bool.or_eq_true,
      Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨idx, hidx⟩
      by_cases h0 : idx.val = 0
      · simp only [h0, ↓reduceDIte, andAllCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
          Circuit.eval_pi, Unbounded.interpretation_and, id_eq, decide_eq_true_eq] at hidx
        exact Or.inl ⟨hidx 0, hidx 1⟩
      · by_cases h1 : idx.val < 1 + n
        · simp only [h0, h1, ↓reduceDIte] at hidx
          split_ifs at hidx with hqi
          · set i : Fin n := ⟨idx.val - 1, by omega⟩
            have hi_val : i.val = idx.val - 1 := rfl
            simp only [andAllCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
              Unbounded.interpretation_and, id_eq, decide_eq_true_eq] at hidx
            right
            refine ⟨Or.inl ((bitsToNat_lt_iff hq x').mpr ⟨i, hqi, fun j hj => ?_, ?_⟩), ?_⟩
            · have h := hidx ⟨j.val, by omega⟩
              simp only [← hi_val, hj, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq] at h
              exact h
            · have h := hidx ⟨i.val, by omega⟩
              simp only [← hi_val, lt_irrefl, ↓reduceDIte, ↓reduceIte, eval_litCircuit,
                decide_eq_true_eq] at h
              exact h
            · have h := hidx ⟨i.val + 1, by omega⟩
              simp only [← hi_val, show ¬(i.val + 1 < i.val) by omega,
                show ¬(i.val + 1 = i.val) by omega, ↓reduceDIte, ↓reduceIte, eval_litCircuit,
                decide_eq_true_eq] at h
              exact h
          · simp only [andAllCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
              Unbounded.interpretation_and, id_eq, decide_eq_true_eq] at hidx
            have ht := hidx 0; have hf := hidx (Fin.succ 0)
            simp only [Fin.cases_zero, Fin.cases_succ, eval_litCircuit, decide_eq_true_eq] at ht hf
            rw [ht] at hf; exact absurd hf (by decide)
        · simp only [h0, h1, ↓reduceDIte] at hidx
          split_ifs at hidx with hmi
          · set i : Fin n := ⟨idx.val - 1 - n, by omega⟩
            have hi_val : i.val = idx.val - 1 - n := rfl
            simp only [andAllCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
              Unbounded.interpretation_and, id_eq, decide_eq_true_eq] at hidx
            right
            refine ⟨Or.inr ⟨?_, (bitsToNat_lt_iff hm y').mpr ⟨i, hmi, fun j hj => ?_, ?_⟩⟩, ?_⟩
            · have hx_eq : x' = natToBits n q := funext fun j => by
                have h := hidx ⟨j.val, by omega⟩
                simp only [j.isLt, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq] at h
                exact h
              rw [hx_eq, bitsToNat_natToBits hq]
            · have h := hidx ⟨n + j.val, by omega⟩
              simp only [← hi_val, show ¬(n + j.val < n) by omega,
                show n + j.val < n + i.val by omega, ↓reduceDIte,
                show n + j.val - n = j.val by omega, eval_litCircuit,
                decide_eq_true_eq] at h
              exact h
            · have h := hidx ⟨n + i.val, by omega⟩
              simp only [← hi_val, show ¬(n + i.val < n) by omega,
                show ¬(n + i.val < n + i.val) by omega,
                ↓reduceDIte, ↓reduceIte, eval_litCircuit, decide_eq_true_eq] at h
              exact h
            · have h := hidx ⟨n + i.val + 1, by omega⟩
              simp only [← hi_val, show ¬(n + i.val + 1 < n) by omega,
                show ¬(n + i.val + 1 < n + i.val) by omega,
                show ¬(n + i.val + 1 = n + i.val) by omega, ↓reduceDIte, ↓reduceIte,
                eval_litCircuit, decide_eq_true_eq] at h
              exact h
          · simp only [andAllCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
              Unbounded.interpretation_and, id_eq, decide_eq_true_eq] at hidx
            have ht := hidx 0; have hf := hidx (Fin.succ 0)
            simp only [Fin.cases_zero, Fin.cases_succ, eval_litCircuit, decide_eq_true_eq] at ht hf
            rw [ht] at hf; exact absurd hf (by decide)
    · rintro (⟨hc1, hc2⟩ | ⟨(hxlt | ⟨hxeq, hylt⟩), hc2⟩)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [↓reduceDIte, andAllCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
          Circuit.eval_pi, Unbounded.interpretation_and, id_eq, decide_eq_true_eq]
        exact fun j => Fin.cases hc1 (fun _ => hc2) j
      · obtain ⟨i, hqi, hagree, hxi⟩ := (bitsToNat_lt_iff hq x').mp hxlt
        refine ⟨⟨1 + i.val, by omega⟩, ?_⟩
        simp only [show 1 + i.val ≠ 0 by omega, show 1 + i.val < 1 + n by omega, ↓reduceDIte,
          show 1 + i.val - 1 = i.val by omega, hqi, ↓reduceIte, andAllCircuit, Circuit.eval_comp,
          Circuit.eval_oneGate, Circuit.eval_pi, Unbounded.interpretation_and, id_eq,
          decide_eq_true_eq]
        intro t
        by_cases ht : t.val < i.val
        · simp only [ht, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq]
          exact hagree ⟨t.val, by omega⟩ ht
        · by_cases hteq : t.val = i.val
          · simp only [hteq, lt_irrefl, ↓reduceDIte, ↓reduceIte, eval_litCircuit, decide_eq_true_eq]
            exact hxi
          · simp only [ht, hteq, ↓reduceDIte, ↓reduceIte, eval_litCircuit, decide_eq_true_eq]
            exact hc2
      · obtain ⟨i, hmi, hagree, hyi⟩ := (bitsToNat_lt_iff hm y').mp hylt
        have hx_eq : x' = natToBits n q := by rw [← hxeq, natToBits_bitsToNat]
        refine ⟨⟨1 + n + i.val, by omega⟩, ?_⟩
        simp only [show 1 + n + i.val ≠ 0 by omega, show ¬(1 + n + i.val < 1 + n) by omega,
          ↓reduceDIte, show 1 + n + i.val - 1 - n = i.val by omega, hmi, ↓reduceIte, andAllCircuit,
          Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi, Unbounded.interpretation_and,
          id_eq, decide_eq_true_eq]
        intro t
        by_cases ht1 : t.val < n
        · simp only [ht1, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq]
          exact congrFun hx_eq ⟨t.val, ht1⟩
        · by_cases ht2 : t.val < n + i.val
          · simp only [ht1, ht2, ↓reduceDIte, eval_litCircuit, decide_eq_true_eq]
            exact hagree ⟨t.val - n, by omega⟩ (by dsimp only; omega)
          · by_cases hteq : t.val = n + i.val
            · simp only [hteq, show ¬(n + i.val < n) by omega, lt_irrefl, ↓reduceDIte, ↓reduceIte,
                eval_litCircuit, decide_eq_true_eq]
              exact hyi
            · simp only [ht1, ht2, hteq, ↓reduceDIte, ↓reduceIte, eval_litCircuit,
                decide_eq_true_eq]
              exact hc2
  unfold balancedCircuit
  rw [Circuit.eval_comp]
  have hpre_xy : ∀ i : Fin n,
      (balancedPreLayer C₁ C₂).eval Unbounded.interpretation xy ⟨i.val, by omega⟩ = x i ∧
      (balancedPreLayer C₁ C₂).eval Unbounded.interpretation xy ⟨n + i.val, by omega⟩ = y i := by
    intro i; constructor
    · simp only [balancedPreLayer, Circuit.eval_append]
      change Fin.append _ _ (Fin.castAdd 1 (Fin.castAdd 1 (Fin.castAdd n i))) = x i
      rw [Fin.append_left, Fin.append_left]; rfl
    · simp only [balancedPreLayer, Circuit.eval_append]
      change Fin.append _ _ (Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd n i))) = y i
      rw [Fin.append_left, Fin.append_left]; rfl
  have hpre_c1 :
      (balancedPreLayer C₁ C₂).eval Unbounded.interpretation xy ⟨n + n, by omega⟩ = c1 := by
    simp only [balancedPreLayer, Circuit.eval_append]
    change Fin.append _ _ (Fin.castAdd 1 (Fin.natAdd (n + n) 0)) = c1
    rw [Fin.append_left, Fin.append_right, Circuit.eval_comp]; rfl
  have hpre_c2 :
      (balancedPreLayer C₁ C₂).eval Unbounded.interpretation xy ⟨n + n + 1, by omega⟩ = c2 := by
    simp only [balancedPreLayer, Circuit.eval_append]
    change Fin.append _ _ (Fin.natAdd (n + n + 1) 0) = c2
    rw [Fin.append_right, Circuit.eval_comp]; rfl
  have hx_fun :
      (fun i : Fin n =>
          (balancedPreLayer C₁ C₂).eval Unbounded.interpretation xy ⟨i.val, by omega⟩) =
        x := funext fun i => (hpre_xy i).1
  have hy_fun :
      (fun i : Fin n =>
          (balancedPreLayer C₁ C₂).eval Unbounded.interpretation xy ⟨n + i.val, by omega⟩) = y :=
    funext fun i => (hpre_xy i).2
  simpa only [hx_fun, hy_fun, hpre_c1, hpre_c2] using
    hpost ((balancedPreLayer C₁ C₂).eval Unbounded.interpretation xy)

/-- Exact accepting-input counting formula for `balancedCircuit C₁ C₂ q m`. -/
theorem card_eval_balancedCircuit_eq {n q m : ℕ} (hq : q < 2 ^ n) (hm : m < 2 ^ n)
    (C₁ C₂ : Circuit Unbounded.signature n 1) :
    #(Finset.univ.filter fun xy : Fin (n + n) → Bool =>
        (balancedCircuit C₁ C₂ q m).eval Unbounded.interpretation xy 0 = true) =
      #(Finset.univ.filter fun x : Fin n → Bool => C₁.eval Unbounded.interpretation x 0 = true) *
        #(Finset.univ.filter fun y : Fin n → Bool => C₂.eval Unbounded.interpretation y 0 = true) +
      q * #(Finset.univ.filter fun y : Fin n → Bool =>
        C₂.eval Unbounded.interpretation y 0 = false) +
      #(Finset.univ.filter fun y : Fin n → Bool =>
        C₂.eval Unbounded.interpretation y 0 = false ∧ bitsToNat y < m) := by
  let splitEquiv : (Fin (n + n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun xy => (fun i => xy (Fin.castAdd n i), fun i => xy (Fin.natAdd n i))
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun xy => funext fun i =>
        Fin.addCases (fun _ => by simp only [Fin.addCases_left])
          (fun _ => by simp only [Fin.addCases_right]) i
      right_inv := fun ⟨_, _⟩ => by ext i <;> simp only [Fin.addCases_left, Fin.addCases_right] }
  set A1 := Finset.univ.filter fun x : Fin n → Bool => C₁.eval Unbounded.interpretation x 0 = true
  set B1 := Finset.univ.filter fun y : Fin n → Bool => C₂.eval Unbounded.interpretation y 0 = true
  set B0 := Finset.univ.filter fun y : Fin n → Bool => C₂.eval Unbounded.interpretation y 0 = false
  set Xlt := Finset.univ.filter fun x : Fin n → Bool => bitsToNat x < q
  set Ylt := Finset.univ.filter fun y : Fin n → Bool =>
    C₂.eval Unbounded.interpretation y 0 = false ∧ bitsToNat y < m
  have hXlt_card : #Xlt = q := by
    refine (Finset.card_bij (fun x _ => bitsToNat x) ?_ ?_ ?_).trans (Finset.card_range q)
    · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x1 _ x2 _ h; exact (finTwoPowEquiv n).injective (Fin.ext h)
    · intro k hk
      have hk_lt : k < 2 ^ n := lt_trans (Finset.mem_range.mp hk) hq
      exact ⟨natToBits n k, by simp [Xlt, bitsToNat_natToBits hk_lt, Finset.mem_range.mp hk],
        bitsToNat_natToBits hk_lt⟩
  let S1 := A1 ×ˢ B1
  let S2 := Xlt ×ˢ B0
  let S3 := ({natToBits n q} : Finset (Fin n → Bool)) ×ˢ Ylt
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
    have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
    have hb0 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
    rw [hb1] at hb0; exact absurd hb0 (by decide)
  have hdisj13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h3 => by
    have hb1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
    have hb0 := (Finset.mem_filter.mp (Finset.mem_product.mp h3).2).2.1
    rw [hb1] at hb0; exact absurd hb0 (by decide)
  have hdisj23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun ⟨_, _⟩ h2 h3 => by
    have hxlt := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    have hxeq := Finset.mem_singleton.mp (Finset.mem_product.mp h3).1
    rw [hxeq, bitsToNat_natToBits hq] at hxlt; omega
  have hbij :
      #(Finset.univ.filter fun xy : Fin (n + n) → Bool =>
          (balancedCircuit C₁ C₂ q m).eval Unbounded.interpretation xy 0 = true) =
        #((S1 ∪ S2) ∪ S3) := by
    refine Finset.card_bij (fun xy _ => splitEquiv xy) ?_
      (fun _ _ _ _ h => splitEquiv.injective h) ?_
    · intro xy hxy
      have hev := (Finset.mem_filter.mp hxy).2
      rw [eval_balancedCircuit hq hm] at hev
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hev
      simp only [Finset.mem_union, S1, S2, S3, Finset.mem_product, A1, B1, B0, Xlt, Ylt,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, splitEquiv,
        Equiv.coe_fn_mk]
      rcases hev with ⟨h1, h2⟩ | ⟨hleft | ⟨hxeq, hylt⟩, h2⟩
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
      · exact Or.inl (Or.inr ⟨hleft, h2⟩)
      · exact Or.inr ⟨by rw [← hxeq, natToBits_bitsToNat], h2, hylt⟩
    · intro p hp
      refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eval_balancedCircuit hq hm]
      have hx : (fun i : Fin n => splitEquiv.symm p (Fin.castAdd n i)) = p.1 :=
        funext fun i => by simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_left]
      have hy : (fun i : Fin n => splitEquiv.symm p (Fin.natAdd n i)) = p.2 :=
        funext fun i => by simp only [splitEquiv, Equiv.coe_fn_symm_mk, Fin.addCases_right]
      rw [hx, hy]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      simp only [Finset.mem_union, S1, S2, S3, Finset.mem_product, A1, B1, B0, Xlt, Ylt,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hp
      rcases hp with (⟨h1, h2⟩ | ⟨hxlt, h2⟩) | ⟨hxeq, h2, hylt⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨Or.inl hxlt, h2⟩
      · exact Or.inr ⟨Or.inr ⟨by rw [hxeq, bitsToNat_natToBits hq], hylt⟩, h2⟩
  rw [hbij, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    Finset.card_union_of_disjoint hdisj12]
  simp only [S1, S2, S3, Finset.card_product, Finset.card_singleton, one_mul, hXlt_card]

/-- Coalition-influence upper bound for `balancedCircuit C₁ C₂ q m` under the uniform distribution:
`I_Q(C') ≤ I_{Q₁}(C₁) + I_{Q₂}(C₂) + P[C₂ = false]`. -/
theorem coalitionInfluence_balancedCircuit_le {n q m : ℕ} (hq : q < 2 ^ n) (hm : m < 2 ^ n)
    (C₁ C₂ : Circuit Unbounded.signature n 1) (Q : Finset (Fin (n + n))) :
    let Q₁ : Finset (Fin n) := Finset.univ.filter fun i => Fin.castAdd n i ∈ Q
    let Q₂ : Finset (Fin n) := Finset.univ.filter fun i => Fin.natAdd n i ∈ Q
    coalitionInfluence (uniformOfFintype (Fin (n + n) → Bool)) Q
        (fun xy => (balancedCircuit C₁ C₂ q m).eval Unbounded.interpretation xy 0) ≤
      coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q₁
        (fun x => C₁.eval Unbounded.interpretation x 0) +
      coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q₂
        (fun y => C₂.eval Unbounded.interpretation y 0) +
      𝔼 y : Fin n → Bool, if C₂.eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0 := by
  intro Q₁ Q₂
  let f' : (Fin (n + n) → Bool) → Bool :=
    fun xy => (balancedCircuit C₁ C₂ q m).eval Unbounded.interpretation xy 0
  let f₁ : (Fin n → Bool) → Bool := fun x => C₁.eval Unbounded.interpretation x 0
  let f₂ : (Fin n → Bool) → Bool := fun y => C₂.eval Unbounded.interpretation y 0
  have hpt : ∀ xy : Fin (n + n) → Bool,
      let x : Fin n → Bool := fun i => xy (Fin.castAdd n i)
      let y : Fin n → Bool := fun i => xy (Fin.natAdd n i)
      IsUndetermined Q f' xy → IsUndetermined Q₁ f₁ x ∨ IsUndetermined Q₂ f₂ y ∨ f₂ y = false := by
    intro xy x y hxy
    by_contra hnot
    push Not at hnot
    obtain ⟨h1, h2, h2t⟩ := hnot
    have hf2_true : f₂ y = true := by cases h : f₂ y <;> simp_all
    obtain ⟨z0, z1, hz0, hz1, hne⟩ := hxy
    let x0 : Fin n → Bool := fun i => z0 (Fin.castAdd n i)
    let y0 : Fin n → Bool := fun i => z0 (Fin.natAdd n i)
    let x1 : Fin n → Bool := fun i => z1 (Fin.castAdd n i)
    let y1 : Fin n → Bool := fun i => z1 (Fin.natAdd n i)
    have hx0_eq : ∀ i ∉ Q₁, x0 i = x i := fun i hi => hz0 _ (by simpa [Q₁] using hi)
    have hx1_eq : ∀ i ∉ Q₁, x1 i = x i := fun i hi => hz1 _ (by simpa [Q₁] using hi)
    have hy0_eq : ∀ i ∉ Q₂, y0 i = y i := fun i hi => hz0 _ (by simpa [Q₂] using hi)
    have hy1_eq : ∀ i ∉ Q₂, y1 i = y i := fun i hi => hz1 _ (by simpa [Q₂] using hi)
    have hf1_eq : f₁ x0 = f₁ x1 := by by_contra hne1; exact h1 ⟨x0, x1, hx0_eq, hx1_eq, hne1⟩
    have hf2_y0 : f₂ y0 = f₂ y := by by_contra hne2; exact h2 ⟨y0, y, hy0_eq, fun _ _ => rfl, hne2⟩
    have hf2_y1 : f₂ y1 = f₂ y := by by_contra hne2; exact h2 ⟨y1, y, hy1_eq, fun _ _ => rfl, hne2⟩
    apply hne
    simp only [f', eval_balancedCircuit hq hm]
    change ((f₁ x0 && f₂ y0) || (_ && !f₂ y0)) = ((f₁ x1 && f₂ y1) || (_ && !f₂ y1))
    rw [hf2_y0, hf2_y1, hf2_true, hf1_eq]; simp
  let splitEquiv : (Fin (n + n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
    { toFun := fun xy => (fun i => xy (Fin.castAdd n i), fun i => xy (Fin.natAdd n i))
      invFun := fun p => Fin.addCases p.1 p.2
      left_inv := fun xy => funext fun i =>
        Fin.addCases (fun _ => by simp only [Fin.addCases_left])
          (fun _ => by simp only [Fin.addCases_right]) i
      right_inv := fun ⟨_, _⟩ => by ext i <;> simp only [Fin.addCases_left, Fin.addCases_right] }
  have hexp_unif : ∀ {k : ℕ} (g : (Fin k → Bool) → ℝ),
      ∑ z : Fin k → Bool, (uniformOfFintype (Fin k → Bool) z).toReal * g z =
        𝔼 z : Fin k → Bool, g z := fun g =>
    Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul g
  change ∑ xy, (uniformOfFintype _ xy).toReal * (if IsUndetermined Q f' xy then (1 : ℝ) else 0) ≤
    (∑ x, (uniformOfFintype _ x).toReal * (if IsUndetermined Q₁ f₁ x then (1 : ℝ) else 0)) +
    (∑ y, (uniformOfFintype _ y).toReal * (if IsUndetermined Q₂ f₂ y then (1 : ℝ) else 0)) +
    𝔼 y : Fin n → Bool, if f₂ y = false then (1 : ℝ) else 0
  rw [hexp_unif, hexp_unif, hexp_unif]
  have hle_pt : ∀ xy : Fin (n + n) → Bool,
      (if IsUndetermined Q f' xy then (1 : ℝ) else 0) ≤
        (if IsUndetermined Q₁ f₁ (splitEquiv xy).1 then (1 : ℝ) else 0) +
        (if IsUndetermined Q₂ f₂ (splitEquiv xy).2 then (1 : ℝ) else 0) +
        (if f₂ (splitEquiv xy).2 = false then (1 : ℝ) else 0) := by
    intro xy
    by_cases h : IsUndetermined Q f' xy
    · rw [ite_eq_left h]
      simp only [splitEquiv, Equiv.coe_fn_mk]
      rcases hpt xy h with h1 | h2 | h3
      · rw [ite_eq_left h1]; split_ifs <;> norm_num
      · rw [ite_eq_left h2]; split_ifs <;> norm_num
      · rw [ite_eq_left h3]; split_ifs <;> norm_num
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  calc 𝔼 xy : Fin (n + n) → Bool, (if IsUndetermined Q f' xy then (1 : ℝ) else 0)
      ≤ 𝔼 xy : Fin (n + n) → Bool,
          ((if IsUndetermined Q₁ f₁ (splitEquiv xy).1 then (1 : ℝ) else 0) +
           (if IsUndetermined Q₂ f₂ (splitEquiv xy).2 then (1 : ℝ) else 0) +
           (if f₂ (splitEquiv xy).2 = false then (1 : ℝ) else 0)) :=
        Finset.expect_le_expect fun xy _ => hle_pt xy
    _ = 𝔼 p : (Fin n → Bool) × (Fin n → Bool),
          ((if IsUndetermined Q₁ f₁ p.1 then (1 : ℝ) else 0) +
           (if IsUndetermined Q₂ f₂ p.2 then (1 : ℝ) else 0) +
           (if f₂ p.2 = false then (1 : ℝ) else 0)) :=
        Fintype.expect_equiv splitEquiv _ _ (fun _ => rfl)
    _ = (𝔼 p : (Fin n → Bool) × (Fin n → Bool), if IsUndetermined Q₁ f₁ p.1 then (1 : ℝ) else 0) +
        (𝔼 p : (Fin n → Bool) × (Fin n → Bool), if IsUndetermined Q₂ f₂ p.2 then (1 : ℝ) else 0) +
        (𝔼 p : (Fin n → Bool) × (Fin n → Bool), if f₂ p.2 = false then (1 : ℝ) else 0) := by
        rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
    _ = (𝔼 x : Fin n → Bool, if IsUndetermined Q₁ f₁ x then (1 : ℝ) else 0) +
        (𝔼 y : Fin n → Bool, if IsUndetermined Q₂ f₂ y then (1 : ℝ) else 0) +
        (𝔼 y : Fin n → Bool, if f₂ y = false then (1 : ℝ) else 0) := by
        rw [Fintype.expect_comp_fst (f := fun x => if IsUndetermined Q₁ f₁ x then (1 : ℝ) else 0),
          Fintype.expect_comp_snd (f := fun y => if IsUndetermined Q₂ f₂ y then (1 : ℝ) else 0),
          Fintype.expect_comp_snd (f := fun y => if f₂ y = false then (1 : ℝ) else 0)]

private theorem exists_prefix_count_eq {n : ℕ} (S : Finset (Fin n → Bool)) {r : ℕ} (hr : r < #S) :
    ∃ m : ℕ, m < 2 ^ n ∧ #(S.filter fun y => bitsToNat y < m) = r := by
  let g : ℕ → ℕ := fun m => #(S.filter fun y => bitsToNat y < m)
  have hg0 : g 0 = 0 := by simp [g]
  have hg_top : g (2 ^ n) = #S := by
    have hfilt : S.filter (fun y => bitsToNat y < 2 ^ n) = S :=
      Finset.filter_true_of_mem fun y _ => bitsToNat_lt y
    simp [g, hfilt]
  have hg_step : ∀ m : ℕ, g (m + 1) ≤ g m + 1 := by
    intro m
    by_cases hm : m < 2 ^ n
    · have hsub : S.filter (fun y => bitsToNat y < m + 1) ⊆
          insert (natToBits n m) (S.filter fun y => bitsToNat y < m) := by
        intro y hy
        obtain ⟨hyS, hylt⟩ := Finset.mem_filter.mp hy
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hylt) with hlt | heq
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS, hlt⟩)
        · exact Finset.mem_insert.mpr (Or.inl (by rw [← heq, natToBits_bitsToNat]))
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · have heq : S.filter (fun y => bitsToNat y < m + 1) = S.filter (fun y => bitsToNat y < m) := by
        ext y; simp only [Finset.mem_filter]
        have := bitsToNat_lt y
        constructor <;> rintro ⟨h1, _⟩ <;> exact ⟨h1, by omega⟩
      simp only [g, heq]; omega
  have hex : ∃ m : ℕ, r ≤ g m := ⟨2 ^ n, by omega⟩
  set m0 := Nat.find hex
  have hm0_ge : r ≤ g m0 := Nat.find_spec hex
  have hm0_lt_top : m0 < 2 ^ n := by
    by_contra hge
    have hle : m0 ≤ 2 ^ n := Nat.find_min' hex (by omega)
    have heq : m0 = 2 ^ n := by omega
    rcases Nat.eq_zero_or_pos r with rfl | _
    · have : m0 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' hex (by omega))
      have : (2 : ℕ) ^ n > 0 := by positivity
      omega
    · have h2pos : 0 < 2 ^ n := by positivity
      have hprev : g (2 ^ n - 1) < r :=
        Nat.lt_of_not_ge (Nat.find_min hex (by omega))
      have hstep := hg_step (2 ^ n - 1)
      have hsub1 : (2 ^ n - 1) + 1 = 2 ^ n := by omega
      rw [hsub1, hg_top] at hstep; omega
  have hm0_eq : g m0 = r := by
    rcases Nat.eq_zero_or_pos m0 with hm0_0 | _
    · rw [hm0_0, hg0] at hm0_ge ⊢; omega
    · have hprev : g (m0 - 1) < r := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
      have hstep := hg_step (m0 - 1)
      rw [show (m0 - 1) + 1 = m0 by omega] at hstep; omega
  exact ⟨m0, hm0_lt_top, hm0_eq⟩

/-- Generic depth-preserving exact balancing theorem for unbounded-fan-in Boolean circuits: given
depth-`≤ d` circuits `C₁, C₂` on `n ≥ 1` inputs with `|𝔼[C₁] - 1 / 2| < ε₁` and
`𝔼[C₂] < 1 - 2 ε₁`, there exist cutoffs `q, m < 2 ^ n` such that `balancedCircuit C₁ C₂ q m` has
depth `≤ d + 2`, exact uniform expectation `1 / 2`, and coalition influence bounded by
`I_{Q₁}(C₁) + I_{Q₂}(C₂) + P[C₂ = false]`. -/
theorem exists_exact_balanced_circuit {n d : ℕ} (hn : 1 ≤ n)
    (C₁ C₂ : Circuit Unbounded.signature n 1)
    (hd1 : C₁.depthWith Unbounded.andOrCost ≤ d) (hd2 : C₂.depthWith Unbounded.andOrCost ≤ d)
    {ε₁ : ℝ}
    (hC1 : |(𝔼 x : Fin n → Bool,
        if C₁.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) - 1 / 2| < ε₁)
    (hC2 : (𝔼 y : Fin n → Bool,
        if C₂.eval Unbounded.interpretation y 0 = true then (1 : ℝ) else 0) < 1 - 2 * ε₁) :
    ∃ q m : ℕ, q < 2 ^ n ∧ m < 2 ^ n ∧
      let C' := balancedCircuit C₁ C₂ q m
      C'.depthWith Unbounded.andOrCost ≤ d + 2 ∧
      (𝔼 xy : Fin (n + n) → Bool,
          if C'.eval Unbounded.interpretation xy 0 = true then (1 : ℝ) else 0) = 1 / 2 ∧
      ∀ Q : Finset (Fin (n + n)),
        let Q₁ : Finset (Fin n) := Finset.univ.filter fun i => Fin.castAdd n i ∈ Q
        let Q₂ : Finset (Fin n) := Finset.univ.filter fun i => Fin.natAdd n i ∈ Q
        coalitionInfluence (uniformOfFintype (Fin (n + n) → Bool)) Q
            (fun xy => C'.eval Unbounded.interpretation xy 0) ≤
          coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q₁
            (fun x => C₁.eval Unbounded.interpretation x 0) +
          coalitionInfluence (uniformOfFintype (Fin n → Bool)) Q₂
            (fun y => C₂.eval Unbounded.interpretation y 0) +
          𝔼 y : Fin n → Bool,
            if C₂.eval Unbounded.interpretation y 0 = false then (1 : ℝ) else 0 := by
  set a : ℕ :=
    #(Finset.univ.filter fun x : Fin n → Bool => C₁.eval Unbounded.interpretation x 0 = true)
  set b : ℕ :=
    #(Finset.univ.filter fun y : Fin n → Bool => C₂.eval Unbounded.interpretation y 0 = false)
  set b1 : ℕ :=
    #(Finset.univ.filter fun y : Fin n → Bool => C₂.eval Unbounded.interpretation y 0 = true)
  have hb_sum : b + b1 = 2 ^ n := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun y => C₂.eval Unbounded.interpretation y 0 = false)
    have hnot :
        (Finset.univ.filter fun y : Fin n → Bool =>
            ¬C₂.eval Unbounded.interpretation y 0 = false) =
          Finset.univ.filter fun y : Fin n → Bool =>
            C₂.eval Unbounded.interpretation y 0 = true := by
      ext y; simp only [mem_filter, mem_univ, true_and]
      cases C₂.eval Unbounded.interpretation y 0 <;> simp
    rw [hnot, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hadd
    exact hadd
  have ha_eq :
      (𝔼 x : Fin n → Bool,
          if C₁.eval Unbounded.interpretation x 0 = true then (1 : ℝ) else 0) =
        (a : ℝ) / (2 : ℝ) ^ n := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; push_cast; rfl
  have hb1_eq :
      (𝔼 y : Fin n → Bool,
          if C₂.eval Unbounded.interpretation y 0 = true then (1 : ℝ) else 0) =
        (b1 : ℝ) / (2 : ℝ) ^ n := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]; push_cast; rfl
  rw [ha_eq] at hC1; rw [hb1_eq] at hC2
  set N2 : ℝ := (2 : ℝ) ^ n
  have hN2_pos : 0 < N2 := by positivity
  set δ : ℝ := (a : ℝ) / N2 - 1 / 2
  set μ : ℝ := (b : ℝ) / N2
  have hμ_eq : 1 - μ = (b1 : ℝ) / N2 := by
    have hcast : (b : ℝ) + (b1 : ℝ) = N2 := by dsimp only [N2]; exact_mod_cast hb_sum
    dsimp only [μ]; field_simp [hN2_pos.ne']; linarith
  have hμ_gt : 2 * ε₁ < μ := by linarith
  have hμ_pos : 0 < μ := by have : 0 ≤ |δ| := abs_nonneg _; linarith
  have hb_pos : 0 < b := Nat.cast_pos.mp ((div_pos_iff_of_pos_right hN2_pos).mp hμ_pos)
  have hhalf_eq : 2 ^ (2 * n - 1) * 2 = 2 ^ (n + n) := by
    rw [← pow_succ, show 2 * n - 1 + 1 = n + n by omega]
  have hhalf_r : (1 / 2 : ℝ) * (N2 * N2) = (2 : ℝ) ^ (2 * n - 1) := by
    have hcast : ((2 ^ (2 * n - 1) : ℕ) : ℝ) * 2 = ((2 ^ (n + n) : ℕ) : ℝ) := by
      exact_mod_cast hhalf_eq
    push_cast at hcast; dsimp only [N2]; rw [← pow_add] at *; linarith
  have hμ_le1 : μ ≤ 1 := by
    dsimp only [μ]; rw [div_le_one hN2_pos]; dsimp only [N2]; exact_mod_cast (by omega : b ≤ 2 ^ n)
  have h1μ : 0 ≤ 1 - μ := sub_nonneg.mpr hμ_le1
  have hlo_nat : a * b1 < 2 ^ (2 * n - 1) := by
    have h1 : (a : ℝ) * (b1 : ℝ) / (N2 * N2) = (1 / 2 + δ) * (1 - μ) := by
      have ha_r : (a : ℝ) / N2 = 1 / 2 + δ := by dsimp only [δ]; ring
      calc (a : ℝ) * (b1 : ℝ) / (N2 * N2) = ((a : ℝ) / N2) * ((b1 : ℝ) / N2) := by ring
        _ = (1 / 2 + δ) * (1 - μ) := by rw [ha_r, hμ_eq]
    have h2 : (1 / 2 + δ) * (1 - μ) < 1 / 2 := by
      have hδ_le : δ < μ / 2 := by linarith [(abs_lt.mp hC1).2]
      have hprod : (1 / 2 + δ) * (1 - μ) - 1 / 2 = δ * (1 - μ) - μ / 2 := by ring
      have hδ1μ : δ * (1 - μ) < μ / 2 := by
        rcases le_or_gt δ 0 with hδ0 | hδpos
        · have : δ * (1 - μ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ0 h1μ; linarith
        · calc δ * (1 - μ) ≤ δ * 1 := mul_le_mul_of_nonneg_left (by linarith) hδpos.le
            _ = δ := mul_one _
            _ < μ / 2 := hδ_le
      linarith
    have hmul := (div_lt_iff₀ (mul_pos hN2_pos hN2_pos)).mp (h1.trans_lt h2)
    have hreal : (a : ℝ) * (b1 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by linarith
    exact_mod_cast hreal
  have hhi_nat : 2 ^ (2 * n - 1) < a * b1 + 2 ^ n * b := by
    have h1 : ((a : ℝ) * (b1 : ℝ) + N2 * (b : ℝ)) / (N2 * N2) = (1 / 2 + δ) * (1 - μ) + μ := by
      have ha_r : (a : ℝ) / N2 = 1 / 2 + δ := by dsimp only [δ]; ring
      calc ((a : ℝ) * (b1 : ℝ) + N2 * (b : ℝ)) / (N2 * N2)
          = ((a : ℝ) / N2) * ((b1 : ℝ) / N2) + (b : ℝ) / N2 := by field_simp [hN2_pos.ne']
        _ = (1 / 2 + δ) * (1 - μ) + μ := by rw [ha_r, hμ_eq]
    have h2 : 1 / 2 < (1 / 2 + δ) * (1 - μ) + μ := by
      have hδ_ge : -(μ / 2) < δ := by linarith [(abs_lt.mp hC1).1]
      have hprod : (1 / 2 + δ) * (1 - μ) + μ - 1 / 2 = μ / 2 + δ * (1 - μ) := by ring
      have hδ1μ : -(μ / 2) < δ * (1 - μ) := by
        rcases le_or_gt 0 δ with hδ0 | hδneg
        · have : 0 ≤ δ * (1 - μ) := mul_nonneg hδ0 h1μ; linarith
        · have : (-δ) * (1 - μ) ≤ (-δ) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
      linarith
    have hmul := (lt_div_iff₀ (mul_pos hN2_pos hN2_pos)).mp (h2.trans_eq h1.symm)
    have hreal : (2 : ℝ) ^ (2 * n - 1) < (a : ℝ) * (b1 : ℝ) + (2 : ℝ) ^ n * (b : ℝ) := by
      dsimp only [N2] at hmul; linarith
    exact_mod_cast hreal
  set Ntarget : ℕ := 2 ^ (2 * n - 1) - a * b1
  set q : ℕ := Ntarget / b
  set r : ℕ := Ntarget % b
  have hq_lt : q < 2 ^ n := (Nat.div_lt_iff_lt_mul hb_pos).mpr (by omega)
  have hr_lt : r < b := Nat.mod_lt Ntarget hb_pos
  obtain ⟨m, hm_lt, hm_cnt⟩ := exists_prefix_count_eq
    (Finset.univ.filter fun y : Fin n → Bool => C₂.eval Unbounded.interpretation y 0 = false) hr_lt
  refine ⟨q, m, hq_lt, hm_lt, depthWith_balancedCircuit_le C₁ C₂ hd1 hd2 q m, ?_, ?_⟩
  · rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, card_eval_balancedCircuit_eq hq_lt hm_lt]
    have hfilt_eq :
        (Finset.univ.filter fun y : Fin n → Bool =>
            C₂.eval Unbounded.interpretation y 0 = false ∧ bitsToNat y < m) =
          (Finset.univ.filter fun y : Fin n → Bool =>
            C₂.eval Unbounded.interpretation y 0 = false).filter fun y => bitsToNat y < m := by
      ext y; simp
    rw [hfilt_eq, hm_cnt]
    have hdiv_mod : q * b + r = Ntarget := by rw [mul_comm]; exact Nat.div_add_mod Ntarget b
    have htot : a * b1 + q * b + r = 2 ^ (2 * n - 1) := by omega
    change ((a * b1 + q * b + r : ℕ) : ℝ) / ((2 ^ (n + n) : ℕ) : ℝ) = 1 / 2
    rw [htot, ← hhalf_eq]; push_cast
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n - 1) := by positivity
    field_simp [h2pos.ne']
  · exact coalitionInfluence_balancedCircuit_le hq_lt hm_lt C₁ C₂

end CslibFrontier.Computability.Circuit.Boolean.Unbounded
