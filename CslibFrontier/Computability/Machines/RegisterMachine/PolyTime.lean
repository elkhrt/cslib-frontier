module

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Data.Nat.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith


/-!
# Integer Register Machines and Polynomial-Time Simulation on Multi-Tape Turing Machines

This module defines an integer register machine (goto program) model with addition, subtraction,
boolean constant assignment, nonnegative conditional branching, and halting over `k + 1` integer
registers `R_0, ..., R_k`, together with binary bit-length measures (`natBitLength`, `bitLength`,
`tupleBitLength`) and a polynomial-time simulation proving that every function computable in
polynomial time on a register machine is computable in polynomial time on a multi-tape Turing
machine (`Turing.MultiTapeTM.ComputableInPolyTime`).

## Main definitions

* `CslibFrontier.Computability.Machines.RegisterMachine.natBitLength`, `bitLength`,
  `tupleBitLength`: positive binary bit-length `ℓ(n) = max 1 n.size` and tuple bit-length.
* `CslibFrontier.Computability.Machines.RegisterMachine.RegInstr`, `RegMachine`, `RegConfig`:
  syntax and operational semantics of integer register machines.
* `CslibFrontier.Computability.Machines.RegisterMachine.ComputableInPolyTimeRM`: polynomial-time
  register-machine computability for functions `(Fin p → ℕ) → ℤ`.

## Main results

* `CslibFrontier.Computability.Machines.RegisterMachine.computableInPolyTime_of_rm`: every
  polynomial-time register-machine function is computable in polynomial time on a multi-tape Turing
  machine.
-/

public section

namespace CslibFrontier.Computability.Machines.RegisterMachine

open Turing.MultiTapeTM

section BitLength

/-- Binary bit-length `ℓ(n) = max 1 n.size` of a natural number (`ℓ(0) = ℓ(1) = 1`). -/
def natBitLength (n : ℕ) : ℕ :=
  max 1 n.size

/-- Binary bit-length `ℓ(z) = ℓ(|z|)` of an integer `z : ℤ`. -/
def bitLength (z : ℤ) : ℕ :=
  natBitLength z.natAbs

/-- Sum of binary bit-lengths `∑ i, natBitLength (x i)` of a tuple `x : Fin p → ℕ`. -/
def tupleBitLength {p : ℕ} (x : Fin p → ℕ) : ℕ :=
  ∑ i : Fin p, natBitLength (x i)

theorem tupleBitLength_eq {p : ℕ} (x : Fin p → ℕ) :
    tupleBitLength x = ∑ i : Fin p, natBitLength (x i) := by
  rfl

theorem natBitLength_le_tupleBitLength {p : ℕ} (x : Fin p → ℕ) (i : Fin p) :
    natBitLength (x i) ≤ tupleBitLength x :=
  Finset.single_le_sum (f := fun j ↦ natBitLength (x j)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

@[simp]
theorem natBitLength_zero : natBitLength 0 = 1 := by
  simp [natBitLength]

@[simp]
theorem natBitLength_one : natBitLength 1 = 1 := by
  simp [natBitLength]

theorem natBitLength_pos (n : ℕ) : 1 ≤ natBitLength n :=
  le_max_left 1 n.size

theorem natBitLength_eq_size_of_pos {n : ℕ} (hn : 0 < n) : natBitLength n = n.size := by
  unfold natBitLength
  have h : 1 ≤ n.size := Nat.size_pos.mpr hn
  exact max_eq_right h

theorem natBitLength_mono {a b : ℕ} (h : a ≤ b) : natBitLength a ≤ natBitLength b :=
  max_le_max_left 1 (Nat.size_le_size h)

theorem natBitLength_le_size_add_one (n : ℕ) : natBitLength n ≤ n.size + 1 := by
  unfold natBitLength
  omega

theorem size_le_natBitLength (n : ℕ) : n.size ≤ natBitLength n :=
  le_max_right 1 n.size

theorem natBitLength_two_pow (k : ℕ) : natBitLength (2 ^ k) = k + 1 := by
  rw [natBitLength_eq_size_of_pos (Nat.two_pow_pos k), Nat.size_pow]

theorem natBitLength_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    natBitLength (2 ^ k - 1) = k := by
  have hpos : 0 < 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  rw [natBitLength_eq_size_of_pos hpos]
  apply le_antisymm
  · rw [Nat.size_le]
    omega
  · by_contra hlt
    push Not at hlt
    have h1 : (2 ^ k - 1).size ≤ k - 1 := by omega
    have h2 : 2 ^ k - 1 < 2 ^ (k - 1) := Nat.size_le.mp h1
    have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h4 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega

theorem bitLength_eq (z : ℤ) : bitLength z = natBitLength z.natAbs := by
  rfl

theorem bitLength_natCast (n : ℕ) : bitLength (n : ℤ) = natBitLength n := by
  simp [bitLength]

theorem bitLength_pos (z : ℤ) : 1 ≤ bitLength z :=
  natBitLength_pos z.natAbs

theorem lt_two_pow_natBitLength (n : ℕ) : n < 2 ^ natBitLength n := by
  calc n < 2 ^ n.size := Nat.lt_size_self n
  _ ≤ 2 ^ natBitLength n := Nat.pow_le_pow_right (by norm_num) (size_le_natBitLength n)

theorem two_pow_natBitLength_sub_one_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (natBitLength n - 1) ≤ n := by
  rw [natBitLength_eq_size_of_pos hn]
  by_contra hlt
  push Not at hlt
  have hs : n.size ≤ n.size - 1 := Nat.size_le.mpr hlt
  have hpos : 1 ≤ n.size := Nat.size_pos.mpr hn
  omega

/-- Computing `natBitLength` in unary is polynomial-time from binary `encNat`. -/
theorem computableInPolyTime_natBitLength_unary :
    ComputableInPolyTime natBitLength encNat encUnary := by
  have h : ComputableInPolyTime (fun n : ℕ ↦ max 1 n.size) encNat encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.const (encOut := encUnary) 1).pair
        ComputableInPolyTime.binary_size)
  exact h

/-- Computing `tupleBitLength` in unary is polynomial-time from `encPi encNat`. -/
theorem computableInPolyTime_tupleBitLength_unary (p : ℕ) :
    ComputableInPolyTime (tupleBitLength (p := p)) (encPi encNat) encUnary := by
  have haux : ∀ n : ℕ, n ≤ p →
      ComputableInPolyTime
        (fun x : Fin p → ℕ ↦ ∑ i ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < n),
          natBitLength (x i))
        (encPi encNat) encUnary := by
    intro n
    induction n with
    | zero =>
      intro _
      have heq : (fun x : Fin p → ℕ ↦
          ∑ i ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < 0), natBitLength (x i)) =
          fun _ ↦ 0 := by
        funext x; simp
      rw [heq]
      exact ComputableInPolyTime.const 0
    | succ m ih =>
      intro hm
      have ih' := ih (Nat.le_of_succ_le hm)
      let j : Fin p := ⟨m, hm⟩
      have hterm : ComputableInPolyTime (fun x : Fin p → ℕ ↦ natBitLength (x j))
          (encPi encNat) encUnary :=
        computableInPolyTime_natBitLength_unary.comp (ComputableInPolyTime.pi_apply encNat j)
      have hsum := ComputableInPolyTime.unary_add' ih' hterm
      refine hsum.of_enc_eq fun x ↦ congrArg encUnary ?_
      have hfilt : Finset.univ.filter (fun i : Fin p ↦ i.val < m + 1) =
          insert j (Finset.univ.filter (fun i : Fin p ↦ i.val < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j]
        omega
      have hjnot : j ∉ Finset.univ.filter (fun i : Fin p ↦ i.val < m) := by
        simp [j]
      rw [hfilt, Finset.sum_insert hjnot, add_comm]
  have hfull := haux p le_rfl
  refine hfull.of_enc_eq fun x ↦ congrArg encUnary ?_
  unfold tupleBitLength
  congr 1
  ext i
  simp

/-- `tupleBitLength x` is bounded by `(encPi encNat x).length + p`. -/
theorem tupleBitLength_le_length_encPi {p : ℕ} (x : Fin p → ℕ) :
    tupleBitLength x ≤ (encPi encNat x).length + p := by
  have h1 : ∀ i : Fin p, (x i).size ≤ (encNat (x i)).length := fun i ↦ by
    rw [encNat_apply, Nat.size_eq_bits_len]
  have hsum : ∑ i : Fin p, (x i).size ≤ (encPi encNat x).length := by
    have hls := sum_length_le_length_encList (enc := encNat)
      (List.ofFn fun i : Fin (Fintype.card (Fin p)) ↦ x ((Fintype.equivFin (Fin p)).symm i))
    rw [← encPi_apply] at hls
    have hmap : (List.map (fun a ↦ (encNat a).length)
        (List.ofFn fun i : Fin (Fintype.card (Fin p)) ↦
          x ((Fintype.equivFin (Fin p)).symm i))).sum =
        ∑ i : Fin p, (encNat (x i)).length := by
      rw [List.map_ofFn, List.sum_ofFn]
      exact Equiv.sum_comp (Fintype.equivFin (Fin p)).symm (fun i ↦ (encNat (x i)).length)
    rw [hmap] at hls
    exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans hls
  calc tupleBitLength x
      = ∑ i : Fin p, max 1 (x i).size := rfl
    _ ≤ ∑ i : Fin p, ((x i).size + 1) :=
        Finset.sum_le_sum fun i _ ↦ by omega
    _ = (∑ i : Fin p, (x i).size) + p := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
    _ ≤ (encPi encNat x).length + p := Nat.add_le_add_right hsum p

end BitLength

section RegisterMachineDefs

/-- Instructions of an integer register machine acting on registers `R_0, ..., R_k`. -/
inductive RegInstr (k : ℕ) : Type
  /-- `R_j := R_j + R_i`, advance to next instruction. -/
  | add (j i : Fin (k + 1)) : RegInstr k
  /-- `R_j := R_j - R_i`, advance to next instruction. -/
  | sub (j i : Fin (k + 1)) : RegInstr k
  /-- `R_j := a` for `a ∈ {0, 1}` (`false ↦ 0`, `true ↦ 1`), advance to next instruction. -/
  | set (j : Fin (k + 1)) (a : Bool) : RegInstr k
  /-- `if R_j ≥ 0 goto target`, else advance to next instruction. -/
  | branchGe (j : Fin (k + 1)) (target : ℕ) : RegInstr k
  /-- Halt the program. -/
  | halt : RegInstr k
  deriving DecidableEq

/-- A register machine program (finite list of labeled instructions) acting on `k + 1` integer
registers `R_0, ..., R_k`. -/
@[ext]
structure RegMachine (k : ℕ) : Type where
  /-- List of instructions indexed from label `0`. Out-of-bounds indices act as `halt`. -/
  prog : List (RegInstr k)

/-- Configuration of a `(k + 1)`-register machine: current instruction label `pc` and
register valuation `regs : Fin (k + 1) → ℤ`. -/
@[ext]
structure RegConfig (k : ℕ) : Type where
  /-- Program counter (label of the current instruction). -/
  pc : ℕ
  /-- Values of registers `R_0, ..., R_k`. -/
  regs : Fin (k + 1) → ℤ

/-- Instruction fetched at label `pc` (defaulting to `halt` if `pc ≥ M.prog.length`). -/
def RegMachine.fetch {k : ℕ} (M : RegMachine k) (pc : ℕ) : RegInstr k :=
  M.prog.getD pc .halt

/-- Initial register-machine configuration for input `x : Fin p → ℕ`: registers
`R_1, ..., R_{min(p, k)}` hold `x_0, ..., x_{min(p, k) - 1}`, all other registers hold `0`, and
`pc = 0`. -/
def RegMachine.initConfig {p k : ℕ} (x : Fin p → ℕ) : RegConfig k where
  pc := 0
  regs := fun j ↦
    if h : 1 ≤ j.val ∧ j.val - 1 < p then (x ⟨j.val - 1, h.2⟩ : ℤ) else 0

@[simp]
theorem RegMachine.initConfig_pc {p k : ℕ} (x : Fin p → ℕ) :
    (RegMachine.initConfig (k := k) x).pc = 0 := by
  rfl

theorem RegMachine.initConfig_regs {p k : ℕ} (x : Fin p → ℕ) (j : Fin (k + 1)) :
    (RegMachine.initConfig (k := k) x).regs j =
      if h : 1 ≤ j.val ∧ j.val - 1 < p then (x ⟨j.val - 1, h.2⟩ : ℤ) else 0 := by
  rfl

theorem RegMachine.initConfig_eq {p k : ℕ} (x : Fin p → ℕ) :
    RegMachine.initConfig (k := k) x = ⟨0, (RegMachine.initConfig (k := k) x).regs⟩ := by
  rfl

/-- Whether configuration `c` is at a `halt` instruction (or past the end of the program). -/
@[expose] def RegMachine.IsHalted {k : ℕ} (M : RegMachine k) (c : RegConfig k) : Prop :=
  M.fetch c.pc = .halt

/-- Single-step transition semantics of an integer register machine. -/
def RegMachine.step {k : ℕ} (M : RegMachine k) (c : RegConfig k) : RegConfig k :=
  match M.fetch c.pc with
  | .add j i => ⟨c.pc + 1, Function.update c.regs j (c.regs j + c.regs i)⟩
  | .sub j i => ⟨c.pc + 1, Function.update c.regs j (c.regs j - c.regs i)⟩
  | .set j a => ⟨c.pc + 1, Function.update c.regs j (if a then 1 else 0)⟩
  | .branchGe j target => ⟨if 0 ≤ c.regs j then target else c.pc + 1, c.regs⟩
  | .halt => c

/-- Run a register machine for `n` steps from configuration `c`. -/
def RegMachine.run {k : ℕ} (M : RegMachine k) (c : RegConfig k) (n : ℕ) : RegConfig k :=
  M.step^[n] c

@[simp]
theorem RegMachine.run_zero {k : ℕ} (M : RegMachine k) (c : RegConfig k) :
    M.run c 0 = c := by
  rfl

theorem RegMachine.run_succ {k : ℕ} (M : RegMachine k) (c : RegConfig k) (n : ℕ) :
    M.run c (n + 1) = M.step (M.run c n) :=
  Function.iterate_succ_apply' M.step n c

theorem RegMachine.run_add {k : ℕ} (M : RegMachine k) (c : RegConfig k) (a b : ℕ) :
    M.run c (a + b) = M.run (M.run c a) b := by
  unfold RegMachine.run
  rw [add_comm, Function.iterate_add_apply]

theorem RegMachine.step_of_halted {k : ℕ} {M : RegMachine k} {c : RegConfig k}
    (h : M.IsHalted c) : M.step c = c := by
  unfold RegMachine.step
  rw [show M.fetch c.pc = .halt from h]

/-- Semantic fetch lemma from `List.getElem?`. -/
theorem RegMachine.fetch_of_getElem? {k : ℕ} {M : RegMachine k} {pc : ℕ} {instr : RegInstr k}
    (h : M.prog[pc]? = some instr) : M.fetch pc = instr := by
  simp [RegMachine.fetch, List.getD_eq_getElem?_getD, h]

/-- Out-of-bounds instruction labels fetch `halt`. -/
theorem RegMachine.fetch_of_ge {k : ℕ} {M : RegMachine k} {pc : ℕ} (h : M.prog.length ≤ pc) :
    M.fetch pc = .halt := by
  simp [RegMachine.fetch, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Semantic step lemma for `RegInstr.add`. -/
theorem RegMachine.step_add {k : ℕ} {M : RegMachine k} {c : RegConfig k}
    {j i : Fin (k + 1)} (h : M.fetch c.pc = .add j i) :
    M.step c = ⟨c.pc + 1, Function.update c.regs j (c.regs j + c.regs i)⟩ := by
  unfold RegMachine.step; rw [h]

/-- Semantic step lemma for `RegInstr.sub`. -/
theorem RegMachine.step_sub {k : ℕ} {M : RegMachine k} {c : RegConfig k}
    {j i : Fin (k + 1)} (h : M.fetch c.pc = .sub j i) :
    M.step c = ⟨c.pc + 1, Function.update c.regs j (c.regs j - c.regs i)⟩ := by
  unfold RegMachine.step; rw [h]

/-- Semantic step lemma for `RegInstr.set`. -/
theorem RegMachine.step_set {k : ℕ} {M : RegMachine k} {c : RegConfig k}
    {j : Fin (k + 1)} {a : Bool} (h : M.fetch c.pc = .set j a) :
    M.step c = ⟨c.pc + 1, Function.update c.regs j (if a then 1 else 0)⟩ := by
  unfold RegMachine.step; rw [h]

/-- Semantic step lemma for `RegInstr.branchGe`. -/
theorem RegMachine.step_branchGe {k : ℕ} {M : RegMachine k} {c : RegConfig k}
    {j : Fin (k + 1)} {target : ℕ} (h : M.fetch c.pc = .branchGe j target) :
    M.step c = ⟨if 0 ≤ c.regs j then target else c.pc + 1, c.regs⟩ := by
  unfold RegMachine.step; rw [h]

theorem RegMachine.run_of_halted {k : ℕ} {M : RegMachine k} {c : RegConfig k}
    (h : M.IsHalted c) (n : ℕ) : M.run c n = c := by
  induction n with
  | zero => rfl
  | succ m ih => rw [M.run_succ, ih, M.step_of_halted h]

theorem RegMachine.run_eq_of_halted_le {k : ℕ} {M : RegMachine k} {c : RegConfig k}
    {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) (h : M.IsHalted (M.run c n₁)) :
    M.run c n₂ = M.run c n₁ := by
  have heq : n₂ = n₁ + (n₂ - n₁) := by omega
  rw [heq, M.run_add, M.run_of_halted h]

/-- `M` computes `f : (Fin p → ℕ) → ℤ` in time `t : ℕ → ℕ`: starting from `initConfig x`, after
`t (tupleBitLength x)` steps `M` has halted with `R_0 = f x`. -/
@[expose] def RegMachine.ComputesInTime {p k : ℕ} (M : RegMachine k)
    (f : (Fin p → ℕ) → ℤ) (t : ℕ → ℕ) : Prop :=
  ∀ x : Fin p → ℕ,
    let finCfg := M.run (RegMachine.initConfig x) (t (tupleBitLength x))
    M.IsHalted finCfg ∧ finCfg.regs 0 = f x

/-- Standard polynomial-time register machine computability: `M` computes `f` in time `t`
for some `PolynomiallyBounded t` (`t n ≤ c * (n + 1)^d`). -/
@[expose] def ComputableInPolyTimeRM {p : ℕ} (f : (Fin p → ℕ) → ℤ) : Prop :=
  ∃ (k : ℕ) (M : RegMachine k) (t : ℕ → ℕ),
    Cslib.PolynomiallyBounded t ∧ M.ComputesInTime f t

end RegisterMachineDefs

section RMToTuring

/-- Clamped register-machine state for polynomial-time Turing machine simulation:
`pc : Fin (M.prog.length + 1)` with `pc.val = M.prog.length` representing halted/out-of-bounds. -/
private abbrev ClampedState (k m : ℕ) : Type :=
  Fin (m + 1) × (Fin (k + 1) → ℤ)

private def clampPc (m pc : ℕ) : Fin (m + 1) :=
  ⟨min m pc, Nat.lt_succ_of_le (Nat.min_le_left m pc)⟩

private def execInstr {k m : ℕ} (pc : Fin (m + 1)) (instr : RegInstr k)
    (regs : Fin (k + 1) → ℤ) : ClampedState k m :=
  match instr with
  | .add j i => (clampPc m (pc.val + 1), Function.update regs j (regs j + regs i))
  | .sub j i => (clampPc m (pc.val + 1), Function.update regs j (regs j - regs i))
  | .set j a => (clampPc m (pc.val + 1), Function.update regs j (if a then 1 else 0))
  | .branchGe j target =>
      (if 0 ≤ regs j then clampPc m target else clampPc m (pc.val + 1), regs)
  | .halt => (pc, regs)

private def stepClamped {k : ℕ} (M : RegMachine k)
    (st : ClampedState k M.prog.length) : ClampedState k M.prog.length :=
  execInstr st.1 (M.fetch st.1.val) st.2

private theorem clampPc_step {k : ℕ} (M : RegMachine k) (c : RegConfig k) :
    stepClamped M (clampPc M.prog.length c.pc, c.regs) =
      (clampPc M.prog.length (M.step c).pc, (M.step c).regs) := by
  by_cases hlt : c.pc < M.prog.length
  · have hmin : (clampPc M.prog.length c.pc).val = c.pc := Nat.min_eq_right hlt.le
    unfold stepClamped execInstr RegMachine.step
    rw [hmin]
    cases M.fetch c.pc with
    | add j i => rfl
    | sub j i => rfl
    | set j a => rfl
    | branchGe j target =>
      by_cases h0 : 0 ≤ c.regs j <;> simp [h0]
    | halt =>
      simp [clampPc, Nat.min_eq_right hlt.le]
  · have hge : M.prog.length ≤ c.pc := Nat.le_of_not_lt hlt
    have hmin : (clampPc M.prog.length c.pc).val = M.prog.length := Nat.min_eq_left hge
    have hfetch1 : M.fetch c.pc = .halt := by
      simp [RegMachine.fetch, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    have hfetch2 : M.fetch M.prog.length = .halt := by
      simp [RegMachine.fetch, List.getD_eq_getElem?_getD]
    unfold stepClamped execInstr RegMachine.step
    rw [hmin, hfetch1, hfetch2]

private theorem iterate_stepClamped {k : ℕ} (M : RegMachine k) (c : RegConfig k) (n : ℕ) :
    (stepClamped M)^[n] (clampPc M.prog.length c.pc, c.regs) =
      (clampPc M.prog.length (M.run c n).pc, (M.run c n).regs) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, clampPc_step, M.run_succ]

private theorem maxSize_stepClamped {k : ℕ} (M : RegMachine k)
    (st : ClampedState k M.prog.length) (B : ℕ)
    (hB : ∀ j : Fin (k + 1), (st.2 j).natAbs.size ≤ B) :
    ∀ j : Fin (k + 1), ((stepClamped M st).2 j).natAbs.size ≤ B + 1 := by
  intro j
  unfold stepClamped execInstr
  cases M.fetch st.1.val with
  | add a b =>
    by_cases hja : j = a
    · subst hja
      simp only [Function.update_self]
      have h1 := Int.size_natAbs_add_le (st.2 j) (st.2 b)
      have h2 := hB j
      have h3 := hB b
      omega
    · simp only [Function.update_of_ne hja]
      exact (hB j).trans (Nat.le_succ B)
  | sub a b =>
    by_cases hja : j = a
    · subst hja
      simp only [Function.update_self]
      have h1 := Int.size_natAbs_sub_le (st.2 j) (st.2 b)
      have h2 := hB j
      have h3 := hB b
      omega
    · simp only [Function.update_of_ne hja]
      exact (hB j).trans (Nat.le_succ B)
  | set a b =>
    by_cases hja : j = a
    · subst hja
      simp only [Function.update_self]
      cases b <;> simp
    · simp only [Function.update_of_ne hja]
      exact (hB j).trans (Nat.le_succ B)
  | branchGe a target =>
    exact (hB j).trans (Nat.le_succ B)
  | halt =>
    exact (hB j).trans (Nat.le_succ B)

private theorem computableInPolyTime_stepClamped {k : ℕ} (M : RegMachine k) :
    let encS := encPair (encFinEnum (Fin (M.prog.length + 1))) (encPi encIntBin)
    ComputableInPolyTime (stepClamped M) encS encS := by
  intro encS
  have hpc : ComputableInPolyTime
      (fun st : ClampedState k M.prog.length ↦ st.1) encS
      (encFinEnum (Fin (M.prog.length + 1))) :=
    ComputableInPolyTime.fst _ _
  have hregs : ComputableInPolyTime
      (fun st : ClampedState k M.prog.length ↦ st.2) encS (encPi encIntBin) :=
    ComputableInPolyTime.snd _ _
  have hfc : ComputableInPolyTime
      (fun st : ClampedState k M.prog.length ↦ execInstr st.1 (M.fetch st.1.val) st.2)
      encS encS := by
    refine ComputableInPolyTime.finite_cases hpc
      (branch := fun pc st ↦ execInstr pc (M.fetch pc.val) st.2) fun pc ↦ ?_
    let encPc := encFinEnum (Fin (M.prog.length + 1))
    unfold execInstr
    cases M.fetch pc.val with
    | add j i =>
      have hval := ComputableInPolyTime.intBin_add'
        ((ComputableInPolyTime.pi_apply encIntBin j).comp hregs)
        ((ComputableInPolyTime.pi_apply encIntBin i).comp hregs)
      exact ComputableInPolyTime.pair (enc₁ := encPc) (enc₂ := encPi encIntBin) (enc := encS)
        (ComputableInPolyTime.const (clampPc M.prog.length (pc.val + 1)))
        (ComputableInPolyTime.pi_update hregs hval j)
    | sub j i =>
      have hval := ComputableInPolyTime.intBin_sub'
        ((ComputableInPolyTime.pi_apply encIntBin j).comp hregs)
        ((ComputableInPolyTime.pi_apply encIntBin i).comp hregs)
      exact ComputableInPolyTime.pair (enc₁ := encPc) (enc₂ := encPi encIntBin) (enc := encS)
        (ComputableInPolyTime.const (clampPc M.prog.length (pc.val + 1)))
        (ComputableInPolyTime.pi_update hregs hval j)
    | set j a =>
      exact ComputableInPolyTime.pair (enc₁ := encPc) (enc₂ := encPi encIntBin) (enc := encS)
        (ComputableInPolyTime.const (clampPc M.prog.length (pc.val + 1)))
        (ComputableInPolyTime.pi_update hregs
          (ComputableInPolyTime.const (if a then (1 : ℤ) else 0)) j)
    | branchGe j target =>
      have hcond : ComputableInPolyTime
          (fun st : ClampedState k M.prog.length ↦ decide ((0 : ℤ) ≤ st.2 j)) encS encBool :=
        ComputableInPolyTime.intBin_le.comp
          (ComputableInPolyTime.pair (enc₁ := encIntBin) (enc₂ := encIntBin)
            (ComputableInPolyTime.const (0 : ℤ))
            ((ComputableInPolyTime.pi_apply encIntBin j).comp hregs))
      have hnextPc : ComputableInPolyTime
          (fun st : ClampedState k M.prog.length ↦
            if decide ((0 : ℤ) ≤ st.2 j) then clampPc M.prog.length target
            else clampPc M.prog.length (pc.val + 1))
          encS encPc :=
        ComputableInPolyTime.ite hcond
          (ComputableInPolyTime.const (clampPc M.prog.length target))
          (ComputableInPolyTime.const (clampPc M.prog.length (pc.val + 1)))
      have hpair := ComputableInPolyTime.pair (enc₁ := encPc) (enc₂ := encPi encIntBin)
        (enc := encS) hnextPc hregs
      refine hpair.of_enc_eq fun st ↦ congrArg encS ?_
      simp only [decide_eq_true_eq]
    | halt =>
      exact ComputableInPolyTime.pair (enc₁ := encPc) (enc₂ := encPi encIntBin) (enc := encS)
        (ComputableInPolyTime.const pc) hregs
  exact hfc

/-- Polynomial-time simulation of integer register machines by multi-tape Turing machines:
every function computable in polynomial time on a register machine belongs to
`Turing.MultiTapeTM.ComputableInPolyTime`. -/
theorem computableInPolyTime_of_rm {p : ℕ} {f : (Fin p → ℕ) → ℤ}
    (hrm : ComputableInPolyTimeRM f) :
    ComputableInPolyTime f (encPi encNat) encIntBin := by
  obtain ⟨k, M, t, ht_poly, hcomp⟩ := hrm
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_poly
  let m := M.prog.length
  let encS : ClampedState k m ↪ List Bool :=
    encPair (encFinEnum (Fin (m + 1))) (encPi encIntBin)
  let count : (Fin p → ℕ) → ℕ := fun x ↦ c * (tupleBitLength x + 1) ^ d
  let init : (Fin p → ℕ) → ClampedState k m :=
    fun x ↦ (clampPc m 0, (RegMachine.initConfig (k := k) x).regs)
  have hcount : ComputableInPolyTime count (encPi encNat) encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const c)
      ((ComputableInPolyTime.unary_pow d).comp
        (ComputableInPolyTime.unary_add'
          (computableInPolyTime_tupleBitLength_unary p)
          (ComputableInPolyTime.const 1)))
  have hinit : ComputableInPolyTime init (encPi encNat) encS := by
    refine ComputableInPolyTime.pair
      (enc₁ := encFinEnum (Fin (m + 1))) (enc₂ := encPi encIntBin) (enc := encS)
      (ComputableInPolyTime.const (clampPc m 0)) ?_
    refine ComputableInPolyTime.pi fun j ↦ ?_
    by_cases h : 1 ≤ j.val ∧ j.val - 1 < p
    · have heq : (fun x : Fin p → ℕ ↦ (RegMachine.initConfig (k := k) x).regs j) =
          fun x ↦ (x ⟨j.val - 1, h.2⟩ : ℤ) := by
        funext x; simp [RegMachine.initConfig, h]
      rw [heq]
      exact ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.pi_apply encNat (⟨j.val - 1, h.2⟩ : Fin p))
    · have heq : (fun x : Fin p → ℕ ↦ (RegMachine.initConfig (k := k) x).regs j) =
          fun _ ↦ (0 : ℤ) := by
        funext x; simp [RegMachine.initConfig, h]
      rw [heq]
      exact ComputableInPolyTime.const 0
  have hstep : ComputableInPolyTime (stepClamped M) encS encS :=
    computableInPolyTime_stepClamped M
  let sizeBound : (Fin p → ℕ) → ℕ :=
    fun x ↦ 2 * (m + 1) + 1 +
      (k + 1) * (2 * ((encPi encNat x).length + count x + 1) + 1)
  have hsize : PolyBounded (fun x ↦ (encPi encNat x).length) sizeBound := by
    have hcount_pb : PolyBounded (fun x ↦ (encPi encNat x).length) count := hcount.polyBounded
    have h1 : PolyBounded (fun x ↦ (encPi encNat x).length)
        (fun x ↦ (encPi encNat x).length + count x + 1) :=
      (PolyBounded.self.add hcount_pb).add (.const 1)
    have h2 : PolyBounded (fun x ↦ (encPi encNat x).length)
        (fun x ↦ (k + 1) * (2 * ((encPi encNat x).length + count x + 1) + 1)) :=
      PolyBounded.const (k + 1) |>.mul (((PolyBounded.const 2).mul h1).add (.const 1))
    exact (PolyBounded.const (2 * (m + 1) + 1)).add h2
  have hiter := ComputableInPolyTime.iterate_spec
    (encIn := encPi encNat) (encState := encS)
    hcount hinit hstep
    (fun x i st ↦ ∀ j : Fin (k + 1), (st.2 j).natAbs.size ≤ (encPi encNat x).length + i)
    (fun x j ↦ by
      simp only [init, RegMachine.initConfig]
      split_ifs with h
      · simp only [Int.natAbs_natCast, add_zero]
        have hl := length_le_encPi encNat x ⟨j.val - 1, h.2⟩
        rw [encNat_apply, Nat.size_eq_bits_len] at hl
        exact hl
      · simp)
    (fun x i st _ hinv ↦ by
      simpa only [Nat.add_assoc] using maxSize_stepClamped M st ((encPi encNat x).length + i) hinv)
    hsize
    (fun x i st hi hinv ↦ by
      simp only [encS, length_encPair]
      have hpc_len : (encFinEnum (Fin (m + 1)) st.1).length < m + 1 := by
        simpa using length_encFinEnum_lt (α := Fin (m + 1)) st.1
      have hreg_len : (encPi encIntBin st.2).length ≤
          (k + 1) * (2 * ((encPi encNat x).length + count x + 1) + 1) := by
        have h := length_encPi_le encIntBin st.2
          (bound := (encPi encNat x).length + count x + 1)
          (fun j ↦ by
            rw [length_encIntBin]
            have := hinv j
            omega)
        rw [Fintype.card_fin] at h
        exact h
      change 2 * (encFinEnum (Fin (m + 1)) st.1).length + 1 + (encPi encIntBin st.2).length ≤
        2 * (m + 1) + 1 + (k + 1) * (2 * ((encPi encNat x).length + count x + 1) + 1)
      omega)
  have hout : ComputableInPolyTime
      (fun x : Fin p → ℕ ↦ ((stepClamped M)^[count x] (init x)).2 0)
      (encPi encNat) encIntBin :=
    (ComputableInPolyTime.pi_apply encIntBin 0).comp
      ((ComputableInPolyTime.snd _ _).comp hiter.1)
  refine hout.of_enc_eq fun x ↦ congrArg encIntBin ?_
  symm
  have h1 := iterate_stepClamped M (RegMachine.initConfig (k := k) x) (count x)
  change ((stepClamped M)^[count x] (clampPc M.prog.length (RegMachine.initConfig (k := k) x).pc,
    (RegMachine.initConfig (k := k) x).regs)).2 0 = f x
  rw [h1]
  have hle : t (tupleBitLength x) ≤ count x := hcd (tupleBitLength x)
  obtain ⟨hhalt, hval⟩ := hcomp x
  rw [M.run_eq_of_halted_le hle hhalt]
  exact hval

end RMToTuring

end CslibFrontier.Computability.Machines.RegisterMachine
