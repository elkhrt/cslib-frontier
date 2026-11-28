module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer Straight-Line Programs and Canonical Complexity Problems

Formalizes arithmetic straight-line programs over the integers (`IntSLP`), their canonical framed
binary encodings, double-exponential magnitude bounds, modular evaluation, program multiplication,
and the associated canonical promise problems `PosSLP` and `PerfectSquareSLP`.

An integer straight-line program starts from `b_0 = 1` and executes a finite list of instructions
applying addition, subtraction, or multiplication to previously computed registers. Valid programs
of length `t` compute integers of magnitude at most `2 ^ (2 ^ t)`, can be evaluated modulo any
positive integer `m` in polynomial time in the program encoding length and `log m`, and support
polynomial-time product composition.

## Main definitions

- `CslibFrontier.Complexity.SLPOp`, `SLPInstr`, `IntSLP`: syntax, validity, exact evaluation,
  modular evaluation, and product of integer straight-line programs.
- `CslibFrontier.Complexity.encSLPOp`, `encSLPInstr`, `encIntSLP`: canonical framed binary
  encodings.
- `CslibFrontier.Complexity.PosSLP`: deciding positivity of the integer computed by a valid SLP.
- `CslibFrontier.Complexity.PerfectSquareSLP`: deciding whether a valid positive-output SLP
  computes a perfect square.

## Main results

- `CslibFrontier.Complexity.IntSLP.eval_abs_le_two_pow_two_pow`: double-exponential output bound
  `|P.eval| ≤ 2 ^ (2 ^ P.size)` for valid programs.
- `CslibFrontier.Complexity.IntSLP.mul_size`, `.mul_isValid`, `.mul_eval`: correctness of SLP
  multiplication.
- `CslibFrontier.Complexity.IntSLP.evalMod_eq_emod`: modular evaluation matches `P.eval % m`.
- `CslibFrontier.Complexity.computableInPolyTime_evalModPos`: modular evaluation is computable in
  polynomial time.
- `CslibFrontier.Complexity.computableInPolyTime_mulSLP`: SLP multiplication is computable in
  polynomial time.
-/

public section

namespace CslibFrontier.Complexity

open Turing.MultiTapeTM Cslib.Complexity

/-- Arithmetic operation of an integer straight-line program instruction. -/
inductive SLPOp : Type
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Evaluate an `SLPOp` over the integers. -/
@[expose] def SLPOp.evalInt : SLPOp → ℤ → ℤ → ℤ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

/-- Evaluate an `SLPOp` modulo a natural number `m` on residues in `{0, ..., m - 1}`. -/
@[expose] def SLPOp.evalMod (m : ℕ) : SLPOp → ℕ → ℕ → ℕ
  | .add, x, y => (x + y) % m
  | .sub, x, y => (x + (m - y % m)) % m
  | .mul, x, y => (x * y) % m

/-- A single instruction of an integer straight-line program. -/
@[ext] structure SLPInstr : Type where
  /-- Binary arithmetic operation. -/
  op : SLPOp
  /-- Left operand register index. -/
  lhs : ℕ
  /-- Right operand register index. -/
  rhs : ℕ
  deriving DecidableEq, Repr

/-- An integer straight-line program starting from register `b_0 = 1`. -/
@[ext] structure IntSLP : Type where
  /-- Sequence of arithmetic instructions. -/
  steps : List SLPInstr
  deriving DecidableEq, Repr

/-- Number of instructions in an integer straight-line program. -/
@[expose] def IntSLP.size (P : IntSLP) : ℕ := P.steps.length

/-- Syntactic validity: instruction `i` only references registers `≤ i`. -/
@[expose] def IntSLP.IsValid (P : IntSLP) : Prop :=
  ∀ (i : ℕ) (h : i < P.steps.length), P.steps[i].lhs ≤ i ∧ P.steps[i].rhs ≤ i

/-- Full register trace `[b_0, b_1, ..., b_ℓ]` of an integer straight-line program. -/
@[expose] def IntSLP.evalTable (P : IntSLP) : List ℤ :=
  P.steps.foldl (fun regs instr =>
    regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) [1]

/-- Final integer computed by an integer straight-line program. -/
@[expose] def IntSLP.eval (P : IntSLP) : ℤ :=
  (P.evalTable).getLast (by
    unfold evalTable
    suffices ∀ (l : List SLPInstr) (acc : List ℤ), acc ≠ [] →
        l.foldl (fun regs instr =>
          regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc ≠ [] from
      this P.steps [1] (by simp)
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons _ _ ih => intro acc _; exact ih _ (by simp))

/-- Modular register trace modulo `m`. -/
@[expose] def IntSLP.evalModTable (P : IntSLP) (m : ℕ) : List ℕ :=
  P.steps.foldl (fun regs instr =>
    regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) [1 % m]

/-- Evaluate an integer straight-line program modulo `m`. -/
@[expose] def IntSLP.evalMod (P : IntSLP) (m : ℕ) : ℕ :=
  (P.evalModTable m).getLast (by
    unfold evalModTable
    suffices ∀ (l : List SLPInstr) (acc : List ℕ), acc ≠ [] →
        l.foldl (fun regs instr =>
          regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc ≠ []
      from this P.steps [1 % m] (by simp)
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons _ _ ih => intro acc _; exact ih _ (by simp))

/-- Shift register indices of an instruction by `off`, keeping register `0` fixed at `1`. -/
@[expose] def SLPInstr.shift (off : ℕ) (instr : SLPInstr) : SLPInstr :=
  ⟨instr.op, if instr.lhs = 0 then 0 else instr.lhs + off,
    if instr.rhs = 0 then 0 else instr.rhs + off⟩

/-- Product of two integer straight-line programs. -/
@[expose] def IntSLP.mul (P Q : IntSLP) : IntSLP :=
  ⟨P.steps ++ Q.steps.map (SLPInstr.shift P.size) ++
    [⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩]⟩

/-- Promise problem `PosSLP`: decide whether a valid integer SLP computes a positive integer. -/
@[expose] def PosSLP : PromiseProblem IntSLP where
  yes := {P | P.IsValid ∧ 0 < P.eval}
  no := {P | P.IsValid ∧ P.eval ≤ 0}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2 h1.2

/-- Promise problem `PerfectSquareSLP`: decide whether a valid positive-output SLP computes a
perfect square. -/
@[expose] def PerfectSquareSLP : PromiseProblem IntSLP where
  yes := {P | P.IsValid ∧ 0 < P.eval ∧ IsSquare P.eval}
  no := {P | P.IsValid ∧ 0 < P.eval ∧ ¬IsSquare P.eval}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => h2.2.2 h1.2.2

/-- Binary encoding of an SLP arithmetic operation. -/
@[expose] def encSLPOp : SLPOp ↪ List Bool :=
  (⟨fun
    | .add => (false, false)
    | .sub => (false, true)
    | .mul => (true, false), by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h⟩ : SLPOp ↪ Bool × Bool).trans
    (encPair encBool encBool)

/-- Framed binary encoding of an SLP instruction with binary register indices. -/
@[expose] def encSLPInstr : SLPInstr ↪ List Bool :=
  (⟨fun i => (i.op, (i.lhs, i.rhs)), by
    rintro ⟨o₁, l₁, r₁⟩ ⟨o₂, l₂, r₂⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl⟩ : SLPInstr ↪ SLPOp × (ℕ × ℕ)).trans
    (encPair encSLPOp (encPair encNat encNat))

/-- Framed list encoding of an integer straight-line program. -/
@[expose] def encIntSLP : IntSLP ↪ List Bool :=
  (⟨IntSLP.steps, fun ⟨_⟩ ⟨_⟩ h => congrArg IntSLP.mk h⟩ : IntSLP ↪ List SLPInstr).trans
    (encList encSLPInstr)

private lemma foldl_evalTable_length (l : List SLPInstr) (acc : List ℤ) :
    (l.foldl (fun regs instr =>
      regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc).length =
      acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons instr l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp only [List.length_append, List.length_singleton]
    omega

private lemma foldl_evalTable_prefix (l : List SLPInstr) (acc : List ℤ) (k : ℕ)
    (hk : k < acc.length) :
    (l.foldl (fun regs instr =>
      regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)]) acc)[k]? =
      acc[k]? := by
  induction l generalizing acc with
  | nil => rfl
  | cons instr l ih =>
    simp only [List.foldl_cons]
    have hk' :
        k < (acc ++ [instr.op.evalInt (acc.getD instr.lhs 0) (acc.getD instr.rhs 0)]).length := by
      simp; omega
    rw [ih _ hk', List.getElem?_append_left hk]

private lemma evalTable_snoc (l : List SLPInstr) (instr : SLPInstr) :
    (IntSLP.mk (l ++ [instr])).evalTable =
      let regs := (IntSLP.mk l).evalTable
      regs ++ [instr.op.evalInt (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)] := by
  simp [IntSLP.evalTable, List.foldl_append]

/-- Length of `P.evalTable` is `P.size + 1`. -/
theorem IntSLP.evalTable_length (P : IntSLP) : P.evalTable.length = P.size + 1 := by
  rw [IntSLP.evalTable, foldl_evalTable_length]
  simp [IntSLP.size, Nat.add_comm]

/-- Register `0` of `P.evalTable` is always `1`. -/
theorem IntSLP.evalTable_zero (P : IntSLP) : P.evalTable[0]? = some 1 := by
  rw [IntSLP.evalTable, foldl_evalTable_prefix P.steps [1] 0 (by simp)]
  rfl

/-- Every integer computed by a valid straight-line program of size `t` satisfies
`|P.eval| ≤ 2 ^ (2 ^ t)`. -/
theorem IntSLP.eval_abs_le_two_pow_two_pow {P : IntSLP} (hP : P.IsValid) :
    |P.eval| ≤ (2 : ℤ) ^ (2 ^ P.size) := by
  have hregs : ∀ (l : List SLPInstr),
      (∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i) →
      ∀ (k : ℕ) (hk : k < (IntSLP.mk l).evalTable.length),
        |(IntSLP.mk l).evalTable[k]| ≤ (2 : ℤ) ^ (2 ^ k) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ k hk
      have hk0 : k = 0 := by
        have := (IntSLP.mk []).evalTable_length
        simp [IntSLP.size] at this
        omega
      subst hk0
      simp [IntSLP.evalTable]
    | append_singleton l instr ih =>
      intro hval k hk
      have hval_l : ∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i := by
        intro i hi
        have h1 := hval i (by simp; omega)
        simpa [List.getElem_append_left hi] using h1
      have hih := ih hval_l
      have hlen_l : (IntSLP.mk l).evalTable.length = l.length + 1 :=
        (IntSLP.mk l).evalTable_length
      have hsnoc := evalTable_snoc l instr
      have hlen_all : (IntSLP.mk (l ++ [instr])).evalTable.length = l.length + 2 := by
        rw [(IntSLP.mk (l ++ [instr])).evalTable_length]
        simp [IntSLP.size]
      by_cases hkl : k < (IntSLP.mk l).evalTable.length
      · have heq : (IntSLP.mk (l ++ [instr])).evalTable[k] = (IntSLP.mk l).evalTable[k] := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[k]? =
              ((IntSLP.mk l).evalTable)[k]? := by
            rw [hsnoc]; exact List.getElem?_append_left hkl
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkl] at h1
          exact Option.some.inj h1
        rw [heq]
        exact hih k hkl
      · have hk_eq : k = l.length + 1 := by omega
        subst hk_eq
        have hinstr := hval l.length (by simp)
        have hget : (l ++ [instr])[l.length]'(by simp) = instr := by simp
        rw [hget] at hinstr
        have hlhs_lt : instr.lhs < (IntSLP.mk l).evalTable.length := by omega
        have hrhs_lt : instr.rhs < (IntSLP.mk l).evalTable.length := by omega
        have heq_last : (IntSLP.mk (l ++ [instr])).evalTable[l.length + 1] =
            instr.op.evalInt ((IntSLP.mk l).evalTable[instr.lhs])
              ((IntSLP.mk l).evalTable[instr.rhs]) := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[l.length + 1]? =
              some (instr.op.evalInt ((IntSLP.mk l).evalTable.getD instr.lhs 0)
                ((IntSLP.mk l).evalTable.getD instr.rhs 0)) := by
            rw [hsnoc, List.getElem?_append_right (by omega), hlen_l, Nat.sub_self]
            rfl
          rw [List.getElem?_eq_getElem hk] at h1
          have h2 := Option.some.inj h1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlhs_lt,
            List.getElem?_eq_getElem hrhs_lt, Option.getD_some] at h2
          exact h2
        rw [heq_last]
        have ha := hih instr.lhs hlhs_lt
        have hb := hih instr.rhs hrhs_lt
        have ha' : |(IntSLP.mk l).evalTable[instr.lhs]| ≤ (2 : ℤ) ^ (2 ^ l.length) :=
          ha.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hinstr.1))
        have hb' : |(IntSLP.mk l).evalTable[instr.rhs]| ≤ (2 : ℤ) ^ (2 ^ l.length) :=
          hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hinstr.2))
        have hpow_mul : (2 : ℤ) ^ (2 ^ l.length) * (2 : ℤ) ^ (2 ^ l.length) =
            (2 : ℤ) ^ (2 ^ (l.length + 1)) := by
          rw [← pow_add, pow_succ, mul_two]
        have h2pow : (2 : ℤ) * (2 : ℤ) ^ (2 ^ l.length) ≤ (2 : ℤ) ^ (2 ^ (l.length + 1)) := by
          rw [← hpow_mul]
          have hge2 : (2 : ℤ) ≤ (2 : ℤ) ^ (2 ^ l.length) := by
            calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
              _ ≤ (2 : ℤ) ^ (2 ^ l.length) :=
                pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
          nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) (2 ^ l.length)]
        cases h_op : instr.op with
        | add =>
          simp only [SLPOp.evalInt]
          exact (abs_add_le _ _).trans (by linarith)
        | sub =>
          simp only [SLPOp.evalInt]
          exact (abs_sub _ _).trans (by linarith)
        | mul =>
          simp only [SLPOp.evalInt, abs_mul]
          rw [← hpow_mul]
          exact mul_le_mul ha' hb' (abs_nonneg _) (by positivity)
  have hlast : P.eval = P.evalTable[P.size]'(by rw [P.evalTable_length]; omega) := by
    rw [IntSLP.eval, List.getLast_eq_getElem]
    congr 1
    rw [P.evalTable_length]
    omega
  rw [hlast]
  exact hregs P.steps hP P.size (by rw [P.evalTable_length]; omega)

/-- The size of `P.mul Q` is `P.size + Q.size + 1`. -/
theorem IntSLP.mul_size (P Q : IntSLP) : (P.mul Q).size = P.size + Q.size + 1 := by
  simp [IntSLP.mul, IntSLP.size]
  omega

/-- `P.mul Q` is valid whenever `P` and `Q` are valid. -/
theorem IntSLP.mul_isValid {P Q : IntSLP} (hP : P.IsValid) (hQ : Q.IsValid) :
    (P.mul Q).IsValid := by
  intro i hi
  dsimp only [IntSLP.mul] at hi ⊢
  have hi_len : i < P.steps.length + Q.steps.length + 1 := by
    simp only [List.length_append, List.length_map, List.length_singleton] at hi
    omega
  by_cases hi1 : i < P.steps.length
  · have hget : (P.steps ++ Q.steps.map (SLPInstr.shift P.size) ++
        [⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩])[i]'hi = P.steps[i]'hi1 := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi1]
    rw [hget]
    exact hP i hi1
  · by_cases hi2 : i < P.steps.length + Q.steps.length
    · have hj : i - P.steps.length < Q.steps.length := by omega
      have hget : (P.steps ++ Q.steps.map (SLPInstr.shift P.size) ++
          [⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩])[i]'hi =
          (Q.steps[i - P.steps.length]'hj).shift P.size := by
        rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_right (by omega), List.getElem_map]
      rw [hget]
      have hqj := hQ (i - P.steps.length) hj
      simp only [SLPInstr.shift, IntSLP.size]
      constructor <;> split_ifs <;> omega
    · have hi3 : i = P.steps.length + Q.steps.length := by omega
      have hget : (P.steps ++ Q.steps.map (SLPInstr.shift P.size) ++
          [⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩])[i]'hi =
          ⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩ := by
        rw [List.getElem_append_right (by simp; omega)]
        simp [hi3]
      rw [hget]
      simp only [IntSLP.size]
      constructor
      · omega
      · by_cases hQ0 : Q.steps.length = 0 <;> simp [hQ0]
        omega

/-- `P.mul Q` computes `P.eval * Q.eval`. -/
theorem IntSLP.mul_eval {P Q : IntSLP} (_hP : P.IsValid) (hQ : Q.IsValid) :
    (P.mul Q).eval = P.eval * Q.eval := by
  have hshift_table : ∀ (l : List SLPInstr),
      (∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i) →
      let base := P.evalTable
      let ext := (IntSLP.mk (P.steps ++ l.map (SLPInstr.shift P.size))).evalTable
      ext.length = P.size + l.length + 1 ∧
        (∀ k, k ≤ P.size → ext[k]? = base[k]?) ∧
        (∀ k, k ≤ l.length →
          ext[if k = 0 then 0 else k + P.size]? = (IntSLP.mk l).evalTable[k]?) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by simpa using P.evalTable_length, fun _ _ ↦ by simp, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      simp only [↓reduceIte, List.map_nil, List.append_nil]
      rw [show (IntSLP.mk P.steps) = P from rfl, P.evalTable_zero]
      rfl
    | append_singleton l instr ih =>
      intro hval
      have hval_l : ∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i := fun i hi ↦ by
        have h1 := hval i (by simp; omega)
        simpa [List.getElem_append_left hi] using h1
      obtain ⟨hlen, hbase, hq⟩ := ih hval_l
      have hinstr := hval l.length (by simp)
      have hget : (l ++ [instr])[l.length]'(by simp) = instr := by simp
      rw [hget] at hinstr
      have hsnoc_ext :
          (IntSLP.mk (P.steps ++ (l ++ [instr]).map (SLPInstr.shift P.size))).evalTable =
            (IntSLP.mk (P.steps ++ l.map (SLPInstr.shift P.size))).evalTable ++
              [(instr.shift P.size).op.evalInt
                ((IntSLP.mk (P.steps ++ l.map (SLPInstr.shift P.size))).evalTable.getD
                  (instr.shift P.size).lhs 0)
                ((IntSLP.mk (P.steps ++ l.map (SLPInstr.shift P.size))).evalTable.getD
                  (instr.shift P.size).rhs 0)] := by
        rw [List.map_append, List.map_singleton, ← List.append_assoc]
        exact evalTable_snoc _ _
      have hsnoc_q := evalTable_snoc l instr
      have hlhs_eq :
          (IntSLP.mk (P.steps ++ l.map (SLPInstr.shift P.size))).evalTable.getD
              (instr.shift P.size).lhs 0 =
            (IntSLP.mk l).evalTable.getD instr.lhs 0 := by
        simp only [List.getD_eq_getElem?_getD, SLPInstr.shift]
        rw [hq instr.lhs hinstr.1]
      have hrhs_eq :
          (IntSLP.mk (P.steps ++ l.map (SLPInstr.shift P.size))).evalTable.getD
              (instr.shift P.size).rhs 0 =
            (IntSLP.mk l).evalTable.getD instr.rhs 0 := by
        simp only [List.getD_eq_getElem?_getD, SLPInstr.shift]
        rw [hq instr.rhs hinstr.2]
      refine ⟨by rw [hsnoc_ext, List.length_append, List.length_singleton, hlen, List.length_append,
          List.length_singleton]; omega, ?_, ?_⟩
      · intro k hk
        rw [hsnoc_ext, List.getElem?_append_left (by omega)]
        exact hbase k hk
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hkl : k ≤ l.length
        · have hidx_lt : (if k = 0 then 0 else k + P.size) <
              (IntSLP.mk (P.steps ++ l.map (SLPInstr.shift P.size))).evalTable.length := by
            rw [hlen]; split_ifs <;> omega
          have hq_lt : k < (IntSLP.mk l).evalTable.length := by
            rw [(IntSLP.mk l).evalTable_length]; simp [IntSLP.size]; omega
          rw [hsnoc_ext, List.getElem?_append_left hidx_lt, hq k hkl,
            hsnoc_q, List.getElem?_append_left hq_lt]
        · have hk_eq : k = l.length + 1 := by omega
          subst hk_eq
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [hsnoc_ext, List.getElem?_append_right (by omega), hlen,
            show l.length + 1 + P.size - (P.size + l.length + 1) = 0 by omega,
            hsnoc_q, List.getElem?_append_right
              (by rw [(IntSLP.mk l).evalTable_length]; simp [IntSLP.size]),
            (IntSLP.mk l).evalTable_length]
          simp only [show (IntSLP.mk l).size = l.length from rfl, Nat.sub_self,
            List.getElem?_cons_zero]
          rw [hlhs_eq, hrhs_eq]
          rfl
  obtain ⟨hlen, hbase, hq⟩ := hshift_table Q.steps hQ
  let lastInstr : SLPInstr := ⟨.mul, P.size, if Q.size = 0 then 0 else P.size + Q.size⟩
  have hsnoc := evalTable_snoc (P.steps ++ Q.steps.map (SLPInstr.shift P.size)) lastInstr
  have hmul_eq : P.mul Q = IntSLP.mk
      ((P.steps ++ Q.steps.map (SLPInstr.shift P.size)) ++ [lastInstr]) := rfl
  rw [hmul_eq, IntSLP.eval, List.getLast_eq_getElem]
  have hlen_full : (IntSLP.mk ((P.steps ++ Q.steps.map (SLPInstr.shift P.size)) ++
      [lastInstr])).evalTable.length = P.size + Q.size + 2 := by
    rw [hsnoc, List.length_append, List.length_singleton, hlen]; rfl
  have hget_last :
      ((IntSLP.mk ((P.steps ++ Q.steps.map (SLPInstr.shift P.size)) ++
        [lastInstr])).evalTable)[
        (IntSLP.mk ((P.steps ++ Q.steps.map (SLPInstr.shift P.size)) ++
          [lastInstr])).evalTable.length - 1]? =
      some (P.eval * Q.eval) := by
    rw [hlen_full, hsnoc, List.getElem?_append_right (by rw [hlen]; simp [IntSLP.size]), hlen]
    have hsub0 : P.size + Q.size + 2 - 1 - (P.size + Q.steps.length + 1) = 0 := by
      simp only [IntSLP.size]; omega
    rw [hsub0, List.getElem?_cons_zero]
    dsimp only [lastInstr, SLPOp.evalInt]
    congr 1
    have h1 : (IntSLP.mk (P.steps ++ Q.steps.map (SLPInstr.shift P.size))).evalTable.getD P.size 0 =
        P.eval := by
      rw [List.getD_eq_getElem?_getD, hbase P.size le_rfl, IntSLP.eval, List.getLast_eq_getElem]
      have hlenP := P.evalTable_length
      have hidx : P.size = P.evalTable.length - 1 := by omega
      rw [hidx, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have h2 : (IntSLP.mk (P.steps ++ Q.steps.map (SLPInstr.shift P.size))).evalTable.getD
        (if Q.size = 0 then 0 else P.size + Q.size) 0 = Q.eval := by
      rw [List.getD_eq_getElem?_getD]
      have hqQ := hq Q.size le_rfl
      have hcomm : (if Q.size = 0 then 0 else P.size + Q.size) =
          (if Q.size = 0 then 0 else Q.size + P.size) := by
        split_ifs <;> omega
      rw [hcomm, hqQ, show (IntSLP.mk Q.steps) = Q from rfl, IntSLP.eval, List.getLast_eq_getElem]
      have hlenQ := Q.evalTable_length
      have hidx : Q.size = Q.evalTable.length - 1 := by omega
      rw [hidx, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [h1, h2]
  have hlt : (IntSLP.mk ((P.steps ++ Q.steps.map (SLPInstr.shift P.size)) ++
      [lastInstr])).evalTable.length - 1 <
      (IntSLP.mk ((P.steps ++ Q.steps.map (SLPInstr.shift P.size)) ++
        [lastInstr])).evalTable.length := by
    rw [hlen_full]; omega
  rw [List.getElem?_eq_getElem hlt] at hget_last
  exact Option.some.inj hget_last

/-- Modular evaluation of an SLP agrees with `P.eval % m` for any positive modulus `m`. -/
theorem IntSLP.evalMod_eq_emod {P : IntSLP} (hP : P.IsValid) {m : ℕ} (hm : 0 < m) :
    (P.evalMod m : ℤ) = P.eval % (m : ℤ) := by
  have htable : ∀ (l : List SLPInstr),
      (∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i) →
      ((IntSLP.mk l).evalModTable m).length = l.length + 1 ∧
        ∀ (k : ℕ) (hk : k < (IntSLP.mk l).evalTable.length),
          ((IntSLP.mk l).evalModTable m)[k]?.map Nat.cast =
            some (((IntSLP.mk l).evalTable[k]) % (m : ℤ)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _
      refine ⟨by simp [IntSLP.evalModTable], fun k hk ↦ ?_⟩
      have hk0 : k = 0 := by
        have := (IntSLP.mk []).evalTable_length; simp [IntSLP.size] at this; omega
      subst hk0
      simp [IntSLP.evalModTable, IntSLP.evalTable]
    | append_singleton l instr ih =>
      intro hval
      have hval_l : ∀ (i : ℕ) (h : i < l.length), l[i].lhs ≤ i ∧ l[i].rhs ≤ i := fun i hi ↦ by
        have h1 := hval i (by simp; omega)
        simpa [List.getElem_append_left hi] using h1
      obtain ⟨hlenM, hih⟩ := ih hval_l
      have hinstr := hval l.length (by simp)
      have hget : (l ++ [instr])[l.length]'(by simp) = instr := by simp
      rw [hget] at hinstr
      have hsnocM : (IntSLP.mk (l ++ [instr])).evalModTable m =
          let regs := (IntSLP.mk l).evalModTable m
          regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)] := by
        simp [IntSLP.evalModTable, List.foldl_append]
      have hsnocE := evalTable_snoc l instr
      refine ⟨by rw [hsnocM, List.length_append, List.length_singleton, hlenM, List.length_append,
        List.length_singleton], fun k hk ↦ ?_⟩
      have hlenE := (IntSLP.mk l).evalTable_length
      by_cases hkl : k < (IntSLP.mk l).evalTable.length
      · have hklM : k < ((IntSLP.mk l).evalModTable m).length := by
          rw [hlenM]; rw [hlenE] at hkl; simpa [IntSLP.size] using hkl
        have heqE : (IntSLP.mk (l ++ [instr])).evalTable[k] = (IntSLP.mk l).evalTable[k] := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[k]? =
              ((IntSLP.mk l).evalTable)[k]? := by
            rw [hsnocE]; exact List.getElem?_append_left hkl
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkl] at h1
          exact Option.some.inj h1
        rw [hsnocM, List.getElem?_append_left hklM, heqE]
        exact hih k hkl
      · have hk_eq : k = l.length + 1 := by
          have := (IntSLP.mk (l ++ [instr])).evalTable_length
          simp [IntSLP.size] at this hlenE
          omega
        subst hk_eq
        have hlhs_lt : instr.lhs < (IntSLP.mk l).evalTable.length := by
          rw [hlenE]; simp [IntSLP.size]; omega
        have hrhs_lt : instr.rhs < (IntSLP.mk l).evalTable.length := by
          rw [hlenE]; simp [IntSLP.size]; omega
        have hlhs_m : ((IntSLP.mk l).evalModTable m).getD instr.lhs 0 =
            (((IntSLP.mk l).evalTable[instr.lhs]) % (m : ℤ)).toNat := by
          have h1 := hih instr.lhs hlhs_lt
          have hltM : instr.lhs < ((IntSLP.mk l).evalModTable m).length := by omega
          rw [List.getElem?_eq_getElem hltM] at h1
          have h2 : (((IntSLP.mk l).evalModTable m)[instr.lhs] : ℤ) =
              ((IntSLP.mk l).evalTable[instr.lhs]) % (m : ℤ) := by simpa using h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltM, Option.getD_some, ← h2]
          simp
        have hrhs_m : ((IntSLP.mk l).evalModTable m).getD instr.rhs 0 =
            (((IntSLP.mk l).evalTable[instr.rhs]) % (m : ℤ)).toNat := by
          have h1 := hih instr.rhs hrhs_lt
          have hltM : instr.rhs < ((IntSLP.mk l).evalModTable m).length := by omega
          rw [List.getElem?_eq_getElem hltM] at h1
          have h2 : (((IntSLP.mk l).evalModTable m)[instr.rhs] : ℤ) =
              ((IntSLP.mk l).evalTable[instr.rhs]) % (m : ℤ) := by simpa using h1
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hltM, Option.getD_some, ← h2]
          simp
        have heq_lastE : (IntSLP.mk (l ++ [instr])).evalTable[l.length + 1] =
            instr.op.evalInt ((IntSLP.mk l).evalTable[instr.lhs])
              ((IntSLP.mk l).evalTable[instr.rhs]) := by
          have h1 : ((IntSLP.mk (l ++ [instr])).evalTable)[l.length + 1]? =
              some (instr.op.evalInt ((IntSLP.mk l).evalTable.getD instr.lhs 0)
                ((IntSLP.mk l).evalTable.getD instr.rhs 0)) := by
            rw [hsnocE, List.getElem?_append_right (by rw [hlenE]; simp [IntSLP.size]), hlenE]
            simp [IntSLP.size]
          rw [List.getElem?_eq_getElem hk] at h1
          have h2 := Option.some.inj h1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlhs_lt,
            List.getElem?_eq_getElem hrhs_lt, Option.getD_some] at h2
          exact h2
        rw [hsnocM, List.getElem?_append_right (by rw [hlenM]), hlenM, Nat.sub_self,
          List.getElem?_cons_zero, Option.map_some, heq_lastE]
        congr 1
        set x : ℤ := (IntSLP.mk l).evalTable[instr.lhs]
        set y : ℤ := (IntSLP.mk l).evalTable[instr.rhs]
        have hxnn : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (Nat.cast_ne_zero.mpr hm.ne')
        have hynn : 0 ≤ y % (m : ℤ) := Int.emod_nonneg y (Nat.cast_ne_zero.mpr hm.ne')
        have hylt : (y % (m : ℤ)).toNat < m := by
          have h1 := Int.emod_lt_of_pos y (Nat.cast_pos.mpr hm)
          omega
        rw [hlhs_m, hrhs_m]
        cases instr.op with
        | add =>
          simp only [SLPOp.evalMod, SLPOp.evalInt]
          rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn,
            Int.add_emod_emod, Int.emod_add_emod]
        | sub =>
          simp only [SLPOp.evalMod, SLPOp.evalInt]
          rw [Nat.mod_eq_of_lt hylt, Int.natCast_emod, Nat.cast_add,
            Nat.cast_sub (le_of_lt hylt), Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn]
          have : (x % (m : ℤ) + ((m : ℤ) - y % (m : ℤ))) % (m : ℤ) =
              ((x % (m : ℤ) - y % (m : ℤ)) + (m : ℤ)) % (m : ℤ) := by ring_nf
          rw [this, Int.add_emod_right, Int.sub_emod_emod, Int.emod_sub_emod]
        | mul =>
          simp only [SLPOp.evalMod, SLPOp.evalInt]
          rw [Int.natCast_emod, Nat.cast_mul, Int.toNat_of_nonneg hxnn, Int.toNat_of_nonneg hynn,
            ← Int.mul_emod]
  obtain ⟨hlenM, hih⟩ := htable P.steps hP
  have hlenE := P.evalTable_length
  have h1 := hih P.size (by rw [hlenE]; omega)
  have hltM : P.size < (P.evalModTable m).length := by rw [hlenM]; simp [IntSLP.size]
  rw [List.getElem?_eq_getElem hltM, Option.map_some, Option.some.injEq] at h1
  have hE : P.eval = P.evalTable[P.size]'(by rw [hlenE]; omega) := by
    rw [IntSLP.eval, List.getLast_eq_getElem]
    congr 1; rw [hlenE]; omega
  have hM : P.evalMod m = (P.evalModTable m)[P.size]'hltM := by
    rw [IntSLP.evalMod, List.getLast_eq_getElem]
    congr 1; rw [hlenM]; simp [IntSLP.size]
  rw [hM, hE, h1]

private theorem poly_instr_op :
    ComputableInPolyTime SLPInstr.op encSLPInstr encSLPOp :=
  (ComputableInPolyTime.fst encSLPOp (encPair encNat encNat)).comp
    (ComputableInPolyTime.of_eq (f := fun i : SLPInstr => (i.op, (i.lhs, i.rhs))) fun _ => rfl)

private theorem poly_instr_lhs :
    ComputableInPolyTime SLPInstr.lhs encSLPInstr encNat :=
  (ComputableInPolyTime.fst encNat encNat).comp
    ((ComputableInPolyTime.snd encSLPOp (encPair encNat encNat)).comp
      (ComputableInPolyTime.of_eq (f := fun i : SLPInstr => (i.op, (i.lhs, i.rhs)))
        fun _ => rfl))

private theorem poly_instr_rhs :
    ComputableInPolyTime SLPInstr.rhs encSLPInstr encNat :=
  (ComputableInPolyTime.snd encNat encNat).comp
    ((ComputableInPolyTime.snd encSLPOp (encPair encNat encNat)).comp
      (ComputableInPolyTime.of_eq (f := fun i : SLPInstr => (i.op, (i.lhs, i.rhs)))
        fun _ => rfl))

private theorem poly_instr_mk {α : Type} {encIn : α ↪ List Bool}
    {fop : α → SLPOp} {flhs frhs : α → ℕ}
    (hop : ComputableInPolyTime fop encIn encSLPOp)
    (hlhs : ComputableInPolyTime flhs encIn encNat)
    (hrhs : ComputableInPolyTime frhs encIn encNat) :
    ComputableInPolyTime (fun x => SLPInstr.mk (fop x) (flhs x) (frhs x)) encIn encSLPInstr :=
  (hop.prod (hlhs.prod hrhs)).of_enc_eq fun _ => rfl

private theorem poly_max_one :
    ComputableInPolyTime (fun m : ℕ => max m 1) encNat encNat := by
  have hcond : ComputableInPolyTime (fun m : ℕ => m == 0) encNat encBool :=
    ComputableInPolyTime.beq ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
  have hite : ComputableInPolyTime (fun m : ℕ => if m == 0 then 1 else m) encNat encNat :=
    hcond.ite (ComputableInPolyTime.const 1) ComputableInPolyTime.id'
  refine hite.of_enc_eq fun m => congrArg encNat ?_
  cases m <;> simp

private theorem poly_slpOp_evalMod :
    ComputableInPolyTime
      (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.1.evalMod q.2.1 q.2.2.1 q.2.2.2)
      (encPair encSLPOp (encPair encNat (encPair encNat encNat))) encNat := by
  let encIn := encPair encSLPOp (encPair encNat (encPair encNat encNat))
  have hop : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.1) encIn encSLPOp :=
    ComputableInPolyTime.fst _ _
  have hrest : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2) encIn
      (encPair encNat (encPair encNat encNat)) := ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hrest
  have hab : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.2) encIn
      (encPair encNat encNat) := (ComputableInPolyTime.snd _ _).comp hrest
  have ha : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp hab
  have hb : ComputableInPolyTime (fun q : SLPOp × (ℕ × (ℕ × ℕ)) => q.2.2.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp hab
  have hadd := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_add' ha hb) hm
  have hsub := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add' ha
      (ComputableInPolyTime.binary_sub' hm (ComputableInPolyTime.binary_mod' hb hm))) hm
  have hmul := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_mul' ha hb) hm
  have hisAdd := ComputableInPolyTime.beq hop (ComputableInPolyTime.const SLPOp.add)
  have hisSub := ComputableInPolyTime.beq hop (ComputableInPolyTime.const SLPOp.sub)
  refine (hisAdd.ite hadd (hisSub.ite hsub hmul)).of_enc_eq fun q => congrArg encNat ?_
  rcases q with ⟨op, m, a, b⟩
  cases op <;> rfl

private theorem poly_evalMod_step :
    ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × SLPInstr =>
        q.1.2 ++ [q.2.op.evalMod q.1.1 (q.1.2.getD q.2.lhs 0) (q.1.2.getD q.2.rhs 0)])
      (encPair (encPair encNat (encList encNat)) encSLPInstr) (encList encNat) := by
  let encS := encPair (encPair encNat (encList encNat)) encSLPInstr
  have h1 : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.1) encS
      (encPair encNat (encList encNat)) := ComputableInPolyTime.fst _ _
  have hm : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.1.1) encS encNat :=
    (ComputableInPolyTime.fst _ _).comp' h1
  have hregs : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.1.2) encS
      (encList encNat) := (ComputableInPolyTime.snd _ _).comp' h1
  have hinstr : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2) encS
      encSLPInstr := ComputableInPolyTime.snd _ _
  have hop : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2.op) encS
      encSLPOp := poly_instr_op.comp' hinstr
  have hlhs : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2.lhs) encS
      encNat := poly_instr_lhs.comp' hinstr
  have hrhs : ComputableInPolyTime (fun q : (ℕ × List ℕ) × SLPInstr => q.2.rhs) encS
      encNat := poly_instr_rhs.comp' hinstr
  have hv1 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hregs hlhs
  have hv2 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hregs hrhs
  have hval := poly_slpOp_evalMod.comp' (hop.prod (hm.prod (hv1.prod hv2)))
  have hsing := (ComputableInPolyTime.cons encNat).comp'
    (hval.prod (ComputableInPolyTime.const ([] : List ℕ)))
  exact (ComputableInPolyTime.listAppend encNat).comp' (hregs.prod hsing)

private theorem poly_evalModTablePos :
    ComputableInPolyTime (fun p : IntSLP × ℕ => p.1.evalModTable (max p.2 1))
      (encPair encIntSLP encNat) (encList encNat) := by
  have hpar := poly_max_one.comp' (ComputableInPolyTime.snd encIntSLP encNat)
  have hstepsOf : ComputableInPolyTime IntSLP.steps encIntSLP (encList encSLPInstr) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlist := hstepsOf.comp' (ComputableInPolyTime.fst encIntSLP encNat)
  have hmod1 := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.const 1) hpar
  have hinit := (ComputableInPolyTime.cons encNat).comp'
    (hmod1.prod (ComputableInPolyTime.const ([] : List ℕ)))
  have hgrowth_poly :
      PolyBounded (fun p : IntSLP × ℕ => (encPair encIntSLP encNat p).length)
        (fun p => 2 * (encNat (max p.2 1)).length + 1) :=
    ((PolyBounded.const 2).mul hpar.polyBounded_length).add (.const 1)
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encSLPInstr)
    (encL := encList encSLPInstr) (encB := encList encNat) (encP := encNat)
    (step := fun m regs instr =>
      regs ++ [instr.op.evalMod m (regs.getD instr.lhs 0) (regs.getD instr.rhs 0)])
    hpar hlist hinit poly_evalMod_step hgrowth_poly fun p regs instr _ => by
      have hm_pos : 0 < max p.2 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
      have hval_lt : instr.op.evalMod (max p.2 1) (regs.getD instr.lhs 0)
          (regs.getD instr.rhs 0) < max p.2 1 := by
        cases instr.op <;> exact Nat.mod_lt _ hm_pos
      have hbits_le : (encNat (instr.op.evalMod (max p.2 1) (regs.getD instr.lhs 0)
          (regs.getD instr.rhs 0))).length ≤ (encNat (max p.2 1)).length := by
        rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
        exact Nat.size_le_size hval_lt.le
      simp only [encList_append, encList_cons, encList_nil, List.length_append,
        List.length_nil, add_zero, length_frame]
      omega
  exact hfold

/-- Modular evaluation `P.evalMod (max m 1)` is computable in polynomial time. -/
theorem computableInPolyTime_evalModPos :
    ComputableInPolyTime (fun p : IntSLP × ℕ => p.1.evalMod (max p.2 1))
      (encPair encIntSLP encNat) encNat := by
  have hrev := (ComputableInPolyTime.listReverse encNat).comp' poly_evalModTablePos
  have hlast := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp' hrev
  refine hlast.of_enc_eq fun p => congrArg encNat ?_
  have hne : p.1.evalModTable (max p.2 1) ≠ [] := by
    unfold IntSLP.evalModTable
    suffices ∀ (l : List SLPInstr) (acc : List ℕ), acc ≠ [] →
        l.foldl (fun regs instr =>
          regs ++ [instr.op.evalMod (max p.2 1) (regs.getD instr.lhs 0)
            (regs.getD instr.rhs 0)]) acc ≠ [] from
      this p.1.steps [1 % max p.2 1] (by simp)
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons _ _ ih => intro acc _; exact ih _ (by simp)
  have hsplit : p.1.evalModTable (max p.2 1) =
      (p.1.evalModTable (max p.2 1)).dropLast ++ [(p.1.evalModTable (max p.2 1)).getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  conv_rhs => rw [hsplit]
  simp only [IntSLP.evalMod, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.headD_cons]

/-- SLP multiplication `P.mul Q` is computable in polynomial time. -/
theorem computableInPolyTime_mulSLP :
    ComputableInPolyTime (fun p : IntSLP × IntSLP => p.1.mul p.2)
      (encPair encIntSLP encIntSLP) encIntSLP := by
  have hshift : ComputableInPolyTime (fun p : ℕ × SLPInstr => p.2.shift p.1)
      (encPair encNat encSLPInstr) encSLPInstr := by
    have hoff := ComputableInPolyTime.fst encNat encSLPInstr
    have hinstr := ComputableInPolyTime.snd encNat encSLPInstr
    have hop := poly_instr_op.comp' hinstr
    have hlhs := poly_instr_lhs.comp' hinstr
    have hrhs := poly_instr_rhs.comp' hinstr
    have hlhs' := (ComputableInPolyTime.beq hlhs (ComputableInPolyTime.const 0)).ite
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.binary_add' hlhs hoff)
    have hrhs' := (ComputableInPolyTime.beq hrhs (ComputableInPolyTime.const 0)).ite
      (ComputableInPolyTime.const 0) (ComputableInPolyTime.binary_add' hrhs hoff)
    refine (poly_instr_mk hop hlhs' hrhs').of_enc_eq fun p => congrArg encSLPInstr ?_
    simp only [SLPInstr.shift, beq_iff_eq]
  have hstepsOf : ComputableInPolyTime IntSLP.steps encIntSLP (encList encSLPInstr) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hmkOf : ComputableInPolyTime IntSLP.mk (encList encSLPInstr) encIntSLP :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hPsteps := hstepsOf.comp' (ComputableInPolyTime.fst encIntSLP encIntSLP)
  have hQsteps := hstepsOf.comp' (ComputableInPolyTime.snd encIntSLP encIntSLP)
  have hPsize := ComputableInPolyTime.unary_to_binary.comp'
    ((ComputableInPolyTime.length_list encSLPInstr).comp' hPsteps)
  have hQsize := ComputableInPolyTime.unary_to_binary.comp'
    ((ComputableInPolyTime.length_list encSLPInstr).comp' hQsteps)
  have hQshift := ComputableInPolyTime.mapWith hshift hPsize hQsteps
  have hlastRhs := (ComputableInPolyTime.beq hQsize (ComputableInPolyTime.const 0)).ite
    (ComputableInPolyTime.const 0) (ComputableInPolyTime.binary_add' hPsize hQsize)
  have hlastInstr := poly_instr_mk (ComputableInPolyTime.const SLPOp.mul) hPsize hlastRhs
  have hlastList := (ComputableInPolyTime.cons encSLPInstr).comp'
    (hlastInstr.prod (ComputableInPolyTime.const ([] : List SLPInstr)))
  have hsteps1 := (ComputableInPolyTime.listAppend encSLPInstr).comp' (hPsteps.prod hQshift)
  have hsteps := (ComputableInPolyTime.listAppend encSLPInstr).comp' (hsteps1.prod hlastList)
  have hcomb := hmkOf.comp' hsteps
  refine hcomb.of_enc_eq fun p => congrArg encIntSLP ?_
  simp only [IntSLP.mul, IntSLP.size, beq_iff_eq]
  rfl

end CslibFrontier.Complexity
