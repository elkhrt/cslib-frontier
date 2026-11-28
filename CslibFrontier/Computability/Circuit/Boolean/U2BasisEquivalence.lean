module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.Depth
import Cslib.Computability.Circuit.Depth
import Mathlib.Tactic.SplitIfs

/-!
# Boolean Circuit Bases (`U_2`, `B_2`, De Morgan, `{∧, ⊕, ¬}`) and Size-Depth Equivalence

This module defines the standard binary Boolean circuit bases `U_2` (all 14 binary Boolean
operations except `XOR` and `XNOR`), `B_2` (all 16 binary Boolean operations), and the
`{∧, ⊕, ¬, 0, 1}` basis over `Cslib.Circuits.Circuit`, and proves simultaneous binary-gate size and
depth equivalence between `U_2` and the De Morgan basis `{∧, ∨, ¬, 0, 1}` (with free negations).

## Main definitions

* `U2Op`, `u2Signature`, `u2Interpretation`: the 14-operator `U_2` basis.
* `B2Op`, `b2Signature`, `b2Interpretation`: the full 16-operator `B_2` basis.
* `XorBasisOp`, `xorBasisSignature`, `xorBasisInterpretation`, `xorBasisBinaryCost`: the
  `{∧, ⊕, ¬, 0, 1}` basis and its binary-gate cost function.
* `u2ToDeMorgan`: semantics-, binary-cost-, and binary-depth-preserving compilation from `U_2`
  circuits to De Morgan circuits.

## Main results

* `u2Op_characterization`: `U2Op.eval` ranges over all binary Boolean functions except `XOR` and
  `XNOR`.
* `u2_demorgan_size_depth_iff`: for every non-constant Boolean function other than a single negated
  input `x ↦ !(x i)`, simultaneous size and depth in `U_2` equals binary gate count and binary
  depth in the De Morgan basis.
* `negInput_u2_demorgan_gap`: sharpness showing that single-variable negation has binary cost `0`
  in De Morgan circuits but size at least `1` in `U_2`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits

/-! ## 1. The `U_2` Basis and Negation-Absorption Rules -/

/-- The 14 binary Boolean operators of `U_2` (all binary Boolean functions except `XOR` and `XNOR`,
comprising constants, projections, negated projections, and signed AND/OR gates). -/
inductive U2Op : Type
  /-- `*₁(p, q) = 1`. -/
  | op1_true : U2Op
  /-- `*₂(p, q) = 0`. -/
  | op2_false : U2Op
  /-- `*₃(p, q) = p`. -/
  | op3_fst : U2Op
  /-- `*₄(p, q) = ¬p`. -/
  | op4_notFst : U2Op
  /-- `*₅(p, q) = q`. -/
  | op5_snd : U2Op
  /-- `*₆(p, q) = ¬q`. -/
  | op6_notSnd : U2Op
  /-- `*₇(p, q) = p ∨ ¬q`. -/
  | op7_orNot : U2Op
  /-- `*₈(p, q) = ¬p ∧ q`. -/
  | op8_notAnd : U2Op
  /-- `*₉(p, q) = ¬p ∨ q`. -/
  | op9_notOr : U2Op
  /-- `*₁₀(p, q) = p ∧ ¬q`. -/
  | op10_andNot : U2Op
  /-- `*₁₁(p, q) = p ∧ q`. -/
  | op11_and : U2Op
  /-- `*₁₂(p, q) = ¬p ∨ ¬q` (NAND). -/
  | op12_nand : U2Op
  /-- `*₁₃(p, q) = p ∨ q`. -/
  | op13_or : U2Op
  /-- `*₁₄(p, q) = ¬p ∧ ¬q` (NOR). -/
  | op14_nor : U2Op
  deriving DecidableEq

/-- Truth-table semantics of the 14 `U_2` operators. -/
@[expose] def U2Op.eval : U2Op → Bool → Bool → Bool
  | .op1_true => fun _ _ ↦ true
  | .op2_false => fun _ _ ↦ false
  | .op3_fst => fun p _ ↦ p
  | .op4_notFst => fun p _ ↦ !p
  | .op5_snd => fun _ q ↦ q
  | .op6_notSnd => fun _ q ↦ !q
  | .op7_orNot => fun p q ↦ p || !q
  | .op8_notAnd => fun p q ↦ !p && q
  | .op9_notOr => fun p q ↦ !p || q
  | .op10_andNot => fun p q ↦ p && !q
  | .op11_and => fun p q ↦ p && q
  | .op12_nand => fun p q ↦ !p || !q
  | .op13_or => fun p q ↦ p || q
  | .op14_nor => fun p q ↦ !p && !q

/-- Exact characterization of `U_2`: `U2Op` realizes every binary Boolean function except `xor`
and `xnor`. -/
theorem u2Op_characterization (f : Bool → Bool → Bool) :
    (∃ op : U2Op, op.eval = f) ↔ (f ≠ xor ∧ f ≠ fun a b ↦ !(xor a b)) := by
  constructor
  · rintro ⟨op, rfl⟩
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases op <;>
      · have h00 := congrFun (congrFun h false) false
        have h01 := congrFun (congrFun h false) true
        have h10 := congrFun (congrFun h true) false
        have h11 := congrFun (congrFun h true) true
        simp [U2Op.eval] at h00 h01 h10 h11
    · cases op <;>
      · have h00 := congrFun (congrFun h false) false
        have h01 := congrFun (congrFun h false) true
        have h10 := congrFun (congrFun h true) false
        have h11 := congrFun (congrFun h true) true
        simp [U2Op.eval] at h00 h01 h10 h11
  · rintro ⟨h_nxor, h_nxnor⟩
    have hf_ext : ∀ g : Bool → Bool → Bool,
        g true true = f true true → g true false = f true false →
        g false true = f false true → g false false = f false false → g = f := by
      intro g h11 h10 h01 h00
      funext a b
      cases a <;> cases b <;> assumption
    cases h11 : f true true <;> cases h10 : f true false <;>
      cases h01 : f false true <;> cases h00 : f false false
    · exact ⟨.op2_false, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op14_nor, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op8_notAnd, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op4_notFst, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op10_andNot, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op6_notSnd, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exfalso; apply h_nxor; exact (hf_ext xor h11.symm h10.symm h01.symm h00.symm).symm
    · exact ⟨.op12_nand, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op11_and, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exfalso; apply h_nxnor
      exact (hf_ext (fun a b ↦ !(xor a b)) h11.symm h10.symm h01.symm h00.symm).symm
    · exact ⟨.op5_snd, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op9_notOr, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op3_fst, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op7_orNot, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op13_or, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩
    · exact ⟨.op1_true, hf_ext _ h11.symm h10.symm h01.symm h00.symm⟩

/-- Whether a `U2Op` is a proper binary operator (`*₇ .. *₁₄`, depending on both inputs). -/
@[expose] def U2Op.isProper : U2Op → Bool
  | .op7_orNot | .op8_notAnd | .op9_notOr | .op10_andNot
  | .op11_and | .op12_nand | .op13_or | .op14_nor => true
  | _ => false

/-- Absorb a negated left input `¬p` into a `U2Op`. -/
@[expose] def U2Op.absorbNegLeft : U2Op → Option U2Op
  | .op7_orNot => some .op12_nand
  | .op8_notAnd => some .op11_and
  | .op9_notOr => some .op13_or
  | .op10_andNot => some .op14_nor
  | .op11_and => some .op8_notAnd
  | .op12_nand => some .op7_orNot
  | .op13_or => some .op9_notOr
  | .op14_nor => some .op10_andNot
  | _ => none

/-- Absorb a negated right input `¬q` into a `U2Op`. -/
@[expose] def U2Op.absorbNegRight : U2Op → Option U2Op
  | .op7_orNot => some .op13_or
  | .op8_notAnd => some .op14_nor
  | .op9_notOr => some .op12_nand
  | .op10_andNot => some .op11_and
  | .op11_and => some .op10_andNot
  | .op12_nand => some .op9_notOr
  | .op13_or => some .op7_orNot
  | .op14_nor => some .op8_notAnd
  | _ => none

/-- Soundness of absorbing a negated left input into a `U2Op`. -/
theorem U2Op.absorbNegLeft_eval {op op' : U2Op} (h : op.absorbNegLeft = some op') (p q : Bool) :
    op'.eval p q = op.eval (!p) q := by
  cases op <;> simp only [U2Op.absorbNegLeft, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> cases p <;> cases q <;> rfl

/-- Soundness of absorbing a negated right input into a `U2Op`. -/
theorem U2Op.absorbNegRight_eval {op op' : U2Op} (h : op.absorbNegRight = some op') (p q : Bool) :
    op'.eval p q = op.eval p (!q) := by
  cases op <;> simp only [U2Op.absorbNegRight, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> cases p <;> cases q <;> rfl

/-- Negate a `U2Op` pointwise (`¬(*₇) = *₈`, `¬(*₉) = *₁₀`, etc.). -/
@[expose] def U2Op.negate : U2Op → U2Op
  | .op1_true => .op2_false
  | .op2_false => .op1_true
  | .op3_fst => .op4_notFst
  | .op4_notFst => .op3_fst
  | .op5_snd => .op6_notSnd
  | .op6_notSnd => .op5_snd
  | .op7_orNot => .op8_notAnd
  | .op8_notAnd => .op7_orNot
  | .op9_notOr => .op10_andNot
  | .op10_andNot => .op9_notOr
  | .op11_and => .op12_nand
  | .op12_nand => .op11_and
  | .op13_or => .op14_nor
  | .op14_nor => .op13_or

/-- Soundness of `U2Op.negate`: `op.negate.eval p q = !(op.eval p q)`. -/
theorem U2Op.eval_negate (op : U2Op) (p q : Bool) : op.negate.eval p q = !(op.eval p q) := by
  cases op <;> cases p <;> cases q <;> rfl

/-- Map each of the 8 signed binary `{AND, OR}` gates
to a single proper `U2Op`. -/
@[expose] def signedBinToU2Op (isOr negL negR : Bool) : U2Op :=
  match isOr, negL, negR with
  | false, false, false => .op11_and
  | false, false, true => .op10_andNot
  | false, true, false => .op8_notAnd
  | false, true, true => .op14_nor
  | true, false, false => .op13_or
  | true, false, true => .op7_orNot
  | true, true, false => .op9_notOr
  | true, true, true => .op12_nand

/-- Soundness of `signedBinToU2Op`: `(signedBinToU2Op isOr negL negR).eval p q` agrees with the
signed binary
De Morgan gate. -/
theorem signedBinToU2Op_eval (isOr negL negR p q : Bool) :
    (signedBinToU2Op isOr negL negR).eval p q =
      if isOr then (xor p negL) || (xor q negR) else (xor p negL) && (xor q negR) := by
  cases isOr <;> cases negL <;> cases negR <;> cases p <;> cases q <;> rfl

/-- `Cslib` circuit signature for the `U_2` basis (14 binary operations, all of arity `2`). -/
abbrev u2Signature : Signature.{0} where
  Op := U2Op
  Arity _ := 2

/-- Standard Boolean interpretation of `u2Signature`. -/
@[expose] def u2Interpretation : Interpretation u2Signature Bool :=
  fun op args ↦ op.eval (args 0) (args 1)

/-! ## 2. The `B_2` Basis and the `{∧, ⊕, ¬, 0, 1}` Basis -/

/-- All 16 binary Boolean operators `B_2`, encoded by their 4-bit truth table `(tt, tf, ft, ff)`. -/
@[ext] structure B2Op : Type where
  /-- Value on `(true, true)`. -/
  tt : Bool
  /-- Value on `(true, false)`. -/
  tf : Bool
  /-- Value on `(false, true)`. -/
  ft : Bool
  /-- Value on `(false, false)`. -/
  ff : Bool
  deriving DecidableEq

/-- Truth-table evaluation of a `B2Op`. -/
@[expose] def B2Op.eval (op : B2Op) (p q : Bool) : Bool :=
  match p, q with
  | true, true => op.tt
  | true, false => op.tf
  | false, true => op.ft
  | false, false => op.ff

/-- Embed `U2Op` into `B2Op`. -/
@[expose] def U2Op.toB2Op (op : U2Op) : B2Op :=
  ⟨op.eval true true, op.eval true false, op.eval false true, op.eval false false⟩

/-- `U2Op.toB2Op` preserves evaluation. -/
theorem U2Op.eval_toB2Op (op : U2Op) (p q : Bool) : op.toB2Op.eval p q = op.eval p q := by
  cases p <;> cases q <;> rfl

/-- Exclusive-or `⊕` in `B_2`. -/
@[expose] def B2Op.xorOp : B2Op := ⟨false, true, true, false⟩

/-- Biconditional `⊙` (`¬⊕`) in `B_2`. -/
@[expose] def B2Op.xnorOp : B2Op := ⟨true, false, false, true⟩

/-- Evaluation of `B2Op.xorOp`. -/
theorem B2Op.eval_xorOp (p q : Bool) : B2Op.xorOp.eval p q = xor p q := by
  cases p <;> cases q <;> rfl

/-- Evaluation of `B2Op.xnorOp`. -/
theorem B2Op.eval_xnorOp (p q : Bool) : B2Op.xnorOp.eval p q = !(xor p q) := by
  cases p <;> cases q <;> rfl

/-- Proper binary `B2Op`s: operators depending genuinely on both inputs (`*₇ .. *₁₄`, `⊕`, `⊙`). -/
@[expose] def B2Op.isProper (op : B2Op) : Bool :=
  (!decide (op.tt = op.ft) || !decide (op.tf = op.ff)) &&
  (!decide (op.tt = op.tf) || !decide (op.ft = op.ff))

/-- `U2Op.toB2Op` preserves `isProper`. -/
theorem U2Op.toB2Op_isProper (op : U2Op) : op.toB2Op.isProper = op.isProper := by
  cases op <;> rfl

/-- Negate any `B2Op`. -/
@[expose] def B2Op.negate (op : B2Op) : B2Op :=
  ⟨!op.tt, !op.tf, !op.ft, !op.ff⟩

/-- Evaluation of `B2Op.negate`. -/
theorem B2Op.eval_negate (op : B2Op) (p q : Bool) : op.negate.eval p q = !(op.eval p q) := by
  rcases op with ⟨tt, tf, ft, ff⟩
  cases p <;> cases q <;> rfl

/-- Absorb a negated left input `¬p` into any `B2Op`. -/
@[expose] def B2Op.absorbNegLeft (op : B2Op) : B2Op :=
  ⟨op.ft, op.ff, op.tt, op.tf⟩

/-- Absorb a negated right input `¬q` into any `B2Op`. -/
@[expose] def B2Op.absorbNegRight (op : B2Op) : B2Op :=
  ⟨op.tf, op.tt, op.ff, op.ft⟩

/-- Evaluation of `B2Op.absorbNegLeft`. -/
theorem B2Op.eval_absorbNegLeft (op : B2Op) (p q : Bool) :
    op.absorbNegLeft.eval p q = op.eval (!p) q := by
  rcases op with ⟨tt, tf, ft, ff⟩
  cases p <;> cases q <;> rfl

/-- Evaluation of `B2Op.absorbNegRight`. -/
theorem B2Op.eval_absorbNegRight (op : B2Op) (p q : Bool) :
    op.absorbNegRight.eval p q = op.eval p (!q) := by
  rcases op with ⟨tt, tf, ft, ff⟩
  cases p <;> cases q <;> rfl

/-- `Cslib` circuit signature for the full binary basis `B_2` (16 operations, all of arity `2`). -/
abbrev b2Signature : Signature.{0} where
  Op := B2Op
  Arity _ := 2

/-- Standard Boolean interpretation of `b2Signature`. -/
@[expose] def b2Interpretation : Interpretation b2Signature Bool :=
  fun op args ↦ op.eval (args 0) (args 1)

/-- Operations of the `{∧, ⊕, ¬, 0, 1}` circuit basis. -/
inductive XorBasisOp : Type
  /-- Constant `0` or `1`. -/
  | const (b : Bool) : XorBasisOp
  /-- Unary negation `¬`. -/
  | not : XorBasisOp
  /-- Binary conjunction `∧`. -/
  | and : XorBasisOp
  /-- Binary exclusive-or `⊕`. -/
  | xor : XorBasisOp
  deriving DecidableEq

/-- `Cslib` circuit signature for the `{∧, ⊕, ¬, 0, 1}` basis. -/
abbrev xorBasisSignature : Signature.{0} where
  Op := XorBasisOp
  Arity
    | .const _ => 0
    | .not => 1
    | .and => 2
    | .xor => 2

/-- Standard Boolean interpretation of `xorBasisSignature`. -/
@[expose] def xorBasisInterpretation : Interpretation xorBasisSignature Bool
  | .const b, _ => b
  | .not, args => !(args 0)
  | .and, args => args 0 && args 1
  | .xor, args => xor (args 0) (args 1)

/-- Binary gate cost on `{∧, ⊕, ¬, 0, 1}`: charges `1` per `∧`/`⊕` gate and `0` for `¬`/`const`. -/
@[expose] def xorBasisBinaryCost : XorBasisOp → ℕ
  | .const _ | .not => 0
  | .and | .xor => 1

/-! ## 3. Generic Depth & Program-Truncation Helpers for `Cslib.Circuits` -/

private theorem boolInterp_const (b : Bool) (args : Fin 0 → Bool) :
    Boolean.interpretation (.const b) args = b := rfl

private theorem boolInterp_not (args : Fin 1 → Bool) :
    Boolean.interpretation .not args = !(args 0) := rfl

private theorem fin2_sup_eq' (f : Fin 2 → ℕ) : Finset.univ.sup f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun a _ ↦ ?_
    have ha : a = 0 ∨ a = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp a.isLt with h0 | h1
      · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp h0))
      · exact Or.inr (Fin.ext h1)
    rcases ha with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))

private theorem line_depth_u2 {n k : ℕ} (op : U2Op) (w : Fin 2 → Wire n k) (ds : Wire n k → ℕ) :
    (⟨op, w⟩ : Line u2Signature n k).depth ds = max (ds (w 0)) (ds (w 1)) + 1 := by
  rw [← Line.depthWith_one, Line.depthWith_eq_sup]
  simp only [Pi.one_apply]
  exact congrArg (· + 1) (fin2_sup_eq' (fun a : Fin 2 ↦ ds (w a)))

private theorem program_depths_gate_castSucc {σ : Signature.{0}} {n g : ℕ}
    (p : Program σ n g) (line : Line σ n g) (j : Fin g) :
    (p.gate line).depths j.castSucc = p.depths j := by
  rw [← Program.depthsWith_one, Program.depthsWith_gate_castSucc, Program.depthsWith_one]

private theorem program_depths_gate_last {σ : Signature.{0}} {n g : ℕ}
    (p : Program σ n g) (line : Line σ n g) :
    (p.gate line).depths (Fin.last g) = line.depth p.wireDepths := by
  rw [← Program.depthsWith_one, Program.depthsWith_gate_last, Program.wireDepthsWith_one,
    Line.depthWith_one]

private theorem circuit_depth_one_output {σ : Signature.{0}} {n : ℕ} (c : Circuit σ n 1) :
    c.depth = c.program.wireDepths (c.outputs 0) := by
  have h1 : c.depth = c.depthWith 1 := (Circuit.depthWith_one c).symm
  rw [h1, Circuit.depthWith_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj; simp
  · have hle := Finset.le_sup (f := fun j : Fin 1 ↦ c.program.wireDepthsWith 1 (c.outputs j))
      (Finset.mem_univ (0 : Fin 1))
    simpa only [Program.wireDepthsWith_one] using hle

private theorem circuit_depthWith_one_output {σ : Signature.{0}} {n : ℕ} (cost : σ.Op → ℕ)
    (c : Circuit σ n 1) :
    c.depthWith cost = c.program.wireDepthsWith cost (c.outputs 0) := by
  rw [Circuit.depthWith_eq_sup]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun j _ ↦ ?_
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj; exact le_rfl
  · exact Finset.le_sup (f := fun j : Fin 1 ↦ c.program.wireDepthsWith cost (c.outputs j))
      (Finset.mem_univ (0 : Fin 1))

private def programTake {σ : Signature.{0}} {n : ℕ} :
    ∀ {g : ℕ}, Program σ n g → (k : ℕ) → k ≤ g → Program σ n k
  | 0, .empty, 0, _ => .empty
  | g + 1, .gate p line, k, hk =>
    if h : k = g + 1 then
      h ▸ Program.gate p line
    else
      programTake p k (by omega)

private theorem programTake_eval {σ : Signature.{0}} {n : ℕ} (i : Interpretation σ Bool)
    (x : BitString n) :
    ∀ {g : ℕ} (p : Program σ n g) (k : ℕ) (hk : k ≤ g) (j : Fin k),
      (programTake p k hk).eval i x j = p.eval i x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
  | 0, .empty, 0, _, j => j.elim0
  | g + 1, .gate p line, k, hk, j => by
    unfold programTake
    by_cases h : k = g + 1
    · subst h; simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt : j.val < g := by have := j.isLt; omega
      have hcast : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin (g + 1)) =
          (⟨j.val, hlt⟩ : Fin g).castSucc := rfl
      rw [hcast, Program.eval_gate_castSucc]
      exact programTake_eval i x p k (by omega) j

private theorem programTake_depths {σ : Signature.{0}} {n : ℕ} :
    ∀ {g : ℕ} (p : Program σ n g) (k : ℕ) (hk : k ≤ g) (j : Fin k),
      (programTake p k hk).depths j = p.depths ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
  | 0, .empty, 0, _, j => j.elim0
  | g + 1, .gate p line, k, hk, j => by
    unfold programTake
    by_cases h : k = g + 1
    · subst h; simp only [↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hlt : j.val < g := by have := j.isLt; omega
      have hcast : (⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ : Fin (g + 1)) =
          (⟨j.val, hlt⟩ : Fin g).castSucc := rfl
      rw [hcast, program_depths_gate_castSucc]
      exact programTake_depths p k (by omega) j

private def wireCastLE {n a b : ℕ} (h : a ≤ b) : Wire n a → Wire n b
  | .input i => .input i
  | .gate j => .gate ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩

private theorem wireCastLE_trans {n a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (w : Wire n a) :
    wireCastLE (le_trans h1 h2) w = wireCastLE h2 (wireCastLE h1 w) := by
  cases w <;> rfl

private theorem trace_wireCastLE_succ {σ : Signature.{0}} {n g : ℕ} (i : Interpretation σ Bool)
    (p : Program σ n g) (line : Line σ n g) (x : BitString n) (w : Wire n g) :
    (p.gate line).trace i x (wireCastLE (Nat.le_succ _) w) = p.trace i x w := by
  cases w with
  | input _ => rfl
  | gate j => exact Program.eval_gate_castSucc p line i x j

private theorem wireDepthsWith_wireCastLE_succ {σ : Signature.{0}} {n g : ℕ} (cost : σ.Op → ℕ)
    (p : Program σ n g) (line : Line σ n g) (w : Wire n g) :
    (p.gate line).wireDepthsWith cost (wireCastLE (Nat.le_succ _) w) =
      p.wireDepthsWith cost w := by
  cases w with
  | input _ => rfl
  | gate j => exact Program.depthsWith_gate_castSucc cost p line j

/-! ## 4. Translation `U_2 → De Morgan` (`u2ToDeMorgan`) -/

private structure DMState (n : ℕ) : Type where
  numGates : ℕ
  prog : Program Boolean.signature n numGates

private structure DMMapAcc (n k : ℕ) : Type where
  st : DMState n
  wireMap : Fin k → Wire n st.numGates

private def dmMapWire {n k : ℕ} (acc : DMMapAcc n k) : Wire n k → Wire n acc.st.numGates
  | .input i => .input i
  | .gate j => acc.wireMap j

private def dmAppend {n : ℕ} (st : DMState n) (line : Line Boolean.signature n st.numGates) :
    DMState n :=
  ⟨st.numGates + 1, st.prog.gate line⟩

private structure DMMaybeNotOut (n m : ℕ) : Type where
  st : DMState n
  hle : m ≤ st.numGates
  wire : Wire n st.numGates

private def dmMaybeNot {n : ℕ} (st : DMState n) (neg : Bool) (w : Wire n st.numGates) :
    DMMaybeNotOut n st.numGates :=
  if neg then
    ⟨dmAppend st ⟨.not, fun _ ↦ w⟩, Nat.le_succ _, .gate (Fin.last st.numGates)⟩
  else
    ⟨st, le_rfl, w⟩

private theorem dm_line_depthWith_not {n k : ℕ} (w : Wire n k) (ds : Wire n k → ℕ) :
    (⟨Boolean.Op.not, fun _ ↦ w⟩ : Line Boolean.signature n k).depthWith Boolean.binaryCost ds =
      ds w := by
  rw [Line.depthWith_eq_sup]
  simp only [Boolean.binaryCost_not, Nat.add_zero]
  exact le_antisymm
    (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin 1 ↦ ds w) (Finset.mem_univ (0 : Fin 1)))

private theorem dm_line_depthWith_bin {n k : ℕ} (isOr : Bool) (w0 w1 : Wire n k)
    (ds : Wire n k → ℕ) :
    (⟨if isOr then Boolean.Op.or else Boolean.Op.and,
      fun a ↦ if a.val = 0 then w0 else w1⟩ : Line Boolean.signature n k).depthWith
        Boolean.binaryCost ds = max (ds w0) (ds w1) + 1 := by
  cases isOr
  · rw [Line.depthWith_eq_sup]
    simp only [Bool.false_eq_true, ↓reduceIte, Boolean.binaryCost_and]
    exact congrArg (· + 1) (fin2_sup_eq' (fun a : Fin 2 ↦ ds (if a.val = 0 then w0 else w1)))
  · rw [Line.depthWith_eq_sup]
    simp only [↓reduceIte, Boolean.binaryCost_or]
    exact congrArg (· + 1) (fin2_sup_eq' (fun a : Fin 2 ↦ ds (if a.val = 0 then w0 else w1)))

private def dmPushConst {n k : ℕ} (acc : DMMapAcc n k) (b : Bool) : DMMapAcc n (k + 1) :=
  let st' := dmAppend acc.st ⟨.const b, Fin.elim0⟩
  { st := st'
    wireMap := Fin.lastCases (.gate (Fin.last acc.st.numGates))
      (fun j ↦ wireCastLE (Nat.le_succ _) (acc.wireMap j)) }

private def dmPushSigned {n k : ℕ} (acc : DMMapAcc n k) (isOr negL negR : Bool)
    (wu wv : Wire n acc.st.numGates) : DMMapAcc n (k + 1) :=
  let r1 := dmMaybeNot acc.st negL wu
  let r2 := dmMaybeNot r1.st negR (wireCastLE r1.hle wv)
  let line : Line Boolean.signature n r2.st.numGates :=
    ⟨if isOr then .or else .and,
      fun a ↦ if a.val = 0 then wireCastLE r2.hle r1.wire else r2.wire⟩
  let st3 := dmAppend r2.st line
  have hle : acc.st.numGates ≤ st3.numGates :=
    le_trans r1.hle (le_trans r2.hle (Nat.le_succ _))
  { st := st3
    wireMap := Fin.lastCases (.gate (Fin.last r2.st.numGates))
      (fun j ↦ wireCastLE hle (acc.wireMap j)) }

private def compileU2Line {n k : ℕ} (acc : DMMapAcc n k) (line : Line u2Signature n k) :
    DMMapAcc n (k + 1) :=
  let wu := dmMapWire acc (line.wires 0)
  let wv := dmMapWire acc (line.wires 1)
  match line.op with
  | .op1_true => dmPushConst acc true
  | .op2_false => dmPushConst acc false
  | .op3_fst => { st := acc.st, wireMap := Fin.lastCases wu acc.wireMap }
  | .op4_notFst =>
    let st1 := dmAppend acc.st ⟨.not, fun _ ↦ wu⟩
    { st := st1
      wireMap := Fin.lastCases (.gate (Fin.last acc.st.numGates))
        (fun j ↦ wireCastLE (Nat.le_succ _) (acc.wireMap j)) }
  | .op5_snd => { st := acc.st, wireMap := Fin.lastCases wv acc.wireMap }
  | .op6_notSnd =>
    let st1 := dmAppend acc.st ⟨.not, fun _ ↦ wv⟩
    { st := st1
      wireMap := Fin.lastCases (.gate (Fin.last acc.st.numGates))
        (fun j ↦ wireCastLE (Nat.le_succ _) (acc.wireMap j)) }
  | .op7_orNot => dmPushSigned acc true false true wu wv
  | .op8_notAnd => dmPushSigned acc false true false wu wv
  | .op9_notOr => dmPushSigned acc true true false wu wv
  | .op10_andNot => dmPushSigned acc false false true wu wv
  | .op11_and => dmPushSigned acc false false false wu wv
  | .op12_nand => dmPushSigned acc true true true wu wv
  | .op13_or => dmPushSigned acc true false false wu wv
  | .op14_nor => dmPushSigned acc false true true wu wv

private def compileU2Program {n : ℕ} :
    ∀ {g : ℕ}, Program u2Signature n g → DMMapAcc n g
  | _, .empty => { st := ⟨0, .empty⟩, wireMap := Fin.elim0 }
  | _, .gate p line => compileU2Line (compileU2Program p) line

/-- Translate any `U_2` circuit into a De Morgan circuit using at most `1` binary `{∧, ∨}` gate
per `U_2` gate and without increasing binary depth. -/
def u2ToDeMorgan {n : ℕ} (U : Circuit u2Signature n 1) : Circuit Boolean.signature n 1 :=
  let acc := compileU2Program U.program
  { size := acc.st.numGates
    program := acc.st.prog
    outputs := fun _ ↦ dmMapWire acc (U.outputs 0) }

/-- Specification of `u2ToDeMorgan`: preserves semantics, binary cost `≤ U.size`, and binary
depth `≤ U.depth`. -/
theorem u2ToDeMorgan_spec {n : ℕ} (U : Circuit u2Signature n 1) :
    (u2ToDeMorgan U).program.cost Boolean.binaryCost ≤ U.size ∧
    (u2ToDeMorgan U).depthWith Boolean.binaryCost ≤ U.depth ∧
    ∀ x : BitString n,
      (u2ToDeMorgan U).eval Boolean.interpretation x 0 = U.eval u2Interpretation x 0 := by
  have hcast_append : ∀ (st : DMState n) (line : Line Boolean.signature n st.numGates)
      (w : Wire n st.numGates),
      (∀ x, (dmAppend st line).prog.trace Boolean.interpretation x (wireCastLE (Nat.le_succ _) w) =
        st.prog.trace Boolean.interpretation x w) ∧
      (dmAppend st line).prog.wireDepthsWith Boolean.binaryCost (wireCastLE (Nat.le_succ _) w) =
        st.prog.wireDepthsWith Boolean.binaryCost w := by
    intro st line w
    cases w with
    | input _ => exact ⟨fun _ ↦ rfl, rfl⟩
    | gate j =>
      refine ⟨fun x ↦ ?_, ?_⟩
      · exact Program.eval_gate_castSucc st.prog line Boolean.interpretation x j
      · exact Program.depthsWith_gate_castSucc Boolean.binaryCost st.prog line j
  have hmaybe : ∀ (st : DMState n) (neg : Bool) (w : Wire n st.numGates),
      let r := dmMaybeNot st neg w
      r.st.prog.cost Boolean.binaryCost = st.prog.cost Boolean.binaryCost ∧
      (∀ (x : BitString n) (w₀ : Wire n st.numGates),
        r.st.prog.trace Boolean.interpretation x (wireCastLE r.hle w₀) =
          st.prog.trace Boolean.interpretation x w₀) ∧
      (∀ w₀ : Wire n st.numGates,
        r.st.prog.wireDepthsWith Boolean.binaryCost (wireCastLE r.hle w₀) =
          st.prog.wireDepthsWith Boolean.binaryCost w₀) ∧
      (∀ x : BitString n,
        r.st.prog.trace Boolean.interpretation x r.wire =
          xor (st.prog.trace Boolean.interpretation x w) neg) ∧
      r.st.prog.wireDepthsWith Boolean.binaryCost r.wire =
        st.prog.wireDepthsWith Boolean.binaryCost w := by
    intro st neg w
    cases neg with
    | false =>
      dsimp only [dmMaybeNot, Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, fun x w₀ ↦ ?_, fun w₀ ↦ ?_, fun x ↦ by simp, rfl⟩
      · cases w₀ <;> rfl
      · cases w₀ <;> rfl
    | true =>
      dsimp only [dmMaybeNot, ↓reduceIte]
      refine ⟨by simp [dmAppend, Program.cost_gate], fun x w₀ ↦ (hcast_append _ _ w₀).1 x,
        fun w₀ ↦ (hcast_append _ _ w₀).2, fun x ↦ ?_, ?_⟩
      · change (st.prog.gate _).eval Boolean.interpretation x (Fin.last st.numGates) = _
        rw [Program.eval_gate_last]
        simp [Line.eval, boolInterp_not, Program.trace]
      · change (st.prog.gate _).depthsWith Boolean.binaryCost (Fin.last st.numGates) = _
        rw [Program.depthsWith_gate_last]
        exact dm_line_depthWith_not w _
  have hprog : ∀ {g : ℕ} (p : Program u2Signature n g),
      let acc := compileU2Program p
      acc.st.prog.cost Boolean.binaryCost ≤ g ∧
      (∀ (x : BitString n) (j : Fin g),
        acc.st.prog.trace Boolean.interpretation x (acc.wireMap j) =
          p.eval u2Interpretation x j) ∧
      (∀ j : Fin g,
        acc.st.prog.wireDepthsWith Boolean.binaryCost (acc.wireMap j) ≤ p.depths j) := by
    intro g p
    induction p with
    | empty => exact ⟨le_rfl, fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
    | @gate k p line ih =>
      rcases ih with ⟨hcnt, hev, hdep⟩
      dsimp only [compileU2Program]
      set acc₀ := compileU2Program p
      have hw_ev : ∀ (x : BitString n) (w : Wire n k),
          acc₀.st.prog.trace Boolean.interpretation x (dmMapWire acc₀ w) =
            Wire.elim x (p.eval u2Interpretation x) w := by
        intro x w; cases w with | input _ => rfl | gate j => exact hev x j
      have hw_dep : ∀ (w : Wire n k),
          acc₀.st.prog.wireDepthsWith Boolean.binaryCost (dmMapWire acc₀ w) ≤ p.wireDepths w := by
        intro w; cases w with | input _ => exact le_rfl | gate j => exact hdep j
      have hpush : ∀ (isOr negL negR : Bool),
          let acc1 := dmPushSigned acc₀ isOr negL negR
            (dmMapWire acc₀ (line.wires 0)) (dmMapWire acc₀ (line.wires 1))
          acc1.st.prog.cost Boolean.binaryCost ≤ k + 1 ∧
          (∀ (x : BitString n) (j : Fin k),
            acc1.st.prog.trace Boolean.interpretation x (acc1.wireMap j.castSucc) =
              p.eval u2Interpretation x j) ∧
          (∀ x : BitString n,
            acc1.st.prog.trace Boolean.interpretation x (acc1.wireMap (Fin.last k)) =
              if isOr then
                xor (Wire.elim x (p.eval u2Interpretation x) (line.wires 0)) negL ||
                xor (Wire.elim x (p.eval u2Interpretation x) (line.wires 1)) negR
              else
                xor (Wire.elim x (p.eval u2Interpretation x) (line.wires 0)) negL &&
                xor (Wire.elim x (p.eval u2Interpretation x) (line.wires 1)) negR) ∧
          (∀ j : Fin k, acc1.st.prog.wireDepthsWith Boolean.binaryCost (acc1.wireMap j.castSucc) ≤
            p.depths j) ∧
          acc1.st.prog.wireDepthsWith Boolean.binaryCost (acc1.wireMap (Fin.last k)) ≤
            max (p.wireDepths (line.wires 0)) (p.wireDepths (line.wires 1)) + 1 := by
        intro isOr negL negR
        dsimp only [dmPushSigned]
        set wu := dmMapWire acc₀ (line.wires 0)
        set wv := dmMapWire acc₀ (line.wires 1)
        set r1 := dmMaybeNot acc₀.st negL wu
        set r2 := dmMaybeNot r1.st negR (wireCastLE r1.hle wv)
        set l3 : Line Boolean.signature n r2.st.numGates :=
          ⟨if isOr then .or else .and,
            fun a ↦ if a.val = 0 then wireCastLE r2.hle r1.wire else r2.wire⟩
        rcases hmaybe acc₀.st negL wu with ⟨hc1, hev1, hdp1, hv1, hd1⟩
        rcases hmaybe r1.st negR (wireCastLE r1.hle wv) with ⟨hc2, hev2, hdp2, hv2, hd2⟩
        have hcost3 : (dmAppend r2.st l3).prog.cost Boolean.binaryCost =
            acc₀.st.prog.cost Boolean.binaryCost + 1 := by
          dsimp only [dmAppend]
          rw [Program.cost_gate, hc2, hc1]
          cases isOr <;> rfl
        refine ⟨by rw [hcost3]; omega, fun x j ↦ ?_, fun x ↦ ?_, fun j ↦ ?_, ?_⟩
        · simp only [Fin.lastCases_castSucc]
          dsimp only [dmAppend]
          have hw_eq : wireCastLE (le_trans r1.hle (le_trans r2.hle (Nat.le_succ _)))
              (acc₀.wireMap j) =
              wireCastLE (Nat.le_succ _)
                (wireCastLE r2.hle (wireCastLE r1.hle (acc₀.wireMap j))) := by
            cases acc₀.wireMap j <;> rfl
          rw [hw_eq, trace_wireCastLE_succ, hev2, hev1]
          exact hev x j
        · simp only [Fin.lastCases_last]
          change (r2.st.prog.gate l3).eval Boolean.interpretation x (Fin.last r2.st.numGates) = _
          rw [Program.eval_gate_last]
          have harg0 : r2.st.prog.trace Boolean.interpretation x (wireCastLE r2.hle r1.wire) =
              xor (Wire.elim x (p.eval u2Interpretation x) (line.wires 0)) negL := by
            rw [hev2, hv1, hw_ev]
          have harg1 : r2.st.prog.trace Boolean.interpretation x r2.wire =
              xor (Wire.elim x (p.eval u2Interpretation x) (line.wires 1)) negR := by
            rw [hv2, hev1, hw_ev]
          cases isOr
          · change (r2.st.prog.trace Boolean.interpretation x (wireCastLE r2.hle r1.wire) &&
              r2.st.prog.trace Boolean.interpretation x r2.wire) = _
            rw [harg0, harg1]; rfl
          · change (r2.st.prog.trace Boolean.interpretation x (wireCastLE r2.hle r1.wire) ||
              r2.st.prog.trace Boolean.interpretation x r2.wire) = _
            rw [harg0, harg1]; rfl
        · simp only [Fin.lastCases_castSucc]
          dsimp only [dmAppend]
          have hw_eq : wireCastLE (le_trans r1.hle (le_trans r2.hle (Nat.le_succ _)))
              (acc₀.wireMap j) =
              wireCastLE (Nat.le_succ _)
                (wireCastLE r2.hle (wireCastLE r1.hle (acc₀.wireMap j))) := by
            cases acc₀.wireMap j <;> rfl
          rw [hw_eq, wireDepthsWith_wireCastLE_succ, hdp2, hdp1]
          exact hdep j
        · simp only [Fin.lastCases_last]
          change (r2.st.prog.gate l3).depthsWith Boolean.binaryCost (Fin.last r2.st.numGates) ≤ _
          rw [Program.depthsWith_gate_last, dm_line_depthWith_bin, hdp2, hd1, hd2, hdp1]
          exact Nat.add_le_add_right (max_le_max (hw_dep (line.wires 0)) (hw_dep (line.wires 1))) 1
      have hdep_last : (p.gate line).depths (Fin.last k) =
          max (p.wireDepths (line.wires 0)) (p.wireDepths (line.wires 1)) + 1 := by
        rw [program_depths_gate_last]
        rcases line with ⟨op, w⟩
        exact line_depth_u2 op w p.wireDepths
      have hdep_cast : ∀ j : Fin k, (p.gate line).depths j.castSucc = p.depths j :=
        program_depths_gate_castSucc p line
      have finish_signed : ∀ (isOr negL negR : Bool),
          (∀ a b, (if isOr then xor a negL || xor b negR else xor a negL && xor b negR) =
            line.op.eval a b) →
          let acc1 := dmPushSigned acc₀ isOr negL negR
            (dmMapWire acc₀ (line.wires 0)) (dmMapWire acc₀ (line.wires 1))
          acc1.st.prog.cost Boolean.binaryCost ≤ k + 1 ∧
          (∀ (x : BitString n) (j : Fin (k + 1)),
            acc1.st.prog.trace Boolean.interpretation x (acc1.wireMap j) =
              (p.gate line).eval u2Interpretation x j) ∧
          (∀ j : Fin (k + 1), acc1.st.prog.wireDepthsWith Boolean.binaryCost (acc1.wireMap j) ≤
            (p.gate line).depths j) := by
        intro isOr negL negR heq_op
        rcases hpush isOr negL negR with ⟨hc, hev_old, hev_last, hdp_old, hdp_last⟩
        refine ⟨hc, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · rw [Program.eval_gate_last, hev_last, heq_op]; rfl
          · rw [Program.eval_gate_castSucc]; exact hev_old x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · rw [hdep_last]; exact hdp_last
          · rw [hdep_cast]; exact hdp_old j₀
      rcases line with ⟨op, w⟩
      cases op with
      | op1_true =>
        dsimp only [compileU2Line, dmPushConst, dmAppend]
        refine ⟨by rw [Program.cost_gate]; simp only [Boolean.binaryCost_const]; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, Program.trace, Wire.elim,
              Line.eval, boolInterp_const, u2Interpretation, U2Op.eval]
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            rw [trace_wireCastLE_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last]
            rw [Line.depthWith_eq_sup]
            simp only [Boolean.binaryCost_const, Nat.add_zero]
            exact Nat.zero_le _
          · simp only [Fin.lastCases_castSucc, hdep_cast]
            rw [wireDepthsWith_wireCastLE_succ]; exact hdep j₀
      | op2_false =>
        dsimp only [compileU2Line, dmPushConst, dmAppend]
        refine ⟨by rw [Program.cost_gate]; simp only [Boolean.binaryCost_const]; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, Program.trace, Wire.elim,
              Line.eval, boolInterp_const, u2Interpretation, U2Op.eval]
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]
            rw [trace_wireCastLE_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last]
            rw [Line.depthWith_eq_sup]
            simp only [Boolean.binaryCost_const, Nat.add_zero]
            exact Nat.zero_le _
          · simp only [Fin.lastCases_castSucc, hdep_cast]
            rw [wireDepthsWith_wireCastLE_succ]; exact hdep j₀
      | op3_fst =>
        dsimp only [compileU2Line]
        refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last]; exact hw_ev x (w 0)
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 0)) (le_max_left _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast]; exact hdep j₀
      | op4_notFst =>
        dsimp only [compileU2Line]
        refine ⟨by dsimp only [dmAppend]; rw [Program.cost_gate]; simp; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, dmAppend, Program.trace,
              Wire.elim, Line.eval, boolInterp_not, u2Interpretation, U2Op.eval,
              Function.comp_apply]
            exact congrArg (!·) (hw_ev x (w 0))
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc, dmAppend]
            rw [trace_wireCastLE_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last, dmAppend, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last, dm_line_depthWith_not]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 0)) (le_max_left _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast, dmAppend]
            rw [wireDepthsWith_wireCastLE_succ]; exact hdep j₀
      | op5_snd =>
        dsimp only [compileU2Line]
        refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last]; exact hw_ev x (w 1)
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 1)) (le_max_right _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast]; exact hdep j₀
      | op6_notSnd =>
        dsimp only [compileU2Line]
        refine ⟨by dsimp only [dmAppend]; rw [Program.cost_gate]; simp; omega,
          fun x j ↦ ?_, fun j ↦ ?_⟩
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, Program.eval_gate_last, dmAppend, Program.trace,
              Wire.elim, Line.eval, boolInterp_not, u2Interpretation, U2Op.eval,
              Function.comp_apply]
            exact congrArg (!·) (hw_ev x (w 1))
          · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc, dmAppend]
            rw [trace_wireCastLE_succ]; exact hev x j₀
        · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
          · simp only [Fin.lastCases_last, hdep_last, dmAppend, Program.wireDepthsWith_gateWire,
              Program.depthsWith_gate_last, dm_line_depthWith_not]
            exact Nat.le_succ_of_le (le_trans (hw_dep (w 1)) (le_max_right _ _))
          · simp only [Fin.lastCases_castSucc, hdep_cast, dmAppend]
            rw [wireDepthsWith_wireCastLE_succ]; exact hdep j₀
      | op7_orNot => exact finish_signed true false true (fun a b ↦ by cases a <;> cases b <;> rfl)
      | op8_notAnd =>
        exact finish_signed false true false (fun a b ↦ by cases a <;> cases b <;> rfl)
      | op9_notOr => exact finish_signed true true false (fun a b ↦ by cases a <;> cases b <;> rfl)
      | op10_andNot =>
        exact finish_signed false false true (fun a b ↦ by cases a <;> cases b <;> rfl)
      | op11_and => exact finish_signed false false false (fun a b ↦ by cases a <;> cases b <;> rfl)
      | op12_nand => exact finish_signed true true true (fun a b ↦ by cases a <;> cases b <;> rfl)
      | op13_or => exact finish_signed true false false (fun a b ↦ by cases a <;> cases b <;> rfl)
      | op14_nor => exact finish_signed false true true (fun a b ↦ by cases a <;> cases b <;> rfl)
  rcases hprog U.program with ⟨hcnt, hev, hdep⟩
  refine ⟨hcnt, ?_, fun x ↦ ?_⟩
  · rw [circuit_depthWith_one_output, circuit_depth_one_output]
    dsimp only [u2ToDeMorgan]
    cases U.outputs 0 with
    | input _ => exact le_rfl
    | gate j => exact hdep j
  · unfold u2ToDeMorgan Circuit.eval
    dsimp only [Function.comp_apply]
    cases U.outputs 0 with
    | input _ => rfl
    | gate j => exact hev x j

/-! ## 5. Translation `De Morgan → U_2` and Simultaneous Size-Depth Equivalence -/

private inductive SignVal (n bound : ℕ) : Type
  | constVal (b : Bool) : SignVal n bound
  | wire (w : Wire n bound) (neg : Bool) : SignVal n bound

private def SignVal.negate {n bound : ℕ} : SignVal n bound → SignVal n bound
  | .constVal b => .constVal (!b)
  | .wire w neg => .wire w (!neg)

private def SignVal.castLE {n a b : ℕ} (h : a ≤ b) : SignVal n a → SignVal n b
  | .constVal c => .constVal c
  | .wire w neg => .wire (wireCastLE h w) neg

private def SignVal.evalWith {σ : Signature.{0}} {n bound : ℕ} (i : Interpretation σ Bool)
    (p : Program σ n bound) (x : BitString n) : SignVal n bound → Bool
  | .constVal b => b
  | .wire w neg => xor (p.trace i x w) neg

private def SignVal.depthWith {σ : Signature.{0}} {n bound : ℕ} (p : Program σ n bound) :
    SignVal n bound → ℕ
  | .constVal _ => 0
  | .wire w _ => p.wireDepths w

private theorem SignVal.evalWith_negate {σ : Signature.{0}} {n bound : ℕ}
    (i : Interpretation σ Bool) (p : Program σ n bound) (x : BitString n) (v : SignVal n bound) :
    v.negate.evalWith i p x = !(v.evalWith i p x) := by
  cases v with
  | constVal b => cases b <;> rfl
  | wire w neg =>
    dsimp only [SignVal.negate, SignVal.evalWith]
    cases p.trace i x w <;> cases neg <;> rfl

private theorem SignVal.depthWith_negate {σ : Signature.{0}} {n bound : ℕ}
    (p : Program σ n bound) (v : SignVal n bound) :
    v.negate.depthWith p = v.depthWith p := by
  cases v <;> rfl

private structure U2Acc (n k : ℕ) : Type where
  numGates : ℕ
  prog : Program u2Signature n numGates
  wireMap : Fin k → SignVal n numGates

private def u2MapWire {n k : ℕ} (acc : U2Acc n k) : Wire n k → SignVal n acc.numGates
  | .input i => .wire (.input i) false
  | .gate j => acc.wireMap j

private def u2EmitBin {n k : ℕ} (acc : U2Acc n k) (isOr : Bool)
    (u v : SignVal n acc.numGates) : U2Acc n (k + 1) :=
  match u, v with
  | .constVal b, v =>
    let res := if b = isOr then .constVal isOr else v
    { numGates := acc.numGates, prog := acc.prog, wireMap := Fin.lastCases res acc.wireMap }
  | .wire wu nu, .constVal b =>
    let res := if b = isOr then .constVal isOr else .wire wu nu
    { numGates := acc.numGates, prog := acc.prog, wireMap := Fin.lastCases res acc.wireMap }
  | .wire wu nu, .wire wv nv =>
    let line : Line u2Signature n acc.numGates :=
      ⟨signedBinToU2Op isOr nu nv, fun a ↦ if a.val = 0 then wu else wv⟩
    { numGates := acc.numGates + 1
      prog := acc.prog.gate line
      wireMap := Fin.lastCases (.wire (.gate (Fin.last acc.numGates)) false)
        (fun j ↦ (acc.wireMap j).castLE (Nat.le_succ _)) }

private def dmToU2Program {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → U2Acc n g
  | _, .empty => { numGates := 0, prog := .empty, wireMap := Fin.elim0 }
  | _, .gate p line =>
    let acc := dmToU2Program p
    match line with
    | ⟨.const b, _⟩ =>
      { numGates := acc.numGates, prog := acc.prog,
        wireMap := Fin.lastCases (.constVal b) acc.wireMap }
    | ⟨.not, w⟩ =>
      { numGates := acc.numGates, prog := acc.prog,
        wireMap := Fin.lastCases (u2MapWire acc (w 0)).negate acc.wireMap }
    | ⟨.and, w⟩ => u2EmitBin acc false (u2MapWire acc (w 0)) (u2MapWire acc (w 1))
    | ⟨.or, w⟩ => u2EmitBin acc true (u2MapWire acc (w 0)) (u2MapWire acc (w 1))

private def u2NegLast {n : ℕ} : ∀ {g : ℕ}, Program u2Signature n (g + 1) →
    Program u2Signature n (g + 1)
  | _, .gate p ⟨op, w⟩ => .gate p ⟨op.negate, w⟩

private theorem u2NegLast_eval {n g : ℕ} (p : Program u2Signature n (g + 1)) (x : BitString n) :
    (u2NegLast p).eval u2Interpretation x (Fin.last g) =
      !(p.eval u2Interpretation x (Fin.last g)) := by
  cases p with
  | gate p₀ line =>
    rcases line with ⟨op, w⟩
    simp only [u2NegLast, Program.eval_gate_last, Line.eval, u2Interpretation, Function.comp_apply,
      U2Op.eval_negate]

private theorem u2NegLast_depth {n g : ℕ} (p : Program u2Signature n (g + 1)) :
    (u2NegLast p).depths (Fin.last g) = p.depths (Fin.last g) := by
  cases p with
  | gate p₀ line =>
    rcases line with ⟨op, w⟩
    rw [← Program.depthsWith_one, ← Program.depthsWith_one]
    simp only [u2NegLast, Program.depthsWith_gate_last, Program.wireDepthsWith_one,
      Line.depthWith_one, line_depth_u2]

/-- Simultaneous size-and-depth equivalence between De Morgan and `U_2` circuits:
For every non-constant Boolean function `f : BitString n → Bool` other than a single negated
input `x ↦ !(x i)`, `f` is computable by a `U_2` circuit of size `≤ s` and depth `≤ d` iff
`f` is computable by a De Morgan circuit of binary gate cost `≤ s` and binary depth `≤ d`. -/
theorem u2_demorgan_size_depth_iff {n : ℕ} (f : BitString n → Bool)
    (h_nonconst : ∀ b : Bool, f ≠ fun _ ↦ b)
    (h_not_negInput : ∀ i : Fin n, f ≠ fun x ↦ !(x i)) (s d : ℕ) :
    (∃ U : Circuit u2Signature n 1,
      U.size ≤ s ∧ U.depth ≤ d ∧ ∀ x, U.eval u2Interpretation x 0 = f x) ↔
    (∃ C : Circuit Boolean.signature n 1,
      C.program.cost Boolean.binaryCost ≤ s ∧
      C.depthWith Boolean.binaryCost ≤ d ∧
      ∀ x, C.eval Boolean.interpretation x 0 = f x) := by
  constructor
  · rintro ⟨U, hUs, hUd, hUev⟩
    rcases u2ToDeMorgan_spec U with ⟨hcs, hcd, hcev⟩
    exact ⟨u2ToDeMorgan U, le_trans hcs hUs, le_trans hcd hUd, fun x ↦ (hcev x).trans (hUev x)⟩
  · rintro ⟨C, hCs, hCd, hCev⟩
    have hprog : ∀ {g : ℕ} (p : Program Boolean.signature n g),
        let acc := dmToU2Program p
        acc.numGates ≤ p.cost Boolean.binaryCost ∧
        (∀ (x : BitString n) (j : Fin g),
          (acc.wireMap j).evalWith u2Interpretation acc.prog x =
            p.eval Boolean.interpretation x j) ∧
        (∀ j : Fin g, (acc.wireMap j).depthWith acc.prog ≤ p.depthsWith Boolean.binaryCost j) := by
      intro g p
      induction p with
      | empty => exact ⟨le_rfl, fun _ j ↦ j.elim0, fun j ↦ j.elim0⟩
      | @gate k p line ih =>
        rcases ih with ⟨hcnt, hev, hdep⟩
        dsimp only [dmToU2Program]
        set acc₀ := dmToU2Program p
        have hw_ev : ∀ (x : BitString n) (w : Wire n k),
            (u2MapWire acc₀ w).evalWith u2Interpretation acc₀.prog x =
              Wire.elim x (p.eval Boolean.interpretation x) w := by
          intro x w
          cases w with
          | input i => exact Bool.xor_false (x i)
          | gate j => exact hev x j
        have hw_dep : ∀ (w : Wire n k),
            (u2MapWire acc₀ w).depthWith acc₀.prog ≤ p.wireDepthsWith Boolean.binaryCost w := by
          intro w
          cases w with
          | input _ => exact le_rfl
          | gate j => exact hdep j
        have hemit : ∀ (isOr : Bool) (u v : SignVal n acc₀.numGates),
            let acc1 := u2EmitBin acc₀ isOr u v
            acc1.numGates ≤ acc₀.numGates + 1 ∧
            (∀ (x : BitString n) (j : Fin k),
              (acc1.wireMap j.castSucc).evalWith u2Interpretation acc1.prog x =
                (acc₀.wireMap j).evalWith u2Interpretation acc₀.prog x) ∧
            (∀ x : BitString n,
              (acc1.wireMap (Fin.last k)).evalWith u2Interpretation acc1.prog x =
                if isOr then
                  u.evalWith u2Interpretation acc₀.prog x ||
                    v.evalWith u2Interpretation acc₀.prog x
                else
                  u.evalWith u2Interpretation acc₀.prog x &&
                    v.evalWith u2Interpretation acc₀.prog x) ∧
            (∀ j : Fin k, (acc1.wireMap j.castSucc).depthWith acc1.prog =
              (acc₀.wireMap j).depthWith acc₀.prog) ∧
            (acc1.wireMap (Fin.last k)).depthWith acc1.prog ≤
              max (u.depthWith acc₀.prog) (v.depthWith acc₀.prog) + 1 := by
          intro isOr u v
          cases u with
          | constVal b =>
            dsimp only [u2EmitBin]
            refine ⟨Nat.le_succ _, fun _ _ ↦ by simp only [Fin.lastCases_castSucc], fun x ↦ ?_,
              fun _ ↦ by simp only [Fin.lastCases_castSucc], ?_⟩
            · simp only [Fin.lastCases_last]
              cases isOr <;> cases b <;> simp [SignVal.evalWith]
            · simp only [Fin.lastCases_last]
              cases isOr <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true,
                Bool.true_eq_false, SignVal.depthWith]
              · exact Nat.zero_le _
              · exact Nat.le_succ_of_le (le_max_right _ _)
              · exact Nat.le_succ_of_le (le_max_right _ _)
              · exact Nat.zero_le _
          | wire wu nu =>
            cases v with
            | constVal b =>
              dsimp only [u2EmitBin]
              refine ⟨Nat.le_succ _, fun _ _ ↦ by simp only [Fin.lastCases_castSucc], fun x ↦ ?_,
                fun _ ↦ by simp only [Fin.lastCases_castSucc], ?_⟩
              · simp only [Fin.lastCases_last]
                cases isOr <;> cases b <;> simp [SignVal.evalWith]
              · simp only [Fin.lastCases_last]
                cases isOr <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true,
                  Bool.true_eq_false, SignVal.depthWith]
                · exact Nat.zero_le _
                · exact Nat.le_succ_of_le (le_max_left _ _)
                · exact Nat.le_succ_of_le (le_max_left _ _)
                · exact Nat.zero_le _
            | wire wv nv =>
              dsimp only [u2EmitBin]
              refine ⟨le_rfl, fun x j ↦ ?_, fun x ↦ ?_, fun j ↦ ?_, ?_⟩
              · simp only [Fin.lastCases_castSucc]
                cases hvj : acc₀.wireMap j with
                | constVal _ => rfl
                | wire wj nj =>
                  cases wj with
                  | input _ => rfl
                  | gate g₀ =>
                    dsimp only [SignVal.castLE, wireCastLE, SignVal.evalWith, Program.trace,
                      Wire.elim]
                    exact congrArg (xor · nj)
                      (Program.eval_gate_castSucc acc₀.prog _ u2Interpretation x g₀)
              · simp only [Fin.lastCases_last, SignVal.evalWith, Program.trace, Wire.elim,
                  Bool.xor_false]
                rw [Program.eval_gate_last]
                dsimp only [Line.eval, u2Interpretation, Function.comp_apply]
                exact signedBinToU2Op_eval isOr nu nv _ _
              · simp only [Fin.lastCases_castSucc]
                cases hvj : acc₀.wireMap j with
                | constVal _ => rfl
                | wire wj _ =>
                  cases wj with
                  | input _ => rfl
                  | gate g₀ =>
                    dsimp only [SignVal.castLE, wireCastLE, SignVal.depthWith, Program.wireDepths,
                      Wire.elim]
                    exact program_depths_gate_castSucc acc₀.prog _ g₀
              · simp only [Fin.lastCases_last, SignVal.depthWith, Program.wireDepths, Wire.elim]
                rw [program_depths_gate_last, line_depth_u2]
                exact le_rfl
        rcases line with ⟨op, w⟩
        cases op with
        | const b =>
          simp only [Program.cost_gate, Boolean.binaryCost_const, Nat.add_zero]
          refine ⟨hcnt, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, Program.eval_gate_last]; rfl
            · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, SignVal.depthWith, Nat.zero_le]
            · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]; exact hdep j₀
        | not =>
          simp only [Program.cost_gate, Boolean.binaryCost_not, Nat.add_zero]
          refine ⟨hcnt, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, Program.eval_gate_last, SignVal.evalWith_negate,
                hw_ev]; rfl
            · simp only [Fin.lastCases_castSucc, Program.eval_gate_castSucc]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · simp only [Fin.lastCases_last, Program.depthsWith_gate_last, SignVal.depthWith_negate]
              have hln : (⟨Boolean.Op.not, w⟩ : Line Boolean.signature n k).depthWith
                  Boolean.binaryCost (p.wireDepthsWith Boolean.binaryCost) =
                  p.wireDepthsWith Boolean.binaryCost (w 0) := by
                rw [Line.depthWith_eq_sup]
                simp only [Boolean.binaryCost_not, Nat.add_zero]
                exact le_antisymm
                  (Finset.sup_le fun a _ ↦ by
                    have ha : a = 0 := Subsingleton.elim a 0; subst ha; exact le_rfl)
                  (Finset.le_sup (f := fun a : Fin 1 ↦ p.wireDepthsWith Boolean.binaryCost (w a))
                    (Finset.mem_univ (0 : Fin 1)))
              rw [hln]; exact hw_dep (w 0)
            · simp only [Fin.lastCases_castSucc, Program.depthsWith_gate_castSucc]; exact hdep j₀
        | and =>
          simp only [Program.cost_gate, Boolean.binaryCost_and]
          rcases hemit false (u2MapWire acc₀ (w 0)) (u2MapWire acc₀ (w 1)) with
            ⟨hc, hev_old, hev_last, hdp_old, hdp_last⟩
          refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.eval_gate_last, hev_last, hw_ev, hw_ev]; rfl
            · rw [Program.eval_gate_castSucc, hev_old]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup, Boolean.binaryCost_and,
                fin2_sup_eq']
              exact le_trans hdp_last
                (Nat.add_le_add_right (max_le_max (hw_dep (w 0)) (hw_dep (w 1))) 1)
            · rw [Program.depthsWith_gate_castSucc, hdp_old]; exact hdep j₀
        | or =>
          simp only [Program.cost_gate, Boolean.binaryCost_or]
          rcases hemit true (u2MapWire acc₀ (w 0)) (u2MapWire acc₀ (w 1)) with
            ⟨hc, hev_old, hev_last, hdp_old, hdp_last⟩
          refine ⟨by omega, fun x j ↦ ?_, fun j ↦ ?_⟩
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.eval_gate_last, hev_last, hw_ev, hw_ev]; rfl
            · rw [Program.eval_gate_castSucc, hev_old]; exact hev x j₀
          · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
            · rw [Program.depthsWith_gate_last, Line.depthWith_eq_sup, Boolean.binaryCost_or,
                fin2_sup_eq']
              exact le_trans hdp_last
                (Nat.add_le_add_right (max_le_max (hw_dep (w 0)) (hw_dep (w 1))) 1)
            · rw [Program.depthsWith_gate_castSucc, hdp_old]; exact hdep j₀
    rcases hprog C.program with ⟨hcnt, hev, hdep⟩
    set acc := dmToU2Program C.program
    have hout_ev : ∀ x : BitString n,
        (u2MapWire acc (C.outputs 0)).evalWith u2Interpretation acc.prog x = f x := by
      intro x
      rw [← hCev x]
      cases h : C.outputs 0 with
      | input i => simp [u2MapWire, SignVal.evalWith, Circuit.eval, Program.trace, h]
      | gate j => simpa [u2MapWire, Circuit.eval, Program.trace, h] using hev x j
    have hout_dep : (u2MapWire acc (C.outputs 0)).depthWith acc.prog ≤ d := by
      refine le_trans ?_ hCd
      rw [circuit_depthWith_one_output]
      cases h : C.outputs 0 with
      | input _ => exact le_rfl
      | gate j => exact hdep j
    cases hout : u2MapWire acc (C.outputs 0) with
    | constVal b =>
      exfalso
      apply h_nonconst b
      funext x
      have hx := hout_ev x
      rw [hout] at hx
      exact hx.symm
    | wire w neg =>
      cases w with
      | input i =>
        cases neg with
        | false =>
          refine ⟨{ size := 0, program := .empty, outputs := fun _ ↦ .input i },
            Nat.zero_le _, Nat.zero_le _, fun x ↦ ?_⟩
          have hx := hout_ev x
          rw [hout] at hx
          simpa [Circuit.eval, Program.trace, SignVal.evalWith] using hx
        | true =>
          exfalso
          apply h_not_negInput i
          funext x
          have hx := hout_ev x
          rw [hout] at hx
          simpa [SignVal.evalWith, Program.trace] using hx.symm
      | gate g_out =>
        let p_take : Program u2Signature n (g_out.val + 1) :=
          programTake acc.prog (g_out.val + 1) g_out.isLt
        let p_final : Program u2Signature n (g_out.val + 1) :=
          if neg then u2NegLast p_take else p_take
        let U : Circuit u2Signature n 1 :=
          { size := g_out.val + 1
            program := p_final
            outputs := fun _ ↦ .gate (Fin.last g_out.val) }
        refine ⟨U, by change g_out.val + 1 ≤ s; have := g_out.isLt; omega, ?_, fun x ↦ ?_⟩
        · rw [circuit_depth_one_output]
          dsimp only [U, p_final, Program.wireDepths, Wire.elim]
          have hdep_take : p_take.depths (Fin.last g_out.val) = acc.prog.depths g_out :=
            programTake_depths acc.prog (g_out.val + 1) g_out.isLt (Fin.last g_out.val)
          have hdep_out : acc.prog.depths g_out ≤ d := by
            simpa [hout, SignVal.depthWith, Program.wireDepths] using hout_dep
          cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte, hdep_take]; exact hdep_out
          · simp only [↓reduceIte, u2NegLast_depth, hdep_take]; exact hdep_out
        · have hx := hout_ev x
          rw [hout] at hx
          dsimp only [U, p_final, Circuit.eval, Function.comp_apply, Program.trace, Wire.elim]
          have hev_take : p_take.eval u2Interpretation x (Fin.last g_out.val) =
              acc.prog.eval u2Interpretation x g_out :=
            programTake_eval u2Interpretation x acc.prog (g_out.val + 1) g_out.isLt
              (Fin.last g_out.val)
          cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte, hev_take]
            simpa [SignVal.evalWith, Program.trace] using hx
          · simp only [↓reduceIte, u2NegLast_eval, hev_take]
            simpa [SignVal.evalWith, Program.trace] using hx

/-- Sharpness witness for `u2_demorgan_size_depth_iff`: the negated single-input
function `f(x) = !(x 0)` on `n = 1` has De Morgan binary cost `0` and binary depth `0`, whereas
every `U_2` circuit computing `f` requires size `≥ 1` and depth `≥ 1`. -/
theorem negInput_u2_demorgan_gap :
    (∃ C : Circuit Boolean.signature 1 1,
      C.program.cost Boolean.binaryCost = 0 ∧
      C.depthWith Boolean.binaryCost = 0 ∧
      ∀ x : BitString 1, C.eval Boolean.interpretation x 0 = !(x 0)) ∧
    (∀ U : Circuit u2Signature 1 1,
      (∀ x : BitString 1, U.eval u2Interpretation x 0 = !(x 0)) →
      1 ≤ U.size ∧ 1 ≤ U.depth) := by
  constructor
  · let C : Circuit Boolean.signature 1 1 :=
      { size := 1
        program := Program.empty.gate ⟨.not, fun _ ↦ .input 0⟩
        outputs := fun _ ↦ .gate 0 }
    refine ⟨C, rfl, ?_, fun x ↦ rfl⟩
    rw [circuit_depthWith_one_output]
    change C.program.depthsWith Boolean.binaryCost (Fin.last 0) = 0
    dsimp only [C]
    rw [Program.depthsWith_gate_last, dm_line_depthWith_not]
    rfl
  · intro U hU
    cases hsz : U.size with
    | zero =>
      exfalso
      rcases U with ⟨prog, outs⟩
      dsimp only at hsz; subst hsz
      cases ho : outs 0 with
      | gate j => exact j.elim0
      | input i =>
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h0 := hU (fun _ ↦ false)
        simp [Circuit.eval, Program.trace, ho] at h0
    | succ k =>
      refine ⟨Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      rw [circuit_depth_one_output]
      cases ho : U.outputs 0 with
      | input i =>
        exfalso
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h0 := hU (fun _ ↦ false)
        simp [Circuit.eval, Program.trace, ho] at h0
      | gate j =>
        dsimp only [Program.wireDepths]
        rw [← Program.depthsWith_one]
        exact Program.cost_le_depthsWith 1 U.program j

end CslibFrontier.Computability.Circuit.Boolean
