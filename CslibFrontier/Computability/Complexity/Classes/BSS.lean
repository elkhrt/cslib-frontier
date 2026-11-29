module


public import CslibFrontier.Computability.Complexity.Classes.SharpP.Completeness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Complex.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Data.List.GetD

/-!
# Complex Blum-Shub-Smale Oracle Polynomial Time

Formalizes polynomial-time computation and polynomial-time Turing reductions over an arbitrary
field `K` (including `ℂ`) in the Blum-Shub-Smale model with exact field arithmetic,
coupled directly to `Turing.MultiTapeTM.ComputableInPolyTime` for discrete control and
`Cslib.Complexity.SharpP` for `#P`-hardness.

A `BSSOracleMachine K encA encB` has a finite list of field constants `consts : List K`, a
polynomial-time discrete initializer `init`, and a polynomial-time discrete step function `step`
emitting field operations (`+`, `-`, `*`, `/`), exact zero-tests, oracle queries, discrete
transitions, or halting with a register index. Both step count and encoded discrete state length
are bounded by polynomials in the encoded input length.

## Main definitions

* `CslibFrontier.Computability.Complexity.FieldOp`,
  `CslibFrontier.Computability.Complexity.BSSAction`: field operations and machine step actions.
* `CslibFrontier.Computability.Complexity.BSSOracleMachine`: polynomial-time BSS oracle machine
  over `K`.
* `CslibFrontier.Computability.Complexity.BSSOracleReducible`: polynomial-time BSS Turing
  reducibility.
* `CslibFrontier.Computability.Complexity.BSSPolyTime`: oracle-free BSS polynomial time over `K`.
* `CslibFrontier.Computability.Complexity.BSSSharpPHard`: `#P`-hardness under polynomial-time BSS
  Turing reductions from `Cslib.Complexity.SharpP`.

## Main results

* `CslibFrontier.Computability.Complexity.BSSOracleReducible.refl`, `.preprocess`,
  `.of_bssPolyTime`, `.of_parsimonious`: reflexivity, discrete preprocessing, oracle lifting, and
  lifting parsimonious counting reductions.
-/

public section

namespace CslibFrontier.Computability.Complexity

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Field Operations and Machine Actions -/

/-- Exact binary field arithmetic operations in a Blum-Shub-Smale machine. -/
inductive FieldOp where
  /-- Field addition `x + y`. -/
  | add
  /-- Field subtraction `x - y`. -/
  | sub
  /-- Field multiplication `x * y`. -/
  | mul
  /-- Field division `x / y` (totalized with `x / 0 = 0`). -/
  | div
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `FieldOp` in any field `K`. -/
@[expose] def FieldOp.eval {K : Type*} [Field K] : FieldOp → K → K → K
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y

instance instFiniteFieldOp : Finite FieldOp :=
  Finite.of_equiv (Fin 4)
    { toFun := fun
        | ⟨0, _⟩ => .add
        | ⟨1, _⟩ => .sub
        | ⟨2, _⟩ => .mul
        | ⟨3, _⟩ => .div
      invFun := fun
        | .add => ⟨0, by decide⟩
        | .sub => ⟨1, by decide⟩
        | .mul => ⟨2, by decide⟩
        | .div => ⟨3, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun op => by cases op <;> rfl }

/-- Fixed two-bit binary encoding of `FieldOp`. -/
@[expose] def encFieldOp : FieldOp ↪ List Bool where
  toFun
    | .add => [false, false]
    | .sub => [false, true]
    | .mul => [true, false]
    | .div => [true, true]
  inj' a b h := by cases a <;> cases b <;> simp_all

@[simp]
theorem length_encFieldOp (op : FieldOp) : (encFieldOp op).length = 2 := by
  cases op <;> rfl

/-- One transition action of a BSS oracle machine with discrete state type `S` and query
type `β`. -/
inductive BSSAction (S β : Type) where
  /-- Halt and output the field element in register `reg`. -/
  | halt (reg : ℕ)
  /-- Pure discrete transition to `next` without altering field registers. -/
  | noop (next : S)
  /-- Apply `op` to registers `lhs` and `rhs`, append the result, and move to `next`. -/
  | fop (op : FieldOp) (lhs rhs : ℕ) (next : S)
  /-- Test whether register `reg` is zero, branching to `ifZero` or `ifNonzero`. -/
  | fzero (reg : ℕ) (ifZero ifNonzero : S)
  /-- Query the oracle at `q`, append the answer to registers, and move to `next`. -/
  | query (q : β) (next : S)
  deriving DecidableEq, Repr

/-- Underlying sum representation of `BSSAction S β` for compositional polynomial-time encoding. -/
abbrev BSSActionRepr (S β : Type) : Type :=
  ℕ ⊕ S ⊕ ((FieldOp × (ℕ × ℕ)) × S) ⊕ ((ℕ × S) × S) ⊕ (β × S)

/-- Equivalence between `BSSAction S β` and its sum-of-products representation. -/
@[expose] def bssActionEquiv (S β : Type) : BSSAction S β ≃ BSSActionRepr S β where
  toFun
    | .halt r => .inl r
    | .noop s => .inr (.inl s)
    | .fop op i j s => .inr (.inr (.inl ((op, (i, j)), s)))
    | .fzero r s0 s1 => .inr (.inr (.inr (.inl ((r, s0), s1))))
    | .query q s => .inr (.inr (.inr (.inr (q, s))))
  invFun
    | .inl r => .halt r
    | .inr (.inl s) => .noop s
    | .inr (.inr (.inl ((op, (i, j)), s))) => .fop op i j s
    | .inr (.inr (.inr (.inl ((r, s0), s1)))) => .fzero r s0 s1
    | .inr (.inr (.inr (.inr (q, s)))) => .query q s
  left_inv a := by cases a <;> rfl
  right_inv a := by rcases a with _ | _ | ⟨⟨_, _, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> rfl

/-- Binary encoding of `BSSActionRepr S β`. -/
@[expose] def encBSSActionRepr {S β : Type} (encS : S ↪ List Bool) (encB : β ↪ List Bool) :
    BSSActionRepr S β ↪ List Bool :=
  encSum encNat
    (encSum encS
      (encSum (encPair (encPair encFieldOp (encPair encNat encNat)) encS)
        (encSum (encPair (encPair encNat encS) encS) (encPair encB encS))))

/-- Binary encoding of `BSSAction S β`. -/
@[expose] def encBSSAction {S β : Type} (encS : S ↪ List Bool) (encB : β ↪ List Bool) :
    BSSAction S β ↪ List Bool :=
  (bssActionEquiv S β).toEmbedding.trans (encBSSActionRepr encS encB)

/-- Canonical encoding of the empty type `Empty` (for oracle-free BSS machines). -/
@[expose] def encEmpty : Empty ↪ List Bool where
  toFun := Empty.elim
  inj' a := a.elim

theorem length_encBSSAction_query_ge {S β : Type} (encS : S ↪ List Bool) (encB : β ↪ List Bool)
    (q : β) (s : S) : (encB q).length ≤ (encBSSAction encS encB (.query q s)).length := by
  simp only [encBSSAction, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    bssActionEquiv, Equiv.coe_fn_mk, encBSSActionRepr, length_encSum, Sum.elim_inr]
  have h := length_le_encPair_left encB encS (q, s)
  dsimp only at h
  omega

/-- Converting from `BSSAction S β` to `BSSActionRepr S β` preserves encodings identically. -/
theorem computableInPolyTime_bssActionEquiv {S β : Type} (encS : S ↪ List Bool)
    (encB : β ↪ List Bool) :
    ComputableInPolyTime (bssActionEquiv S β) (encBSSAction encS encB)
      (encBSSActionRepr encS encB) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Converting from `BSSActionRepr S β` to `BSSAction S β` preserves encodings identically. -/
theorem computableInPolyTime_bssActionEquiv_symm {S β : Type} (encS : S ↪ List Bool)
    (encB : β ↪ List Bool) :
    ComputableInPolyTime (bssActionEquiv S β).symm (encBSSActionRepr encS encB)
      (encBSSAction encS encB) :=
  ComputableInPolyTime.of_eq fun a => by
    simp only [encBSSAction, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply]

@[fun_prop]
theorem computableInPolyTime_bssAction_halt {γ S β : Type} {encG : γ ↪ List Bool}
    {encS : S ↪ List Bool} {encB : β ↪ List Bool} {r : γ → ℕ}
    (hr : ComputableInPolyTime r encG encNat) :
    ComputableInPolyTime (fun x => BSSAction.halt (S := S) (β := β) (r x))
      encG (encBSSAction encS encB) :=
  (computableInPolyTime_bssActionEquiv_symm encS encB).comp
    ((ComputableInPolyTime.sumInl encNat _).comp hr)

@[fun_prop]
theorem computableInPolyTime_bssAction_noop {γ S β : Type} {encG : γ ↪ List Bool}
    {encS : S ↪ List Bool} {encB : β ↪ List Bool} {s : γ → S}
    (hs : ComputableInPolyTime s encG encS) :
    ComputableInPolyTime (fun x => BSSAction.noop (β := β) (s x))
      encG (encBSSAction encS encB) :=
  (computableInPolyTime_bssActionEquiv_symm encS encB).comp
    ((ComputableInPolyTime.sumInr encNat _).comp
      ((ComputableInPolyTime.sumInl encS _).comp hs))

@[fun_prop]
theorem computableInPolyTime_bssAction_fop {γ S β : Type} {encG : γ ↪ List Bool}
    {encS : S ↪ List Bool} {encB : β ↪ List Bool} {op : γ → FieldOp} {i j : γ → ℕ} {s : γ → S}
    (hop : ComputableInPolyTime op encG encFieldOp)
    (hi : ComputableInPolyTime i encG encNat)
    (hj : ComputableInPolyTime j encG encNat)
    (hs : ComputableInPolyTime s encG encS) :
    ComputableInPolyTime (fun x => BSSAction.fop (β := β) (op x) (i x) (j x) (s x))
      encG (encBSSAction encS encB) :=
  (computableInPolyTime_bssActionEquiv_symm encS encB).comp
    ((ComputableInPolyTime.sumInr encNat _).comp
      ((ComputableInPolyTime.sumInr encS _).comp
        ((ComputableInPolyTime.sumInl _ _).comp ((hop.prod (hi.prod hj)).prod hs))))

@[fun_prop]
theorem computableInPolyTime_bssAction_fzero {γ S β : Type} {encG : γ ↪ List Bool}
    {encS : S ↪ List Bool} {encB : β ↪ List Bool} {r : γ → ℕ} {s0 s1 : γ → S}
    (hr : ComputableInPolyTime r encG encNat)
    (hs0 : ComputableInPolyTime s0 encG encS)
    (hs1 : ComputableInPolyTime s1 encG encS) :
    ComputableInPolyTime (fun x => BSSAction.fzero (β := β) (r x) (s0 x) (s1 x))
      encG (encBSSAction encS encB) :=
  (computableInPolyTime_bssActionEquiv_symm encS encB).comp
    ((ComputableInPolyTime.sumInr encNat _).comp
      ((ComputableInPolyTime.sumInr encS _).comp
        ((ComputableInPolyTime.sumInr _ _).comp
          ((ComputableInPolyTime.sumInl _ _).comp ((hr.prod hs0).prod hs1)))))

@[fun_prop]
theorem computableInPolyTime_bssAction_query {γ S β : Type} {encG : γ ↪ List Bool}
    {encS : S ↪ List Bool} {encB : β ↪ List Bool} {q : γ → β} {s : γ → S}
    (hq : ComputableInPolyTime q encG encB)
    (hs : ComputableInPolyTime s encG encS) :
    ComputableInPolyTime (fun x => BSSAction.query (q x) (s x))
      encG (encBSSAction encS encB) :=
  (computableInPolyTime_bssActionEquiv_symm encS encB).comp
    ((ComputableInPolyTime.sumInr encNat _).comp
      ((ComputableInPolyTime.sumInr encS _).comp
        ((ComputableInPolyTime.sumInr _ _).comp
          ((ComputableInPolyTime.sumInr _ _).comp (hq.prod hs)))))

/-- Polynomial-time elimination on a `BSSAction S β` paired with a captured context `γ`. -/
theorem computableInPolyTime_bssActionElim {γ δ S β : Type} {encG : γ ↪ List Bool}
    {encD : δ ↪ List Bool} {encS : S ↪ List Bool} {encB : β ↪ List Bool}
    {fHalt : γ → ℕ → δ} {fNoop : γ → S → δ}
    {fFop : γ → FieldOp → ℕ → ℕ → S → δ}
    {fFzero : γ → ℕ → S → S → δ}
    {fQuery : γ → β → S → δ}
    (hHalt : ComputableInPolyTime (fun p : γ × ℕ => fHalt p.1 p.2) (encPair encG encNat) encD)
    (hNoop : ComputableInPolyTime (fun p : γ × S => fNoop p.1 p.2) (encPair encG encS) encD)
    (hFop : ComputableInPolyTime
      (fun p : γ × ((FieldOp × (ℕ × ℕ)) × S) => fFop p.1 p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2)
      (encPair encG (encPair (encPair encFieldOp (encPair encNat encNat)) encS)) encD)
    (hFzero : ComputableInPolyTime
      (fun p : γ × ((ℕ × S) × S) => fFzero p.1 p.2.1.1 p.2.1.2 p.2.2)
      (encPair encG (encPair (encPair encNat encS) encS)) encD)
    (hQuery : ComputableInPolyTime
      (fun p : γ × (β × S) => fQuery p.1 p.2.1 p.2.2)
      (encPair encG (encPair encB encS)) encD) :
    ComputableInPolyTime
      (fun p : γ × BSSAction S β =>
        match p.2 with
        | .halt r => fHalt p.1 r
        | .noop s => fNoop p.1 s
        | .fop op i j s => fFop p.1 op i j s
        | .fzero r s0 s1 => fFzero p.1 r s0 s1
        | .query q s => fQuery p.1 q s)
      (encPair encG (encBSSAction encS encB)) encD := by
  have h4 := ComputableInPolyTime.sumElimSnd
    (left := fun g (y : (ℕ × S) × S) => fFzero g y.1.1 y.1.2 y.2)
    (right := fun g (y : β × S) => fQuery g y.1 y.2) hFzero hQuery
  have h3 := ComputableInPolyTime.sumElimSnd
    (left := fun g (y : (FieldOp × (ℕ × ℕ)) × S) => fFop g y.1.1 y.1.2.1 y.1.2.2 y.2)
    (right := fun g (x : ((ℕ × S) × S) ⊕ (β × S)) =>
      x.elim (fun y => fFzero g y.1.1 y.1.2 y.2) (fun y => fQuery g y.1 y.2)) hFop h4
  have h2 := ComputableInPolyTime.sumElimSnd
    (left := fNoop)
    (right := fun g (x : ((FieldOp × (ℕ × ℕ)) × S) ⊕ (((ℕ × S) × S) ⊕ (β × S))) =>
      x.elim (fun y => fFop g y.1.1 y.1.2.1 y.1.2.2 y.2)
        (fun z => z.elim (fun y => fFzero g y.1.1 y.1.2 y.2) (fun y => fQuery g y.1 y.2)))
    hNoop h3
  have hElim := ComputableInPolyTime.sumElimSnd
    (left := fHalt)
    (right := fun g (x : S ⊕ (((FieldOp × (ℕ × ℕ)) × S) ⊕ (((ℕ × S) × S) ⊕ (β × S)))) =>
      x.elim (fNoop g) (fun u => u.elim (fun y => fFop g y.1.1 y.1.2.1 y.1.2.2 y.2)
        (fun z => z.elim (fun y => fFzero g y.1.1 y.1.2 y.2) (fun y => fQuery g y.1 y.2))))
    hHalt h2
  have hConv : ComputableInPolyTime
      (fun p : γ × BSSAction S β => (p.1, bssActionEquiv S β p.2))
      (encPair encG (encBSSAction encS encB))
      (encPair encG (encBSSActionRepr encS encB)) :=
    (ComputableInPolyTime.fst _ _).prod
      ((computableInPolyTime_bssActionEquiv encS encB).comp (ComputableInPolyTime.snd _ _))
  have hComp := hElim.comp hConv
  have heq :
      ((fun p : γ × BSSActionRepr S β =>
          p.2.elim (fHalt p.1) (fun x => x.elim (fNoop p.1)
            (fun u => u.elim (fun y => fFop p.1 y.1.1 y.1.2.1 y.1.2.2 y.2)
              (fun z => z.elim (fun y => fFzero p.1 y.1.1 y.1.2 y.2)
                (fun y => fQuery p.1 y.1 y.2))))) ∘
        fun p : γ × BSSAction S β => (p.1, bssActionEquiv S β p.2)) =
      (fun p : γ × BSSAction S β =>
        match p.2 with
        | .halt r => fHalt p.1 r
        | .noop s => fNoop p.1 s
        | .fop op i j s => fFop p.1 op i j s
        | .fzero r s0 s1 => fFzero p.1 r s0 s1
        | .query q s => fQuery p.1 q s) := by
    funext ⟨g, a⟩
    cases a <;> rfl
  exact heq ▸ hComp

/-! ### Blum-Shub-Smale Oracle Machines -/

/-- A polynomial-time Blum-Shub-Smale oracle machine over field `K`, taking discrete inputs `α`
encoded by `encA` and querying an oracle `β → K` with queries encoded by `encB`. -/
structure BSSOracleMachine (K : Type*) [Field K] {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) where
  /-- Discrete control state type. -/
  State : Type
  /-- Binary encoding of discrete control states. -/
  encState : State ↪ List Bool
  /-- Fixed finite list of field constants embedded in the machine. -/
  consts : List K
  /-- Polynomial-time discrete initializer. -/
  init : α → State
  /-- Polynomial-time discrete step function emitting one BSS action. -/
  step : State → BSSAction State β
  /-- Polynomial bound on the number of execution steps. -/
  timeBound : Polynomial ℕ
  /-- Polynomial bound on the encoded discrete state bit-length at every step. -/
  stateBound : Polynomial ℕ
  /-- `init` is computable in polynomial time on a multi-tape Turing machine. -/
  init_polyTime : ComputableInPolyTime init encA encState
  /-- `step` is computable in polynomial time on a multi-tape Turing machine. -/
  step_polyTime : ComputableInPolyTime step encState (encBSSAction encState encB)

namespace BSSOracleMachine

variable {K : Type*} [Field K] {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

/-- Execution configuration: either halted with output `Sum.inl v` or running with discrete state
and append-only field register bank `Sum.inr (s, regs)`. -/
abbrev Config (M : BSSOracleMachine K encA encB) : Type _ :=
  K ⊕ (M.State × List K)

open Classical in
/-- Execute one step of `M` against oracle `O`. Once halted, the output is sticky. -/
@[expose] noncomputable def execOne (M : BSSOracleMachine K encA encB) (O : β → K) :
    M.Config → M.Config
  | .inl v => .inl v
  | .inr (s, regs) =>
      match M.step s with
      | .halt r => .inl (regs.getD r 0)
      | .noop s' => .inr (s', regs)
      | .fop op i j s' => .inr (s', regs ++ [op.eval (regs.getD i 0) (regs.getD j 0)])
      | .fzero r s0 s1 =>
          if regs.getD r 0 = 0 then .inr (s0, regs) else .inr (s1, regs)
      | .query q s' => .inr (s', regs ++ [O q])

/-- Initial configuration of `M` on input `a`. -/
@[expose] def initConfig (M : BSSOracleMachine K encA encB) (a : α) : M.Config :=
  .inr (M.init a, M.consts)

/-- Configuration reached after `t` steps of `M` on input `a` against oracle `O`. -/
@[expose] noncomputable def configAt (M : BSSOracleMachine K encA encB) (O : β → K) (a : α)
    (t : ℕ) : M.Config :=
  (M.execOne O)^[t] (M.initConfig a)

@[simp]
theorem configAt_zero (M : BSSOracleMachine K encA encB) (O : β → K) (a : α) :
    M.configAt O a 0 = M.initConfig a := rfl

@[simp]
theorem configAt_succ (M : BSSOracleMachine K encA encB) (O : β → K) (a : α) (t : ℕ) :
    M.configAt O a (t + 1) = M.execOne O (M.configAt O a t) :=
  Function.iterate_succ_apply' _ _ _

/-- Once halted at step `t₁`, `M` remains halted with the same output at all later steps
`t₂ ≥ t₁`. -/
theorem configAt_inl_mono {M : BSSOracleMachine K encA encB} {O : β → K} {a : α} {v : K}
    {t₁ t₂ : ℕ} (h : M.configAt O a t₁ = .inl v) (hle : t₁ ≤ t₂) :
    M.configAt O a t₂ = .inl v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, configAt_succ, ih]; rfl

/-- Encoded discrete state length of a configuration (`0` once halted). -/
@[expose] def configStateLen (M : BSSOracleMachine K encA encB) : M.Config → ℕ
  | .inl _ => 0
  | .inr (s, _) => (M.encState s).length

/-- `M` computes `f` against oracle `O` within its polynomial time and discrete-state bounds. -/
@[expose] def Computes (M : BSSOracleMachine K encA encB) (O : β → K) (f : α → K) : Prop :=
  (∀ a, M.configAt O a (M.timeBound.eval (encA a).length) = .inl (f a)) ∧
    (∀ a t, t ≤ M.timeBound.eval (encA a).length →
      M.configStateLen (M.configAt O a t) ≤ M.stateBound.eval (encA a).length)

end BSSOracleMachine

/-! ### Polynomial-Time BSS Reducibility, `BSSPolyTime`, and `#P`-Hardness -/

/-- `f` reduces to `g` by a polynomial-time Blum-Shub-Smale Turing reduction over `K`. -/
@[expose] def BSSOracleReducible (K : Type*) [Field K] {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) (f : α → K) (g : β → K) : Prop :=
  ∃ M : BSSOracleMachine K encA encB, M.Computes g f

/-- `f` is computable in polynomial time in the Blum-Shub-Smale model over `K` (no oracle). -/
@[expose] def BSSPolyTime (K : Type*) [Field K] {α : Type} (encA : α ↪ List Bool) (f : α → K) :
    Prop :=
  BSSOracleReducible K encA encEmpty f Empty.elim

/-- `g : β → ℂ` is `#P`-hard under polynomial-time complex BSS Turing reductions: every counting
function in `Cslib.Complexity.SharpP` (under any binary encoding) reduces to `g`. -/
@[expose] def BSSSharpPHard {β : Type} (encB : β ↪ List Bool) (g : β → ℂ) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpP encA → BSSOracleReducible ℂ encA encB (fun a => (f a : ℂ)) g

/-! ### Basic Closure Theorems -/

namespace BSSOracleReducible

variable {K : Type*} [Field K]

/-- Every function `f : α → K` BSS-Turing reduces to itself in two steps. -/
theorem refl {α : Type} (encA : α ↪ List Bool) (f : α → K) :
    BSSOracleReducible K encA encA f f := by
  let stFun : Option α → BSSAction (Option α) α
    | some a => BSSAction.query a none
    | none => BSSAction.halt 0
  have hStep : ComputableInPolyTime stFun (encOption encA)
      (encBSSAction (encOption encA) encA) := by
    have h := ComputableInPolyTime.optionElimWithInput
      (encC := encBSSAction (encOption encA) encA)
      (value := id)
      (fallback := fun _ => BSSAction.halt (S := Option α) (β := α) 0)
      (body := fun _ a => BSSAction.query (S := Option α) (β := α) a none)
      (ComputableInPolyTime.id' (encIn := encOption encA))
      (ComputableInPolyTime.const (BSSAction.halt (S := Option α) (β := α) 0))
      (computableInPolyTime_bssAction_query
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const (none : Option α)))
    have heq :
        (fun x : Option α => x.elim (BSSAction.halt (S := Option α) (β := α) 0)
          (fun a => BSSAction.query (S := Option α) (β := α) a none)) = stFun := by
      funext x; cases x <;> rfl
    rwa [← heq]
  refine ⟨{
    State := Option α
    encState := encOption encA
    consts := []
    init := some
    step := stFun
    timeBound := Polynomial.C 2
    stateBound := Polynomial.X + Polynomial.C 1
    init_polyTime := ComputableInPolyTime.optionSome encA
    step_polyTime := hStep
  }, ?_, ?_⟩
  · intro a
    simp only [Polynomial.eval_C, BSSOracleMachine.configAt, BSSOracleMachine.initConfig,
      Function.iterate_succ_apply, Function.iterate_zero, id_eq, BSSOracleMachine.execOne, stFun,
      List.nil_append, List.getD_cons_zero]
  · intro a t ht
    simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X] at ht ⊢
    interval_cases t
    · simp [BSSOracleMachine.configAt, BSSOracleMachine.initConfig, BSSOracleMachine.configStateLen,
        encOption_some]
    · simp [BSSOracleMachine.configAt, BSSOracleMachine.initConfig, BSSOracleMachine.execOne, stFun,
        BSSOracleMachine.configStateLen, encOption_none]
    · simp [BSSOracleMachine.configAt, BSSOracleMachine.initConfig, BSSOracleMachine.execOne, stFun,
        BSSOracleMachine.configStateLen]

/-- Precomposing with a polynomial-time discrete reduction preserves `BSSOracleReducible`. -/
theorem preprocess {α α' β : Type} {encA : α ↪ List Bool} {encA' : α' ↪ List Bool}
    {encB : β ↪ List Bool} {f : α' → K} {g : β → K} {r : α → α'}
    (hr : ComputableInPolyTime r encA encA')
    (hfg : BSSOracleReducible K encA' encB f g) :
    BSSOracleReducible K encA encB (f ∘ r) g := by
  obtain ⟨M, hres, hst⟩ := hfg
  obtain ⟨Ptime, hPtime⟩ := hr.exists_polynomial_eval_length_le M.timeBound
  obtain ⟨Pstate, hPstate⟩ := hr.exists_polynomial_eval_length_le M.stateBound
  let M' : BSSOracleMachine K encA encB :=
    { State := M.State
      encState := M.encState
      consts := M.consts
      init := fun a => M.init (r a)
      step := M.step
      timeBound := Ptime
      stateBound := Pstate
      init_polyTime := M.init_polyTime.comp hr
      step_polyTime := M.step_polyTime }
  have hcfg : ∀ a t, M'.configAt g a t = M.configAt g (r a) t := by
    intro a t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [BSSOracleMachine.configAt_succ, BSSOracleMachine.configAt_succ, ih]
        cases M.configAt g (r a) t with
        | inl v => rfl
        | inr p =>
            rcases p with ⟨s, regs⟩
            dsimp only [BSSOracleMachine.execOne, M']
            cases M.step s <;> rfl
  have hlen : ∀ c : K ⊕ (M.State × List K), M'.configStateLen c = M.configStateLen c := by
    intro c; cases c <;> rfl
  refine ⟨M', ?_, ?_⟩
  · intro a
    rw [hcfg]
    exact BSSOracleMachine.configAt_inl_mono (hres (r a)) (hPtime a)
  · intro a t _
    rw [hlen, hcfg]
    by_cases hle : t ≤ M.timeBound.eval (encA' (r a)).length
    · exact (hst (r a) t hle).trans (hPstate a)
    · have hhalt : M.configAt g (r a) t = .inl (f (r a)) :=
        BSSOracleMachine.configAt_inl_mono (hres (r a)) (by omega)
      rw [hhalt]
      exact Nat.zero_le _

/-- Every oracle-free BSS polynomial-time function reduces to any oracle `g`. -/
theorem of_bssPolyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → K} {g : β → K} (hf : BSSPolyTime K encA f) :
    BSSOracleReducible K encA encB f g := by
  obtain ⟨M, hres, hst⟩ := hf
  let liftAct : BSSAction M.State Empty → BSSAction M.State β
    | .halt r => .halt r
    | .noop s => .noop s
    | .fop op i j s => .fop op i j s
    | .fzero r s0 s1 => .fzero r s0 s1
    | .query q _ => Empty.elim q
  have hStepLift : ComputableInPolyTime (fun s => liftAct (M.step s))
      M.encState (encBSSAction M.encState encB) := by
    have hElim := computableInPolyTime_bssActionElim
      (encG := encUnit) (encD := encBSSAction M.encState encB)
      (encS := M.encState) (encB := encEmpty)
      (fHalt := fun _ r => .halt r)
      (fNoop := fun _ s => .noop s)
      (fFop := fun _ op i j s => .fop op i j s)
      (fFzero := fun _ r s0 s1 => .fzero r s0 s1)
      (fQuery := fun _ q _ => Empty.elim q)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.of_finite _)
    have hComp := hElim.comp ((ComputableInPolyTime.const ()).prod M.step_polyTime)
    convert hComp using 1
    funext s
    dsimp only [Function.comp_apply, liftAct]
    cases M.step s with
    | query q _ => exact q.elim
    | _ => rfl
  let M' : BSSOracleMachine K encA encB :=
    { State := M.State
      encState := M.encState
      consts := M.consts
      init := M.init
      step := fun s => liftAct (M.step s)
      timeBound := M.timeBound
      stateBound := M.stateBound
      init_polyTime := M.init_polyTime
      step_polyTime := hStepLift }
  have hcfg : ∀ a t, M'.configAt g a t = M.configAt Empty.elim a t := by
    intro a t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [BSSOracleMachine.configAt_succ, BSSOracleMachine.configAt_succ, ih]
        cases M.configAt Empty.elim a t with
        | inl v => rfl
        | inr p =>
            rcases p with ⟨s, regs⟩
            dsimp only [BSSOracleMachine.execOne, M', liftAct]
            cases M.step s with
            | halt r => rfl
            | noop s' => rfl
            | fop op i j s' => rfl
            | fzero r s0 s1 => rfl
            | query q _ => exact q.elim
  have hlen : ∀ c : K ⊕ (M.State × List K), M'.configStateLen c = M.configStateLen c := by
    intro c; cases c <;> rfl
  exact ⟨M', fun a => (hcfg a _).trans (hres a), fun a t ht => by
    rw [hlen, hcfg a t]
    exact hst a t ht⟩

/-- Every parsimonious counting reduction lifts to a complex BSS Turing reduction. -/
theorem of_parsimonious {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → ℕ} {g : β → ℕ} (hred : ParsimoniousReducible encA encB f g) :
    BSSOracleReducible ℂ encA encB (fun a => (f a : ℂ)) (fun b => (g b : ℂ)) := by
  obtain ⟨r, hr, hfg⟩ := hred
  have h1 : BSSOracleReducible ℂ encA encB ((fun b => (g b : ℂ)) ∘ r) (fun b => (g b : ℂ)) :=
    (refl encB _).preprocess hr
  have hfun : ((fun b => (g b : ℂ)) ∘ r) = (fun a => (f a : ℂ)) := by
    funext a
    simp [hfg a]
  rwa [hfun] at h1

/-- Congruence in the target function `f`. -/
theorem congr_left {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f f' : α → K} {g : β → K} (h : BSSOracleReducible K encA encB f g) (heq : ∀ a, f a = f' a) :
    BSSOracleReducible K encA encB f' g := by
  have : f = f' := funext heq
  rwa [← this]

/-- Congruence in the oracle function `g`. -/
theorem congr_right {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → K} {g g' : β → K} (h : BSSOracleReducible K encA encB f g) (heq : ∀ b, g b = g' b) :
    BSSOracleReducible K encA encB f g' := by
  have : g = g' := funext heq
  rwa [← this]

end BSSOracleReducible

end CslibFrontier.Computability.Complexity
