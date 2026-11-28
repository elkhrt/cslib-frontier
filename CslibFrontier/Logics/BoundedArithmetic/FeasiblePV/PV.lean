/-
Copyright (c) 2026 Lean Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.BoundedArithmetic.FeasiblePV.TuringSimulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Feasible Function Algebra and Equational Calculus PV

This module formalizes the syntax, standard semantics, polynomial-time equivalence, monotone
upper-bound theorem, and equational proof system `PV` for polynomial-time computable functions on
the natural numbers.

## Main definitions

* `Cslib.Logic.BoundedArithmetic.PVFunc`: syntactic function symbols generated from zero,
  projections, binary successors, smash, composition, and syntactically truncated limited
  recursion on notation.
* `Cslib.Logic.BoundedArithmetic.PVFunc.eval`: standard interpretation of `PVFunc k` as a
  function `(Fin k → ℕ) → ℕ`.
* `Cslib.Logic.BoundedArithmetic.PVFunc.monoBound`: syntactic monotone upper bound for every
  `PVFunc`.
* `Cslib.Logic.BoundedArithmetic.PVTerm`: first-order terms over `PVFunc` in `n` free variables,
  with renaming, weakening, substitution, and conversion to `PVFunc`.
* `Cslib.Logic.BoundedArithmetic.PVProves`: Horn-equational proof system `PV` with defining
  equations for composition, limited recursion on notation, conditional branching, and induction
  on binary notation (`irn`).

## Main results

* `Cslib.Logic.BoundedArithmetic.pvFunc_iff_cobham`: a function `(Fin k → ℕ) → ℕ` is represented
  by a `PVFunc k` if and only if it belongs to Cobham's algebra.
* `Cslib.Logic.BoundedArithmetic.pvFunc_iff_computableInPolyTime`: a function is represented by a
  `PVFunc k` if and only if it is computable in polynomial time on a multi-tape Turing machine.
* `Cslib.Logic.BoundedArithmetic.PVFunc.monoBound_mono` and `.eval_le_monoBound`: every `PVFunc`
  admits a monotone `PVFunc` upper bound.
* `Cslib.Logic.BoundedArithmetic.PVProves.sound`: every derivation in `PV` is sound in `ℕ`.
* `Cslib.Logic.BoundedArithmetic.PVProves.div2_s0` and `.div2_s1`: concrete equational
  derivations in `PV` using induction on binary notation.
-/

@[expose] public section

namespace Cslib.Logic.BoundedArithmetic

open Turing.MultiTapeTM

/-! ### Truncated recursion on binary notation -/

/-- Truncated recursion on binary notation:
* `lrnRecMin g h0 h1 b 0 x = g x`,
* `lrnRecMin g h0 h1 b (2 * y) x = min (h0 (y, r, x)) (b (2 * y, x))` for `0 < y`,
* `lrnRecMin g h0 h1 b (2 * y + 1) x = min (h1 (y, r, x)) (b (2 * y + 1, x))`. -/
def lrnRecMin {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (b : (Fin (k + 1) → ℕ) → ℕ) (y : ℕ) (x : Fin k → ℕ) : ℕ :=
  if hy : y = 0 then g x
  else
    let q := y / 2
    let r := lrnRecMin g h0 h1 b q x
    if y % 2 = 0 then min (h0 (Fin.cons q (Fin.cons r x))) (b (Fin.cons y x))
    else min (h1 (Fin.cons q (Fin.cons r x))) (b (Fin.cons y x))
termination_by y
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero hy) (by omega)

@[simp] theorem lrnRecMin_zero {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (b : (Fin (k + 1) → ℕ) → ℕ) (x : Fin k → ℕ) :
    lrnRecMin g h0 h1 b 0 x = g x := by
  rw [lrnRecMin]; simp

theorem lrnRecMin_two_mul {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (b : (Fin (k + 1) → ℕ) → ℕ) {y : ℕ} (hy : 0 < y) (x : Fin k → ℕ) :
    lrnRecMin g h0 h1 b (2 * y) x =
      min (h0 (Fin.cons y (Fin.cons (lrnRecMin g h0 h1 b y x) x))) (b (Fin.cons (2 * y) x)) := by
  rw [lrnRecMin]
  have hne : 2 * y ≠ 0 := by omega
  have hdiv : 2 * y / 2 = y := by omega
  have hmod : 2 * y % 2 = 0 := by omega
  simp [hne, hdiv, hmod]

theorem lrnRecMin_two_mul_add_one {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (b : (Fin (k + 1) → ℕ) → ℕ) (y : ℕ) (x : Fin k → ℕ) :
    lrnRecMin g h0 h1 b (2 * y + 1) x =
      min (h1 (Fin.cons y (Fin.cons (lrnRecMin g h0 h1 b y x) x)))
        (b (Fin.cons (2 * y + 1) x)) := by
  rw [lrnRecMin]
  have hdiv : (2 * y + 1) / 2 = y := by omega
  simp [hdiv]

/-- `lrnRecMin` is unconditionally bounded by `max (g x) (b (Fin.cons y x))`. -/
theorem lrnRecMin_le_max {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h0 h1 : (Fin (k + 2) → ℕ) → ℕ)
    (b : (Fin (k + 1) → ℕ) → ℕ) (y : ℕ) (x : Fin k → ℕ) :
    lrnRecMin g h0 h1 b y x ≤ max (g x) (b (Fin.cons y x)) := by
  rw [lrnRecMin]
  split_ifs with hy hm
  · exact le_max_left _ _
  · exact (Nat.min_le_right _ _).trans (le_max_right _ _)
  · exact (Nat.min_le_right _ _).trans (le_max_right _ _)

/-! ### Syntactic PV function symbols and semantics -/

/-- Syntactic function symbols of the feasible function calculus `PV`, indexed by arity.
Limited recursion on notation (`lrn`) enforces its bound via truncation `min`, so every
syntactic `PVFunc` denotes a polynomial-time computable function unconditionally. -/
inductive PVFunc : ℕ → Type where
  /-- Constant zero of arity `k`. -/
  | zero {k : ℕ} : PVFunc k
  /-- Coordinate projection `x ↦ x i` of arity `k`. -/
  | proj {k : ℕ} (i : Fin k) : PVFunc k
  /-- Binary successor `x ↦ 2 * x`. -/
  | s0 : PVFunc 1
  /-- Binary successor `x ↦ 2 * x + 1`. -/
  | s1 : PVFunc 1
  /-- Smash operation `(x, y) ↦ 2 ^ (x.size * y.size)`. -/
  | smash : PVFunc 2
  /-- Composition `x ↦ g (hs 0 x, ..., hs (m - 1) x)`. -/
  | comp {m k : ℕ} (g : PVFunc m) (hs : Fin m → PVFunc k) : PVFunc k
  /-- Truncated limited recursion on notation. -/
  | lrn {k : ℕ} (g : PVFunc k) (h0 h1 : PVFunc (k + 2)) (b : PVFunc (k + 1)) : PVFunc (k + 1)

namespace PVFunc

/-- Standard interpretation of a `PVFunc k` as a function `(Fin k → ℕ) → ℕ`. -/
def eval : {k : ℕ} → PVFunc k → (Fin k → ℕ) → ℕ
  | _, .zero => fun _ => 0
  | _, .proj i => fun x => x i
  | _, .s0 => fun x => 2 * x 0
  | _, .s1 => fun x => 2 * x 0 + 1
  | _, .smash => fun x => BoundedArithmetic.smash (x 0) (x 1)
  | _, .comp g hs => fun x => eval g (fun j => eval (hs j) x)
  | _, .lrn g h0 h1 b => fun v => lrnRecMin (eval g) (eval h0) (eval h1) (eval b) (v 0) (Fin.tail v)

@[simp] theorem eval_zero {k : ℕ} (x : Fin k → ℕ) : (PVFunc.zero (k := k)).eval x = 0 := rfl

@[simp] theorem eval_proj {k : ℕ} (i : Fin k) (x : Fin k → ℕ) :
    (PVFunc.proj i).eval x = x i := rfl

@[simp] theorem eval_s0 (x : Fin 1 → ℕ) : PVFunc.s0.eval x = 2 * x 0 := rfl

@[simp] theorem eval_s1 (x : Fin 1 → ℕ) : PVFunc.s1.eval x = 2 * x 0 + 1 := rfl

@[simp] theorem eval_smash (x : Fin 2 → ℕ) :
    PVFunc.smash.eval x = BoundedArithmetic.smash (x 0) (x 1) := rfl

@[simp] theorem eval_comp {m k : ℕ} (g : PVFunc m) (hs : Fin m → PVFunc k) (x : Fin k → ℕ) :
    (PVFunc.comp g hs).eval x = g.eval (fun j => (hs j).eval x) := rfl

theorem eval_lrn_zero {k : ℕ} (g : PVFunc k) (h0 h1 : PVFunc (k + 2)) (b : PVFunc (k + 1))
    (x : Fin k → ℕ) :
    (PVFunc.lrn g h0 h1 b).eval (Fin.cons 0 x) = g.eval x := by
  simp [eval]

theorem eval_lrn_two_mul {k : ℕ} (g : PVFunc k) (h0 h1 : PVFunc (k + 2)) (b : PVFunc (k + 1))
    {y : ℕ} (hy : 0 < y) (x : Fin k → ℕ) :
    (PVFunc.lrn g h0 h1 b).eval (Fin.cons (2 * y) x) =
      min (h0.eval (Fin.cons y (Fin.cons ((PVFunc.lrn g h0 h1 b).eval (Fin.cons y x)) x)))
        (b.eval (Fin.cons (2 * y) x)) := by
  simp [eval, lrnRecMin_two_mul _ _ _ _ hy]

theorem eval_lrn_two_mul_add_one {k : ℕ} (g : PVFunc k) (h0 h1 : PVFunc (k + 2))
    (b : PVFunc (k + 1)) (y : ℕ) (x : Fin k → ℕ) :
    (PVFunc.lrn g h0 h1 b).eval (Fin.cons (2 * y + 1) x) =
      min (h1.eval (Fin.cons y (Fin.cons ((PVFunc.lrn g h0 h1 b).eval (Fin.cons y x)) x)))
        (b.eval (Fin.cons (2 * y + 1) x)) := by
  simp [eval, lrnRecMin_two_mul_add_one]

/-- Compose a unary `PVFunc` with a `k`-ary `PVFunc`. -/
def comp1 {k : ℕ} (g : PVFunc 1) (h : PVFunc k) : PVFunc k :=
  .comp g ![h]

/-- Compose a binary `PVFunc` with two `k`-ary `PVFunc`s. -/
def comp2 {k : ℕ} (g : PVFunc 2) (h₁ h₂ : PVFunc k) : PVFunc k :=
  .comp g ![h₁, h₂]

/-- Compose a ternary `PVFunc` with three `k`-ary `PVFunc`s. -/
def comp3 {k : ℕ} (g : PVFunc 3) (h₁ h₂ h₃ : PVFunc k) : PVFunc k :=
  .comp g ![h₁, h₂, h₃]

/-- Reindex arguments of a `PVFunc` by any map `ρ : Fin m → Fin k`. -/
def reindex {m k : ℕ} (f : PVFunc m) (ρ : Fin m → Fin k) : PVFunc k :=
  .comp f (fun j => .proj (ρ j))

/-- `2 * f x` as a `PVFunc`. -/
def s0' {k : ℕ} (f : PVFunc k) : PVFunc k := comp1 .s0 f

/-- `2 * f x + 1` as a `PVFunc`. -/
def s1' {k : ℕ} (f : PVFunc k) : PVFunc k := comp1 .s1 f

/-- `smash (f x) (g x)` as a `PVFunc`. -/
def smash' {k : ℕ} (f g : PVFunc k) : PVFunc k := comp2 .smash f g

@[simp] theorem eval_comp1 {k : ℕ} (g : PVFunc 1) (h : PVFunc k) (x : Fin k → ℕ) :
    (comp1 g h).eval x = g.eval ![h.eval x] := by
  dsimp [comp1, eval]; congr 1; funext i; fin_cases i; rfl

@[simp] theorem eval_comp2 {k : ℕ} (g : PVFunc 2) (h₁ h₂ : PVFunc k) (x : Fin k → ℕ) :
    (comp2 g h₁ h₂).eval x = g.eval ![h₁.eval x, h₂.eval x] := by
  dsimp [comp2, eval]; congr 1; funext i; fin_cases i <;> rfl

@[simp] theorem eval_comp3 {k : ℕ} (g : PVFunc 3) (h₁ h₂ h₃ : PVFunc k) (x : Fin k → ℕ) :
    (comp3 g h₁ h₂ h₃).eval x = g.eval ![h₁.eval x, h₂.eval x, h₃.eval x] := by
  dsimp [comp3, eval]; congr 1; funext i; fin_cases i <;> rfl

@[simp] theorem eval_reindex {m k : ℕ} (f : PVFunc m) (ρ : Fin m → Fin k) (x : Fin k → ℕ) :
    (reindex f ρ).eval x = f.eval (fun j => x (ρ j)) := rfl

@[simp] theorem eval_s0' {k : ℕ} (f : PVFunc k) (x : Fin k → ℕ) :
    (s0' f).eval x = 2 * f.eval x := rfl

@[simp] theorem eval_s1' {k : ℕ} (f : PVFunc k) (x : Fin k → ℕ) :
    (s1' f).eval x = 2 * f.eval x + 1 := rfl

@[simp] theorem eval_smash' {k : ℕ} (f g : PVFunc k) (x : Fin k → ℕ) :
    (smash' f g).eval x = BoundedArithmetic.smash (f.eval x) (g.eval x) := rfl

/-- Constant numeral `c` as a `PVFunc k`, constructed by binary notation. -/
def const {k : ℕ} (c : ℕ) : PVFunc k :=
  if h : c = 0 then .zero
  else if c % 2 = 0 then s0' (const (c / 2))
  else s1' (const (c / 2))
termination_by c
decreasing_by all_goals exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

@[simp] theorem eval_const {k : ℕ} (c : ℕ) (x : Fin k → ℕ) :
    (const (k := k) c).eval x = c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [const]
    split_ifs with h0 hm
    · simp [h0]
    · simp only [eval_s0', ih (c / 2) (by omega)]
      omega
    · simp only [eval_s1', ih (c / 2) (by omega)]
      omega

/-! ### Exact equivalence with Cobham's algebra and polynomial time -/

/-- Every syntactic `PVFunc` denotes a function in Cobham's algebra. -/
theorem cobham : {k : ℕ} → (f : PVFunc k) → Cobham f.eval
  | _, .zero => Cobham.zero
  | _, .proj i => Cobham.proj i
  | _, .s0 => Cobham.s0
  | _, .s1 => Cobham.s1
  | _, .smash => Cobham.smashOp
  | _, .comp g hs =>
    Cobham.comp (g := g.eval) (hs := fun j => (hs j).eval) (cobham g) (fun j => cobham (hs j))
  | k + 1, .lrn g h0 h1 b => by
    have hg : Cobham g.eval := cobham g
    have hh0 : Cobham h0.eval := cobham h0
    have hh1 : Cobham h1.eval := cobham h1
    have hb : Cobham b.eval := cobham b
    let bEven : (Fin (k + 2) → ℕ) → ℕ :=
      fun w => b.eval (Fin.cons (2 * w 0) (Fin.tail (Fin.tail w)))
    let bOdd : (Fin (k + 2) → ℕ) → ℕ :=
      fun w => b.eval (Fin.cons (2 * w 0 + 1) (Fin.tail (Fin.tail w)))
    have hbEven : Cobham bEven := by
      let args : Fin (k + 1) → (Fin (k + 2) → ℕ) → ℕ :=
        Fin.cases (fun w => 2 * w 0) (fun j w => w j.succ.succ)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases (Cobham.s0' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ.succ) j
      refine (Cobham.comp hb hargs).of_eq fun w => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hbOdd : Cobham bOdd := by
      let args : Fin (k + 1) → (Fin (k + 2) → ℕ) → ℕ :=
        Fin.cases (fun w => 2 * w 0 + 1) (fun j w => w j.succ.succ)
      have hargs : ∀ j, Cobham (args j) := fun j =>
        Fin.cases (Cobham.s1' (Cobham.proj 0)) (fun j' => Cobham.proj j'.succ.succ) j
      refine (Cobham.comp hb hargs).of_eq fun w => ?_
      congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hstep0 : Cobham (fun w : Fin (k + 2) → ℕ => min (h0.eval w) (bEven w)) :=
      Cobham.min' hh0 hbEven
    have hstep1 : Cobham (fun w : Fin (k + 2) → ℕ => min (h1.eval w) (bOdd w)) :=
      Cobham.min' hh1 hbOdd
    have hbound : Cobham (fun v : Fin (k + 1) → ℕ => max (g.eval (Fin.tail v)) (b.eval v)) :=
      Cobham.max' (Cobham.reindex hg Fin.succ) hb
    refine Cobham.lrn hg hstep0 hstep1 hbound
      (fun x => eval_lrn_zero g h0 h1 b x)
      (fun y x hy => by
        rw [eval_lrn_two_mul g h0 h1 b hy x]
        rfl)
      (fun y x => by
        rw [eval_lrn_two_mul_add_one g h0 h1 b y x]
        rfl)
      (fun y x => by
        simpa [eval] using lrnRecMin_le_max g.eval h0.eval h1.eval b.eval y x)

/-- Every syntactic `PVFunc` is computable in polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime {k : ℕ} (f : PVFunc k) :
    ComputableInPolyTime f.eval (encPi encNat) encNat :=
  f.cobham.computableInPolyTime

end PVFunc

/-- Every function in Cobham's algebra is represented by a syntactic `PVFunc`. -/
theorem Cobham.exists_pvFunc {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    ∃ p : PVFunc k, p.eval = f := by
  induction hf with
  | zero => exact ⟨.zero, rfl⟩
  | proj i => exact ⟨.proj i, rfl⟩
  | s0 => exact ⟨.s0, rfl⟩
  | s1 => exact ⟨.s1, rfl⟩
  | smashOp => exact ⟨.smash, rfl⟩
  | comp _ _ ihg ihh =>
    rcases ihg with ⟨pg, rfl⟩
    choose ph hph using ihh
    refine ⟨.comp pg ph, funext fun x => ?_⟩
    simp [PVFunc.eval, hph]
  | @lrn k f g h0 h1 b _ _ _ _ hf0 hfe hfo hfb ihg ih0 ih1 ihb =>
    rcases ihg with ⟨pg, rfl⟩
    rcases ih0 with ⟨ph0, rfl⟩
    rcases ih1 with ⟨ph1, rfl⟩
    rcases ihb with ⟨pb, rfl⟩
    refine ⟨.lrn pg ph0 ph1 pb, funext fun v => ?_⟩
    have hcons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    rw [← hcons]
    generalize v 0 = y
    generalize Fin.tail v = x
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
      · cases q with
        | zero =>
          rw [PVFunc.eval_lrn_zero]
          exact (hf0 x).symm
        | succ q =>
          rw [PVFunc.eval_lrn_two_mul pg ph0 ph1 pb (by omega) x,
            ih (q + 1) (by omega), ← hfe (q + 1) x (by omega)]
          exact Nat.min_eq_left (hfb (2 * (q + 1)) x)
      · rw [PVFunc.eval_lrn_two_mul_add_one pg ph0 ph1 pb q x,
          ih q (by omega), ← hfo q x]
        exact Nat.min_eq_left (hfb (2 * q + 1) x)

/-- Exact equivalence between syntactic `PVFunc` realizability and Cobham's function algebra. -/
theorem pvFunc_iff_cobham {k : ℕ} (f : (Fin k → ℕ) → ℕ) :
    (∃ p : PVFunc k, p.eval = f) ↔ Cobham f :=
  ⟨fun ⟨p, hp⟩ => hp ▸ p.cobham, Cobham.exists_pvFunc⟩

/-- Exact equivalence between syntactic `PVFunc` realizability and deterministic multi-tape
polynomial-time computability. -/
theorem pvFunc_iff_computableInPolyTime {k : ℕ} (f : (Fin k → ℕ) → ℕ) :
    (∃ p : PVFunc k, p.eval = f) ↔ ComputableInPolyTime f (encPi encNat) encNat :=
  (pvFunc_iff_cobham f).trans (cobham_iff_computableInPolyTime f)

/-! ### Monotone upper-bound theorem for PV -/

/-- Coordinatewise monotonicity for a `k`-ary numeric function. -/
def MonoVec {k : ℕ} (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∀ ⦃x y : Fin k → ℕ⦄, (∀ i, x i ≤ y i) → f x ≤ f y

namespace PVFunc

/-- Syntactic monotone upper bound `monoBound f : PVFunc k` dominating `f` everywhere. -/
def monoBound : {k : ℕ} → PVFunc k → PVFunc k
  | _, .zero => .zero
  | _, .proj i => .proj i
  | _, .s0 => .s0
  | _, .s1 => .s1
  | _, .smash => .smash
  | _, .comp g hs => .comp (monoBound g) (fun j => monoBound (hs j))
  | _, .lrn g _ _ b => smash' (s1' (reindex (monoBound g) Fin.succ)) (s1' (monoBound b))

/-- `monoBound f` is coordinatewise monotone. -/
theorem monoBound_mono : {k : ℕ} → (f : PVFunc k) → MonoVec (monoBound f).eval
  | _, .zero, _, _, _ => le_rfl
  | _, .proj i, _, _, h => h i
  | _, .s0, _, _, h => by dsimp [monoBound, eval]; have := h 0; omega
  | _, .s1, _, _, h => by dsimp [monoBound, eval]; have := h 0; omega
  | _, .smash, _, _, h => smash_mono (h 0) (h 1)
  | _, .comp g hs, _, _, h =>
    monoBound_mono g (fun j => monoBound_mono (hs j) h)
  | _, .lrn g _ _ b, x, y, h => by
    change BoundedArithmetic.smash
        (2 * (monoBound g).eval (fun j => x j.succ) + 1) (2 * (monoBound b).eval x + 1) ≤
      BoundedArithmetic.smash
        (2 * (monoBound g).eval (fun j => y j.succ) + 1) (2 * (monoBound b).eval y + 1)
    have hg := monoBound_mono g (fun j => h j.succ)
    have hb := monoBound_mono b h
    exact smash_mono (by omega) (by omega)

/-- `monoBound f` dominates `f` on every input vector. -/
theorem eval_le_monoBound : {k : ℕ} → (f : PVFunc k) → ∀ x : Fin k → ℕ,
    f.eval x ≤ (monoBound f).eval x
  | _, .zero, _ => le_rfl
  | _, .proj _, _ => le_rfl
  | _, .s0, _ => le_rfl
  | _, .s1, _ => le_rfl
  | _, .smash, _ => le_rfl
  | _, .comp g hs, x =>
    (eval_le_monoBound g _).trans
      (monoBound_mono g (fun j => eval_le_monoBound (hs j) x))
  | _, .lrn g h0 h1 b, v => by
    change (PVFunc.lrn g h0 h1 b).eval v ≤
      BoundedArithmetic.smash
        (2 * (monoBound g).eval (fun j => v j.succ) + 1) (2 * (monoBound b).eval v + 1)
    have hcons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
    have h1 : (PVFunc.lrn g h0 h1 b).eval v ≤ max (g.eval (Fin.tail v)) (b.eval v) := by
      have hm := lrnRecMin_le_max g.eval h0.eval h1.eval b.eval (v 0) (Fin.tail v)
      simpa [eval, hcons] using hm
    have hg : g.eval (Fin.tail v) ≤ (monoBound g).eval (fun j => v j.succ) :=
      eval_le_monoBound g (Fin.tail v)
    have hb : b.eval v ≤ (monoBound b).eval v := eval_le_monoBound b v
    have hmax : max (g.eval (Fin.tail v)) (b.eval v) ≤
        max ((monoBound g).eval (fun j => v j.succ)) ((monoBound b).eval v) :=
      max_le_max hg hb
    refine h1.trans (hmax.trans (max_le ?_ ?_))
    · exact le_smash_s1_left _ _
    · exact le_smash_s1_right _ _

/-! ### Standard named PV functions -/

/-- Lift any Cobham function to a `PVFunc` with the same semantics. -/
noncomputable def ofCobham {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) : PVFunc k :=
  Classical.choose (Cobham.exists_pvFunc hf)

@[simp] theorem eval_ofCobham {k : ℕ} {f : (Fin k → ℕ) → ℕ} (hf : Cobham f) :
    (ofCobham hf).eval = f :=
  Classical.choose_spec (Cobham.exists_pvFunc hf)

/-- Concrete syntactic halving `x ↦ x / 2` in `PV`. -/
def div2 : PVFunc 1 := .lrn .zero (.proj 0) (.proj 0) (.proj 0)

/-- Concrete syntactic parity `x ↦ x % 2` in `PV`. -/
def mod2 : PVFunc 1 := .lrn .zero .zero (const 1) (const 1)

/-- Concrete syntactic conditional `cond c a b = if c = 0 then a else b` in `PV`. -/
def cond : PVFunc 3 :=
  .lrn (.proj 0) (.proj 3) (.proj 3) (smash' (s1' (.proj 1)) (s1' (.proj 2)))

/-- Concrete syntactic successor `x ↦ x + 1` in `PV`. -/
def succ : PVFunc 1 := .lrn (const 1) (s1' (.proj 0)) (s0' (.proj 1)) (s1' (.proj 0))

/-- Concrete syntactic predecessor `x ↦ x - 1` in `PV`. -/
def pred : PVFunc 1 := .lrn .zero (s1' (.proj 1)) (s0' (.proj 0)) (.proj 0)

/-- Binary minimum in `PV`. -/
noncomputable def minOp : PVFunc 2 := ofCobham (Cobham.min' (Cobham.proj 0) (Cobham.proj 1))

/-- Binary maximum in `PV`. -/
noncomputable def maxOp : PVFunc 2 := ofCobham (Cobham.max' (Cobham.proj 0) (Cobham.proj 1))

/-- Binary addition in `PV`. -/
noncomputable def addOp : PVFunc 2 := ofCobham Cobham.add

/-- Binary truncated subtraction in `PV`. -/
noncomputable def subOp : PVFunc 2 := ofCobham Cobham.sub

/-- Binary multiplication in `PV`. -/
noncomputable def mulOp : PVFunc 2 := ofCobham Cobham.mul

/-- Binary integer division in `PV`. -/
noncomputable def divOp : PVFunc 2 := ofCobham Cobham.div

/-- Binary integer remainder in `PV`. -/
noncomputable def modOp : PVFunc 2 := ofCobham Cobham.mod

/-- Binary bit-length `x ↦ x.size` in `PV`. -/
noncomputable def bitlenOp : PVFunc 1 := ofCobham Cobham.bitlen

/-- Comparison indicator `(a, b) ↦ if a ≤ b then 1 else 0` in `PV`. -/
noncomputable def leIndOp : PVFunc 2 := ofCobham Cobham.leInd

/-- Bit-interleaving pairing in `PV`. -/
noncomputable def interleaveOp : PVFunc 2 := ofCobham Cobham.interleave_mem

/-- Left unpairing in `PV`. -/
noncomputable def unpairLeftOp : PVFunc 1 := ofCobham Cobham.unpairLeft_mem

/-- Right unpairing in `PV`. -/
noncomputable def unpairRightOp : PVFunc 1 := ofCobham Cobham.unpairRight_mem

/-- Sequence indexing `seqGet` in `PV`. -/
noncomputable def seqGetOp : PVFunc 2 := ofCobham Cobham.seqGet_mem

@[simp] theorem eval_div2 (x : Fin 1 → ℕ) : div2.eval x = x 0 / 2 := by
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons]
  generalize x 0 = y
  generalize Fin.tail x = t
  rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
  · cases q with
    | zero => simp [div2, eval]
    | succ q =>
      rw [div2, eval_lrn_two_mul _ _ _ _ (by omega)]
      simp only [eval_proj, Fin.cons_zero]
      omega
  · rw [div2, eval_lrn_two_mul_add_one]
    simp only [eval_proj, Fin.cons_zero]
    omega

@[simp] theorem eval_mod2 (x : Fin 1 → ℕ) : mod2.eval x = x 0 % 2 := by
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons]
  generalize x 0 = y
  generalize Fin.tail x = t
  rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
  · cases q with
    | zero => simp [mod2, eval]
    | succ q =>
      rw [mod2, eval_lrn_two_mul _ _ _ _ (by omega)]
      simp only [eval_zero, eval_const, Fin.cons_zero]
      omega
  · rw [mod2, eval_lrn_two_mul_add_one]
    simp only [eval_const, Fin.cons_zero]
    omega

private lemma fin_cons_one' {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 1) → α) :
    (Fin.cons a v : Fin (n + 2) → α) 1 = v 0 := rfl

private lemma fin_cons_two' {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 2) → α) :
    (Fin.cons a v : Fin (n + 3) → α) 2 = v 1 := rfl

private lemma fin_cons_three' {α : Type*} {n : ℕ} (a : α) (v : Fin (n + 3) → α) :
    (Fin.cons a v : Fin (n + 4) → α) 3 = v 2 := rfl

@[simp] theorem eval_cond (x : Fin 3 → ℕ) :
    cond.eval x = if x 0 = 0 then x 1 else x 2 := by
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons]
  generalize x 0 = y
  generalize Fin.tail x = t
  rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
  · cases q with
    | zero => simp [cond, eval]
    | succ q =>
      rw [cond, eval_lrn_two_mul _ _ _ _ (by omega)]
      simp only [eval_proj, eval_smash', Fin.cons_zero, fin_cons_one',
        fin_cons_two', fin_cons_three']
      have hne : 2 * (q + 1) ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      exact Nat.min_eq_left (le_smash_s1_right (t 0) (t 1))
  · rw [cond, eval_lrn_two_mul_add_one]
    simp only [eval_proj, eval_smash', Fin.cons_zero, fin_cons_one',
      fin_cons_two', fin_cons_three']
    have hne : 2 * q + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    exact Nat.min_eq_left (le_smash_s1_right (t 0) (t 1))

@[simp] theorem eval_succ (x : Fin 1 → ℕ) : succ.eval x = x 0 + 1 := by
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons]
  generalize x 0 = y
  generalize Fin.tail x = t
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
    · cases q with
      | zero => simp [succ, eval]
      | succ q =>
        rw [succ, eval_lrn_two_mul _ _ _ _ (by omega)]
        simp only [eval_s1', eval_proj, Fin.cons_zero]
        omega
    · rw [succ, eval_lrn_two_mul_add_one]
      have hq := ih q (by omega)
      simp only [eval_s0', eval_s1', eval_proj, Fin.cons_zero, fin_cons_one']
      rw [succ] at hq
      rw [hq]
      simp only [Fin.cons_zero]
      omega

@[simp] theorem eval_pred (x : Fin 1 → ℕ) : pred.eval x = x 0 - 1 := by
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons]
  generalize x 0 = y
  generalize Fin.tail x = t
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
    · cases q with
      | zero => simp [pred, eval]
      | succ q =>
        rw [pred, eval_lrn_two_mul _ _ _ _ (by omega)]
        have hq := ih (q + 1) (by omega)
        simp only [eval_s1', eval_proj, Fin.cons_zero, fin_cons_one']
        rw [pred] at hq
        rw [hq]
        simp only [Fin.cons_zero]
        omega
    · rw [pred, eval_lrn_two_mul_add_one]
      simp only [eval_s0', eval_proj, Fin.cons_zero]
      omega

@[simp] theorem eval_minOp (x : Fin 2 → ℕ) : minOp.eval x = min (x 0) (x 1) := by
  rw [minOp, eval_ofCobham]

@[simp] theorem eval_maxOp (x : Fin 2 → ℕ) : maxOp.eval x = max (x 0) (x 1) := by
  rw [maxOp, eval_ofCobham]

@[simp] theorem eval_addOp (x : Fin 2 → ℕ) : addOp.eval x = x 0 + x 1 := by
  rw [addOp, eval_ofCobham]

@[simp] theorem eval_subOp (x : Fin 2 → ℕ) : subOp.eval x = x 0 - x 1 := by
  rw [subOp, eval_ofCobham]

@[simp] theorem eval_mulOp (x : Fin 2 → ℕ) : mulOp.eval x = x 0 * x 1 := by
  rw [mulOp, eval_ofCobham]

@[simp] theorem eval_divOp (x : Fin 2 → ℕ) : divOp.eval x = x 0 / x 1 := by
  rw [divOp, eval_ofCobham]

@[simp] theorem eval_modOp (x : Fin 2 → ℕ) : modOp.eval x = x 0 % x 1 := by
  rw [modOp, eval_ofCobham]

@[simp] theorem eval_bitlenOp (x : Fin 1 → ℕ) : bitlenOp.eval x = (x 0).size := by
  rw [bitlenOp, eval_ofCobham]

@[simp] theorem eval_leIndOp (x : Fin 2 → ℕ) :
    leIndOp.eval x = if x 0 ≤ x 1 then 1 else 0 := by
  rw [leIndOp, eval_ofCobham]

@[simp] theorem eval_interleaveOp (x : Fin 2 → ℕ) :
    interleaveOp.eval x = interleave (x 0) (x 1) := by
  rw [interleaveOp, eval_ofCobham]

@[simp] theorem eval_unpairLeftOp (x : Fin 1 → ℕ) :
    unpairLeftOp.eval x = unpairLeft (x 0) := by
  rw [unpairLeftOp, eval_ofCobham]

@[simp] theorem eval_unpairRightOp (x : Fin 1 → ℕ) :
    unpairRightOp.eval x = unpairRight (x 0) := by
  rw [unpairRightOp, eval_ofCobham]

@[simp] theorem eval_seqGetOp (x : Fin 2 → ℕ) :
    seqGetOp.eval x = seqGet (x 0) (x 1) := by
  rw [seqGetOp, eval_ofCobham]

end PVFunc

/-! ### First-order PV terms, renaming, and substitution -/

/-- First-order terms over `PVFunc` with free variables indexed by `Fin n`. -/
inductive PVTerm (n : ℕ) : Type where
  /-- Free variable `i`. -/
  | var (i : Fin n) : PVTerm n
  /-- Function symbol application `f (args 0, ..., args (k - 1))`. -/
  | app {k : ℕ} (f : PVFunc k) (args : Fin k → PVTerm n) : PVTerm n

namespace PVTerm

/-- Evaluate a `PVTerm n` under a variable assignment `env : Fin n → ℕ`. -/
def eval {n : ℕ} (env : Fin n → ℕ) : PVTerm n → ℕ
  | .var i => env i
  | .app f args => f.eval (fun j => eval env (args j))

/-- Rename free variables along `ρ : Fin n → Fin m`. -/
def rename {n m : ℕ} (ρ : Fin n → Fin m) : PVTerm n → PVTerm m
  | .var i => .var (ρ i)
  | .app f args => .app f (fun j => rename ρ (args j))

/-- Shift all free variable indices up by `1` (inserting a fresh variable at index `0`). -/
def weaken {n : ℕ} (t : PVTerm n) : PVTerm (n + 1) :=
  t.rename Fin.succ

/-- Simultaneous substitution of terms `σ : Fin n → PVTerm m` for free variables. -/
def subst {n m : ℕ} (σ : Fin n → PVTerm m) : PVTerm n → PVTerm m
  | .var i => σ i
  | .app f args => .app f (fun j => subst σ (args j))

/-- Substitute `t : PVTerm n` for variable `0` in `u : PVTerm (n + 1)`. -/
def subst0 {n : ℕ} (u : PVTerm (n + 1)) (t : PVTerm n) : PVTerm n :=
  u.subst (Fin.cons t PVTerm.var)

/-- Lift a substitution `σ : Fin n → PVTerm m` under one binder. -/
def liftSubst {n m : ℕ} (σ : Fin n → PVTerm m) : Fin (n + 1) → PVTerm (m + 1) :=
  Fin.cons (.var 0) (fun i => (σ i).weaken)

/-- Convert any `PVTerm n` into an equivalent `PVFunc n`. -/
def toFunc {n : ℕ} : PVTerm n → PVFunc n
  | .var i => .proj i
  | .app f args => .comp f (fun j => toFunc (args j))

@[simp] theorem eval_var {n : ℕ} (env : Fin n → ℕ) (i : Fin n) :
    (PVTerm.var i).eval env = env i := rfl

@[simp] theorem eval_app {n k : ℕ} (env : Fin n → ℕ) (f : PVFunc k) (args : Fin k → PVTerm n) :
    (PVTerm.app f args).eval env = f.eval (fun j => (args j).eval env) := rfl

@[simp] theorem eval_rename {n m : ℕ} (ρ : Fin n → Fin m) (env : Fin m → ℕ) :
    ∀ t : PVTerm n, (t.rename ρ).eval env = t.eval (fun i => env (ρ i))
  | .var _ => rfl
  | .app f args => by
    simp only [rename, eval_app]
    congr 1; funext j; exact eval_rename ρ env (args j)

@[simp] theorem eval_weaken {n : ℕ} (y : ℕ) (env : Fin n → ℕ) (t : PVTerm n) :
    t.weaken.eval (Fin.cons y env) = t.eval env := by
  simp [weaken]

@[simp] theorem eval_subst {n m : ℕ} (σ : Fin n → PVTerm m) (env : Fin m → ℕ) :
    ∀ t : PVTerm n, (t.subst σ).eval env = t.eval (fun i => (σ i).eval env)
  | .var _ => rfl
  | .app f args => by
    simp only [subst, eval_app]
    congr 1; funext j; exact eval_subst σ env (args j)

@[simp] theorem eval_subst0 {n : ℕ} (t : PVTerm n) (u : PVTerm (n + 1)) (env : Fin n → ℕ) :
    (u.subst0 t).eval env = u.eval (Fin.cons (t.eval env) env) := by
  rw [subst0, eval_subst]
  congr 1
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

@[simp] theorem eval_toFunc {n : ℕ} (t : PVTerm n) (env : Fin n → ℕ) :
    t.toFunc.eval env = t.eval env := by
  induction t with
  | var _ => rfl
  | app f args ih =>
    simp only [toFunc, PVFunc.eval_comp, eval_app]
    congr 1; funext j; exact ih j

@[simp] theorem rename_id {n : ℕ} : ∀ t : PVTerm n, t.rename id = t
  | .var _ => rfl
  | .app f args => by
    simp only [rename]
    congr 1; funext j; exact rename_id (args j)

theorem rename_comp {n m p : ℕ} (ρ₁ : Fin n → Fin m) (ρ₂ : Fin m → Fin p) :
    ∀ t : PVTerm n, (t.rename ρ₁).rename ρ₂ = t.rename (ρ₂ ∘ ρ₁)
  | .var _ => rfl
  | .app f args => by
    simp only [rename]
    congr 1; funext j; exact rename_comp ρ₁ ρ₂ (args j)

theorem subst_var {n : ℕ} : ∀ t : PVTerm n, t.subst PVTerm.var = t
  | .var _ => rfl
  | .app f args => by
    simp only [subst]
    congr 1; funext j; exact subst_var (args j)

theorem subst_rename {n m p : ℕ} (ρ : Fin n → Fin m) (σ : Fin m → PVTerm p) :
    ∀ t : PVTerm n, (t.rename ρ).subst σ = t.subst (fun i => σ (ρ i))
  | .var _ => rfl
  | .app f args => by
    simp only [rename, subst]
    congr 1; funext j; exact subst_rename ρ σ (args j)

theorem rename_subst {n m p : ℕ} (σ : Fin n → PVTerm m) (ρ : Fin m → Fin p) :
    ∀ t : PVTerm n, (t.subst σ).rename ρ = t.subst (fun i => (σ i).rename ρ)
  | .var _ => rfl
  | .app f args => by
    simp only [rename, subst]
    congr 1; funext j; exact rename_subst σ ρ (args j)

theorem subst_subst {n m p : ℕ} (σ : Fin n → PVTerm m) (τ : Fin m → PVTerm p) :
    ∀ t : PVTerm n, (t.subst σ).subst τ = t.subst (fun i => (σ i).subst τ)
  | .var _ => rfl
  | .app f args => by
    simp only [subst]
    congr 1; funext j; exact subst_subst σ τ (args j)

@[simp] theorem subst0_weaken {n : ℕ} (t u : PVTerm n) :
    u.weaken.subst0 t = u := by
  rw [weaken, subst0, subst_rename]
  simpa using subst_var u

/-! #### Convenience term constructors -/

/-- Constant `0` term. -/
def zero {n : ℕ} : PVTerm n := .app (PVFunc.zero (k := 0)) Fin.elim0

/-- Constant numeral `c` term. -/
def const {n : ℕ} (c : ℕ) : PVTerm n := .app (PVFunc.const (k := 0) c) Fin.elim0

/-- Binary successor `2 * t`. -/
def s0 {n : ℕ} (t : PVTerm n) : PVTerm n := .app .s0 ![t]

/-- Binary successor `2 * t + 1`. -/
def s1 {n : ℕ} (t : PVTerm n) : PVTerm n := .app .s1 ![t]

/-- Halving term `t / 2`. -/
def div2 {n : ℕ} (t : PVTerm n) : PVTerm n := .app .div2 ![t]

/-- Parity term `t % 2`. -/
def mod2 {n : ℕ} (t : PVTerm n) : PVTerm n := .app .mod2 ![t]

/-- Conditional term `if c = 0 then a else b`. -/
def cond {n : ℕ} (c a b : PVTerm n) : PVTerm n := .app .cond ![c, a, b]

/-- Successor term `t + 1`. -/
def succ {n : ℕ} (t : PVTerm n) : PVTerm n := .app .succ ![t]

/-- Predecessor term `t - 1`. -/
def pred {n : ℕ} (t : PVTerm n) : PVTerm n := .app .pred ![t]

/-- Smash term `a # b`. -/
def smash {n : ℕ} (a b : PVTerm n) : PVTerm n := .app .smash ![a, b]

/-- Minimum term `min a b`. -/
noncomputable def min {n : ℕ} (a b : PVTerm n) : PVTerm n := .app .minOp ![a, b]

/-- Maximum term `max a b`. -/
noncomputable def max {n : ℕ} (a b : PVTerm n) : PVTerm n := .app .maxOp ![a, b]

/-- Addition term `a + b`. -/
noncomputable def add {n : ℕ} (a b : PVTerm n) : PVTerm n := .app .addOp ![a, b]

/-- Truncated subtraction term `a - b`. -/
noncomputable def sub {n : ℕ} (a b : PVTerm n) : PVTerm n := .app .subOp ![a, b]

/-- Multiplication term `a * b`. -/
noncomputable def mul {n : ℕ} (a b : PVTerm n) : PVTerm n := .app .mulOp ![a, b]

/-- Bit-length term `|a|`. -/
noncomputable def bitlen {n : ℕ} (a : PVTerm n) : PVTerm n := .app .bitlenOp ![a]

@[simp] theorem eval_zero {n : ℕ} (env : Fin n → ℕ) : (zero (n := n)).eval env = 0 := rfl

@[simp] theorem eval_const {n : ℕ} (c : ℕ) (env : Fin n → ℕ) :
    (const (n := n) c).eval env = c := by simp [const]

@[simp] theorem eval_s0 {n : ℕ} (t : PVTerm n) (env : Fin n → ℕ) :
    t.s0.eval env = 2 * t.eval env := rfl

@[simp] theorem eval_s1 {n : ℕ} (t : PVTerm n) (env : Fin n → ℕ) :
    t.s1.eval env = 2 * t.eval env + 1 := rfl

@[simp] theorem eval_div2 {n : ℕ} (t : PVTerm n) (env : Fin n → ℕ) :
    t.div2.eval env = t.eval env / 2 := by simp [div2]

@[simp] theorem eval_mod2 {n : ℕ} (t : PVTerm n) (env : Fin n → ℕ) :
    t.mod2.eval env = t.eval env % 2 := by simp [mod2]

@[simp] theorem eval_cond {n : ℕ} (c a b : PVTerm n) (env : Fin n → ℕ) :
    (cond c a b).eval env = if c.eval env = 0 then a.eval env else b.eval env := by
  simp only [cond, eval_app, PVFunc.eval_cond, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rfl

@[simp] theorem eval_succ {n : ℕ} (t : PVTerm n) (env : Fin n → ℕ) :
    t.succ.eval env = t.eval env + 1 := by simp [succ]

@[simp] theorem eval_pred {n : ℕ} (t : PVTerm n) (env : Fin n → ℕ) :
    t.pred.eval env = t.eval env - 1 := by simp [pred]

@[simp] theorem eval_smash {n : ℕ} (a b : PVTerm n) (env : Fin n → ℕ) :
    (smash a b).eval env = BoundedArithmetic.smash (a.eval env) (b.eval env) := rfl

@[simp] theorem eval_min {n : ℕ} (a b : PVTerm n) (env : Fin n → ℕ) :
    (min a b).eval env = Nat.min (a.eval env) (b.eval env) := by simp [min]

@[simp] theorem eval_max {n : ℕ} (a b : PVTerm n) (env : Fin n → ℕ) :
    (max a b).eval env = Nat.max (a.eval env) (b.eval env) := by simp [max]

@[simp] theorem eval_add {n : ℕ} (a b : PVTerm n) (env : Fin n → ℕ) :
    (add a b).eval env = a.eval env + b.eval env := by simp [add]

@[simp] theorem eval_sub {n : ℕ} (a b : PVTerm n) (env : Fin n → ℕ) :
    (sub a b).eval env = a.eval env - b.eval env := by simp [sub]

@[simp] theorem eval_mul {n : ℕ} (a b : PVTerm n) (env : Fin n → ℕ) :
    (mul a b).eval env = a.eval env * b.eval env := by simp [mul]

@[simp] theorem eval_bitlen {n : ℕ} (a : PVTerm n) (env : Fin n → ℕ) :
    (bitlen a).eval env = (a.eval env).size := by simp [bitlen]

@[simp] theorem subst_var_apply {n m : ℕ} (σ : Fin n → PVTerm m) (i : Fin n) :
    (PVTerm.var i).subst σ = σ i := rfl

@[simp] theorem subst_zero {n m : ℕ} (σ : Fin n → PVTerm m) :
    (zero (n := n)).subst σ = zero := by
  simp only [zero, subst]; congr 1; funext j; exact Fin.elim0 j

@[simp] theorem subst_s0 {n m : ℕ} (σ : Fin n → PVTerm m) (t : PVTerm n) :
    t.s0.subst σ = (t.subst σ).s0 := by
  simp only [s0, subst]; congr 1; funext j; fin_cases j; rfl

@[simp] theorem subst_s1 {n m : ℕ} (σ : Fin n → PVTerm m) (t : PVTerm n) :
    t.s1.subst σ = (t.subst σ).s1 := by
  simp only [s1, subst]; congr 1; funext j; fin_cases j; rfl

@[simp] theorem subst_div2 {n m : ℕ} (σ : Fin n → PVTerm m) (t : PVTerm n) :
    t.div2.subst σ = (t.subst σ).div2 := by
  simp only [div2, subst]; congr 1; funext j; fin_cases j; rfl

@[simp] theorem subst_cond {n m : ℕ} (σ : Fin n → PVTerm m) (c a b : PVTerm n) :
    (cond c a b).subst σ = cond (c.subst σ) (a.subst σ) (b.subst σ) := by
  simp only [cond, subst]; congr 1; funext j; fin_cases j <;> rfl

end PVTerm

/-! ### Cook's equational calculus PV -/

/-- Horn-equational proof system `PV`: `PVProves Γ (s, t)` asserts that the equation `s = t` is
derivable from the equational hypotheses `Γ` using equational logic, substitution, defining
equations of `PVFunc`, and induction on binary notation (`irn`). -/
inductive PVProves : {n : ℕ} → List (PVTerm n × PVTerm n) → PVTerm n × PVTerm n → Prop where
  /-- Hypothesis from the equational context. -/
  | hyp {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} {e : PVTerm n × PVTerm n} :
      e ∈ Γ → PVProves Γ e
  /-- Reflexivity of equality. -/
  | refl {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (t : PVTerm n) :
      PVProves Γ (t, t)
  /-- Symmetry of equality. -/
  | symm {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} {s t : PVTerm n} :
      PVProves Γ (s, t) → PVProves Γ (t, s)
  /-- Transitivity of equality. -/
  | trans {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} {r s t : PVTerm n} :
      PVProves Γ (r, s) → PVProves Γ (s, t) → PVProves Γ (r, t)
  /-- Congruence for any `PVFunc` symbol. -/
  | cong {n k : ℕ} {Γ : List (PVTerm n × PVTerm n)} (f : PVFunc k)
      {as bs : Fin k → PVTerm n} :
      (∀ j, PVProves Γ (as j, bs j)) → PVProves Γ (.app f as, .app f bs)
  /-- Simultaneous substitution rule. -/
  | subst {n m : ℕ} {Γ : List (PVTerm n × PVTerm n)} {Δ : List (PVTerm m × PVTerm m)}
      {s t : PVTerm n} (σ : Fin n → PVTerm m) :
      PVProves Γ (s, t) →
      (∀ e ∈ Γ, PVProves Δ (e.1.subst σ, e.2.subst σ)) →
      PVProves Δ (s.subst σ, t.subst σ)
  /-- Defining equation of `PVFunc.zero`. -/
  | defZero {n k : ℕ} {Γ : List (PVTerm n × PVTerm n)} (as : Fin k → PVTerm n) :
      PVProves Γ (.app .zero as, .zero)
  /-- Defining equation of `PVFunc.proj`. -/
  | defProj {n k : ℕ} {Γ : List (PVTerm n × PVTerm n)} (i : Fin k) (as : Fin k → PVTerm n) :
      PVProves Γ (.app (.proj i) as, as i)
  /-- Defining equation of `PVFunc.comp`. -/
  | defComp {n m k : ℕ} {Γ : List (PVTerm n × PVTerm n)} (g : PVFunc m)
      (hs : Fin m → PVFunc k) (as : Fin k → PVTerm n) :
      PVProves Γ (.app (.comp g hs) as, .app g (fun j => .app (hs j) as))
  /-- Base defining equation of `PVFunc.lrn` at `0`. -/
  | defLrnZero {n k : ℕ} {Γ : List (PVTerm n × PVTerm n)}
      (g : PVFunc k) (h0 h1 : PVFunc (k + 2)) (b : PVFunc (k + 1))
      (xs : Fin k → PVTerm n) :
      PVProves Γ (.app (.lrn g h0 h1 b) (Fin.cons .zero xs), .app g xs)
  /-- Even step defining equation of `PVFunc.lrn` at `s0 y`. -/
  | defLrnEven {n k : ℕ} {Γ : List (PVTerm n × PVTerm n)}
      (g : PVFunc k) (h0 h1 : PVFunc (k + 2)) (b : PVFunc (k + 1))
      (y : PVTerm n) (xs : Fin k → PVTerm n) :
      PVProves Γ
        (.app (.lrn g h0 h1 b) (Fin.cons (.s0 y) xs),
          .cond y (.app g xs)
            (.min (.app h0 (Fin.cons y (Fin.cons (.app (.lrn g h0 h1 b) (Fin.cons y xs)) xs)))
              (.app b (Fin.cons (.s0 y) xs))))
  /-- Odd step defining equation of `PVFunc.lrn` at `s1 y`. -/
  | defLrnOdd {n k : ℕ} {Γ : List (PVTerm n × PVTerm n)}
      (g : PVFunc k) (h0 h1 : PVFunc (k + 2)) (b : PVFunc (k + 1))
      (y : PVTerm n) (xs : Fin k → PVTerm n) :
      PVProves Γ
        (.app (.lrn g h0 h1 b) (Fin.cons (.s1 y) xs),
          .min (.app h1 (Fin.cons y (Fin.cons (.app (.lrn g h0 h1 b) (Fin.cons y xs)) xs)))
            (.app b (Fin.cons (.s1 y) xs)))
  /-- `2 * 0 = 0`. -/
  | s0Zero {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} :
      PVProves Γ (.s0 .zero, .zero)
  /-- `cond 0 a b = a`. -/
  | condZero {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (a b : PVTerm n) :
      PVProves Γ (.cond .zero a b, a)
  /-- `cond (2 * y) a b = cond y a b`. -/
  | condS0 {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (y a b : PVTerm n) :
      PVProves Γ (.cond (.s0 y) a b, .cond y a b)
  /-- `cond (2 * y + 1) a b = b`. -/
  | condS1 {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (y a b : PVTerm n) :
      PVProves Γ (.cond (.s1 y) a b, b)
  /-- `min a a = a`. -/
  | minIdem {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (a : PVTerm n) :
      PVProves Γ (.min a a, a)
  /-- `min y (2 * y) = y`. -/
  | minS0 {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (y : PVTerm n) :
      PVProves Γ (.min y (.s0 y), y)
  /-- `min y (2 * y + 1) = y`. -/
  | minS1 {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (y : PVTerm n) :
      PVProves Γ (.min y (.s1 y), y)
  /-- Induction on binary notation (`IRN`) on variable `0`:
  from `Γ ⊢ s[0/x] = t[0/x]`, `(s = t) :: Γ↑ ⊢ s[s0 x/x] = t[s0 x/x]`, and
  `(s = t) :: Γ↑ ⊢ s[s1 x/x] = t[s1 x/x]`, derive `Γ↑ ⊢ s = t`. -/
  | irn {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} {s t : PVTerm (n + 1)} :
      PVProves Γ (s.subst0 .zero, t.subst0 .zero) →
      PVProves ((s, t) :: Γ.map (fun e => (e.1.weaken, e.2.weaken)))
        (s.subst (Fin.cons (.s0 (.var 0)) (fun i => .var i.succ)),
          t.subst (Fin.cons (.s0 (.var 0)) (fun i => .var i.succ))) →
      PVProves ((s, t) :: Γ.map (fun e => (e.1.weaken, e.2.weaken)))
        (s.subst (Fin.cons (.s1 (.var 0)) (fun i => .var i.succ)),
          t.subst (Fin.cons (.s1 (.var 0)) (fun i => .var i.succ))) →
      PVProves (Γ.map (fun e => (e.1.weaken, e.2.weaken))) (s, t)

namespace PVProves

/-- Soundness of Cook's equational calculus `PV` in the standard model `ℕ`. -/
theorem sound {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} {e : PVTerm n × PVTerm n}
    (h : PVProves Γ e) :
    ∀ env : Fin n → ℕ, (∀ p ∈ Γ, p.1.eval env = p.2.eval env) → e.1.eval env = e.2.eval env := by
  induction h with
  | hyp hmem => intro env hΓ; exact hΓ _ hmem
  | refl _ => intro _ _; rfl
  | symm _ ih => intro env hΓ; exact (ih env hΓ).symm
  | trans _ _ ih1 ih2 => intro env hΓ; exact (ih1 env hΓ).trans (ih2 env hΓ)
  | cong f _ ih =>
    intro env hΓ
    simp only [PVTerm.eval_app]
    congr 1; funext j; exact ih j env hΓ
  | subst σ _ _ ih1 ih2 =>
    intro env hΔ
    simp only [PVTerm.eval_subst]
    refine ih1 (fun i => (σ i).eval env) fun p hp => ?_
    simpa [PVTerm.eval_subst] using ih2 p hp env hΔ
  | defZero _ => intro _ _; simp
  | defProj _ _ => intro _ _; simp
  | defComp _ _ _ => intro _ _; simp
  | defLrnZero g h0 h1 b xs =>
    intro env _
    have harg : (fun j => PVTerm.eval env ((Fin.cons PVTerm.zero xs : Fin (_ + 1) → PVTerm _) j)) =
        Fin.cons 0 (fun j => (xs j).eval env) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    simp only [PVTerm.eval_app, harg, PVFunc.eval_lrn_zero]
  | defLrnEven g h0 h1 b y xs =>
    intro env _
    have harg : (fun j => PVTerm.eval env ((Fin.cons y.s0 xs : Fin (_ + 1) → PVTerm _) j)) =
        Fin.cons (2 * y.eval env) (fun j => (xs j).eval env) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hargY : (fun j => PVTerm.eval env ((Fin.cons y xs : Fin (_ + 1) → PVTerm _) j)) =
        Fin.cons (y.eval env) (fun j => (xs j).eval env) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hargStep : (fun j => PVTerm.eval env
        ((Fin.cons y (Fin.cons (.app (.lrn g h0 h1 b) (Fin.cons y xs)) xs) :
          Fin (_ + 2) → PVTerm _) j)) =
        Fin.cons (y.eval env) (Fin.cons ((PVFunc.lrn g h0 h1 b).eval
          (Fin.cons (y.eval env) (fun j => (xs j).eval env))) (fun j => (xs j).eval env)) := by
      funext j
      refine Fin.cases rfl (fun j' => Fin.cases ?_ (fun _ => rfl) j') j
      simp [hargY]
    simp only [PVTerm.eval_app, PVTerm.eval_cond, PVTerm.eval_min, harg, hargStep]
    by_cases hy : y.eval env = 0
    · simp [hy, PVFunc.eval_lrn_zero]
    · simp only [hy, ↓reduceIte]
      exact PVFunc.eval_lrn_two_mul g h0 h1 b (Nat.pos_of_ne_zero hy) _
  | defLrnOdd g h0 h1 b y xs =>
    intro env _
    have harg : (fun j => PVTerm.eval env ((Fin.cons y.s1 xs : Fin (_ + 1) → PVTerm _) j)) =
        Fin.cons (2 * y.eval env + 1) (fun j => (xs j).eval env) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hargY : (fun j => PVTerm.eval env ((Fin.cons y xs : Fin (_ + 1) → PVTerm _) j)) =
        Fin.cons (y.eval env) (fun j => (xs j).eval env) := by
      funext j; refine Fin.cases rfl (fun _ => rfl) j
    have hargStep : (fun j => PVTerm.eval env
        ((Fin.cons y (Fin.cons (.app (.lrn g h0 h1 b) (Fin.cons y xs)) xs) :
          Fin (_ + 2) → PVTerm _) j)) =
        Fin.cons (y.eval env) (Fin.cons ((PVFunc.lrn g h0 h1 b).eval
          (Fin.cons (y.eval env) (fun j => (xs j).eval env))) (fun j => (xs j).eval env)) := by
      funext j
      refine Fin.cases rfl (fun j' => Fin.cases ?_ (fun _ => rfl) j') j
      simp [hargY]
    simp only [PVTerm.eval_app, PVTerm.eval_min, harg, hargStep]
    exact PVFunc.eval_lrn_two_mul_add_one g h0 h1 b (y.eval env) _
  | s0Zero => intro _ _; simp
  | condZero _ _ => intro _ _; simp
  | condS0 y _ _ =>
    intro env _
    simp only [PVTerm.eval_cond, PVTerm.eval_s0]
    by_cases hy : y.eval env = 0 <;> simp [hy]
  | condS1 y _ _ =>
    intro env _
    simp
  | minIdem _ => intro _ _; simp
  | minS0 y =>
    intro env _
    simp only [PVTerm.eval_min, PVTerm.eval_s0]
    exact Nat.min_eq_left (by omega)
  | minS1 y =>
    intro env _
    simp only [PVTerm.eval_min, PVTerm.eval_s1]
    exact Nat.min_eq_left (by omega)
  | @irn n Γ s t _ _ _ ih0 ihEven ihOdd =>
    intro env hΓ
    have hcons : Fin.cons (env 0) (Fin.tail env) = env := Fin.cons_self_tail env
    have hΓ' : ∀ p ∈ Γ, p.1.eval (Fin.tail env) = p.2.eval (Fin.tail env) := by
      intro p hp
      have hm := hΓ (p.1.weaken, p.2.weaken) (List.mem_map_of_mem hp)
      rw [← hcons] at hm
      simp only [PVTerm.eval_weaken] at hm
      exact hm
    rw [← hcons]
    generalize env 0 = y
    generalize Fin.tail env = x at hΓ' ⊢
    induction y using Nat.strong_induction_on with
    | _ y ih =>
      rcases Nat.even_or_odd' y with ⟨q, rfl | rfl⟩
      · cases q with
        | zero => simpa using ih0 x hΓ'
        | succ q =>
          have hq := ih (q + 1) (by omega)
          have hstep := ihEven (Fin.cons (q + 1) x) fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact hq
            · rcases List.mem_map.mp hp' with ⟨p₀, hp₀, rfl⟩
              simpa using hΓ' p₀ hp₀
          have harg : (fun i : Fin (n + 1) => PVTerm.eval (Fin.cons (q + 1) x)
              ((Fin.cons (PVTerm.s0 (PVTerm.var 0)) (fun j => PVTerm.var j.succ) :
                Fin (n + 1) → PVTerm (n + 1)) i)) =
              Fin.cons (2 * (q + 1)) x := by
            funext i; refine Fin.cases rfl (fun _ => rfl) i
          simpa [PVTerm.eval_subst, harg] using hstep
      · have hq := ih q (by omega)
        have hstep := ihOdd (Fin.cons q x) fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hq
          · rcases List.mem_map.mp hp' with ⟨p₀, hp₀, rfl⟩
            simpa using hΓ' p₀ hp₀
        have harg : (fun i : Fin (n + 1) => PVTerm.eval (Fin.cons q x)
            ((Fin.cons (PVTerm.s1 (PVTerm.var 0)) (fun j => PVTerm.var j.succ) :
              Fin (n + 1) → PVTerm (n + 1)) i)) =
            Fin.cons (2 * q + 1) x := by
          funext i; refine Fin.cases rfl (fun _ => rfl) i
        simpa [PVTerm.eval_subst, harg] using hstep

/-- Weakening of equational hypotheses in `PV`. -/
theorem weak {n : ℕ} {Γ Δ : List (PVTerm n × PVTerm n)} {e : PVTerm n × PVTerm n}
    (h : PVProves Γ e) (hsub : ∀ p ∈ Γ, p ∈ Δ) : PVProves Δ e := by
  have hs := PVProves.subst (Δ := Δ) PVTerm.var h fun p hp => by
    simpa [PVTerm.subst_var] using PVProves.hyp (hsub p hp)
  simpa [PVTerm.subst_var] using hs

/-! ### Concrete derivations in PV -/

/-- `PV ⊢ div2 0 = 0`. -/
theorem div2_zero {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} :
    PVProves Γ (.div2 .zero, .zero) := by
  have h1 : PVProves Γ (.app .div2 (Fin.cons .zero Fin.elim0), .app .zero Fin.elim0) :=
    PVProves.defLrnZero .zero (.proj 0) (.proj 0) (.proj 0) Fin.elim0
  have harg : (Fin.cons PVTerm.zero Fin.elim0 : Fin 1 → PVTerm n) = ![PVTerm.zero] := by
    funext j; fin_cases j; rfl
  rw [harg] at h1
  exact h1

/-- `PV ⊢ div2 (2 * y + 1) = y`. -/
theorem div2_s1 {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (y : PVTerm n) :
    PVProves Γ (.div2 (.s1 y), y) := by
  have h1 := PVProves.defLrnOdd (Γ := Γ) .zero (.proj 0) (.proj 0) (.proj 0) y Fin.elim0
  have harg : (Fin.cons y.s1 Fin.elim0 : Fin 1 → PVTerm n) = ![y.s1] := by
    funext j; fin_cases j; rfl
  rw [harg] at h1
  have hp1 : PVProves Γ
      (.app (.proj 0) (Fin.cons y (Fin.cons (.app .div2 (Fin.cons y Fin.elim0)) Fin.elim0)), y) :=
    PVProves.defProj 0 _
  have hp2 : PVProves Γ (.app (.proj 0) (Fin.cons y.s1 Fin.elim0), y.s1) :=
    PVProves.defProj 0 _
  have hmin : PVProves Γ
      (.min (.app (.proj 0) (Fin.cons y (Fin.cons (.app .div2 (Fin.cons y Fin.elim0)) Fin.elim0)))
            (.app (.proj 0) (Fin.cons y.s1 Fin.elim0)),
        .min y y.s1) :=
    PVProves.cong .minOp (fun j => by
      fin_cases j
      · exact hp1
      · exact hp2)
  exact h1.trans (hmin.trans (PVProves.minS1 y))

private theorem congS0 {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} {a b : PVTerm n}
    (h : PVProves Γ (a, b)) : PVProves Γ (.s0 a, .s0 b) :=
  PVProves.cong .s0 (as := ![a]) (bs := ![b]) fun j => by fin_cases j; exact h

/-- Helper PV derivation by induction on notation: `PV ⊢ cond x 0 (s0 x) = s0 x`. -/
private theorem cond_zero_s0_var :
    PVProves (n := 1) [] (.cond (.var 0) .zero (.s0 (.var 0)), .s0 (.var 0)) := by
  have h := PVProves.irn (n := 0) (Γ := [])
    (s := .cond (.var 0) .zero (.s0 (.var 0))) (t := .s0 (.var 0))
    (by
      simp only [PVTerm.subst0, PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0,
        PVTerm.subst_var_apply, Fin.cons_zero]
      exact (PVProves.condZero .zero (.s0 .zero)).trans PVProves.s0Zero.symm)
    (by
      let ctx : List (PVTerm 1 × PVTerm 1) := [(.cond (.var 0) .zero (.s0 (.var 0)), .s0 (.var 0))]
      have harg_s : (PVTerm.cond (.var (0 : Fin 1)) .zero (.s0 (.var 0))).subst
          (Fin.cons (.s0 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
          .cond (.s0 (.var (0 : Fin 1))) .zero (.s0 (.s0 (.var 0))) := by
        simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
      have harg_t : (PVTerm.s0 (.var (0 : Fin 1))).subst
          (Fin.cons (.s0 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
          .s0 (.s0 (.var (0 : Fin 1))) := by
        simp [PVTerm.subst_s0]
      rw [harg_s, harg_t]
      have h1 : PVProves ctx
          (.cond (.s0 (.var 0)) .zero (.s0 (.s0 (.var 0))),
            .cond (.var 0) .zero (.s0 (.s0 (.var 0)))) :=
        PVProves.condS0 (.var 0) .zero (.s0 (.s0 (.var 0)))
      have hih : PVProves ctx (.cond (.var 0) .zero (.s0 (.var 0)), .s0 (.var 0)) :=
        PVProves.hyp (List.mem_cons_self ..)
      have hs0_ih : PVProves ctx
          (.s0 (.cond (.var 0) .zero (.s0 (.var 0))), .s0 (.s0 (.var 0))) :=
        congS0 hih
      have hcomm : PVProves (n := 2) []
          (.cond (.var 0) .zero (.s0 (.var 1)),
            .s0 (.cond (.var 0) .zero (.var 1))) := by
        have hi := PVProves.irn (n := 1) (Γ := [])
          (s := .cond (.var 0) .zero (.s0 (.var 1)))
          (t := .s0 (.cond (.var 0) .zero (.var 1)))
          (by
            have h0s : (PVTerm.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1))).subst0 .zero =
                .cond .zero .zero (.s0 (.var (0 : Fin 1))) := by
              simp [PVTerm.subst0, PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
            have h0t : (PVTerm.s0 (.cond (.var (0 : Fin 2)) .zero (.var 1))).subst0 .zero =
                .s0 (.cond .zero .zero (.var (0 : Fin 1))) := by
              simp [PVTerm.subst0, PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
            rw [h0s, h0t]
            have hL : PVProves [] (.cond .zero .zero (.s0 (.var (0 : Fin 1))), .zero) :=
              PVProves.condZero _ _
            have hR : PVProves [] (.s0 (.cond .zero .zero (.var (0 : Fin 1))), .zero) :=
              (congS0 (PVProves.condZero _ _)).trans PVProves.s0Zero
            exact hL.trans hR.symm)
          (by
            have hes : (PVTerm.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1))).subst
                (Fin.cons (.s0 (.var 0)) (fun i : Fin 1 => .var i.succ)) =
                .cond (.s0 (.var (0 : Fin 2))) .zero (.s0 (.var 1)) := by
              simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
            have het : (PVTerm.s0 (.cond (.var (0 : Fin 2)) .zero (.var 1))).subst
                (Fin.cons (.s0 (.var 0)) (fun i : Fin 1 => .var i.succ)) =
                .s0 (.cond (.s0 (.var (0 : Fin 2))) .zero (.var 1)) := by
              simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
            rw [hes, het]
            have hih2 := PVProves.hyp (Γ := [(.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1)),
              .s0 (.cond (.var 0) .zero (.var 1)))]) (List.mem_cons_self ..)
            have hL := PVProves.condS0 (Γ := [(.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1)),
              .s0 (.cond (.var 0) .zero (.var 1)))]) (.var 0) .zero (.s0 (.var 1))
            have hR := congS0 (Γ := [(.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1)),
              .s0 (.cond (.var 0) .zero (.var 1)))])
              (PVProves.condS0 (.var 0) .zero (.var 1))
            exact (hL.trans hih2).trans hR.symm)
          (by
            have hos : (PVTerm.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1))).subst
                (Fin.cons (.s1 (.var 0)) (fun i : Fin 1 => .var i.succ)) =
                .cond (.s1 (.var (0 : Fin 2))) .zero (.s0 (.var 1)) := by
              simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
            have hot : (PVTerm.s0 (.cond (.var (0 : Fin 2)) .zero (.var 1))).subst
                (Fin.cons (.s1 (.var 0)) (fun i : Fin 1 => .var i.succ)) =
                .s0 (.cond (.s1 (.var (0 : Fin 2))) .zero (.var 1)) := by
              simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
            rw [hos, hot]
            have hL := PVProves.condS1 (Γ := [(.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1)),
              .s0 (.cond (.var 0) .zero (.var 1)))]) (.var 0) .zero (.s0 (.var 1))
            have hR := congS0 (Γ := [(.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1)),
              .s0 (.cond (.var 0) .zero (.var 1)))])
              (PVProves.condS1 (.var 0) .zero (.var 1))
            exact hL.trans hR.symm)
        simpa using hi
      have hcomm_inst := PVProves.subst (Δ := ctx) ![.var (0 : Fin 1), .s0 (.var 0)] hcomm
        (fun _ hmem => (List.not_mem_nil hmem).elim)
      have hc1 : (PVTerm.cond (.var (0 : Fin 2)) .zero (.s0 (.var 1))).subst
          ![.var (0 : Fin 1), .s0 (.var 0)] =
          .cond (.var (0 : Fin 1)) .zero (.s0 (.s0 (.var 0))) := by
        simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
      have hc2 : (PVTerm.s0 (.cond (.var (0 : Fin 2)) .zero (.var 1))).subst
          ![.var (0 : Fin 1), .s0 (.var 0)] =
          .s0 (.cond (.var (0 : Fin 1)) .zero (.s0 (.var 0))) := by
        simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
      rw [hc1, hc2] at hcomm_inst
      exact (h1.trans hcomm_inst).trans hs0_ih)
    (by
      have hos : (PVTerm.cond (.var (0 : Fin 1)) .zero (.s0 (.var 0))).subst
          (Fin.cons (.s1 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
          .cond (.s1 (.var (0 : Fin 1))) .zero (.s0 (.s1 (.var 0))) := by
        simp [PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_s0]
      have hot : (PVTerm.s0 (.var (0 : Fin 1))).subst
          (Fin.cons (.s1 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
          .s0 (.s1 (.var (0 : Fin 1))) := by
        simp [PVTerm.subst_s0]
      rw [hos, hot]
      exact PVProves.condS1 (.var 0) .zero (.s0 (.s1 (.var 0))))
  simpa using h

/-- `PV ⊢ div2 (2 * y) = y`, derived using induction on binary notation. -/
theorem div2_s0 {n : ℕ} {Γ : List (PVTerm n × PVTerm n)} (y : PVTerm n) :
    PVProves Γ (.div2 (.s0 y), y) := by
  have h1 := PVProves.defLrnEven (Γ := Γ) .zero (.proj 0) (.proj 0) (.proj 0) y Fin.elim0
  have harg : (Fin.cons y.s0 Fin.elim0 : Fin 1 → PVTerm n) = ![y.s0] := by
    funext j; fin_cases j; rfl
  rw [harg] at h1
  have hp1 : PVProves Γ
      (.app (.proj 0) (Fin.cons y (Fin.cons (.app .div2 (Fin.cons y Fin.elim0)) Fin.elim0)), y) :=
    PVProves.defProj 0 _
  have hp2 : PVProves Γ (.app (.proj 0) (Fin.cons y.s0 Fin.elim0), y.s0) :=
    PVProves.defProj 0 _
  have hmin : PVProves Γ
      (.min (.app (.proj 0) (Fin.cons y (Fin.cons (.app .div2 (Fin.cons y Fin.elim0)) Fin.elim0)))
            (.app (.proj 0) (Fin.cons y.s0 Fin.elim0)), y) :=
    (PVProves.cong .minOp (fun j => by
      fin_cases j
      · exact hp1
      · exact hp2)).trans (PVProves.minS0 y)
  have hcond : PVProves Γ
      (.cond y (.app .zero Fin.elim0)
        (.min (.app (.proj 0) (Fin.cons y (Fin.cons (.app .div2 (Fin.cons y Fin.elim0)) Fin.elim0)))
              (.app (.proj 0) (Fin.cons y.s0 Fin.elim0))),
        .cond y .zero y) :=
    PVProves.cong .cond (fun j => by
      fin_cases j
      · exact PVProves.refl y
      · exact PVProves.defZero Fin.elim0
      · exact hmin)
  have hcond_self : PVProves (n := 1) [] (.cond (.var 0) .zero (.var 0), .var 0) := by
    have hi := PVProves.irn (n := 0) (Γ := [])
      (s := .cond (.var 0) .zero (.var 0)) (t := .var 0)
      (by
        simp only [PVTerm.subst0, PVTerm.subst_cond, PVTerm.subst_zero, PVTerm.subst_var_apply,
          Fin.cons_zero]
        exact PVProves.condZero _ _)
      (by
        have hes : (PVTerm.cond (.var (0 : Fin 1)) .zero (.var 0)).subst
            (Fin.cons (.s0 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
            .cond (.s0 (.var (0 : Fin 1))) .zero (.s0 (.var 0)) := by
          simp [PVTerm.subst_cond, PVTerm.subst_zero]
        have het : (PVTerm.var (0 : Fin 1)).subst
            (Fin.cons (.s0 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
            .s0 (.var (0 : Fin 1)) := rfl
        rw [hes, het]
        exact (PVProves.condS0 (.var 0) .zero (.s0 (.var 0))).trans
          (cond_zero_s0_var.weak fun _ hmem => (List.not_mem_nil hmem).elim))
      (by
        have hos : (PVTerm.cond (.var (0 : Fin 1)) .zero (.var 0)).subst
            (Fin.cons (.s1 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
            .cond (.s1 (.var (0 : Fin 1))) .zero (.s1 (.var 0)) := by
          simp [PVTerm.subst_cond, PVTerm.subst_zero]
        have hot : (PVTerm.var (0 : Fin 1)).subst
            (Fin.cons (.s1 (.var 0)) (fun i : Fin 0 => .var i.succ)) =
            .s1 (.var (0 : Fin 1)) := rfl
        rw [hos, hot]
        exact PVProves.condS1 (.var 0) .zero (.s1 (.var 0)))
    simpa using hi
  have hinst := PVProves.subst (Δ := Γ) ![y] hcond_self
    (fun _ hmem => (List.not_mem_nil hmem).elim)
  have hs_eq : (PVTerm.cond (.var (0 : Fin 1)) .zero (.var 0)).subst ![y] = .cond y .zero y := by
    simp [PVTerm.subst_cond, PVTerm.subst_zero]
  rw [hs_eq] at hinst
  exact (h1.trans hcond).trans hinst

end PVProves

end Cslib.Logic.BoundedArithmetic
