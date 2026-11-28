module

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Cslib.Computability.Circuit.Composition
import Cslib.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Log

/-!
# Algebraic Circuits over Ordered Rings

This module develops the foundational model of algebraic circuits over rings equipped with a
comparison relation `<`, following the Blum–Cucker–Shub–Smale and Cucker–Meer tradition of
real and algebraic circuit complexity. Circuits operate over a ring carrier `R` using constant
gates, unbounded- or bounded-fan-in addition and multiplication gates of positive arity, and
binary `<`-comparison gates returning `1` or `0`.

## Main definitions

* `CslibFrontier.Computability.Circuit.OrderedRing.orderSign`:
  the `{0, 1}`-valued strict-positivity indicator `x ↦ if 0 < x then 1 else 0` induced by `<` on
  `R`.
* `CslibFrontier.Computability.Circuit.OrderedRing.AlgOp`,
  `CslibFrontier.Computability.Circuit.OrderedRing.algSignature`,
  `CslibFrontier.Computability.Circuit.OrderedRing.algInterpretation`:
  the algebraic gate signature and its evaluation semantics on `[CommSemiring R] [LT R]`.
* `CslibFrontier.Computability.Circuit.OrderedRing.IsSimpleDAG`:
  wire-injectivity predicate forbidding parallel edges between the same pair of gates.
* `CslibFrontier.Computability.Circuit.OrderedRing.IsPath`,
  `CslibFrontier.Computability.Circuit.OrderedRing.IsBalancedDAG`:
  directed input-to-gate paths in a straight-line circuit program and path-length uniformity
  (balanced DAGs).
* `CslibFrontier.Computability.Circuit.OrderedRing.DecidesSlice`,
  `CslibFrontier.Computability.Circuit.OrderedRing.DepthClass`,
  `CslibFrontier.Computability.Circuit.OrderedRing.AC`,
  `CslibFrontier.Computability.Circuit.OrderedRing.NC`:
  nonuniform algebraic circuit complexity classes `AC^i_R` (unbounded fan-in) and `NC^i_R`
  (fan-in at most `2`) of polynomial size and depth `O((log_2 n)^i)`.

## Main results

* `CslibFrontier.Computability.Circuit.OrderedRing.lt_iff_orderSign_sub_eq_one`:
  in a nontrivial ring with translation-invariant `<`, `a < b` holds if and only if
  `orderSign R (b - a) = 1`.
* `CslibFrontier.Computability.Circuit.OrderedRing.exists_simple_balanced_circuit`:
  simultaneous wire-deduplication and path-balancing transforming any algebraic circuit into an
  evaluation-equivalent circuit satisfying both `IsSimpleDAG` and `IsBalancedDAG` with depth at
  most `2 * depth`, polynomial size overhead, and preserving `FanInAtMost r`.
* `CslibFrontier.Computability.Circuit.OrderedRing.NC_subset_AC`,
  `CslibFrontier.Computability.Circuit.OrderedRing.AC_mono`,
  `CslibFrontier.Computability.Circuit.OrderedRing.NC_mono`:
  hierarchy inclusions `NC^i_R ⊆ AC^i_R` and exponent monotonicity.
-/

public section

namespace CslibFrontier.Computability.Circuit.OrderedRing

open Cslib Cslib.Circuits

universe u

section OrderSign

variable (R : Type u)

/-- Strict-positivity indicator `sign_{(R, <)}(x)` returning `1` when `0 < x` and `0` otherwise. -/
noncomputable def orderSign [Zero R] [One R] [LT R] (x : R) : R :=
  @ite R (0 < x) (Classical.propDecidable (0 < x)) 1 0

variable {R}

/-- `orderSign` evaluates to `1` on strictly positive elements. -/
theorem orderSign_of_pos [Zero R] [One R] [LT R] {x : R} (hx : 0 < x) :
    orderSign R x = 1 := by
  simp only [orderSign, hx, ↓reduceIte]

/-- `orderSign` evaluates to `0` when `¬ (0 < x)`. -/
theorem orderSign_of_not_pos [Zero R] [One R] [LT R] {x : R} (hx : ¬ 0 < x) :
    orderSign R x = 0 := by
  simp only [orderSign, hx, ↓reduceIte]

/-- `orderSign R 0 = 0` for any irreflexive order `<` on `R`. -/
@[simp]
theorem orderSign_zero [Zero R] [One R] [Preorder R] : orderSign R (0 : R) = 0 :=
  orderSign_of_not_pos (lt_irrefl 0)

/-- Every value of `orderSign` is either `0` or `1`. -/
theorem orderSign_eq_zero_or_one [Zero R] [One R] [LT R] (x : R) :
    orderSign R x = 0 ∨ orderSign R x = 1 := by
  by_cases hx : 0 < x
  · exact Or.inr (orderSign_of_pos hx)
  · exact Or.inl (orderSign_of_not_pos hx)

/-- Over a nontrivial ring with translation-invariant `<`, `a < b` iff
`orderSign R (b - a) = 1`. -/
theorem lt_iff_orderSign_sub_eq_one [Ring R] [Nontrivial R] [PartialOrder R]
    [IsOrderedAddMonoid R] (a b : R) :
    a < b ↔ orderSign R (b - a) = 1 := by
  constructor
  · intro hab
    exact orderSign_of_pos (sub_pos.mpr hab)
  · intro h
    by_contra hnot
    have h0 : orderSign R (b - a) = 0 :=
      orderSign_of_not_pos (fun hpos => hnot (sub_pos.mp hpos))
    exact zero_ne_one (h0.symm.trans h)

end OrderSign

section Gates

/-- Gate operations of an algebraic circuit over `(R, <)`: ring constants of arity `0`,
addition and multiplication gates of positive arity `m + 1`, and binary `<` comparison gates. -/
inductive AlgOp (R : Type u) : Type u where
  /-- Constant gate outputting `c : R` (indegree `0`). -/
  | const (c : R) : AlgOp R
  /-- Addition gate of indegree `m + 1 ≥ 1`. -/
  | add (m : ℕ) : AlgOp R
  /-- Multiplication gate of indegree `m + 1 ≥ 1`. -/
  | mul (m : ℕ) : AlgOp R
  /-- Strict order comparison gate `<` of indegree `2`. -/
  | lt : AlgOp R

/-- Arity of an algebraic circuit operation over `R`. -/
abbrev AlgOp.arity {R : Type u} : AlgOp R → ℕ
  | .const _ => 0
  | .add m => m + 1
  | .mul m => m + 1
  | .lt => 2

theorem AlgOp.arity_const {R : Type u} (c : R) : (AlgOp.const c).arity = 0 := rfl

theorem AlgOp.arity_add {R : Type u} (m : ℕ) : (AlgOp.add m : AlgOp R).arity = m + 1 := rfl

theorem AlgOp.arity_mul {R : Type u} (m : ℕ) : (AlgOp.mul m : AlgOp R).arity = m + 1 := rfl

theorem AlgOp.arity_lt {R : Type u} : (AlgOp.lt : AlgOp R).arity = 2 := rfl

/-- The `Cslib.Circuits.Signature` of algebraic circuits over `R`. -/
abbrev algSignature (R : Type u) : Signature.{u} where
  Op := AlgOp R
  Arity := AlgOp.arity

/-- Evaluation semantics of `algSignature R` over `[CommSemiring R] [LT R]`. -/
noncomputable def algInterpretation (R : Type u) [CommSemiring R] [LT R] :
    Interpretation (algSignature R) R
  | .const c, _ => c
  | .add _, args => ∑ i, args i
  | .mul _, args => ∏ i, args i
  | .lt, args => @ite R (args 0 < args 1) (Classical.propDecidable (args 0 < args 1)) 1 0

@[simp]
theorem algInterpretation_const {R : Type u} [CommSemiring R] [LT R] (c : R)
    (args : Fin 0 → R) :
    algInterpretation R (.const c) args = c := by
  simp [algInterpretation]

@[simp]
theorem algInterpretation_add {R : Type u} [CommSemiring R] [LT R] (m : ℕ)
    (args : Fin (m + 1) → R) :
    algInterpretation R (.add m) args = ∑ i, args i := by
  simp [algInterpretation]

@[simp]
theorem algInterpretation_mul {R : Type u} [CommSemiring R] [LT R] (m : ℕ)
    (args : Fin (m + 1) → R) :
    algInterpretation R (.mul m) args = ∏ i, args i := by
  simp [algInterpretation]

theorem algInterpretation_lt {R : Type u} [CommSemiring R] [LT R] (args : Fin 2 → R) :
    algInterpretation R .lt args =
      @ite R (args 0 < args 1) (Classical.propDecidable (args 0 < args 1)) 1 0 := by
  unfold algInterpretation
  rfl

/-- Unary addition gate `add 0` acts as the identity on its single input wire. -/
theorem algInterpretation_unary_add {R : Type u} [CommSemiring R] [LT R] (args : Fin 1 → R) :
    algInterpretation R (.add 0) args = args 0 := by
  simp

end Gates

section DAGStructure

/-- A circuit program is a simple DAG if no gate reads the same predecessor wire more than once. -/
def ProgramIsSimpleDAG {σ : Signature.{u}} {n g : ℕ} (p : Program σ n g) : Prop :=
  ∀ k : Fin g, Function.Injective (p.lines k).wires

/-- An algebraic or Boolean circuit is a simple DAG if its underlying program has no parallel
wires into the same gate. -/
def IsSimpleDAG {σ : Signature.{u}} {n m : ℕ} (c : Circuit σ n m) : Prop :=
  ProgramIsSimpleDAG c.program

/-- Characterize `IsSimpleDAG` in terms of wire injectivity at every gate. -/
theorem isSimpleDAG_iff {σ : Signature.{u}} {n m : ℕ} {c : Circuit σ n m} :
    IsSimpleDAG c ↔ ∀ k : Fin c.size, Function.Injective (c.program.lines k).wires := by
  rfl

/-- Directed paths of length `len` between wires in a straight-line program `p`. -/
inductive IsPath {σ : Signature.{u}} {n g : ℕ} (p : Program σ n g) :
    Wire n g → Wire n g → ℕ → Prop where
  /-- Zero-edge path from any wire to itself. -/
  | refl (w : Wire n g) : IsPath p w w 0
  /-- Extend a path to argument `a` of gate `k` by one directed edge into `.gate k`. -/
  | step {w₁ : Wire n g} {k : Fin g} {len : ℕ} (a : Fin (σ.Arity (p.lines k).op))
      (h : IsPath p w₁ ((p.lines k).wires a) len) :
      IsPath p w₁ (.gate k) (len + 1)

/-- A program is a balanced DAG if for every gate `k`, all directed paths from input wires to
`k` have the same length. -/
def ProgramIsBalancedDAG {σ : Signature.{u}} {n g : ℕ} (p : Program σ n g) : Prop :=
  ∀ (k : Fin g) (i₁ i₂ : Fin n) (ℓ₁ ℓ₂ : ℕ),
    IsPath p (.input i₁) (.gate k) ℓ₁ →
    IsPath p (.input i₂) (.gate k) ℓ₂ → ℓ₁ = ℓ₂

/-- A circuit is a balanced DAG if its underlying straight-line program is path-balanced. -/
def IsBalancedDAG {σ : Signature.{u}} {n m : ℕ} (c : Circuit σ n m) : Prop :=
  ProgramIsBalancedDAG c.program

/-- Uniform-predecessor-depth predicate: every argument wire of gate `k` sits strictly one depth
level below `p.depths k`. -/
def ProgramHasUniformDepths {σ : Signature.{u}} {n g : ℕ} (p : Program σ n g) : Prop :=
  ∀ (k : Fin g) (a : Fin (σ.Arity (p.lines k).op)),
    p.wireDepths ((p.lines k).wires a) + 1 = p.depths k

/-- Unfolding lemma for `ProgramHasUniformDepths`. -/
theorem programHasUniformDepths_iff {σ : Signature.{u}} {n g : ℕ} {p : Program σ n g} :
    ProgramHasUniformDepths p ↔
      ∀ (k : Fin g) (a : Fin (σ.Arity (p.lines k).op)),
        p.wireDepths ((p.lines k).wires a) + 1 = p.depths k := by
  rfl

/-- If every argument wire of every gate sits strictly one depth level below that gate, every
directed path from an input wire to `w` has length equal to `p.wireDepths w`. -/
theorem IsPath.len_eq_wireDepths_of_uniform {σ : Signature.{u}} {n g : ℕ} {p : Program σ n g}
    (hunif : ProgramHasUniformDepths p)
    {i : Fin n} {w : Wire n g} {ℓ : ℕ} (hp : IsPath p (.input i) w ℓ) :
    ℓ = p.wireDepths w := by
  induction hp with
  | refl => simp
  | @step k len a _ ih =>
    rw [ih, Program.wireDepths_gateWire, hunif k a]

/-- Uniform predecessor depth implies `ProgramIsBalancedDAG`. -/
theorem programIsBalancedDAG_of_uniform {σ : Signature.{u}} {n g : ℕ} {p : Program σ n g}
    (hunif : ProgramHasUniformDepths p) :
    ProgramIsBalancedDAG p := by
  intro k i₁ i₂ ℓ₁ ℓ₂ h₁ h₂
  rw [h₁.len_eq_wireDepths_of_uniform hunif, h₂.len_eq_wireDepths_of_uniform hunif]

end DAGStructure

section PaddingAndBalancing

private def wireEquivSum (n g : ℕ) : Wire n g ≃ Fin n ⊕ Fin g where
  toFun
    | .input i => .inl i
    | .gate j => .inr j
  invFun
    | .inl i => .input i
    | .inr j => .gate j
  left_inv w := by cases w <;> rfl
  right_inv s := by cases s <;> rfl

private theorem program_depth_le_size {σ : Signature.{u}} {n g : ℕ} (p : Program σ n g) :
    p.depth ≤ g := by
  induction p with
  | empty => simp
  | @gate g q line ih =>
    rw [Program.depth_gate]
    refine max_le (ih.trans (Nat.le_succ g)) ?_
    refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
    exact (q.wireDepths_le_depth _).trans ih

private theorem wire_renaming_castSucc_inj {n g : ℕ} :
    Function.Injective (Wire.Renaming.castSucc : Wire n g → Wire n (g + 1)) := by
  intro a b h
  cases a with
  | input i =>
    cases b with
    | input j => exact congrArg Wire.input (Wire.input.inj h)
    | gate j => cases h
  | gate i =>
    cases b with
    | input j => cases h
    | gate j =>
      change Wire.gate i.castSucc = Wire.gate j.castSucc at h
      exact congrArg Wire.gate (Fin.castSucc_inj.mp (Wire.gate.inj h))

private theorem programIsSimpleDAG_gate {σ : Signature.{u}} {n g : ℕ}
    {p : Program σ n g} {line : Line σ n g}
    (hp : ProgramIsSimpleDAG p) (hl : Function.Injective line.wires) :
    ProgramIsSimpleDAG (p.gate line) := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [Program.lines_gate_last]
    intro a b hab
    exact hl (wire_renaming_castSucc_inj hab)
  | cast k =>
    rw [Program.lines_gate_castSucc]
    intro a b hab
    exact hp k (wire_renaming_castSucc_inj hab)

private theorem wire_renaming_castSucc_eq {n g : ℕ} (u : Wire n g) :
    (Wire.Renaming.castSucc : Wire n g → Wire n (g + 1)) u = u.castSucc := by
  cases u <;> rfl

private theorem programHasUniformDepths_gate {σ : Signature.{u}} {n g : ℕ}
    {p : Program σ n g} {line : Line σ n g}
    (hp : ProgramHasUniformDepths p)
    (hl : ∀ a : Fin (σ.Arity line.op),
      p.wireDepths (line.wires a) + 1 = Line.depth line p.wireDepths) :
    ProgramHasUniformDepths (p.gate line) := by
  intro k
  induction k using Fin.lastCases with
  | last =>
    rw [Program.lines_gate_last, Program.depths_gate_last]
    dsimp only [Line.mapWires_op]
    intro a
    rw [Line.mapWires_wires, wire_renaming_castSucc_eq, Program.wireDepths_gate_castSucc]
    exact hl a
  | cast k =>
    rw [Program.lines_gate_castSucc, Program.depths_gate_castSucc]
    dsimp only [Line.mapWires_op]
    intro a
    rw [Line.mapWires_wires, wire_renaming_castSucc_eq, Program.wireDepths_gate_castSucc]
    exact hp k a

/-- Append a chain of `t` unary identity (`add 0`) gates starting at wire `w`. -/
private def appendUnaryChain {R : Type u} {n : ℕ} :
    ∀ (t : ℕ) {g : ℕ}, Program (algSignature R) n g → Wire n g →
      Program (algSignature R) n (g + t) × Wire n (g + t)
  | 0, _, p, w => (p, w)
  | t + 1, g, p, w =>
    let step := appendUnaryChain t p w
    (step.1.gate ⟨AlgOp.add 0, fun _ => step.2⟩, .gate (Fin.last (g + t)))

private theorem trace_appendUnaryChain_castAdd {R : Type u} [CommSemiring R] [LT R] {n : ℕ} :
    ∀ (t : ℕ) {g : ℕ} (p : Program (algSignature R) n g) (w : Wire n g)
      (x : Fin n → R) (u : Wire n g),
      (appendUnaryChain t p w).1.trace (algInterpretation R) x (u.castAdd t) =
        p.trace (algInterpretation R) x u
  | 0, _, _, _, _, u => by cases u <;> rfl
  | t + 1, _, p, w, x, u => by
    have ih := trace_appendUnaryChain_castAdd t p w x u
    cases u with
    | input _ => rfl
    | gate j =>
      have hcast : (Wire.gate j : Wire n _).castAdd (t + 1) =
          ((Wire.gate j : Wire n _).castAdd t).castSucc := rfl
      rw [hcast, appendUnaryChain, Program.trace_gate_castSucc]
      exact ih

private theorem trace_appendUnaryChain_out {R : Type u} [CommSemiring R] [LT R] {n : ℕ} :
    ∀ (t : ℕ) {g : ℕ} (p : Program (algSignature R) n g) (w : Wire n g) (x : Fin n → R),
      (appendUnaryChain t p w).1.trace (algInterpretation R) x (appendUnaryChain t p w).2 =
        p.trace (algInterpretation R) x w
  | 0, _, _, _, _ => rfl
  | t + 1, _, p, w, x => by
    dsimp only [appendUnaryChain]
    rw [Program.trace_gate_last, algInterpretation_unary_add]
    exact trace_appendUnaryChain_out t p w x

private theorem wireDepths_appendUnaryChain_castAdd {R : Type u} {n : ℕ} :
    ∀ (t : ℕ) {g : ℕ} (p : Program (algSignature R) n g) (w : Wire n g) (u : Wire n g),
      (appendUnaryChain t p w).1.wireDepths (u.castAdd t) = p.wireDepths u
  | 0, _, _, _, u => by cases u <;> rfl
  | t + 1, _, p, w, u => by
    have ih := wireDepths_appendUnaryChain_castAdd t p w u
    cases u with
    | input _ => rfl
    | gate j =>
      have hcast : (Wire.gate j : Wire n _).castAdd (t + 1) =
          ((Wire.gate j : Wire n _).castAdd t).castSucc := rfl
      rw [hcast, appendUnaryChain, Program.wireDepths_gate_castSucc]
      exact ih

private theorem line_depth_unary_add {R : Type u} {n g : ℕ}
    (p : Program (algSignature R) n g) (w : Wire n g) :
    Line.depth (σ := algSignature R) ⟨AlgOp.add 0, fun _ => w⟩ p.wireDepths =
      p.wireDepths w + 1 := by
  set L : Line (algSignature R) n g := ⟨AlgOp.add 0, fun _ => w⟩
  apply le_antisymm
  · exact (Line.depth_le_add_one_iff L p.wireDepths).mpr fun _ => le_rfl
  · have hp : 0 < L.depth p.wireDepths := Line.depth_pos L p.wireDepths
    have h0 : p.wireDepths w ≤ L.depth p.wireDepths - 1 :=
      (Line.depth_le_add_one_iff L p.wireDepths (d := L.depth p.wireDepths - 1)).mp (by omega) 0
    omega

private theorem wireDepths_appendUnaryChain_out {R : Type u} {n : ℕ} :
    ∀ (t : ℕ) {g : ℕ} (p : Program (algSignature R) n g) (w : Wire n g),
      (appendUnaryChain t p w).1.wireDepths (appendUnaryChain t p w).2 = p.wireDepths w + t
  | 0, _, _, _ => by simp [appendUnaryChain]
  | t + 1, _, p, w => by
    dsimp only [appendUnaryChain]
    rw [Program.wireDepths_gateWire, Program.depths_gate_last, line_depth_unary_add,
      wireDepths_appendUnaryChain_out t p w]
    omega

private theorem isSimpleDAG_appendUnaryChain {R : Type u} {n : ℕ} :
    ∀ (t : ℕ) {g : ℕ} {p : Program (algSignature R) n g} (_hp : ProgramIsSimpleDAG p)
      (w : Wire n g), ProgramIsSimpleDAG (appendUnaryChain t p w).1
  | 0, _, _, hp, _ => hp
  | t + 1, _, _, hp, w =>
    programIsSimpleDAG_gate (isSimpleDAG_appendUnaryChain t hp w)
      (fun (a b : Fin 1) _ => Subsingleton.elim a b)

private theorem uniformDepths_appendUnaryChain {R : Type u} {n : ℕ} :
    ∀ (t : ℕ) {g : ℕ} {p : Program (algSignature R) n g} (_hp : ProgramHasUniformDepths p)
      (w : Wire n g), ProgramHasUniformDepths (appendUnaryChain t p w).1
  | 0, _, _, hp, _ => hp
  | t + 1, _, _, hp, w =>
    programHasUniformDepths_gate (uniformDepths_appendUnaryChain t hp w)
      (fun _ => (line_depth_unary_add _ _).symm)

private theorem fanInAtMost_appendUnaryChain {R : Type u} {n : ℕ} :
    ∀ (t : ℕ) {g r : ℕ} {p : Program (algSignature R) n g} (_hr : 1 ≤ r) (_hp : p.FanInAtMost r)
      (w : Wire n g), (appendUnaryChain t p w).1.FanInAtMost r
  | 0, _, _, _, _, hp, _ => hp
  | t + 1, _, _, _, hr, hp, w =>
    ⟨fanInAtMost_appendUnaryChain t hr hp w, hr⟩

/-- State bundle for iteratively appending unary chains over a tuple of wires, carrying a wire
embedding from the base program `p₀`. -/
private structure ChainAcc (R : Type u) (n g₀ : ℕ) (m : ℕ) where
  g : ℕ
  prog : Program (algSignature R) n g
  embed : Wire n g₀ → Wire n g
  outs : Fin m → Fin g

private def buildChains {R : Type u} {n g₀ : ℕ} (p₀ : Program (algSignature R) n g₀) :
    ∀ {m : ℕ}, (Fin m → Wire n g₀) → (Fin m → ℕ) → ChainAcc R n g₀ m
  | 0, _, _ => ⟨g₀, p₀, id, Fin.elim0⟩
  | m + 1, ws, ts =>
    let prev := buildChains p₀ (fun i => ws i.castSucc) (fun i => ts i.castSucc)
    let len := ts (Fin.last m)
    let ch := appendUnaryChain len prev.prog (prev.embed (ws (Fin.last m)))
    let pNext := ch.1.gate ⟨AlgOp.add 0, fun _ => ch.2⟩
    { g := prev.g + len + 1
      prog := pNext
      embed := fun u => ((prev.embed u).castAdd len).castSucc
      outs := Fin.snoc (fun i => ((prev.outs i).castAdd len).castSucc)
        (Fin.last (prev.g + len)) }

private theorem buildChains_outs_strictMono {R : Type u} {n g₀ : ℕ}
    (p₀ : Program (algSignature R) n g₀) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ),
      StrictMono (buildChains p₀ ws ts).outs
  | 0, _, _ => fun i => i.elim0
  | m + 1, ws, ts => by
    intro i j hij
    dsimp only [buildChains]
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast i =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Fin.castSucc_lt_last _
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_gt (Fin.castSucc_lt_last j))
      | cast i =>
        have hij' : i < j := Fin.castSucc_lt_castSucc_iff.mp hij
        simp only [Fin.snoc_castSucc]
        exact Fin.lt_def.mpr (Fin.lt_def.mp (buildChains_outs_strictMono p₀ _ _ hij'))

private theorem buildChains_trace_embed {R : Type u} [CommSemiring R] [LT R] {n g₀ : ℕ}
    (p₀ : Program (algSignature R) n g₀) (x : Fin n → R) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ) (u : Wire n g₀),
      (buildChains p₀ ws ts).prog.trace (algInterpretation R) x
        ((buildChains p₀ ws ts).embed u) = p₀.trace (algInterpretation R) x u
  | 0, _, _, _ => rfl
  | _ + 1, ws, ts, u => by
    dsimp only [buildChains]
    rw [Program.trace_gate_castSucc, trace_appendUnaryChain_castAdd]
    exact buildChains_trace_embed p₀ x _ _ u

private theorem buildChains_trace_outs {R : Type u} [CommSemiring R] [LT R] {n g₀ : ℕ}
    (p₀ : Program (algSignature R) n g₀) (x : Fin n → R) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ) (i : Fin m),
      (buildChains p₀ ws ts).prog.trace (algInterpretation R) x
        (.gate ((buildChains p₀ ws ts).outs i)) =
        p₀.trace (algInterpretation R) x (ws i)
  | 0, _, _, i => i.elim0
  | m + 1, ws, ts, i => by
    dsimp only [buildChains]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Program.trace_gate_last, algInterpretation_unary_add,
        trace_appendUnaryChain_out]
      exact buildChains_trace_embed p₀ x _ _ (ws (Fin.last m))
    | cast i =>
      rw [Fin.snoc_castSucc]
      have hwire : (Wire.gate (((buildChains p₀ (fun k => ws k.castSucc)
          (fun k => ts k.castSucc)).outs i).castAdd (ts (Fin.last m))).castSucc : Wire n _) =
          ((Wire.gate ((buildChains p₀ (fun k => ws k.castSucc)
            (fun k => ts k.castSucc)).outs i) : Wire n _).castAdd (ts (Fin.last m))).castSucc := rfl
      rw [hwire, Program.trace_gate_castSucc, trace_appendUnaryChain_castAdd]
      exact buildChains_trace_outs p₀ x _ _ i

private theorem buildChains_wireDepths_embed {R : Type u} {n g₀ : ℕ}
    (p₀ : Program (algSignature R) n g₀) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ) (u : Wire n g₀),
      (buildChains p₀ ws ts).prog.wireDepths ((buildChains p₀ ws ts).embed u) =
        p₀.wireDepths u
  | 0, _, _, _ => rfl
  | _ + 1, ws, ts, u => by
    dsimp only [buildChains]
    rw [Program.wireDepths_gate_castSucc, wireDepths_appendUnaryChain_castAdd]
    exact buildChains_wireDepths_embed p₀ _ _ u

private theorem buildChains_wireDepths_outs {R : Type u} {n g₀ : ℕ}
    (p₀ : Program (algSignature R) n g₀) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ) (i : Fin m),
      (buildChains p₀ ws ts).prog.wireDepths (.gate ((buildChains p₀ ws ts).outs i)) =
        p₀.wireDepths (ws i) + ts i + 1
  | 0, _, _, i => i.elim0
  | m + 1, ws, ts, i => by
    dsimp only [buildChains]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Program.wireDepths_gateWire, Program.depths_gate_last,
        line_depth_unary_add, wireDepths_appendUnaryChain_out, buildChains_wireDepths_embed]
    | cast i =>
      rw [Fin.snoc_castSucc]
      have hwire : (Wire.gate (((buildChains p₀ (fun k => ws k.castSucc)
          (fun k => ts k.castSucc)).outs i).castAdd (ts (Fin.last m))).castSucc : Wire n _) =
          ((Wire.gate ((buildChains p₀ (fun k => ws k.castSucc)
            (fun k => ts k.castSucc)).outs i) : Wire n _).castAdd (ts (Fin.last m))).castSucc := rfl
      rw [hwire, Program.wireDepths_gate_castSucc, wireDepths_appendUnaryChain_castAdd]
      exact buildChains_wireDepths_outs p₀ _ _ i

private theorem buildChains_isSimpleDAG {R : Type u} {n g₀ : ℕ}
    {p₀ : Program (algSignature R) n g₀} (hp₀ : ProgramIsSimpleDAG p₀) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ),
      ProgramIsSimpleDAG (buildChains p₀ ws ts).prog
  | 0, _, _ => hp₀
  | m + 1, ws, ts =>
    programIsSimpleDAG_gate
      (isSimpleDAG_appendUnaryChain (ts (Fin.last m))
        (buildChains_isSimpleDAG hp₀ (fun i => ws i.castSucc) (fun i => ts i.castSucc)) _)
      (fun (a b : Fin 1) _ => Subsingleton.elim a b)

private theorem buildChains_uniform {R : Type u} {n g₀ : ℕ}
    {p₀ : Program (algSignature R) n g₀} (hunif : ProgramHasUniformDepths p₀) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ),
      ProgramHasUniformDepths (buildChains p₀ ws ts).prog
  | 0, _, _ => hunif
  | m + 1, ws, ts =>
    programHasUniformDepths_gate
      (uniformDepths_appendUnaryChain (ts (Fin.last m))
        (buildChains_uniform hunif (fun i => ws i.castSucc) (fun i => ts i.castSucc)) _)
      (fun _ => (line_depth_unary_add _ _).symm)

private theorem buildChains_fanIn {R : Type u} {n g₀ r : ℕ}
    {p₀ : Program (algSignature R) n g₀} (hr : 1 ≤ r) (hp₀ : p₀.FanInAtMost r) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ),
      (buildChains p₀ ws ts).prog.FanInAtMost r
  | 0, _, _ => hp₀
  | m + 1, ws, ts =>
    ⟨fanInAtMost_appendUnaryChain (ts (Fin.last m)) hr
      (buildChains_fanIn hr hp₀ (fun i => ws i.castSucc) (fun i => ts i.castSucc)) _, hr⟩

private theorem buildChains_size {R : Type u} {n g₀ : ℕ}
    (p₀ : Program (algSignature R) n g₀) :
    ∀ {m : ℕ} (ws : Fin m → Wire n g₀) (ts : Fin m → ℕ),
      (buildChains p₀ ws ts).g = g₀ + ∑ i : Fin m, (ts i + 1)
  | 0, _, _ => by simp [buildChains]
  | m + 1, ws, ts => by
    dsimp only [buildChains]
    rw [Fin.sum_univ_castSucc]
    have ih := buildChains_size p₀ (fun i => ws i.castSucc) (fun i => ts i.castSucc)
    omega

/-- State produced by simultaneous wire-deduplication and path-balancing of a program. -/
private structure BalanceState (R : Type u) (n g : ℕ) where
  size : ℕ
  prog : Program (algSignature R) n size
  ren : Wire n g → Wire n size

private def balanceProgram {R : Type u} {n g : ℕ} :
    Program (algSignature R) n g → BalanceState R n g
  | .empty => ⟨0, .empty, id⟩
  | .gate p line =>
    let prev := balanceProgram p
    let ar := (algSignature R).Arity line.op
    let baseWires : Fin ar → Wire n prev.size := fun a => prev.ren (line.wires a)
    let targetPrevDepth : ℕ :=
      Fin.foldl ar (fun acc a => max acc (prev.prog.wireDepths (baseWires a))) 0
    let padLengths : Fin ar → ℕ := fun a =>
      targetPrevDepth - prev.prog.wireDepths (baseWires a)
    let ch := buildChains prev.prog baseWires padLengths
    let newLine : Line (algSignature R) n ch.g :=
      ⟨line.op, fun a => .gate (ch.outs a)⟩
    { size := ch.g + 1
      prog := ch.prog.gate newLine
      ren := fun w => match w with
        | .input i => .input i
        | .gate j => Fin.lastCases (.gate (Fin.last ch.g))
            (fun j' => (ch.embed (prev.ren (.gate j'))).castSucc) j }

private theorem foldl_max_mono {m : ℕ} (f : Fin m → ℕ) (init : ℕ) :
    init ≤ Fin.foldl m (fun acc i => max acc (f i)) init := by
  induction m generalizing init with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Fin.foldl_succ]
    exact le_trans (le_max_left init (f 0)) (ih (fun i => f i.succ) (max init (f 0)))

private theorem foldl_max_ge {m : ℕ} (f : Fin m → ℕ) (init : ℕ) (a : Fin m) :
    f a ≤ Fin.foldl m (fun acc i => max acc (f i)) init := by
  induction m generalizing init with
  | zero => exact a.elim0
  | succ m ih =>
    rw [Fin.foldl_succ]
    induction a using Fin.cases with
    | zero => exact le_trans (le_max_right init (f 0)) (foldl_max_mono (fun i => f i.succ) _)
    | succ a => exact ih (fun i => f i.succ) (max init (f 0)) a

private theorem foldl_max_le {m : ℕ} (f : Fin m → ℕ) (init B : ℕ) (h0 : init ≤ B)
    (hf : ∀ a, f a ≤ B) :
    Fin.foldl m (fun acc i => max acc (f i)) init ≤ B := by
  induction m generalizing init with
  | zero => exact h0
  | succ m ih =>
    rw [Fin.foldl_succ]
    exact ih (fun i => f i.succ) (max init (f 0)) (max_le h0 (hf 0)) (fun i => hf i.succ)

private theorem balanceProgram_spec {R : Type u} [CommSemiring R] [LT R] {n : ℕ} :
    ∀ {g : ℕ} (p : Program (algSignature R) n g),
      ProgramIsSimpleDAG (balanceProgram p).prog ∧
      ProgramHasUniformDepths (balanceProgram p).prog ∧
      (∀ (x : Fin n → R) (w : Wire n g),
         (balanceProgram p).prog.trace (algInterpretation R) x ((balanceProgram p).ren w) =
           p.trace (algInterpretation R) x w) ∧
      (∀ w : Wire n g,
         (balanceProgram p).prog.wireDepths ((balanceProgram p).ren w) ≤
           2 * p.wireDepths w) ∧
      (∀ r : ℕ, 1 ≤ r → p.FanInAtMost r → (balanceProgram p).prog.FanInAtMost r) ∧
      (∀ B : ℕ, p.FanInAtMost B →
         (balanceProgram p).size ≤ g * (B * (2 * p.depth + 1) + 1)) := by
  intro g p
  induction p with
  | empty =>
    refine ⟨fun k => k.elim0, fun k => k.elim0, fun _ _ => rfl, ?_, fun _ _ _ => trivial, ?_⟩
    · intro w
      cases w with
      | input _ => simp [balanceProgram]
      | gate j => exact j.elim0
    · intro _ _
      simp [balanceProgram]
  | @gate g p line ih =>
    obtain ⟨hsimp, hunif, htrace, hdepth, hfan, hsize⟩ := ih
    set prev := balanceProgram p
    set ar := (algSignature R).Arity line.op
    set baseWires : Fin ar → Wire n prev.size := fun a => prev.ren (line.wires a)
    set targetPrevDepth : ℕ :=
      Fin.foldl ar (fun acc a => max acc (prev.prog.wireDepths (baseWires a))) 0
    set padLengths : Fin ar → ℕ := fun a =>
      targetPrevDepth - prev.prog.wireDepths (baseWires a)
    set ch := buildChains prev.prog baseWires padLengths
    set newLine : Line (algSignature R) n ch.g := ⟨line.op, fun a => .gate (ch.outs a)⟩
    have houtDepth : ∀ a : Fin ar, ch.prog.wireDepths (.gate (ch.outs a)) =
      targetPrevDepth + 1 := by
      intro a
      rw [buildChains_wireDepths_outs]
      have hle : prev.prog.wireDepths (baseWires a) ≤ targetPrevDepth :=
        foldl_max_ge (fun b => prev.prog.wireDepths (baseWires b)) 0 a
      dsimp only [padLengths]
      omega
    have hnewLineDepth : Line.depth newLine ch.prog.wireDepths =
        if ar = 0 then 1 else targetPrevDepth + 2 := by
      split_ifs with har0
      · apply le_antisymm
        · refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
          have ha : a.val < ar := a.isLt
          omega
        · exact Line.depth_pos _ _
      · have harPos : 0 < ar := Nat.pos_of_ne_zero har0
        apply le_antisymm
        · refine (Line.depth_le_add_one_iff _ _).mpr fun a => ?_
          dsimp only [newLine]
          rw [houtDepth a]
        · have hp := Line.depth_pos newLine ch.prog.wireDepths
          have h0 : ch.prog.wireDepths (.gate (ch.outs ⟨0, harPos⟩)) ≤
              Line.depth newLine ch.prog.wireDepths - 1 :=
            (Line.depth_le_add_one_iff newLine ch.prog.wireDepths
              (d := Line.depth newLine ch.prog.wireDepths - 1)).mp (by omega) ⟨0, harPos⟩
          rw [houtDepth ⟨0, harPos⟩] at h0
          omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1. Simple DAG
      exact programIsSimpleDAG_gate (buildChains_isSimpleDAG hsimp baseWires padLengths)
        (fun a b hab =>
          (buildChains_outs_strictMono prev.prog baseWires padLengths).injective
            (Wire.gate.inj hab))
    · -- 2. Uniform layer depths
      refine programHasUniformDepths_gate (buildChains_uniform hunif baseWires padLengths)
        fun a => ?_
      have harNe : ar ≠ 0 := fun h0 => nomatch (h0 ▸ a : Fin 0)
      rw [hnewLineDepth]
      simp only [harNe, ↓reduceIte]
      rw [houtDepth a]
    · -- 3. Trace preservation
      dsimp only [balanceProgram]
      intro x w
      cases w with
      | input _ => rfl
      | gate j =>
        dsimp only
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Program.trace_gate_last, Program.trace_gate_last]
          dsimp only [newLine]
          congr 1
          funext a
          exact (buildChains_trace_outs prev.prog x baseWires padLengths a).trans
            (htrace x (line.wires a))
        | cast j =>
          rw [Fin.lastCases_castSucc, Program.trace_gate_castSucc, buildChains_trace_embed]
          exact (htrace x (.gate j)).trans (Program.trace_gate_castSucc p line _ x (.gate j)).symm
    · -- 4. Depth at most 2 * original
      dsimp only [balanceProgram]
      intro w
      cases w with
      | input _ => simp
      | gate j =>
        dsimp only
        induction j using Fin.lastCases with
        | last =>
          rw [Fin.lastCases_last, Program.wireDepths_gateWire, Program.depths_gate_last,
            Program.wireDepths_gateWire, Program.depths_gate_last, hnewLineDepth]
          split_ifs with har0
          · have hpos := Line.depth_pos line p.wireDepths
            omega
          · have htarg : targetPrevDepth ≤ 2 * (Line.depth line p.wireDepths - 1) := by
              refine foldl_max_le _ 0 _ (Nat.zero_le _) fun a => ?_
              have ha : prev.prog.wireDepths (baseWires a) ≤ 2 * p.wireDepths (line.wires a) :=
                hdepth (line.wires a)
              have hlp := Line.depth_pos line p.wireDepths
              have hla := (Line.depth_le_add_one_iff line p.wireDepths
                (d := Line.depth line p.wireDepths - 1)).mp (by omega) a
              omega
            have hlp := Line.depth_pos line p.wireDepths
            omega
        | cast j =>
          have hrhs : (p.gate line).wireDepths (.gate j.castSucc) = p.wireDepths (.gate j) :=
            Program.wireDepths_gate_castSucc p line (.gate j)
          rw [Fin.lastCases_castSucc, Program.wireDepths_gate_castSucc,
            buildChains_wireDepths_embed, hrhs]
          exact hdepth (.gate j)
    · -- 5. FanInAtMost preservation
      dsimp only [balanceProgram]
      intro r hr hfanG
      exact ⟨buildChains_fanIn hr (hfan r hr hfanG.1) baseWires padLengths, hfanG.2⟩
    · -- 6. Polynomial size bound
      dsimp only [balanceProgram]
      intro B hfanB
      have hpDepth : p.depth ≤ (p.gate line).depth := by
        rw [Program.depth_gate]
        exact le_max_left _ _
      have hprevSize := hsize B hfanB.1
      have hchSize : ch.g = prev.size + ∑ a : Fin ar, (padLengths a + 1) :=
        buildChains_size prev.prog baseWires padLengths
      have hpadBound : ∀ a : Fin ar, padLengths a + 1 ≤ 2 * (p.gate line).depth + 1 := by
        intro a
        have htarg : targetPrevDepth ≤ 2 * p.depth := by
          refine foldl_max_le _ 0 _ (Nat.zero_le _) fun b => ?_
          exact (hdepth (line.wires b)).trans (Nat.mul_le_mul_left 2 (p.wireDepths_le_depth _))
        dsimp only [padLengths]
        omega
      have hsumBound : ∑ a : Fin ar, (padLengths a + 1) ≤ ar * (2 * (p.gate line).depth + 1) := by
        calc ∑ a : Fin ar, (padLengths a + 1)
            ≤ ∑ _ : Fin ar, (2 * (p.gate line).depth + 1) :=
              Finset.sum_le_sum fun a _ => hpadBound a
          _ = ar * (2 * (p.gate line).depth + 1) := by simp
      have harB : ar ≤ B := hfanB.2
      have hmulAr : ar * (2 * (p.gate line).depth + 1) ≤ B * (2 * (p.gate line).depth + 1) :=
        Nat.mul_le_mul_right _ harB
      have hstepIn : B * (2 * p.depth + 1) + 1 ≤ B * (2 * (p.gate line).depth + 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left B (by omega)) 1
      have hmulPrev : g * (B * (2 * p.depth + 1) + 1) ≤
          g * (B * (2 * (p.gate line).depth + 1) + 1) :=
        Nat.mul_le_mul_left g hstepIn
      calc ch.g + 1
          = prev.size + (∑ a : Fin ar, (padLengths a + 1)) + 1 := by omega
        _ ≤ g * (B * (2 * (p.gate line).depth + 1) + 1) +
              (B * (2 * (p.gate line).depth + 1) + 1) := by omega
        _ = (g + 1) * (B * (2 * (p.gate line).depth + 1) + 1) := by ring

/-- Every algebraic circuit `c` over `R` with gate fan-in at most `B` is evaluation-equivalent to
a circuit `c'` that is simultaneously a simple DAG (`IsSimpleDAG`) and a balanced DAG
(`IsBalancedDAG`), with depth at most `2 * c.depth`, size at most
`c.size * (B * (2 * c.program.depth + 1) + 1)`, and preserving `FanInAtMost r` for all `r ≥ 1`. -/
theorem exists_simple_balanced_circuit {R : Type u} [CommSemiring R] [LT R] {n m B : ℕ}
    (c : Circuit (algSignature R) n m) (hB : c.FanInAtMost B) :
    ∃ c' : Circuit (algSignature R) n m,
      IsSimpleDAG c' ∧
      IsBalancedDAG c' ∧
      ProgramHasUniformDepths c'.program ∧
      c'.eval (algInterpretation R) = c.eval (algInterpretation R) ∧
      c'.depth ≤ 2 * c.depth ∧
      c'.size ≤ c.size * (B * (2 * c.program.depth + 1) + 1) ∧
      (∀ r : ℕ, 1 ≤ r → c.FanInAtMost r → c'.FanInAtMost r) := by
  obtain ⟨hsimp, hunif, htrace, hdepth, hfan, hsize⟩ := balanceProgram_spec (R := R) c.program
  let c' : Circuit (algSignature R) n m :=
    { size := (balanceProgram c.program).size
      program := (balanceProgram c.program).prog
      outputs := fun j => (balanceProgram c.program).ren (c.outputs j) }
  refine ⟨c', hsimp, programIsBalancedDAG_of_uniform hunif, hunif, ?_, ?_, hsize B hB, hfan⟩
  · ext x j
    exact htrace x (c.outputs j)
  · rw [Circuit.depth_le_iff]
    intro j
    exact (hdepth (c.outputs j)).trans
      (Nat.mul_le_mul_left 2 (c.outputDepths_le_depth j))

end PaddingAndBalancing

section ComplexityClasses

/-- A single-output algebraic circuit `c` over `R` decides a slice `f : (Fin n → R) → Bool` if it
evaluates to `1` on accepted inputs and `0` on rejected inputs. -/
def DecidesSlice {R : Type u} [CommSemiring R] [LT R] {n : ℕ}
    (c : Circuit (algSignature R) n 1) (f : (Fin n → R) → Bool) : Prop :=
  ∀ x : Fin n → R, c.eval (algInterpretation R) x 0 = if f x then 1 else 0

/-- Semantic unfolding of `DecidesSlice`. -/
theorem decidesSlice_iff {R : Type u} [CommSemiring R] [LT R] {n : ℕ}
    {c : Circuit (algSignature R) n 1} {f : (Fin n → R) → Bool} :
    DecidesSlice c f ↔
      ∀ x : Fin n → R, c.eval (algInterpretation R) x 0 = if f x then 1 else 0 := by
  rfl

/-- Nonuniform algebraic circuit class of polynomial size, simple-DAG wires, and depth `O(D n)`. -/
def DepthClass (R : Type u) [CommSemiring R] [LT R] (D : ℕ → ℕ) : Set (Language R) :=
  {L | ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit (algSignature R) n 1,
      IsSimpleDAG C ∧ DecidesSlice C (L.slice n) ∧
      C.depth ≤ c_depth * D n ∧ C.size ≤ s n}

/-- Nonuniform bounded-fan-in (`≤ 2`) algebraic circuit class of polynomial size and depth
`O(D n)`. -/
def BoundedDepthClass (R : Type u) [CommSemiring R] [LT R] (D : ℕ → ℕ) : Set (Language R) :=
  {L | ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit (algSignature R) n 1,
      IsSimpleDAG C ∧ C.FanInAtMost 2 ∧ DecidesSlice C (L.slice n) ∧
      C.depth ≤ c_depth * D n ∧ C.size ≤ s n}

/-- **`AC^i_R`**: sets in `R^*` decidable by nonuniform algebraic circuit families of polynomial
size and depth `O((log_2 n)^i)` (using envelope `(⌊log_2 n⌋ + 1)^i` so `n ≤ 1` is
non-degenerate). -/
def AC (R : Type u) [CommSemiring R] [LT R] (i : ℕ) : Set (Language R) :=
  DepthClass R (fun n => (Nat.log 2 n + 1) ^ i)

/-- **`NC^i_R`**: sets in `R^*` decidable by nonuniform bounded-fan-in (`≤ 2`) algebraic circuit
families of polynomial size and depth `O((log_2 n)^i)`. -/
def NC (R : Type u) [CommSemiring R] [LT R] (i : ℕ) : Set (Language R) :=
  BoundedDepthClass R (fun n => (Nat.log 2 n + 1) ^ i)

/-- Membership characterization for `AC R i`. -/
theorem mem_AC_iff {R : Type u} [CommSemiring R] [LT R] {i : ℕ} {L : Language R} :
    L ∈ AC R i ↔
      ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
        ∃ C : Circuit (algSignature R) n 1,
          IsSimpleDAG C ∧ DecidesSlice C (L.slice n) ∧
          C.depth ≤ c_depth * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n := by
  rfl

/-- Membership characterization for `NC R i`. -/
theorem mem_NC_iff {R : Type u} [CommSemiring R] [LT R] {i : ℕ} {L : Language R} :
    L ∈ NC R i ↔
      ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
        ∃ C : Circuit (algSignature R) n 1,
          IsSimpleDAG C ∧ C.FanInAtMost 2 ∧ DecidesSlice C (L.slice n) ∧
          C.depth ≤ c_depth * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n := by
  rfl

/-- Every bounded-fan-in `NC^i_R` language lies in `AC^i_R`. -/
theorem NC_subset_AC (R : Type u) [CommSemiring R] [LT R] (i : ℕ) :
    NC R i ⊆ AC R i := by
  rintro L ⟨cd, s, hs, hC⟩
  refine ⟨cd, s, hs, fun n => ?_⟩
  obtain ⟨C, hsimp, -, hdec, hd, hsz⟩ := hC n
  exact ⟨C, hsimp, hdec, hd, hsz⟩

/-- `AC^i_R` is monotone in the polylogarithmic depth exponent `i`. -/
theorem AC_mono (R : Type u) [CommSemiring R] [LT R] {i j : ℕ} (hij : i ≤ j) :
    AC R i ⊆ AC R j := by
  rintro L ⟨cd, s, hs, hC⟩
  refine ⟨cd, s, hs, fun n => ?_⟩
  obtain ⟨C, hsimp, hdec, hd, hsz⟩ := hC n
  refine ⟨C, hsimp, hdec, hd.trans (Nat.mul_le_mul_left cd ?_), hsz⟩
  exact Nat.pow_le_pow_right (by omega) hij

/-- `NC^i_R` is monotone in the polylogarithmic depth exponent `i`. -/
theorem NC_mono (R : Type u) [CommSemiring R] [LT R] {i j : ℕ} (hij : i ≤ j) :
    NC R i ⊆ NC R j := by
  rintro L ⟨cd, s, hs, hC⟩
  refine ⟨cd, s, hs, fun n => ?_⟩
  obtain ⟨C, hsimp, hfan, hdec, hd, hsz⟩ := hC n
  refine ⟨C, hsimp, hfan, hdec, hd.trans (Nat.mul_le_mul_left cd ?_), hsz⟩
  exact Nat.pow_le_pow_right (by omega) hij

/-- In a simple DAG circuit `C` on `n` inputs, every gate `k` has arity at most `n + C.size`. -/
theorem fanInAtMost_of_isSimpleDAG {σ : Signature.{u}} {n m : ℕ} {C : Circuit σ n m}
    (hsimp : IsSimpleDAG C) : C.FanInAtMost (n + C.size) := by
  change C.program.FanInAtMost (n + C.size)
  rw [Program.fanInAtMost_iff]
  intro k
  have hinj : Function.Injective (fun a => wireEquivSum n C.size ((C.program.lines k).wires a)) :=
    (wireEquivSum n C.size).injective.comp (hsimp k)
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa using hcard

/-- Every `AC^i_R` language is decided by an `AC^i_R` family of balanced simple-DAG circuits. -/
theorem exists_balanced_family_of_mem_AC {R : Type u} [CommSemiring R] [LT R] {i : ℕ}
    {L : Language R} (hL : L ∈ AC R i) :
    ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit (algSignature R) n 1,
        IsSimpleDAG C ∧ IsBalancedDAG C ∧ ProgramHasUniformDepths C.program ∧
        DecidesSlice C (L.slice n) ∧
        C.depth ≤ c_depth * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n := by
  obtain ⟨cd, s, hs, hC⟩ := hL
  let s' : ℕ → ℕ := fun n => s n * ((n + s n) * (2 * s n + 1) + 1)
  have hs' : PolynomiallyBounded s' := by
    dsimp only [s']
    fun_prop
  refine ⟨2 * cd, s', hs', fun n => ?_⟩
  obtain ⟨C, hsimp, hdec, hd, hsz⟩ := hC n
  have hfan := fanInAtMost_of_isSimpleDAG hsimp
  obtain ⟨C', hsimp', hbal', hunif', heval, hd', hsz', -⟩ := exists_simple_balanced_circuit C hfan
  refine ⟨C', hsimp', hbal', hunif', fun x => ?_, ?_, ?_⟩
  · rw [congrFun (congrFun heval x) 0, hdec x]
  · calc C'.depth ≤ 2 * C.depth := hd'
      _ ≤ 2 * (cd * (Nat.log 2 n + 1) ^ i) := Nat.mul_le_mul_left 2 hd
      _ = (2 * cd) * (Nat.log 2 n + 1) ^ i := (Nat.mul_assoc 2 cd _).symm
  · have hpdepth : C.program.depth ≤ C.size := program_depth_le_size C.program
    have h1 : n + C.size ≤ n + s n := Nat.add_le_add_left hsz n
    have h2 : 2 * C.program.depth + 1 ≤ 2 * s n + 1 := by omega
    have h3 : (n + C.size) * (2 * C.program.depth + 1) + 1 ≤
        (n + s n) * (2 * s n + 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1
    exact hsz'.trans (Nat.mul_le_mul hsz h3)

/-- Every `NC^i_R` language is decided by an `NC^i_R` family of balanced simple-DAG circuits. -/
theorem exists_balanced_family_of_mem_NC {R : Type u} [CommSemiring R] [LT R] {i : ℕ}
    {L : Language R} (hL : L ∈ NC R i) :
    ∃ (c_depth : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit (algSignature R) n 1,
        IsSimpleDAG C ∧ IsBalancedDAG C ∧ ProgramHasUniformDepths C.program ∧
        C.FanInAtMost 2 ∧ DecidesSlice C (L.slice n) ∧
        C.depth ≤ c_depth * (Nat.log 2 n + 1) ^ i ∧ C.size ≤ s n := by
  obtain ⟨cd, s, hs, hC⟩ := hL
  let s' : ℕ → ℕ := fun n => s n * (2 * (2 * s n + 1) + 1)
  have hs' : PolynomiallyBounded s' := by
    dsimp only [s']
    fun_prop
  refine ⟨2 * cd, s', hs', fun n => ?_⟩
  obtain ⟨C, -, hfan, hdec, hd, hsz⟩ := hC n
  obtain ⟨C', hsimp', hbal', hunif', heval, hd', hsz', hfan'⟩ :=
    exists_simple_balanced_circuit C hfan
  refine ⟨C', hsimp', hbal', hunif', hfan' 2 (by omega) hfan, fun x => ?_, ?_, ?_⟩
  · rw [congrFun (congrFun heval x) 0, hdec x]
  · calc C'.depth ≤ 2 * C.depth := hd'
      _ ≤ 2 * (cd * (Nat.log 2 n + 1) ^ i) := Nat.mul_le_mul_left 2 hd
      _ = (2 * cd) * (Nat.log 2 n + 1) ^ i := (Nat.mul_assoc 2 cd _).symm
  · have hpdepth : C.program.depth ≤ C.size := program_depth_le_size C.program
    have h3 : 2 * (2 * C.program.depth + 1) + 1 ≤ 2 * (2 * s n + 1) + 1 := by omega
    exact hsz'.trans (Nat.mul_le_mul hsz h3)

end ComplexityClasses

end CslibFrontier.Computability.Circuit.OrderedRing
