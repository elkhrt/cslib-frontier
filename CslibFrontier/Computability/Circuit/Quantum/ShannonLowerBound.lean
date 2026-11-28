module

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting Bounds for Quantum Circuits Computing Boolean Functions

This module develops foundational tools for counting Boolean functions computable by
bounded-arity quantum circuits over `Cslib.Quantum.Circuit`:

1. **Bounded-arity circuits and topologies**: circuits of `r` gates of arity in `[1, q]`
   on `n + t` qubits, quotiented by stripped-gate topology (`CircuitTopology`), satisfy
   `Nat.card (CircuitTopology q n r t) ≤ q^r · (n + t)^{q·r}`.
2. **Polynomial representation of squared transition amplitudes**: for any fixed circuit
   topology `T ∈ CircuitTopology q n r t` and computational basis strings `u, v`, there is
   a real multivariate polynomial `topologyAmpSqPoly T u v` in `2 · 2^{2q} · r` real
   gate-entry variables of total degree at most `2r` that evaluates to `|⟨u | U(C) | v⟩|^2`
   for every circuit `C` of topology `T`.
3. **Stringent, approximate, and `δ`-stringent Boolean computation**: exact oracle
   computation (`ComputesStringently`) implies approximate threshold computation
   (`ComputesApprox`) with arbitrary ancilla padding, and `δ`-stringent computation is
   stable under operator-norm perturbations `< δ / 2`.
4. **Gate-approximation invariants**: telescoping operator-norm bounds for unitary
   products and the determinant invariant `det(U(C))^8 = 1` for circuits over Clifford,
   `T`, and Toffoli gates.
5. **Real-algebraic counting reduction (quantum Shannon lower bound)**: given any
   exponential upper bound `(K · N · d)^k` on the number of realizable sign conditions of
   `N` degree-`≤ d` real polynomials in `k` variables, the number of `n`-variable Boolean
   functions computable approximately by circuits with `r` gates of arity `≤ q` and `1 + t`
   ancillas is bounded by `t^{q·r} · (2^n · r)^{c · 2^{2q} · r}`, and a `1 - 2^{-2^{n-1}} → 1`
   fraction of `n`-variable Boolean functions require `Ω(2^n / n)` gates even with `2^n`
   ancilla qubits.

## Main definitions

* `CslibFrontier.Quantum.HasArityAtMost`: every gate in a circuit has arity in `[1, q]`.
* `CslibFrontier.Quantum.BoundedCircuit`: quantum circuits with fixed gate count `r` and
  arity bound `q`.
* `CslibFrontier.Quantum.CircuitTopology`: equivalence classes of circuits with identical
  wire-placement structure.
* `CslibFrontier.Quantum.ComputesStringently`, `CslibFrontier.Quantum.ComputesApprox`,
  `CslibFrontier.Quantum.ComputesDeltaStringently`: exact, approximate, and margin-robust
  computation of Boolean functions by quantum circuits.
* `CslibFrontier.Quantum.topologyAmpSqPoly`: real polynomial of degree `≤ 2r` representing
  squared transition amplitudes for a fixed topology.
* `CslibFrontier.Quantum.RealSignConditionBound`: abstract real-algebraic bound on
  realizable sign conditions of real multivariate polynomials.

## Main results

* `CslibFrontier.Quantum.card_circuitTopology_le`:
  `Nat.card (CircuitTopology q n r t) ≤ q^r · (n + t)^{q·r}`.
* `CslibFrontier.Quantum.topologyAmpSqPoly_totalDegree_le` and
  `CslibFrontier.Quantum.eval_topologyAmpSqPoly`: polynomial degree `≤ 2r` and exact
  evaluation identity for squared circuit amplitudes.
* `CslibFrontier.Quantum.opNorm_list_prod_sub_le`: telescoping unitary product bound.
* `CslibFrontier.Quantum.det_pow_eight_eq_one_of_isOver_cliffordTToffoli`: every circuit
  over Clifford, `T`, and Toffoli gates has determinant an 8th root of unity.
* `CslibFrontier.Quantum.card_computableApproxSet_le_of_signBound` and
  `CslibFrontier.Quantum.quantum_shannon_lower_bound_of_signBound`: counting and
  asymptotic Shannon lower bounds for quantum circuits from a polynomial sign-condition
  bound.
-/

public section

noncomputable section

open Cslib.Quantum Filter Matrix MvPolynomial Set
open scoped Kronecker

namespace CslibFrontier.Quantum

/-! ### Bounded-arity circuits and Boolean computation models -/

/-- A quantum circuit has arity at most `q` if every gate acts on `k` qubits with
`1 ≤ k ≤ q`. -/
public def HasArityAtMost {m : ℕ} (q : ℕ) (C : Circuit m) : Prop :=
  ∀ g ∈ C, 1 ≤ g.arity ∧ g.arity ≤ q

/-- Quantum circuits on `n` input qubits and `t` ancilla qubits with `r` gates of arity
at most `q`. -/
@[ext]
public structure BoundedCircuit (q n r t : ℕ) where
  /-- The underlying quantum circuit on `n + t` qubits. -/
  circuit : Circuit (n + t)
  /-- The circuit has exactly `r` gates. -/
  length_eq : circuit.length = r
  /-- Every gate has arity between `1` and `q`. -/
  arity_le : HasArityAtMost q circuit

/-- The unitary matrix `U(C)` implemented by a bounded-arity quantum circuit. -/
public def BoundedCircuit.matrix {q n r t : ℕ} (C : BoundedCircuit q n r t) :
    unitaryGroup (Fin (n + t) → Bool) ℂ :=
  C.circuit.matrix

/-- Computational basis string `|x, y⟩` on `n + 1` qubits. -/
public def stringentBasisState {n : ℕ} (x : Fin n → Bool) (y : Bool) : Fin (n + 1) → Bool :=
  Fin.addCases x (fun _ : Fin 1 ↦ y)

/-- Computational basis string `|x, y, 0^t⟩` on `n + (1 + t)` qubits. -/
public def basisState {n : ℕ} (t : ℕ) (x : Fin n → Bool) (y : Bool) :
    Fin (n + (1 + t)) → Bool :=
  Fin.addCases x (Fin.addCases (fun _ : Fin 1 ↦ y) (fun _ : Fin t ↦ false))

/-- Extracting the `n` input bits from an `(n + 1)`-qubit basis string. -/
public def inputBits {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i ↦ w (Fin.castAdd 1 i)

/-- The involutive reversible-oracle permutation `(x, y) ↦ (x, f(x) ⊕ y)`. -/
public def oraclePermFun {n : ℕ} (f : (Fin n → Bool) → Bool) (w : Fin (n + 1) → Bool) :
    Fin (n + 1) → Bool :=
  stringentBasisState (inputBits w) (xor (f (inputBits w)) (w (Fin.natAdd n 0)))

private theorem stringentBasisState_eta {n : ℕ} (w : Fin (n + 1) → Bool) :
    stringentBasisState (inputBits w) (w (Fin.natAdd n 0)) = w := by
  funext j
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp [stringentBasisState, inputBits]
  · fin_cases i
    simp [stringentBasisState]

private theorem stringentBasisState_injective {n : ℕ} {x x' : Fin n → Bool} {y y' : Bool}
    (h : stringentBasisState x y = stringentBasisState x' y') : x = x' ∧ y = y' := by
  refine ⟨funext fun i ↦ ?_, ?_⟩
  · simpa [stringentBasisState] using congrFun h (Fin.castAdd 1 i)
  · simpa [stringentBasisState] using congrFun h (Fin.natAdd n 0)

theorem oraclePermFun_involutive {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Function.Involutive (oraclePermFun f) := by
  intro w
  have hin : inputBits (stringentBasisState (inputBits w)
      (xor (f (inputBits w)) (w (Fin.natAdd n 0)))) = inputBits w := by
    funext i; simp [inputBits, stringentBasisState]
  have hnat : stringentBasisState (inputBits w)
      (xor (f (inputBits w)) (w (Fin.natAdd n 0))) (Fin.natAdd n 0) =
      xor (f (inputBits w)) (w (Fin.natAdd n 0)) := by
    simp [stringentBasisState]
  simp only [oraclePermFun, hin, hnat]
  have hxor : xor (f (inputBits w)) (xor (f (inputBits w)) (w (Fin.natAdd n 0))) =
      w (Fin.natAdd n 0) := by
    cases f (inputBits w) <;> cases w (Fin.natAdd n 0) <;> rfl
  rw [hxor]
  exact stringentBasisState_eta w

/-- The reversible oracle unitary `U_f` sending `|x, y⟩` to `|x, f(x) ⊕ y⟩`. -/
public def oracleUnitary {n : ℕ} (f : (Fin n → Bool) → Bool) :
    unitaryGroup (Fin (n + 1) → Bool) ℂ :=
  Gate.ofInvolutive (oraclePermFun f) (oraclePermFun_involutive f)

/-- Exact (stringent) oracle computation of a Boolean function `f` by an `(n + 1)`-qubit
circuit: `U(C) = U_f`. -/
public def ComputesStringently {n : ℕ} (C : Circuit (n + 1)) (f : (Fin n → Bool) → Bool) : Prop :=
  C.matrix = oracleUnitary f

/-- Approximate threshold computation of `f` by a circuit on `n + (1 + t)` qubits:
`|⟨x', y, 0^t | U(C) | x, 0, 0^t⟩|^2 > 1/2` if `x' = x` and `y ⊕ f(x) = false`, and
`< 1/2` otherwise. -/
public def ComputesApprox {n t : ℕ} (C : Circuit (n + (1 + t)))
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x x' : Fin n → Bool) (y : Bool),
    if x' = x ∧ xor y (f x) = false then
      (1 / 2 : ℝ) <
        ‖(C.matrix : Matrix _ _ ℂ) (basisState t x' y) (basisState t x false)‖ ^ 2
    else
      ‖(C.matrix : Matrix _ _ ℂ) (basisState t x' y) (basisState t x false)‖ ^ 2 <
        (1 / 2 : ℝ)

/-- Margin-robust (`δ`-stringent) computation of `f` with threshold gap `δ`. -/
public def ComputesDeltaStringently {n t : ℕ} (δ : ℝ) (C : Circuit (n + (1 + t)))
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ (x x' : Fin n → Bool) (y : Bool),
    if x' = x ∧ xor y (f x) = false then
      (1 / 2 : ℝ) + δ <
        ‖(C.matrix : Matrix _ _ ℂ) (basisState t x' y) (basisState t x false)‖ ^ 2
    else
      ‖(C.matrix : Matrix _ _ ℂ) (basisState t x' y) (basisState t x false)‖ ^ 2 <
        (1 / 2 : ℝ) - δ

/-- Boolean functions computable approximately by a circuit in `BoundedCircuit q n r (1 + t)`. -/
public def ComputableApproxSet (q n r t : ℕ) : Set ((Fin n → Bool) → Bool) :=
  { f | ∃ C : BoundedCircuit q n r (1 + t), ComputesApprox C.circuit f }

/-- Boolean functions computable approximately with at most `R` gates of arity `≤ q` and
`1 + t` ancillas. -/
public def ComputableApproxLeSet (q n R t : ℕ) : Set ((Fin n → Bool) → Bool) :=
  { f | ∃ r ≤ R, ∃ C : BoundedCircuit q n r (1 + t), ComputesApprox C.circuit f }

/-- Boolean functions computable stringently with at most `R` gates of arity `≤ q`. -/
public def ComputableStringentLeSet (q n R : ℕ) : Set ((Fin n → Bool) → Bool) :=
  { f | ∃ C : Circuit (n + 1), C.length ≤ R ∧ HasArityAtMost q C ∧ ComputesStringently C f }

/-- Wire embedding from `n + 1` qubits into `n + (1 + t)` qubits. -/
public def embedStringentWires (n t : ℕ) : Fin (n + 1) ↪ Fin (n + (1 + t)) :=
  ⟨Fin.castLE (by omega), fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

private theorem matrix_mapWires_eq_place {p m : ℕ} (e : Fin p ↪ Fin m) (C : Circuit p) :
    (Circuit.mapWires e C).matrix = place e C.matrix := by
  induction C with
  | nil => simp [Circuit.mapWires]
  | cons g C ih =>
    simp only [Circuit.mapWires, List.map_cons, Circuit.matrix_cons, map_mul]
    simp only [Circuit.mapWires] at ih
    rw [ih]
    congr 1
    cases g with
    | mk a U w =>
      apply Subtype.ext
      ext y x
      simp only [PlacedGate.mapWires]
      rw [PlacedGate.matrix_apply, place_apply, PlacedGate.matrix_apply]
      have hcond : (∀ j : Fin m, (¬∃ i : Fin a, (w.trans e) i = j) → y j = x j) ↔
          ((∀ j : Fin m, (¬∃ i : Fin p, e i = j) → y j = x j) ∧
            (∀ j : Fin p, (¬∃ i : Fin a, w i = j) → y (e j) = x (e j))) := by
        constructor
        · intro h
          refine ⟨fun j hj ↦ h j fun ⟨i, hi⟩ ↦ hj ⟨w i, hi⟩,
            fun j hj ↦ h (e j) fun ⟨i, hi⟩ ↦ hj ⟨i, e.injective hi⟩⟩
        · rintro ⟨h1, h2⟩ j hj
          by_cases he : ∃ k : Fin p, e k = j
          · obtain ⟨k, rfl⟩ := he
            exact h2 k fun ⟨i, hi⟩ ↦ hj ⟨i, congrArg e hi⟩
          · exact h1 j he
      simp only [Function.comp_apply]
      by_cases hA : ∀ j : Fin m, (¬∃ i : Fin a, (w.trans e) i = j) → y j = x j
      · obtain ⟨hB, hC⟩ := hcond.mp hA
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hA).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hB).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hC).elim)]
        rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hA h).elim)]
        by_cases hB : ∀ j : Fin m, (¬∃ i : Fin p, e i = j) → y j = x j
        · have hC : ¬∀ j : Fin p, (¬∃ i : Fin a, w i = j) → y (e j) = x (e j) :=
            fun hC ↦ hA (hcond.mpr ⟨hB, hC⟩)
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hB).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hC h).elim)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hB h).elim)]

/-- Stringent oracle computation implies approximate computation with any number `t` of
extra ancilla qubits. -/
public theorem ComputesStringently.computesApprox_pad {n : ℕ} (t : ℕ)
    {C : Circuit (n + 1)} {f : (Fin n → Bool) → Bool}
    (hC : ComputesStringently C f) :
    ComputesApprox (Circuit.mapWires (embedStringentWires n t) C) f := by
  intro x x' y
  have hcomp : ∀ (a : Fin n → Bool) (b : Bool),
      basisState t a b ∘ embedStringentWires n t = stringentBasisState a b := by
    intro a b
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · have h : embedStringentWires n t (Fin.castAdd 1 i) = Fin.castAdd (1 + t) i := Fin.ext rfl
      simp [h, basisState, stringentBasisState]
    · fin_cases i
      have h : embedStringentWires n t (Fin.natAdd n 0) = Fin.natAdd n (Fin.castAdd t 0) :=
        Fin.ext rfl
      simp [h, basisState, stringentBasisState]
  have hoff : ∀ j : Fin (n + (1 + t)),
      (¬∃ i : Fin (n + 1), embedStringentWires n t i = j) →
      basisState t x' y j = basisState t x false j := by
    intro j
    refine Fin.addCases (fun i hj ↦ ?_) (fun k hj ↦ ?_) j
    · exfalso; exact hj ⟨Fin.castAdd 1 i, Fin.ext rfl⟩
    · revert hj
      refine Fin.addCases (fun i hj ↦ ?_) (fun l _ ↦ ?_) k
      · fin_cases i; exfalso; exact hj ⟨Fin.natAdd n 0, Fin.ext rfl⟩
      · simp [basisState]
  have hmat :
      ((Circuit.mapWires (embedStringentWires n t) C).matrix : Matrix _ _ ℂ)
        (basisState t x' y) (basisState t x false) =
      if x' = x ∧ y = xor (f x) false then 1 else 0 := by
    rw [matrix_mapWires_eq_place, place_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h hoff).elim), hcomp, hcomp, hC,
      oracleUnitary, Gate.ofInvolutive, Gate.ofPerm_apply]
    have hperm : (oraclePermFun_involutive f).toPerm (oraclePermFun f)
        (stringentBasisState x false) = stringentBasisState x (xor (f x) false) := by
      have hin : inputBits (stringentBasisState x false) = x := by
        funext i; simp [inputBits, stringentBasisState]
      simp [oraclePermFun, hin, stringentBasisState]
    rw [hperm]
    refine if_congr ?_ rfl rfl
    exact ⟨stringentBasisState_injective, by rintro ⟨rfl, rfl⟩; rfl⟩
  rw [hmat]
  have hiff : (x' = x ∧ xor y (f x) = false) ↔ (x' = x ∧ y = xor (f x) false) := by
    cases y <;> cases f x <;> simp
  by_cases h1 : x' = x ∧ xor y (f x) = false
  · have h2 := hiff.mp h1
    rw [ite_eq_left h1, ite_eq_left h2]; norm_num
  · have h2 : ¬(x' = x ∧ y = xor (f x) false) := fun h2 ↦ h1 (hiff.mpr h2)
    rw [ite_eq_right h1, ite_eq_right h2]; norm_num

/-- Embedding of stringently computable Boolean functions into approximately computable
Boolean functions. -/
public theorem computableStringentLeSet_subset_computableApproxLeSet (q n R t : ℕ) :
    ComputableStringentLeSet q n R ⊆ ComputableApproxLeSet q n R t := by
  rintro f ⟨C, hlen, harity, hcomp⟩
  refine ⟨C.length, hlen, ⟨Circuit.mapWires (embedStringentWires n t) C, by simp [Circuit.mapWires],
    fun g hg ↦ by
      simp only [Circuit.mapWires, List.mem_map] at hg
      obtain ⟨g₀, hg₀, rfl⟩ := hg
      exact harity g₀ hg₀⟩, hcomp.computesApprox_pad t⟩

/-! ### Circuit topologies and counting -/

/-- Replace a placed gate's unitary matrix by the identity on the same wires. -/
public def stripGate {m : ℕ} (g : PlacedGate m) : PlacedGate m :=
  ⟨g.arity, 1, g.wires⟩

/-- Strip all gate matrices in a circuit, keeping only the arity and wire structure. -/
public def stripGates {m : ℕ} (C : Circuit m) : Circuit m :=
  C.map stripGate

/-- Equivalence relation identifying bounded circuits with the same wire-placement topology. -/
public def topologySetoid (q n r t : ℕ) : Setoid (BoundedCircuit q n r t) where
  r C D := stripGates C.circuit = stripGates D.circuit
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The finite set of wire-placement topologies for `r`-gate circuits of arity `≤ q` on
`n + t` qubits. -/
public abbrev CircuitTopology (q n r t : ℕ) : Type :=
  Quotient (topologySetoid q n r t)

/-- Projection from a bounded circuit to its topology. -/
public def BoundedCircuit.topology {q n r t : ℕ} (C : BoundedCircuit q n r t) :
    CircuitTopology q n r t :=
  Quotient.mk (topologySetoid q n r t) C

private abbrev GateDesc (q m : ℕ) : Type :=
  Σ k : Fin q, Fin (k.1 + 1) ↪ Fin m

private def circuitToDesc {q n r t : ℕ} (C : BoundedCircuit q n r t) :
    Fin r → GateDesc q (n + t) :=
  fun i ↦
    let g := C.circuit.get (i.cast C.length_eq.symm)
    have h1 : 1 ≤ g.arity := (C.arity_le g (List.get_mem _ _)).1
    have hq : g.arity ≤ q := (C.arity_le g (List.get_mem _ _)).2
    ⟨⟨g.arity - 1, by omega⟩,
      (finCongr (Nat.sub_add_cancel h1)).toEmbedding.trans g.wires⟩

private theorem gateDesc_congr {q m : ℕ} {g₁ g₂ : PlacedGate m}
    (h1 : 1 ≤ g₁.arity) (hq1 : g₁.arity ≤ q) (h2 : 1 ≤ g₂.arity) (hq2 : g₂.arity ≤ q)
    (hstrip : stripGate g₁ = stripGate g₂) :
    (⟨⟨g₁.arity - 1, by omega⟩, (finCongr (Nat.sub_add_cancel h1)).toEmbedding.trans g₁.wires⟩ :
      GateDesc q m) =
    ⟨⟨g₂.arity - 1, by omega⟩, (finCongr (Nat.sub_add_cancel h2)).toEmbedding.trans g₂.wires⟩ := by
  cases g₁ with
  | mk a₁ u₁ w₁ =>
    cases g₂ with
    | mk a₂ u₂ w₂ =>
      dsimp only [stripGate] at hstrip
      cases hstrip
      rfl

private theorem circuitToDesc_congr {q n r t : ℕ} {C D : BoundedCircuit q n r t}
    (h : stripGates C.circuit = stripGates D.circuit) :
    circuitToDesc C = circuitToDesc D := by
  funext i
  dsimp only [circuitToDesc]
  have hstrip : stripGate (C.circuit.get (i.cast C.length_eq.symm)) =
      stripGate (D.circuit.get (i.cast D.length_eq.symm)) := by
    have h1 : (stripGates C.circuit).get (i.cast (by simp [stripGates, C.length_eq])) =
        stripGate (C.circuit.get (i.cast C.length_eq.symm)) := by
      simp [stripGates]; rfl
    have h2 : (stripGates D.circuit).get (i.cast (by simp [stripGates, D.length_eq])) =
        stripGate (D.circuit.get (i.cast D.length_eq.symm)) := by
      simp [stripGates]; rfl
    rw [← h1, ← h2]
    exact List.get_of_eq h _
  exact gateDesc_congr (C.arity_le _ (List.get_mem _ _)).1 (C.arity_le _ (List.get_mem _ _)).2
    (D.arity_le _ (List.get_mem _ _)).1 (D.arity_le _ (List.get_mem _ _)).2 hstrip

private def topologyToDesc {q n r t : ℕ} :
    CircuitTopology q n r t → (Fin r → GateDesc q (n + t)) :=
  Quotient.lift circuitToDesc (fun _ _ h ↦ circuitToDesc_congr h)

private theorem stripGate_eq_of_gateDesc_eq {q m : ℕ} {g₁ g₂ : PlacedGate m}
    (h1 : 1 ≤ g₁.arity) (hq1 : g₁.arity ≤ q) (h2 : 1 ≤ g₂.arity) (hq2 : g₂.arity ≤ q)
    (h : (⟨⟨g₁.arity - 1, by omega⟩,
        (finCongr (Nat.sub_add_cancel h1)).toEmbedding.trans g₁.wires⟩ : GateDesc q m) =
      ⟨⟨g₂.arity - 1, by omega⟩,
        (finCongr (Nat.sub_add_cancel h2)).toEmbedding.trans g₂.wires⟩) :
    stripGate g₁ = stripGate g₂ := by
  cases g₁ with
  | mk a₁ u₁ w₁ =>
    cases g₂ with
    | mk a₂ u₂ w₂ =>
      dsimp only at h h1 h2
      have ha_sub : a₁ - 1 = a₂ - 1 := congrArg (fun x ↦ x.1.1) h
      have ha : a₁ = a₂ := by omega
      subst ha
      have hw_eq :
          (finCongr (Nat.sub_add_cancel h1)).toEmbedding.trans w₁ =
          (finCongr (Nat.sub_add_cancel h2)).toEmbedding.trans w₂ :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hw : w₁ = w₂ := by
        ext j
        have := congrArg (fun f : Fin (a₁ - 1 + 1) ↪ Fin m ↦
          f ((finCongr (Nat.sub_add_cancel h1)).symm j)) hw_eq
        exact congrArg Fin.val (by simpa using this)
      subst hw
      rfl

private theorem topologyToDesc_injective {q n r t : ℕ} :
    Function.Injective (topologyToDesc (q := q) (n := n) (r := r) (t := t)) := by
  intro T₁ T₂ h
  refine Quotient.inductionOn₂ T₁ T₂ (fun C D hCD ↦ ?_) h
  rw [Quotient.eq (r := topologySetoid q n r t)]
  change stripGates C.circuit = stripGates D.circuit
  refine List.ext_get (by simp [stripGates, C.length_eq, D.length_eq]) fun idx h1 h2 ↦ ?_
  have hi : idx < r := by simpa [stripGates, C.length_eq] using h1
  have hdi := congrFun hCD ⟨idx, hi⟩
  simp only [topologyToDesc, Quotient.lift_mk, circuitToDesc] at hdi
  have hstrip_eq : stripGate (C.circuit.get (Fin.cast C.length_eq.symm ⟨idx, hi⟩)) =
      stripGate (D.circuit.get (Fin.cast D.length_eq.symm ⟨idx, hi⟩)) :=
    stripGate_eq_of_gateDesc_eq
      (C.arity_le _ (List.get_mem _ _)).1 (C.arity_le _ (List.get_mem _ _)).2
      (D.arity_le _ (List.get_mem _ _)).1 (D.arity_le _ (List.get_mem _ _)).2 hdi
  simpa [stripGates] using hstrip_eq

public instance instFiniteCircuitTopology (q n r t : ℕ) :
    Finite (CircuitTopology q n r t) :=
  Finite.of_injective topologyToDesc topologyToDesc_injective

/-- Upper bound `q^r · (n + t)^{q·r}` on the number of circuit topologies. -/
public theorem card_circuitTopology_le {q n r t : ℕ} (hm : 0 < n + t) :
    Nat.card (CircuitTopology q n r t) ≤ q ^ r * (n + t) ^ (q * r) := by
  classical
  have hcard_emb : ∀ k : Fin q,
      Fintype.card (Fin (k.1 + 1) ↪ Fin (n + t)) ≤ (n + t) ^ q := by
    intro k
    calc Fintype.card (Fin (k.1 + 1) ↪ Fin (n + t))
        ≤ Fintype.card (Fin (k.1 + 1) → Fin (n + t)) :=
          Fintype.card_le_of_injective _ DFunLike.coe_injective
      _ = (n + t) ^ (k.1 + 1) := by simp
      _ ≤ (n + t) ^ q := Nat.pow_le_pow_right (by omega) k.isLt
  have hcard_desc : Fintype.card (GateDesc q (n + t)) ≤ q * (n + t) ^ q := by
    rw [Fintype.card_sigma]
    calc ∑ k : Fin q, Fintype.card (Fin (k.1 + 1) ↪ Fin (n + t))
        ≤ ∑ _k : Fin q, (n + t) ^ q := Finset.sum_le_sum fun k _ ↦ hcard_emb k
      _ = q * (n + t) ^ q := by simp
  calc Nat.card (CircuitTopology q n r t)
      ≤ Nat.card (Fin r → GateDesc q (n + t)) :=
        Nat.card_le_card_of_injective topologyToDesc topologyToDesc_injective
    _ = Fintype.card (Fin r → GateDesc q (n + t)) := Nat.card_eq_fintype_card
    _ = (Fintype.card (GateDesc q (n + t))) ^ r := by simp
    _ ≤ (q * (n + t) ^ q) ^ r := Nat.pow_le_pow_left hcard_desc r
    _ = q ^ r * (n + t) ^ (q * r) := by rw [mul_pow, ← pow_mul]

/-! ### Polynomial representation of squared transition amplitudes -/

/-- Index type for the `2 · 2^{2q} · r` real and imaginary gate-entry indeterminates. -/
public abbrev GateParamIdx (q r : ℕ) : Type :=
  Fin r × (Fin q → Bool) × (Fin q → Bool) × Bool

theorem card_gateParamIdx (q r : ℕ) :
    Fintype.card (GateParamIdx q r) = 2 * 2 ^ (2 * q) * r := by
  simp only [GateParamIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  rw [show 2 * q = q + q by omega, pow_add]
  ring

private def padBits {k q : ℕ} (_hk : k ≤ q) (b : Fin k → Bool) : Fin q → Bool :=
  fun j ↦ if h : j.1 < k then b ⟨j.1, h⟩ else false

private theorem padBits_comp_castLE {k q : ℕ} (hk : k ≤ q) (b : Fin k → Bool) :
    padBits hk b ∘ Fin.castLE hk = b := by
  funext i; simp [padBits, i.isLt]

/-- Real and imaginary gate entries of a bounded circuit `C`. -/
public def circuitParamVec {q n r t : ℕ} (C : BoundedCircuit q n r t) :
    GateParamIdx q r → ℝ :=
  fun ⟨i, h, h', isIm⟩ ↦
    let g := C.circuit.get (i.cast C.length_eq.symm)
    have hk : g.arity ≤ q := (C.arity_le g (List.get_mem _ _)).2
    let entry : ℂ := (g.gate : Matrix _ _ ℂ) (h ∘ Fin.castLE hk) (h' ∘ Fin.castLE hk)
    if isIm then entry.im else entry.re

private def placedGatePolyPair {q r m : ℕ} (i : Fin r) (g : PlacedGate m) (hg : g.arity ≤ q)
    (u v : Fin m → Bool) :
    MvPolynomial (GateParamIdx q r) ℝ × MvPolynomial (GateParamIdx q r) ℝ := by
  classical
  exact if ∀ j : Fin m, (¬∃ a : Fin g.arity, g.wires a = j) → u j = v j then
    (X (i, padBits hg (u ∘ g.wires), padBits hg (v ∘ g.wires), false),
      X (i, padBits hg (u ∘ g.wires), padBits hg (v ∘ g.wires), true))
  else (0, 0)

private def prefixPolyPair {q r m : ℕ} (L : Circuit m) (hL : L.length = r)
    (harity : HasArityAtMost q L) :
    ∀ l : ℕ, l ≤ r → (Fin m → Bool) → (Fin m → Bool) →
      MvPolynomial (GateParamIdx q r) ℝ × MvPolynomial (GateParamIdx q r) ℝ
  | 0, _, u, v =>
      letI := Classical.decEq (Fin m → Bool)
      if u = v then (1, 0) else (0, 0)
  | l + 1, hl, u, v =>
      let i : Fin r := ⟨l, by omega⟩
      let g := L.get (i.cast hL.symm)
      have hg : g.arity ≤ q := (harity g (List.get_mem _ _)).2
      let prev := prefixPolyPair L hL harity l (by omega)
      (∑ w : Fin m → Bool,
          ((placedGatePolyPair i g hg u w).1 * (prev w v).1 -
            (placedGatePolyPair i g hg u w).2 * (prev w v).2),
       ∑ w : Fin m → Bool,
          ((placedGatePolyPair i g hg u w).1 * (prev w v).2 +
            (placedGatePolyPair i g hg u w).2 * (prev w v).1))

private theorem totalDegree_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (n : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (h a (Finset.mem_insert_self _ _))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private theorem prefixPolyPair_totalDegree_le {q r m : ℕ} (L : Circuit m) (hL : L.length = r)
    (harity : HasArityAtMost q L) :
    ∀ (l : ℕ) (hl : l ≤ r) (u v : Fin m → Bool),
      (prefixPolyPair L hL harity l hl u v).1.totalDegree ≤ l ∧
      (prefixPolyPair L hL harity l hl u v).2.totalDegree ≤ l
  | 0, _, u, v => by classical simp only [prefixPolyPair]; split_ifs <;> simp
  | l + 1, hl, u, v => by
    have ih := prefixPolyPair_totalDegree_le L hL harity l (by omega)
    let i : Fin r := ⟨l, by omega⟩
    let g := L.get (i.cast hL.symm)
    have hg : g.arity ≤ q := (harity g (List.get_mem _ _)).2
    have hstep (w : Fin m → Bool) :
        (placedGatePolyPair i g hg u w).1.totalDegree ≤ 1 ∧
        (placedGatePolyPair i g hg u w).2.totalDegree ≤ 1 := by
      classical simp only [placedGatePolyPair]; split_ifs <;> simp [totalDegree_X]
    dsimp only [i, g] at hstep
    constructor
    · refine totalDegree_sum_le _ _ _ fun w _ ↦ ?_
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by have := (hstep w).1; have := (ih w v).1; omega)
      · exact (totalDegree_mul _ _).trans (by have := (hstep w).2; have := (ih w v).2; omega)
    · refine totalDegree_sum_le _ _ _ fun w _ ↦ ?_
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by have := (hstep w).1; have := (ih w v).2; omega)
      · exact (totalDegree_mul _ _).trans (by have := (hstep w).2; have := (ih w v).1; omega)

private theorem prefixPolyPair_congr_strip {q r m : ℕ}
    {L₁ L₂ : Circuit m} (hL₁ : L₁.length = r) (hL₂ : L₂.length = r)
    (ha₁ : HasArityAtMost q L₁) (ha₂ : HasArityAtMost q L₂)
    (hstrip : stripGates L₁ = stripGates L₂) :
    ∀ (l : ℕ) (hl : l ≤ r) (u v : Fin m → Bool),
      prefixPolyPair L₁ hL₁ ha₁ l hl u v = prefixPolyPair L₂ hL₂ ha₂ l hl u v
  | 0, _, _, _ => rfl
  | l + 1, hl, u, v => by
    have ih := prefixPolyPair_congr_strip hL₁ hL₂ ha₁ ha₂ hstrip l (by omega)
    let i : Fin r := ⟨l, by omega⟩
    let g₁ := L₁.get (i.cast hL₁.symm)
    let g₂ := L₂.get (i.cast hL₂.symm)
    have hg_strip : stripGate g₁ = stripGate g₂ := by
      have h1 : (stripGates L₁).get (i.cast (by simp [stripGates, hL₁])) = stripGate g₁ := by
        simp [stripGates, g₁]; rfl
      have h2 : (stripGates L₂).get (i.cast (by simp [stripGates, hL₂])) = stripGate g₂ := by
        simp [stripGates, g₂]; rfl
      rw [← h1, ← h2]
      exact List.get_of_eq hstrip _
    have hgate_eq (w : Fin m → Bool) :
        placedGatePolyPair i g₁ (ha₁ g₁ (List.get_mem _ _)).2 u w =
          placedGatePolyPair i g₂ (ha₂ g₂ (List.get_mem _ _)).2 u w := by
      change placedGatePolyPair i (stripGate g₁) _ u w = placedGatePolyPair i (stripGate g₂) _ u w
      generalize_proofs p1 p2
      revert p1 p2
      rw [hg_strip]
      intro _ _; rfl
    simp only [prefixPolyPair]
    ext1
    · refine Finset.sum_congr rfl fun w _ ↦ by rw [hgate_eq w, ih w v]
    · refine Finset.sum_congr rfl fun w _ ↦ by rw [hgate_eq w, ih w v]

private theorem eval_prefixPolyPair {q n r t : ℕ} (C : BoundedCircuit q n r t) :
    ∀ (l : ℕ) (hl : l ≤ r) (u v : Fin (n + t) → Bool),
      eval (circuitParamVec C) (prefixPolyPair C.circuit C.length_eq C.arity_le l hl u v).1 =
        ((Circuit.matrix (C.circuit.take l) : Matrix _ _ ℂ) u v).re ∧
      eval (circuitParamVec C) (prefixPolyPair C.circuit C.length_eq C.arity_le l hl u v).2 =
        ((Circuit.matrix (C.circuit.take l) : Matrix _ _ ℂ) u v).im
  | 0, _, u, v => by
    classical
    simp only [prefixPolyPair, List.take_zero, Circuit.matrix_nil, Submonoid.coe_one,
      Matrix.one_apply]
    split_ifs <;> simp
  | l + 1, hl, u, v => by
    have ih := eval_prefixPolyPair C l (by omega)
    have hlen := C.length_eq
    have hl' : l < C.circuit.length := by omega
    have htake : Circuit.matrix (C.circuit.take (l + 1)) =
        (C.circuit.get ⟨l, hl'⟩).matrix * Circuit.matrix (C.circuit.take l) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hl', Option.toList_some,
        Circuit.matrix_append]
      simp
    rw [htake]
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Complex.re_sum, Complex.im_sum,
      Complex.mul_re, Complex.mul_im, prefixPolyPair, map_sum, map_sub, map_add, map_mul]
    let i : Fin r := ⟨l, by omega⟩
    have hget : C.circuit.get (i.cast C.length_eq.symm) = C.circuit.get ⟨l, hl'⟩ := by congr 1
    have hg_eval (w : Fin (n + t) → Bool) :
        let g := C.circuit.get (i.cast C.length_eq.symm)
        let hg : g.arity ≤ q := (C.arity_le g (List.get_mem _ _)).2
        eval (circuitParamVec C) (placedGatePolyPair i g hg u w).1 =
          ((g.matrix : Matrix _ _ ℂ) u w).re ∧
        eval (circuitParamVec C) (placedGatePolyPair i g hg u w).2 =
          ((g.matrix : Matrix _ _ ℂ) u w).im := by
      classical
      intro g hg
      rw [PlacedGate.matrix_apply]
      simp only [placedGatePolyPair]
      split_ifs <;> simp [eval_X, circuitParamVec, g, padBits_comp_castLE]
    constructor
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      have h1 := (hg_eval w).1; have h2 := (hg_eval w).2
      have h3 := (ih w v).1; have h4 := (ih w v).2
      dsimp only [i] at h1 h2; rw [h1, h2, h3, h4, hget]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      have h1 := (hg_eval w).1; have h2 := (hg_eval w).2
      have h3 := (ih w v).1; have h4 := (ih w v).2
      dsimp only [i] at h1 h2; rw [h1, h2, h3, h4, hget]

/-- Real multivariate polynomial of degree at most `2r` representing `|⟨u | U(C) | v⟩|^2`
uniformly across all circuits `C` having topology `T`. -/
public def topologyAmpSqPoly {q n r t : ℕ} (T : CircuitTopology q n r t)
    (u v : Fin (n + t) → Bool) : MvPolynomial (GateParamIdx q r) ℝ :=
  Quotient.lift
    (fun C : BoundedCircuit q n r t ↦
      let pair := prefixPolyPair C.circuit C.length_eq C.arity_le r le_rfl u v
      pair.1 ^ 2 + pair.2 ^ 2)
    (fun C D h ↦ by
      dsimp only
      rw [prefixPolyPair_congr_strip C.length_eq D.length_eq C.arity_le D.arity_le h r le_rfl u v])
    T

/-- Total degree bound `deg(topologyAmpSqPoly T u v) ≤ 2r`. -/
public theorem topologyAmpSqPoly_totalDegree_le {q n r t : ℕ} (T : CircuitTopology q n r t)
    (u v : Fin (n + t) → Bool) :
    (topologyAmpSqPoly T u v).totalDegree ≤ 2 * r := by
  refine Quotient.inductionOn T fun C ↦ ?_
  dsimp only [topologyAmpSqPoly]
  have hdeg := prefixPolyPair_totalDegree_le C.circuit C.length_eq C.arity_le r le_rfl u v
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pow _ 2).trans (by omega)
  · exact (totalDegree_pow _ 2).trans (by omega)

/-- Exact evaluation identity for `topologyAmpSqPoly`. -/
public theorem eval_topologyAmpSqPoly {q n r t : ℕ} (C : BoundedCircuit q n r t)
    (u v : Fin (n + t) → Bool) :
    eval (circuitParamVec C) (topologyAmpSqPoly C.topology u v) =
      ‖(C.matrix : Matrix _ _ ℂ) u v‖ ^ 2 := by
  simp only [BoundedCircuit.topology, topologyAmpSqPoly, Quotient.lift_mk, map_add, map_pow]
  have hev := eval_prefixPolyPair C r le_rfl u v
  have htake : C.circuit.take r = C.circuit := List.take_of_length_le C.length_eq.le
  rw [htake] at hev
  rw [hev.1, hev.2, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  rfl

/-! ### Operator-norm stability and Clifford + `T` + Toffoli determinant invariant -/

/-- Operator norm of a complex matrix on `EuclideanSpace ℂ ι`. -/
public def matrixOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖

private theorem matrixOpNorm_unitary_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : unitaryGroup ι ℂ) : matrixOpNorm (U : Matrix ι ι ℂ) ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have heq : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U : Matrix ι ι ℂ) v = unitaryEquiv U v := by
    ext i
    exact congrFun (Matrix.ofLp_toEuclideanCLM (U : Matrix ι ι ℂ) v) i
  rw [heq, (unitaryEquiv U).norm_map, one_mul]

private theorem norm_entry_le_matrixOpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (y x : ι) : ‖A y x‖ ≤ matrixOpNorm A := by
  have h1 : A y x = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
      (EuclideanSpace.single x (1 : ℂ))).ofLp y := by
    rw [Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.mulVec, dotProduct]
  rw [h1]
  calc ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (EuclideanSpace.single x (1 : ℂ))).ofLp y‖
      ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (EuclideanSpace.single x (1 : ℂ))‖ :=
        PiLp.norm_apply_le _ y
    _ ≤ matrixOpNorm A * ‖EuclideanSpace.single x (1 : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = matrixOpNorm A := by simp

/-- Telescoping operator-norm error bound for equal-length products of unitary matrices. -/
public theorem opNorm_list_prod_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Us Vs : List (unitaryGroup ι ℂ)) (hlen : Us.length = Vs.length) {δ : ℝ}
    (hδ : 0 ≤ δ)
    (hclose : ∀ i (hi : i < Us.length),
      matrixOpNorm ((Us[i] : Matrix ι ι ℂ) - (Vs[i]'(hlen ▸ hi) : Matrix ι ι ℂ)) ≤ δ) :
    matrixOpNorm ((Us.prod : Matrix ι ι ℂ) - (Vs.prod : Matrix ι ι ℂ)) ≤
      (Us.length : ℝ) * δ := by
  induction Us generalizing Vs with
  | nil => cases Vs with
    | nil => simp [matrixOpNorm]
    | cons _ _ => simp at hlen
  | cons U Us ih =>
    cases Vs with
    | nil => simp at hlen
    | cons V Vs =>
      have hlen' : Us.length = Vs.length := by simpa using hlen
      have hsplit :
          (((U :: Us).prod : unitaryGroup ι ℂ) : Matrix ι ι ℂ) -
            (((V :: Vs).prod : unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
          (U : Matrix ι ι ℂ) * ((Us.prod : Matrix ι ι ℂ) - (Vs.prod : Matrix ι ι ℂ)) +
            ((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) * (Vs.prod : Matrix ι ι ℂ) := by
        simp only [List.prod_cons, Submonoid.coe_mul, mul_sub, sub_mul]; abel
      rw [hsplit]
      have hstep0 := hclose 0 (by simp)
      have htail := ih Vs hlen' fun i hi ↦ hclose (i + 1) (by simpa using hi)
      have hadd : ∀ A B : Matrix ι ι ℂ, matrixOpNorm (A + B) ≤ matrixOpNorm A + matrixOpNorm B :=
        fun A B ↦ by simp only [matrixOpNorm, map_add]; exact norm_add_le _ _
      have hmul : ∀ A B : Matrix ι ι ℂ, matrixOpNorm (A * B) ≤ matrixOpNorm A * matrixOpNorm B :=
        fun A B ↦ by simp only [matrixOpNorm, map_mul]; exact ContinuousLinearMap.opNorm_comp_le _ _
      have h1 : matrixOpNorm ((U : Matrix ι ι ℂ) *
          ((Us.prod : Matrix ι ι ℂ) - (Vs.prod : Matrix ι ι ℂ))) ≤ (Us.length : ℝ) * δ :=
        (hmul _ _).trans <|
          (mul_le_mul (matrixOpNorm_unitary_le_one U) htail (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
      have h2 : matrixOpNorm (((U : Matrix ι ι ℂ) - (V : Matrix ι ι ℂ)) *
          (Vs.prod : Matrix ι ι ℂ)) ≤ δ :=
        (hmul _ _).trans <|
          (mul_le_mul hstep0 (matrixOpNorm_unitary_le_one Vs.prod) (norm_nonneg _) hδ).trans
            (by rw [mul_one])
      calc matrixOpNorm _ ≤ (Us.length : ℝ) * δ + δ := (hadd _ _).trans (add_le_add h1 h2)
        _ = ((U :: Us).length : ℝ) * δ := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Operator-norm approximations within `< δ / 2` preserve approximate computation from a
`δ`-stringent quantum circuit. -/
public theorem computesApprox_of_computesDeltaStringently {n t : ℕ} {δ : ℝ}
    {C C' : Circuit (n + (1 + t))} {f : (Fin n → Bool) → Bool}
    (hC : ComputesDeltaStringently δ C f)
    (hclose : matrixOpNorm (C.matrix.1 - C'.matrix.1) < δ / 2) :
    ComputesApprox C' f := by
  intro x x' y
  set u := basisState t x' y
  set v := basisState t x false
  set a : ℂ := C.matrix.1 u v
  set b : ℂ := C'.matrix.1 u v
  have ha : ‖a‖ ≤ 1 := (norm_entry_le_matrixOpNorm C.matrix.1 u v).trans
    (matrixOpNorm_unitary_le_one C.matrix)
  have hb : ‖b‖ ≤ 1 := (norm_entry_le_matrixOpNorm C'.matrix.1 u v).trans
    (matrixOpNorm_unitary_le_one C'.matrix)
  have hab : ‖a - b‖ < δ / 2 := (norm_entry_le_matrixOpNorm (C.matrix.1 - C'.matrix.1) u v).trans_lt
    hclose
  have hdiff : |‖a‖ ^ 2 - ‖b‖ ^ 2| < δ := by
    have hfac : ‖a‖ ^ 2 - ‖b‖ ^ 2 = (‖a‖ + ‖b‖) * (‖a‖ - ‖b‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    have hsub : |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
    calc (‖a‖ + ‖b‖) * |‖a‖ - ‖b‖|
        ≤ (1 + 1) * |‖a‖ - ‖b‖| := mul_le_mul_of_nonneg_right (add_le_add ha hb) (abs_nonneg _)
      _ ≤ 2 * ‖a - b‖ := by linarith
      _ < δ := by linarith
  have hspec := hC x x' y
  have hlo : -δ < ‖a‖ ^ 2 - ‖b‖ ^ 2 := (abs_lt.mp hdiff).1
  have hhi : ‖a‖ ^ 2 - ‖b‖ ^ 2 < δ := (abs_lt.mp hdiff).2
  split_ifs at hspec ⊢
  · change (1 / 2 : ℝ) < ‖b‖ ^ 2
    change (1 / 2 : ℝ) + δ < ‖a‖ ^ 2 at hspec
    linarith
  · change ‖b‖ ^ 2 < (1 / 2 : ℝ)
    change ‖a‖ ^ 2 < (1 / 2 : ℝ) - δ at hspec
    linarith

/-- The 1-qubit phase gate `S = diag(1, i)`. -/
public def phaseS : Gate 1 :=
  ⟨Matrix.of fun y x ↦ if y = x then (if x 0 then Complex.I else 1) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_eq_single y (fun z hz ↦ by simp [hz.symm])]
    by_cases hyx : y = x
    · subst hyx; cases y 0 <;> simp
    · simp [hyx, Ne.symm hyx]⟩

/-- The Clifford + `T` + Toffoli gate set `{H, S, X, Z, T, CNOT, Toffoli}`. -/
public def cliffordTToffoliGateSet : Set (Σ k, Gate k) :=
  { ⟨1, Gate.phaseT⟩, ⟨1, Gate.hadamard⟩, ⟨1, phaseS⟩, ⟨1, Gate.not⟩, ⟨1, Gate.pauliZ⟩,
    ⟨2, Gate.cnot⟩, ⟨3, Gate.toffoli⟩ }

/-- Every quantum circuit over the Clifford + `T` + Toffoli gate set has determinant an
8th root of unity. -/
public theorem det_pow_eight_eq_one_of_isOver_cliffordTToffoli {m : ℕ} {C : Circuit m}
    (hC : C.IsOver cliffordTToffoliGateSet) :
    (C.matrix : Matrix (Fin m → Bool) (Fin m → Bool) ℂ).det ^ 8 = 1 := by
  have hdet_place : ∀ {k : ℕ} (A : Fin k ↪ Fin m) (U : Gate k),
      (place A U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ).det =
        (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ).det ^
          Fintype.card ({j : Fin m // ¬∃ i, A i = j} → Bool) := by
    intro k A U
    have hmat : (place A U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) =
        ((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ({j // ¬∃ i, A i = j} → Bool) _ ℂ)).submatrix
          (splitEquiv A) (splitEquiv A) := rfl
    rw [hmat, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, Matrix.det_one, one_pow,
      mul_one]
  have hgen : ∀ {k : ℕ} {U : Gate k},
      (⟨k, U⟩ : Σ k, Gate k) ∈ cliffordTToffoliGateSet →
      (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ).det ^ 8 = 1 := by
    intro k U hU
    have hofPerm : ∀ {j : ℕ} (σ : Equiv.Perm (Fin j → Bool)),
        (Gate.ofPerm σ).1.det ^ 8 = 1 := by
      intro j σ
      change (σ⁻¹.permMatrix ℂ).det ^ 8 = 1
      rw [Matrix.det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ⁻¹) with h | h
      · simp [h]
      · simp [h]; norm_num
    have hpair : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : x 0
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    simp only [cliffordTToffoliGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hU
    rcases hU with hT | hH | hS | hX | hZ | hCNOT | hTof
    · cases hT
      have hdiag : (Gate.phaseT : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          Matrix.diagonal (fun x : Fin 1 → Bool ↦
            if x 0 then Complex.exp (Complex.I * (Real.pi / 4)) else 1) := by
        ext y x; rw [Gate.phaseT_apply, Matrix.diagonal_apply]
        have hiff : y = x ↔ y 0 = x 0 :=
          ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
        by_cases h : y = x <;> [simp [h]; simp [h, mt hiff.mpr h]]
      rw [hdiag, Matrix.det_diagonal, hpair,
        Finset.prod_pair (by intro h; have := congrFun h 0; simp at this)]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, ← Complex.exp_nat_mul]
      rw [show ((8 : ℕ) : ℂ) * (Complex.I * (Real.pi / 4)) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    · cases hH
      have hsub : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          Gate.hadamardMatrix.submatrix (Equiv.funUnique (Fin 1) Bool)
            (Equiv.funUnique (Fin 1) Bool) := rfl
      have hdet : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).det = -1 := by
        rw [hsub, Matrix.det_submatrix_equiv_self]
        let e : Bool ≃ Fin 2 :=
          { toFun := fun b ↦ if b then 1 else 0
            invFun := fun i ↦ i == 1
            left_inv := fun b ↦ by cases b <;> rfl
            right_inv := fun i ↦ by fin_cases i <;> rfl }
        rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_two]
        simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, Gate.hadamardMatrix]
        norm_num
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        linear_combination -2 * hsq
      rw [hdet]; norm_num
    · cases hS
      have hdiag : (phaseS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          Matrix.diagonal (fun x : Fin 1 → Bool ↦ if x 0 then Complex.I else 1) := by
        ext y x
        by_cases h : y = x
        · subst h; simp [phaseS]
        · simp [phaseS, h]
      rw [hdiag, Matrix.det_diagonal, hpair,
        Finset.prod_pair (by intro h; have := congrFun h 0; simp at this)]
      simp [show (Complex.I : ℂ) ^ 8 = (Complex.I ^ 2) ^ 4 by ring]
      norm_num
    · cases hX; exact hofPerm _
    · cases hZ
      have hdiag : (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
          Matrix.diagonal (fun x : Fin 1 → Bool ↦ if x 0 then (-1 : ℂ) else 1) := by
        ext y x; rw [Gate.pauliZ_apply, Matrix.diagonal_apply]
        have hiff : y = x ↔ y 0 = x 0 :=
          ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
        by_cases h : y = x <;> [simp [h]; simp [h, mt hiff.mpr h]]
      rw [hdiag, Matrix.det_diagonal, hpair,
        Finset.prod_pair (by intro h; have := congrFun h 0; simp at this)]
      norm_num
    · cases hCNOT; exact hofPerm _
    · cases hTof; exact hofPerm _
  induction C with
  | nil => simp
  | cons g C ih =>
    have hg := hC g (by simp)
    have hC' : Circuit.IsOver cliffordTToffoliGateSet C := fun g' hg' ↦ hC g' (by simp [hg'])
    rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.det_mul, mul_pow, ih hC', one_mul]
    rw [show g.matrix = place g.wires g.gate from rfl, hdet_place, ← pow_mul, mul_comm,
      pow_mul, hgen hg, one_pow]

/-! ### Quantum Shannon lower bound from a polynomial sign-condition bound -/

/-- A real-algebraic exponential bound `(K · N · d)^k` on the number of realizable sign
conditions of `N` real multivariate polynomials of degree at most `d` in `k` variables. -/
public def RealSignConditionBound (K : ℕ) : Prop :=
  ∀ {k N d : ℕ}, 1 ≤ k → 1 ≤ N → 1 ≤ d →
    ∀ p : Fin N → MvPolynomial (Fin k) ℝ, (∀ i, (p i).totalDegree ≤ d) →
      (range (fun x : Fin k → ℝ ↦ fun i : Fin N ↦ SignType.sign (eval x (p i)))).ncard ≤
        (K * N * d) ^ k

private theorem ncard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have heq : (⋃ i ∈ insert a s, f i) = f a ∪ ⋃ i ∈ s, f i := by ext x; simp
    rw [heq]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Counting bound on `ComputableApproxSet q n r t` parameterized by a real-algebraic
sign-condition bound `(K · N · d)^k`. -/
public theorem card_computableApproxSet_le_of_signBound {K : ℕ}
    (hSign : RealSignConditionBound K) :
    ∃ c : ℕ, 0 < c ∧ ∀ (q n r t : ℕ), 1 ≤ q → 1 ≤ n → 1 ≤ r → 1 ≤ t →
      (ComputableApproxSet q n r t).ncard ≤
        t ^ (q * r) * (2 ^ n * r) ^ (c * 2 ^ (2 * q) * r) := by
  let mK : ℕ := Nat.clog 2 K + 4
  refine ⟨2 * mK + 3, by omega, fun q n r t hq hn hr ht ↦ ?_⟩
  classical
  let _ : Fintype (CircuitTopology q n r (1 + t)) := Fintype.ofFinite _
  let ByTop (T : CircuitTopology q n r (1 + t)) : Set ((Fin n → Bool) → Bool) :=
    { f | ∃ C : BoundedCircuit q n r (1 + t), C.topology = T ∧ ComputesApprox C.circuit f }
  have hperTop : ∀ T : CircuitTopology q n r (1 + t),
      (ByTop T).ncard ≤ (2 ^ n * r) ^ (2 * mK * 2 ^ (2 * q) * r) := by
    intro T
    set k : ℕ := 2 * 2 ^ (2 * q) * r
    set N : ℕ := 2 ^ (2 * n + 1)
    have hk_pos : 1 ≤ k := Nat.mul_pos (Nat.mul_pos (by omega) (Nat.two_pow_pos (2 * q))) hr
    have hN_pos : 1 ≤ N := Nat.one_le_two_pow
    have hd_pos : 1 ≤ 2 * r := by omega
    have hcard_idx : Fintype.card ((Fin n → Bool) × (Fin n → Bool) × Bool) = N := by
      simp only [N, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      rw [show 2 * n + 1 = n + n + 1 by omega, pow_add, pow_add, pow_one]; ring
    let eIdx : Fin N ≃ (Fin n → Bool) × (Fin n → Bool) × Bool :=
      (Fintype.equivFinOfCardEq hcard_idx).symm
    let eVar : Fin k ≃ GateParamIdx q r :=
      (Fintype.equivFinOfCardEq (card_gateParamIdx q r)).symm
    let p : Fin N → MvPolynomial (Fin k) ℝ := fun j ↦
      let (x, x', y) := eIdx j
      MvPolynomial.rename eVar.symm
        (topologyAmpSqPoly T (basisState t x' y) (basisState t x false) - MvPolynomial.C (1 / 2))
    have hp_deg : ∀ j : Fin N, (p j).totalDegree ≤ 2 * r := fun j ↦
      (MvPolynomial.totalDegree_rename_le eVar.symm _).trans
        ((MvPolynomial.totalDegree_sub_C_le _ _).trans (topologyAmpSqPoly_totalDegree_le T _ _))
    choose C_of hC_top hC_comp using fun f : ByTop T ↦ f.2
    let S_sign := range (fun x : Fin k → ℝ ↦ fun i : Fin N ↦ SignType.sign (eval x (p i)))
    let toSign : ByTop T → S_sign := fun f ↦
      ⟨fun i ↦ SignType.sign (eval (circuitParamVec (C_of f) ∘ eVar) (p i)), ⟨_, rfl⟩⟩
    have htoSign_inj : Function.Injective toSign := by
      intro f₁ f₂ heq
      apply Subtype.ext; funext x; by_contra hne
      let j : Fin N := eIdx.symm (x, x, f₁.1 x)
      have hj := congrFun (congrArg Subtype.val heq) j
      have heval : ∀ f : ByTop T,
          eval (circuitParamVec (C_of f) ∘ eVar) (p j) =
            ‖((C_of f).matrix : Matrix _ _ ℂ)
              (basisState t x (f₁.1 x)) (basisState t x false)‖ ^ 2 - 1 / 2 := by
        intro f
        simp only [p, j, Equiv.apply_symm_apply, MvPolynomial.eval_rename]
        have hcomp : (circuitParamVec (C_of f) ∘ eVar) ∘ eVar.symm = circuitParamVec (C_of f) := by
          funext a; simp
        have htop_poly : topologyAmpSqPoly T = topologyAmpSqPoly (C_of f).topology :=
          congrArg topologyAmpSqPoly (hC_top f).symm
        rw [hcomp, map_sub, MvPolynomial.eval_C, htop_poly, eval_topologyAmpSqPoly]
      have h1_pos : 0 < eval (circuitParamVec (C_of f₁) ∘ eVar) (p j) := by
        rw [heval f₁]
        have hcomp1 := hC_comp f₁ x x (f₁.1 x)
        have hxor : xor (f₁.1 x) (f₁.1 x) = false := by cases f₁.1 x <;> rfl
        simp only [true_and, hxor, ↓reduceIte] at hcomp1
        change (1 / 2 : ℝ) <
          ‖(C_of f₁).matrix.1 (basisState t x (f₁.1 x)) (basisState t x false)‖ ^ 2 at hcomp1
        linarith
      have h2_neg : eval (circuitParamVec (C_of f₂) ∘ eVar) (p j) < 0 := by
        rw [heval f₂]
        have hcomp2 := hC_comp f₂ x x (f₁.1 x)
        have hxor : xor (f₁.1 x) (f₂.1 x) ≠ false := by
          cases hf1 : f₁.1 x <;> cases hf2 : f₂.1 x <;> simp_all
        rw [ite_eq_right (by simp [hxor])] at hcomp2
        change ‖(C_of f₂).matrix.1 (basisState t x (f₁.1 x)) (basisState t x false)‖ ^ 2 <
          (1 / 2 : ℝ) at hcomp2
        linarith
      simp only [toSign] at hj
      rw [sign_pos h1_pos, sign_neg h2_neg] at hj
      exact absurd hj (by decide)
    have hcard_le : (ByTop T).ncard ≤ S_sign.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      have : Finite S_sign := (Set.toFinite S_sign).to_subtype
      exact Nat.card_le_card_of_injective toSign htoSign_inj
    have hK_le : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by omega) K
    have hbase : K * N * (2 * r) ≤ (2 ^ n * r) ^ mK := by
      have hpow2 : 2 ^ Nat.clog 2 K * N * 2 = 2 ^ (2 * n + Nat.clog 2 K + 2) := by
        calc 2 ^ Nat.clog 2 K * N * 2
            = 2 ^ Nat.clog 2 K * 2 ^ (2 * n + 1) * 2 ^ 1 := by simp [N]
          _ = 2 ^ (Nat.clog 2 K + (2 * n + 1) + 1) := by rw [← pow_add, ← pow_add]
          _ = 2 ^ (2 * n + Nat.clog 2 K + 2) := by congr 1; omega
      have hle1 : 2 ^ (2 * n + Nat.clog 2 K + 2) ≤ (2 ^ n) ^ mK := by
        rw [← pow_mul]
        refine Nat.pow_le_pow_right (by omega) ?_
        dsimp only [mK]; nlinarith
      have hle2 : r ≤ r ^ mK := by
        calc r = r ^ 1 := (pow_one r).symm
          _ ≤ r ^ mK := Nat.pow_le_pow_right hr (by dsimp only [mK]; omega)
      calc K * N * (2 * r) = (K * N * 2) * r := by ring
        _ ≤ (2 ^ Nat.clog 2 K * N * 2) * r := Nat.mul_le_mul_right r
            (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right N hK_le))
        _ = 2 ^ (2 * n + Nat.clog 2 K + 2) * r := by rw [hpow2]
        _ ≤ (2 ^ n) ^ mK * r ^ mK := Nat.mul_le_mul hle1 hle2
        _ = (2 ^ n * r) ^ mK := (mul_pow _ _ mK).symm
    calc (ByTop T).ncard ≤ S_sign.ncard := hcard_le
      _ ≤ (K * N * (2 * r)) ^ k := hSign hk_pos hN_pos hd_pos p hp_deg
      _ ≤ ((2 ^ n * r) ^ mK) ^ k := Nat.pow_le_pow_left hbase k
      _ = (2 ^ n * r) ^ (2 * mK * 2 ^ (2 * q) * r) := by
          rw [← pow_mul]; congr 1; simp only [k]; ring
  have hunion : ComputableApproxSet q n r t =
      ⋃ T ∈ (Finset.univ : Finset (CircuitTopology q n r (1 + t))), ByTop T := by
    ext f
    simp only [ComputableApproxSet, ByTop, mem_ofPred_eq, mem_iUnion, exists_prop,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨C, hC⟩ ↦ ⟨C.topology, C, rfl, hC⟩, fun ⟨_, C, _, hC⟩ ↦ ⟨C, hC⟩⟩
  have htop := card_circuitTopology_le (q := q) (n := n) (r := r) (t := 1 + t) (by omega)
  rw [Nat.card_eq_fintype_card] at htop
  have hnt : n + (1 + t) ≤ 2 ^ (n + 1) * t := by
    have h2n_all : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m ↦ by
      induction m with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have h2n : n + 2 ≤ 2 ^ (n + 1) := h2n_all (n + 1)
    calc n + (1 + t) = (n + 1) + t := by omega
      _ ≤ (n + 1) * t + t := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) t
      _ = (n + 2) * t := by ring
      _ ≤ 2 ^ (n + 1) * t := Nat.mul_le_mul_right t h2n
  have hbase_top : q * (2 ^ (n + 1)) ^ q ≤ (2 ^ n * r) ^ (3 * 2 ^ (2 * q)) := by
    have hq_pow : q ≤ (2 ^ n) ^ q :=
      Nat.lt_two_pow_self.le.trans
        (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith))
    have h2n_pow : (2 ^ (n + 1)) ^ q ≤ (2 ^ n) ^ (2 * q) := by
      rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h3q : q ≤ 2 ^ (2 * q) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hpos : 1 ≤ 2 ^ n * r := Nat.mul_pos (Nat.two_pow_pos n) (by omega)
    calc q * (2 ^ (n + 1)) ^ q
        ≤ (2 ^ n) ^ q * (2 ^ n) ^ (2 * q) := Nat.mul_le_mul hq_pow h2n_pow
      _ = (2 ^ n) ^ (3 * q) := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 ^ n * r) ^ (3 * q) := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _
      _ ≤ (2 ^ n * r) ^ (3 * 2 ^ (2 * q)) := Nat.pow_le_pow_right hpos (by omega)
  have htop_bound : Fintype.card (CircuitTopology q n r (1 + t)) ≤
      t ^ (q * r) * (2 ^ n * r) ^ (3 * 2 ^ (2 * q) * r) := by
    calc Fintype.card (CircuitTopology q n r (1 + t))
        ≤ q ^ r * (n + (1 + t)) ^ (q * r) := htop
      _ ≤ q ^ r * (2 ^ (n + 1) * t) ^ (q * r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnt _)
      _ = t ^ (q * r) * (q * (2 ^ (n + 1)) ^ q) ^ r := by rw [mul_pow, pow_mul, mul_pow]; ring
      _ ≤ t ^ (q * r) * ((2 ^ n * r) ^ (3 * 2 ^ (2 * q))) ^ r :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_top r)
      _ = t ^ (q * r) * (2 ^ n * r) ^ (3 * 2 ^ (2 * q) * r) := by rw [← pow_mul]
  calc (ComputableApproxSet q n r t).ncard
      = (⋃ T ∈ (Finset.univ : Finset (CircuitTopology q n r (1 + t))), ByTop T).ncard := by
          rw [hunion]
    _ ≤ ∑ T : CircuitTopology q n r (1 + t), (ByTop T).ncard := ncard_biUnion_finset_le _ _
    _ ≤ ∑ _T : CircuitTopology q n r (1 + t), (2 ^ n * r) ^ (2 * mK * 2 ^ (2 * q) * r) :=
        Finset.sum_le_sum fun T _ ↦ hperTop T
    _ = Fintype.card (CircuitTopology q n r (1 + t)) *
          (2 ^ n * r) ^ (2 * mK * 2 ^ (2 * q) * r) := by simp
    _ ≤ (t ^ (q * r) * (2 ^ n * r) ^ (3 * 2 ^ (2 * q) * r)) *
          (2 ^ n * r) ^ (2 * mK * 2 ^ (2 * q) * r) := Nat.mul_le_mul_right _ htop_bound
    _ = t ^ (q * r) * (2 ^ n * r) ^ ((2 * mK + 3) * 2 ^ (2 * q) * r) := by
        rw [mul_assoc, ← pow_add]; congr 2; ring

/-- Quantum Shannon lower bound deduced from any polynomial sign-condition bound: for
every `q ≥ 1`, there exists `c ∈ (0, 1)` such that for every `n ≥ 1`, at most `2^{2^{n-1}}`
Boolean functions on `n` variables are computable approximately with `2^n` ancillas and
at most `⌊c · 2^n / n⌋` gates of arity `≤ q`. -/
public theorem quantum_shannon_lower_bound_of_signBound {K : ℕ}
    (hSign : RealSignConditionBound K) {q : ℕ} (hq : 1 ≤ q) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      (ComputableApproxLeSet q n ⌊c * (2 ^ n : ℝ) / (n : ℝ)⌋₊ (2 ^ n - 1)).ncard ≤
        2 ^ (2 ^ (n - 1)) := by
  obtain ⟨c₀, -, hthm⟩ := card_computableApproxSet_le_of_signBound hSign
  set M : ℕ := q + 2 * c₀ * 2 ^ (2 * q)
  set D : ℕ := 2 * (1 + M)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  refine ⟨1 / (D : ℝ), one_div_pos.mpr hD_pos,
    (div_lt_one hD_pos).mpr (by exact_mod_cast (by omega : 1 < D)), fun n hn ↦ ?_⟩
  set R : ℕ := ⌊(1 / (D : ℝ)) * (2 ^ n : ℝ) / (n : ℝ)⌋₊
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDnR : D * n * R ≤ 2 ^ n := by
    have hR_real : (R : ℝ) ≤ (1 / (D : ℝ)) * (2 ^ n : ℝ) / (n : ℝ) := Nat.floor_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hR_real (mul_nonneg hD_pos.le hnR_pos.le)
    have hsimp : (D : ℝ) * (n : ℝ) * ((1 / (D : ℝ)) * (2 ^ n : ℝ) / (n : ℝ)) = (2 ^ n : ℝ) := by
      field_simp [hD_pos.ne', hnR_pos.ne']
    have hreal : ((D * n * R : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by push_cast; linarith
    exact_mod_cast hreal
  have hpow_half : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hexp_le : (1 + M) * n * R ≤ 2 ^ (n - 1) := by
    have : 2 * ((1 + M) * n * R) = D * n * R := by dsimp only [D]; ring
    omega
  have hR_le_2n : R ≤ 2 ^ n := by
    calc R ≤ 1 * 1 * R := by omega
      _ ≤ D * n * R := Nat.mul_le_mul_right R (Nat.mul_le_mul (by omega) hn)
      _ ≤ 2 ^ n := hDnR
  have hzero : (ComputableApproxSet q n 0 (2 ^ n - 1)).ncard ≤ 1 := by
    have hsub : ComputableApproxSet q n 0 (2 ^ n - 1) ⊆ {fun _ : Fin n → Bool ↦ false} := by
      rintro f ⟨C, hcomp⟩
      simp only [mem_singleton_iff]
      have hnil : C.circuit = [] := List.eq_nil_of_length_eq_zero C.length_eq
      funext x
      have hx := hcomp x x false
      rw [hnil] at hx
      simp only [Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply, ↓reduceIte,
        norm_one, one_pow, true_and, Bool.false_xor] at hx
      cases hf : f x
      · rfl
      · rw [hf] at hx; simp only [Bool.true_eq_false, ↓reduceIte] at hx; norm_num at hx
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)
  have hunion : ComputableApproxLeSet q n R (2 ^ n - 1) =
      ⋃ r ∈ Finset.range (R + 1), ComputableApproxSet q n r (2 ^ n - 1) := by
    ext f
    simp only [ComputableApproxLeSet, ComputableApproxSet, mem_ofPred_eq, mem_iUnion,
      exists_prop, Finset.mem_range, Nat.lt_succ_iff]
  have hterm : ∀ r ∈ Finset.range (R + 1),
      (ComputableApproxSet q n r (2 ^ n - 1)).ncard ≤ 2 ^ (M * n * R) := by
    intro r hr
    have hrR : r ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · exact hzero.trans Nat.one_le_two_pow
    · have ht_pos : 1 ≤ 2 ^ n - 1 := by
        have : 2 ≤ 2 ^ n := (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by omega) hn)
        omega
      have h1 := hthm q n r (2 ^ n - 1) hq hn hr_pos ht_pos
      have h2 : (2 ^ n - 1) ^ (q * r) ≤ 2 ^ (q * n * r) := by
        calc (2 ^ n - 1) ^ (q * r) ≤ (2 ^ n) ^ (q * r) := Nat.pow_le_pow_left (Nat.sub_le _ _) _
          _ = 2 ^ (q * n * r) := by rw [← pow_mul]; ring_nf
      have h3 : (2 ^ n * r) ^ (c₀ * 2 ^ (2 * q) * r) ≤ 2 ^ (2 * c₀ * 2 ^ (2 * q) * n * r) := by
        have hbase : 2 ^ n * r ≤ 2 ^ (2 * n) := by
          calc 2 ^ n * r ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_left _ (hrR.trans hR_le_2n)
            _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
        calc (2 ^ n * r) ^ (c₀ * 2 ^ (2 * q) * r)
            ≤ (2 ^ (2 * n)) ^ (c₀ * 2 ^ (2 * q) * r) := Nat.pow_le_pow_left hbase _
          _ = 2 ^ (2 * c₀ * 2 ^ (2 * q) * n * r) := by rw [← pow_mul]; ring_nf
      calc (ComputableApproxSet q n r (2 ^ n - 1)).ncard
          ≤ 2 ^ (q * n * r) * 2 ^ (2 * c₀ * 2 ^ (2 * q) * n * r) := h1.trans (Nat.mul_le_mul h2 h3)
        _ = 2 ^ (M * n * r) := by rw [← pow_add]; congr 1; dsimp only [M]; ring
        _ ≤ 2 ^ (M * n * R) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (M * n) hrR)
  have hR_succ : R + 1 ≤ 2 ^ (n * R) := by
    have h1 : R + 1 ≤ 2 ^ R := Nat.lt_two_pow_self
    have h2 : 2 ^ R ≤ 2 ^ (n * R) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left R (by omega))
    exact h1.trans h2
  calc (ComputableApproxLeSet q n R (2 ^ n - 1)).ncard
      = (⋃ r ∈ Finset.range (R + 1), ComputableApproxSet q n r (2 ^ n - 1)).ncard := by rw [hunion]
    _ ≤ ∑ r ∈ Finset.range (R + 1), (ComputableApproxSet q n r (2 ^ n - 1)).ncard :=
        ncard_biUnion_finset_le _ _
    _ ≤ (R + 1) * 2 ^ (M * n * R) := (Finset.sum_le_sum hterm).trans (by simp)
    _ ≤ 2 ^ (n * R) * 2 ^ (M * n * R) := Nat.mul_le_mul_right _ hR_succ
    _ = 2 ^ ((1 + M) * n * R) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (2 ^ (n - 1)) := Nat.pow_le_pow_right (by omega) hexp_le

end CslibFrontier.Quantum
