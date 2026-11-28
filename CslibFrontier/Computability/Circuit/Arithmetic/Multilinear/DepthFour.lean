module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.TopLayer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Depth-Four Reduction from Balanced Circuits

Constructs depth-four $\Sigma\Pi(\Sigma\Pi)_t$ circuits from balanced syntactically multi-$k$-ic
`SPCircuit`s over any commutative semiring `K`:

1. Side-by-side straight-line program concatenation (`appendProgram`) and shared-subcircuit
   sum-of-products composition (`composeSumProd`), preserving evaluation, product-depth, total
   depth, gate operation symbols, and coordinatewise syntactic degree vectors.
2. Direct monomial-expansion $\Sigma\Pi$ circuits (`buildBottomSigmaPi`) of product-depth `≤ 1`,
   depth `≤ 2`, size `≤ 2 ^ t + 1`, and edge count `≤ (t + 1) * 2 ^ t` for any wire of weight
   at most `t`.
3. Reduction from any balanced multi-$k$-ic `SPCircuit` `C` of size parameter
   `s₁ = max 2 (1 + edgeCount C)` and weight threshold `t ≥ 1` to an equivalent multi-$k$-ic
   $\Sigma\Pi(\Sigma\Pi)_t$ circuit `C'` with top fan-in at most `s₁ ^ (16 * k * n / t)`,
   gate count at most `2 ^ t * s₁ ^ (16 * k * n / t + 3)`, and total size at most
   `2 ^ (2 * t) * s₁ ^ (17 * k * n / t + 4)`.

## Main definitions

* `CslibFrontier.Circuits.Arithmetic.Multilinear.appendProgram`: Side-by-side concatenation of
  programs.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.composeSumProd`: Shared-subcircuit top-layer
  compiler for depth-four and higher-depth reductions.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.buildBottomSigmaPi`: Depth-2 monomial-expansion
  $\Sigma\Pi$ circuit for any wire of weight at most `t`.

## Main results

* `CslibFrontier.Circuits.Arithmetic.Multilinear.from_balanced_to_depth_four_of_weight`:
  Weight-parameterized depth-four reduction for any balanced `SPCircuit`.
* `CslibFrontier.Circuits.Arithmetic.Multilinear.from_balanced_to_depth_four`: Depth-four
  reduction for balanced syntactically multi-$k$-ic `SPCircuit`s.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic.Multilinear

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

/-! ### Side-by-side program composition (`appendProgram`) -/

/-- `ProgExtends` preserves `wireDepthsWith` under `liftWire`. -/
theorem ProgExtends.wireDepthsWith_liftWire {σ : Signature} {n g g' : ℕ}
    {p : Program σ n g} {p' : Program σ n g'} (ext : ProgExtends p p')
    (cost : σ.Op → ℕ) (w : Wire n g) :
    p'.wireDepthsWith cost (liftWire ext.le w) = p.wireDepthsWith cost w := by
  suffices h : ∀ (m : ℕ) (w : Wire n g), w.toNat = m →
      p'.wireDepthsWith cost (liftWire ext.le w) = p.wireDepthsWith cost w from h w.toNat w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hw
    cases w with
    | input i => simp [liftWire_input, Program.wireDepthsWith_input]
    | gate k =>
      rw [liftWire_gate, Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire,
        Program.depthsWith_eq_depthWith_lines, Program.depthsWith_eq_depthWith_lines,
        ext.lines_eq k, Line.depthWith_eq_sup, Line.depthWith_eq_sup]
      dsimp only
      congr 1
      refine Finset.sup_congr rfl fun a _ ↦ ?_
      have hlt := wire_toNat_lt_gate p k a
      exact ih ((p.lines k).wires a).toNat (hw ▸ hlt) ((p.lines k).wires a) rfl

/-- `ProgExtends` preserves the gate operation symbol of every pre-existing gate. -/
theorem ProgExtends.lines_op {σ : Signature} {n g g' : ℕ}
    {p : Program σ n g} {p' : Program σ n g'} (ext : ProgExtends p p') (k : Fin g) :
    (p'.lines ⟨k.val, Nat.lt_of_lt_of_le k.isLt ext.le⟩).op = (p.lines k).op := by
  rw [ext.lines_eq k]

private theorem liftWire_trans_succ {n g₁ g₂ : ℕ} (h : g₁ ≤ g₂) (w : Wire n g₁) :
    liftWire (le_trans h (Nat.le_succ g₂)) w = (liftWire h w).castSucc := by
  rw [← liftWire_succ, liftWire_trans]

private theorem lines_gate_last_wires {σ : Signature} {n g : ℕ}
    (p : Program σ n g) (line : Line σ n g)
    (i : Fin (σ.Arity ((p.gate line).lines (Fin.last g)).op)) :
    ((p.gate line).lines (Fin.last g)).wires i =
      (line.wires ⟨i.val,
        lt_of_lt_of_eq i.isLt (by rw [Program.lines_gate_last]; rfl)⟩).castSucc := by
  have h : ∀ (L : Line σ n (g + 1)) (hL : L = line.mapWires Wire.Renaming.castSucc.apply)
      (i : Fin (σ.Arity L.op)),
      L.wires i = (line.wires ⟨i.val,
        lt_of_lt_of_eq i.isLt (by rw [hL]; rfl)⟩).castSucc := by
    rintro L rfl i
    rfl
  exact h _ (Program.lines_gate_last p line) i

private theorem trace_eq_spPoly {K : Type*} [CommSemiring K] {n g : ℕ}
    (p : Program (sigmaPiSignature K) n g) (w : Wire n g) :
    p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w = spPoly p w :=
  spCircuit_polynomial_eq_spPoly { size := g, program := p, outputs := fun _ ↦ w }

/-- Shift a wire in `Wire n gSub` upward by `g` gates into `Wire n (g + gSub)`. -/
def shiftWire {n : ℕ} (g : ℕ) {gSub : ℕ} : Wire n gSub → Wire n (g + gSub)
  | .input i => .input i
  | .gate k => .gate ⟨g + k.val, Nat.add_lt_add_left k.isLt g⟩

/-- Shift all input wires of a `Line` upward by `g` gates. -/
def shiftLine {σ : Signature} {n : ℕ} (g : ℕ) {gSub : ℕ} (line : Line σ n gSub) :
    Line σ n (g + gSub) where
  op := line.op
  wires := fun a ↦ shiftWire g (line.wires a)

/-- Concatenate a subprogram `sub` directly after an existing program `prog`. -/
def appendProgram {σ : Signature} {n g : ℕ} (prog : Program σ n g) :
    {gSub : ℕ} → Program σ n gSub → Program σ n (g + gSub)
  | 0, .empty => prog
  | _ + 1, .gate sub line => (appendProgram prog sub).gate (shiftLine g line)

private theorem shiftWire_castSucc {n g gSub : ℕ} (w : Wire n gSub) :
    shiftWire g w.castSucc = (shiftWire g w).castSucc := by
  cases w <;> rfl

/-- `appendProgram prog sub` extends `prog`. -/
theorem appendProgram_extends {σ : Signature} {n g gSub : ℕ}
    (prog : Program σ n g) (sub : Program σ n gSub) :
    ProgExtends prog (appendProgram prog sub) := by
  induction sub with
  | empty => exact ProgExtends.refl prog
  | gate sub' line ih => exact ih.trans (ProgExtends.gate _ _)

/-- Evaluation of `appendProgram prog sub` on a shifted wire equals evaluation of `sub`. -/
theorem trace_appendProgram_shiftWire {σ : Signature} {n g gSub : ℕ} {U : Type*}
    (prog : Program σ n g) (sub : Program σ n gSub) (I : Interpretation σ U) (x : Fin n → U)
    (w : Wire n gSub) :
    (appendProgram prog sub).trace I x (shiftWire g w) = sub.trace I x w := by
  induction sub with
  | empty =>
    cases w with
    | input i => simp [appendProgram, shiftWire, Program.trace_input]
    | gate k => exact k.elim0
  | @gate gSub' sub' line ih =>
    induction w using Wire.lastCases with
    | last =>
      have hlast : shiftWire g (.gate (Fin.last gSub') : Wire n (gSub' + 1)) =
          .gate (Fin.last (g + gSub')) := by
        simp only [shiftWire, Fin.last]
      rw [hlast]
      change ((appendProgram prog sub').gate (shiftLine g line)).trace I x
          (.gate (Fin.last (g + gSub'))) = (sub'.gate line).trace I x (.gate (Fin.last gSub'))
      rw [Program.trace_gate_last, Program.trace_gate_last]
      simp only [shiftLine]
      congr 1
      funext a
      exact ih (line.wires a)
    | castSucc w' =>
      rw [shiftWire_castSucc]
      change ((appendProgram prog sub').gate (shiftLine g line)).trace I x
          (shiftWire g w').castSucc = (sub'.gate line).trace I x w'.castSucc
      rw [Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact ih w'

/-- `spPoly` of a shifted wire in `appendProgram prog sub` equals its `spPoly` in `sub`. -/
theorem spPoly_appendProgram_shiftWire {K : Type*} [CommSemiring K] {n g gSub : ℕ}
    (prog : Program (sigmaPiSignature K) n g) (sub : Program (sigmaPiSignature K) n gSub)
    (w : Wire n gSub) :
    spPoly (appendProgram prog sub) (shiftWire g w) = spPoly sub w := by
  rw [← trace_eq_spPoly, ← trace_eq_spPoly]
  exact trace_appendProgram_shiftWire prog sub _ _ w

/-- Weighted depth of a shifted wire in `appendProgram prog sub` equals its weighted depth in
`sub`. -/
theorem wireDepthsWith_appendProgram_shiftWire {σ : Signature} {n g gSub : ℕ}
    (prog : Program σ n g) (sub : Program σ n gSub) (cost : σ.Op → ℕ) (w : Wire n gSub) :
    (appendProgram prog sub).wireDepthsWith cost (shiftWire g w) = sub.wireDepthsWith cost w := by
  induction sub with
  | empty =>
    cases w with
    | input i => simp [appendProgram, shiftWire, Program.wireDepthsWith_input]
    | gate k => exact k.elim0
  | @gate gSub' sub' line ih =>
    induction w using Wire.lastCases with
    | last =>
      have hlast : shiftWire g (.gate (Fin.last gSub') : Wire n (gSub' + 1)) =
          .gate (Fin.last (g + gSub')) := by
        simp only [shiftWire, Fin.last]
      rw [hlast, Program.wireDepthsWith_gateWire, Program.wireDepthsWith_gateWire]
      change ((appendProgram prog sub').gate (shiftLine g line)).depthsWith cost
          (Fin.last (g + gSub')) = (sub'.gate line).depthsWith cost (Fin.last gSub')
      rw [Program.depthsWith_gate_last, Program.depthsWith_gate_last,
        Line.depthWith_eq_sup, Line.depthWith_eq_sup]
      simp only [shiftLine]
      congr 1
      exact Finset.sup_congr rfl fun a _ ↦ ih (line.wires a)
    | castSucc w' =>
      rw [shiftWire_castSucc]
      change ((appendProgram prog sub').gate (shiftLine g line)).wireDepthsWith cost
          (shiftWire g w').castSucc = (sub'.gate line).wireDepthsWith cost w'.castSucc
      rw [Program.wireDepthsWith_gate_castSucc, Program.wireDepthsWith_gate_castSucc]
      exact ih w'

/-- Gate operation symbol of a shifted gate in `appendProgram prog sub`. -/
theorem lines_op_appendProgram_shift {σ : Signature} {n g gSub : ℕ}
    (prog : Program σ n g) (sub : Program σ n gSub) (k : Fin gSub) :
    ((appendProgram prog sub).lines ⟨g + k.val, Nat.add_lt_add_left k.isLt g⟩).op =
      (sub.lines k).op := by
  induction sub with
  | empty => exact k.elim0
  | @gate gSub' sub' line ih =>
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · change (((appendProgram prog sub').gate (shiftLine g line)).lines
          (Fin.last (g + gSub'))).op = ((sub'.gate line).lines (Fin.last gSub')).op
      rw [Program.lines_gate_last, Program.lines_gate_last]; rfl
    · change (((appendProgram prog sub').gate (shiftLine g line)).lines
          (Fin.castSucc ⟨g + k'.val, Nat.add_lt_add_left k'.isLt g⟩)).op =
        ((sub'.gate line).lines k'.castSucc).op
      rw [Program.lines_gate_castSucc, Program.lines_gate_castSucc]
      exact ih k'

/-- Edge count is additive under `appendProgram`. -/
theorem edgeCountProgram_appendProgram {σ : Signature} {n g gSub : ℕ}
    (prog : Program σ n g) (sub : Program σ n gSub) :
    edgeCountProgram (appendProgram prog sub) = edgeCountProgram prog + edgeCountProgram sub := by
  induction sub with
  | empty => simp [appendProgram, edgeCountProgram_empty]
  | gate sub' line ih =>
    simp only [appendProgram, edgeCountProgram_gate, shiftLine, ih]
    omega

/-- Every gate of `appendProgram prog sub` inherits its `spVarVec` from either `prog` or `sub`. -/
theorem spVarVec_appendProgram_gate {K : Type*} {n g gSub : ℕ}
    (prog : Program (sigmaPiSignature K) n g) (sub : Program (sigmaPiSignature K) n gSub)
    (k : Fin (g + gSub)) :
    (∃ k₁ : Fin g, spVarVec (appendProgram prog sub) (.gate k) = spVarVec prog (.gate k₁)) ∨
      ∃ k₂ : Fin gSub, spVarVec (appendProgram prog sub) (.gate k) = spVarVec sub (.gate k₂) := by
  by_cases hlt : k.val < g
  · left
    refine ⟨⟨k.val, hlt⟩, ?_⟩
    have hlift : (Wire.gate k : Wire n (g + gSub)) =
        liftWire (appendProgram_extends prog sub).le (.gate ⟨k.val, hlt⟩) := by
      rw [liftWire_gate]
    rw [hlift]
    exact (appendProgram_extends prog sub).spVarVec_liftWire (.gate ⟨k.val, hlt⟩)
  · right
    have hsub : k.val - g < gSub := by omega
    refine ⟨⟨k.val - g, hsub⟩, ?_⟩
    have hsh : (Wire.gate k : Wire n (g + gSub)) = shiftWire g (.gate ⟨k.val - g, hsub⟩) := by
      simp only [shiftWire]
      congr 1
      ext
      dsimp only
      omega
    rw [hsh, spVarVec_eq_trace, spVarVec_eq_trace]
    exact trace_appendProgram_shiftWire prog sub _ _ _

/-! ### Shared-subcircuit sum-of-products composition (`composeSumProd`) -/

/-- Append a list of subcircuits indexed by keys `W : List α`, recording the output wire of each
key `a ∈ W` inside the combined program. -/
private noncomputable def appendSubList {K : Type*} [CommSemiring K] {n : ℕ} {α : Type*}
    [DecidableEq α] (sub : α → SPCircuit K n) (V : Fin n → ℕ)
    (dP dD subG subE : ℕ) :
    (W : List α) →
    (∀ a ∈ W, ∀ k : Fin (sub a).size, spVarVec (sub a).program (.gate k) ≤ V) →
    (∀ a ∈ W, (sub a).productDepth ≤ dP) →
    (∀ a ∈ W, (sub a).depth ≤ dD) →
    (∀ a ∈ W, (sub a).size ≤ subG) →
    (∀ a ∈ W, edgeCount (sub a) ≤ subE) →
    { r : Σ g : ℕ, Program (sigmaPiSignature K) n g × ((a : α) → a ∈ W → Wire n g) //
      (∀ (a : α) (ha : a ∈ W),
        spPoly r.2.1 (r.2.2 a ha) = (sub a).polynomial ∧
        spVarVec r.2.1 (r.2.2 a ha) = spVarVec (sub a).program ((sub a).outputs 0) ∧
        r.2.1.wireDepthsWith SigmaPiOp.mulCost (r.2.2 a ha) ≤ dP ∧
        r.2.1.wireDepthsWith 1 (r.2.2 a ha) ≤ dD ∧
        (∀ (k₀ : Fin (sub a).size), (sub a).outputs 0 = .gate k₀ →
          ∃ k : Fin r.1, r.2.2 a ha = .gate k ∧
            (r.2.1.lines k).op = ((sub a).program.lines k₀).op)) ∧
      (∀ k : Fin r.1, spVarVec r.2.1 (.gate k) ≤ V) ∧
      r.1 ≤ W.length * subG ∧
      edgeCountProgram r.2.1 ≤ W.length * subE }
  | [], _, _, _, _, _ =>
    ⟨⟨0, .empty, fun _ h ↦ False.elim (List.not_mem_nil h)⟩,
      fun _ h ↦ False.elim (List.not_mem_nil h),
      fun k ↦ k.elim0, by simp, by simp [edgeCountProgram_empty]⟩
  | a₀ :: rest, hV, hdP, hdD, hG, hE =>
    let rRest := appendSubList sub V dP dD subG subE rest
      (fun a ha ↦ hV a (by simp [ha])) (fun a ha ↦ hdP a (by simp [ha]))
      (fun a ha ↦ hdD a (by simp [ha])) (fun a ha ↦ hG a (by simp [ha]))
      (fun a ha ↦ hE a (by simp [ha]))
    let prog' := appendProgram rRest.1.2.1 (sub a₀).program
    let ext := appendProgram_extends rRest.1.2.1 (sub a₀).program
    let wMap : (a : α) → a ∈ a₀ :: rest → Wire n (rRest.1.1 + (sub a₀).size) :=
      fun a ha ↦
        if h : a = a₀ then
          shiftWire rRest.1.1 ((sub a₀).outputs 0)
        else
          liftWire ext.le (rRest.1.2.2 a ((List.mem_cons.mp ha).resolve_left h))
    ⟨⟨rRest.1.1 + (sub a₀).size, prog', wMap⟩, by
      refine ⟨fun a ha ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
      · by_cases h : a = a₀
        · subst h
          simp only [wMap, ↓reduceDIte]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [spPoly_appendProgram_shiftWire, spCircuit_polynomial_eq_spPoly]
          · rw [spVarVec_eq_trace, spVarVec_eq_trace]
            exact trace_appendProgram_shiftWire rRest.1.2.1 (sub a).program _ _ _
          · rw [wireDepthsWith_appendProgram_shiftWire]
            exact le_trans
              (Circuit.wireDepthsWith_outputs_le_depthWith SigmaPiOp.mulCost (sub a) 0)
              (hdP a (by simp))
          · rw [wireDepthsWith_appendProgram_shiftWire]
            have h1 := Circuit.wireDepthsWith_outputs_le_depthWith 1 (sub a) 0
            rw [Circuit.depthWith_one] at h1
            exact le_trans h1 (hdD a (by simp))
          · intro k₀ hk₀
            refine ⟨⟨rRest.1.1 + k₀.val, Nat.add_lt_add_left k₀.isLt _⟩, ?_, ?_⟩
            · rw [hk₀]; rfl
            · exact lines_op_appendProgram_shift rRest.1.2.1 (sub a).program k₀
        · simp only [wMap, h, ↓reduceDIte]
          have hmem : a ∈ rest := (List.mem_cons.mp ha).resolve_left h
          have hspec := rRest.2.1 a hmem
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [ext.spPoly_liftWire]; exact hspec.1
          · rw [ext.spVarVec_liftWire]; exact hspec.2.1
          · rw [ext.wireDepthsWith_liftWire]; exact hspec.2.2.1
          · rw [ext.wireDepthsWith_liftWire]; exact hspec.2.2.2.1
          · intro k₀ hk₀
            rcases hspec.2.2.2.2 k₀ hk₀ with ⟨k, hwk, hop⟩
            refine ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt ext.le⟩, ?_, ?_⟩
            · rw [hwk, liftWire_gate]
            · rw [ext.lines_op k, hop]
      · rcases spVarVec_appendProgram_gate rRest.1.2.1 (sub a₀).program k with
          ⟨k₁, hk₁⟩ | ⟨k₂, hk₂⟩
        · rw [hk₁]; exact rRest.2.2.1 k₁
        · rw [hk₂]; exact hV a₀ (by simp) k₂
      · have h1 := rRest.2.2.2.1
        have h2 := hG a₀ (by simp)
        simp only [List.length_cons, Nat.succ_mul]
        omega
      · have h1 := rRest.2.2.2.2
        have h2 := hE a₀ (by simp)
        rw [edgeCount_eq] at h2
        rw [edgeCountProgram_appendProgram]
        simp only [List.length_cons, Nat.succ_mul]
        omega⟩

/-- Result of pushing one product gate per summand in `terms`. -/
private structure PushProdResult {K : Type*} [CommSemiring K] {n : ℕ} {α : Type*}
    (V : Fin n → ℕ) (dP dD maxProdLen : ℕ) {g₀ : ℕ}
    (prog₀ : Program (sigmaPiSignature K) n g₀)
    (wireOf : α → Wire n g₀) (fPoly : α → MvPolynomial (Fin n) K)
    (terms : List (K × List α)) where
  size' : ℕ
  prog' : Program (sigmaPiSignature K) n size'
  prodIdx : Fin terms.length → Fin size'
  ext : ProgExtends prog₀ prog'
  poly_eq : ∀ ℓ : Fin terms.length,
    spPoly prog' (.gate (prodIdx ℓ)) = ((terms.get ℓ).2.map fPoly).prod
  mulDepth_le : ∀ ℓ : Fin terms.length,
    prog'.wireDepthsWith SigmaPiOp.mulCost (.gate (prodIdx ℓ)) ≤ dP + 1
  depth_le : ∀ ℓ : Fin terms.length,
    prog'.wireDepthsWith 1 (.gate (prodIdx ℓ)) ≤ dD + 1
  lines_eq : ∀ ℓ : Fin terms.length,
    prog'.lines (prodIdx ℓ) =
      { op := .mul (terms.get ℓ).2.length
        wires := fun j ↦ liftWire ext.le (wireOf ((terms.get ℓ).2.get j)) }
  var_le : ∀ k : Fin size', spVarVec prog' (.gate k) ≤ V
  size_eq : size' = g₀ + terms.length
  edge_le : edgeCountProgram prog' ≤ edgeCountProgram prog₀ + terms.length * maxProdLen

/-- Push one product gate per summand in `terms`, returning the extended program and product gate
indices. -/
private noncomputable def pushProdList {K : Type*} [CommSemiring K] {n : ℕ} {α : Type*}
    (V : Fin n → ℕ) (dP dD maxProdLen : ℕ)
    {g₀ : ℕ} (prog₀ : Program (sigmaPiSignature K) n g₀)
    (hV₀ : ∀ k : Fin g₀, spVarVec prog₀ (.gate k) ≤ V)
    (wireOf : α → Wire n g₀)
    (fPoly : α → MvPolynomial (Fin n) K) (fVar : α → (Fin n → ℕ)) :
    (terms : List (K × List α)) →
    (∀ p ∈ terms, p.2.length ≤ maxProdLen) →
    (∀ p ∈ terms, ∀ a ∈ p.2,
      spPoly prog₀ (wireOf a) = fPoly a ∧
      spVarVec prog₀ (wireOf a) ≤ fVar a ∧
      prog₀.wireDepthsWith SigmaPiOp.mulCost (wireOf a) ≤ dP ∧
      prog₀.wireDepthsWith 1 (wireOf a) ≤ dD) →
    (∀ p ∈ terms, ∀ i, (p.2.map fun a ↦ fVar a i).sum ≤ V i) →
    PushProdResult V dP dD maxProdLen prog₀ wireOf fPoly terms
  | [], _, _, _ =>
    { size' := g₀
      prog' := prog₀
      prodIdx := Fin.elim0
      ext := ProgExtends.refl prog₀
      poly_eq := fun ℓ ↦ ℓ.elim0
      mulDepth_le := fun ℓ ↦ ℓ.elim0
      depth_le := fun ℓ ↦ ℓ.elim0
      lines_eq := fun ℓ ↦ ℓ.elim0
      var_le := hV₀
      size_eq := by simp
      edge_le := by simp }
  | p₀ :: rest, hlen, hwire, hsumV => by
    rcases pushProdList V dP dD maxProdLen prog₀ hV₀ wireOf fPoly fVar rest
      (fun p hp ↦ hlen p (by simp [hp]))
      (fun p hp ↦ hwire p (by simp [hp]))
      (fun p hp ↦ hsumV p (by simp [hp])) with
      ⟨gR, progR, idxR, extR, hpolyR, hmulDR, hdepR, hlinesR, hvarR, hszR, hedgeR⟩
    let line : Line (sigmaPiSignature K) n gR :=
      ⟨.mul p₀.2.length, fun j ↦ liftWire extR.le (wireOf (p₀.2.get j))⟩
    let prog' := progR.gate line
    let extStep := ProgExtends.gate progR line
    let extAll := extR.trans extStep
    let prodIdx : Fin (rest.length + 1) → Fin (gR + 1) :=
      Fin.cons (Fin.last gR) (fun ℓ ↦ (idxR ℓ).castSucc)
    have hp₀w := hwire p₀ (by simp)
    refine
      { size' := gR + 1
        prog' := prog'
        prodIdx := prodIdx
        ext := extAll
        poly_eq := fun ℓ ↦ ?_
        mulDepth_le := fun ℓ ↦ ?_
        depth_le := fun ℓ ↦ ?_
        lines_eq := fun ℓ ↦ ?_
        var_le := fun k ↦ ?_
        size_eq := ?_
        edge_le := ?_ }
    · refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
      · simp only [prodIdx, Fin.cons_zero]
        rw [spPoly_gate_last, sigmaPiInterpretationWith_mul]
        simp only [line, extR.spPoly_liftWire]
        have hprod : (∏ j : Fin p₀.2.length, spPoly prog₀ (wireOf (p₀.2.get j))) =
            ∏ j : Fin p₀.2.length, fPoly (p₀.2.get j) :=
          Finset.prod_congr rfl fun j _ ↦ (hp₀w (p₀.2.get j) (List.get_mem _ _)).1
        rw [hprod]
        exact prod_univ_get_eq_list_prod p₀.2 fPoly
      · simp only [prodIdx, Fin.cons_succ]
        rw [show Wire.gate (idxR ℓ').castSucc = (Wire.gate (idxR ℓ')).castSucc from rfl,
          spPoly_gate_castSucc]
        exact hpolyR ℓ'
    · refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
      · simp only [prodIdx, Fin.cons_zero]
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
        simp only [line, SigmaPiOp.mulCost_mul, extR.wireDepthsWith_liftWire]
        refine Nat.add_le_add_right (Finset.sup_le fun j _ ↦ ?_) 1
        exact (hp₀w (p₀.2.get j) (List.get_mem _ _)).2.2.1
      · simp only [prodIdx, Fin.cons_succ]
        rw [show Wire.gate (idxR ℓ').castSucc = (Wire.gate (idxR ℓ')).castSucc from rfl,
          Program.wireDepthsWith_gate_castSucc]
        exact hmulDR ℓ'
    · refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
      · simp only [prodIdx, Fin.cons_zero]
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
        simp only [line, Pi.one_apply, extR.wireDepthsWith_liftWire]
        refine Nat.add_le_add_right (Finset.sup_le fun j _ ↦ ?_) 1
        exact (hp₀w (p₀.2.get j) (List.get_mem _ _)).2.2.2
      · simp only [prodIdx, Fin.cons_succ]
        rw [show Wire.gate (idxR ℓ').castSucc = (Wire.gate (idxR ℓ')).castSucc from rfl,
          Program.wireDepthsWith_gate_castSucc]
        exact hdepR ℓ'
    · refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
      · simp only [prodIdx, Fin.cons_zero, prog', Program.lines_gate_last]
        refine Line.ext rfl ?_
        funext j
        exact (liftWire_trans_succ extR.le _).symm
      · simp only [prodIdx, Fin.cons_succ, prog', Program.lines_gate_castSucc, hlinesR ℓ']
        refine Line.ext rfl ?_
        funext j
        exact (liftWire_trans_succ extR.le _).symm
    · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · intro i
        rw [spVarVec_gate_last]
        simp only [line, varOpSP_mul, extR.spVarVec_liftWire]
        have hle1 : (∑ j : Fin p₀.2.length, spVarVec prog₀ (wireOf (p₀.2.get j)) i) ≤
            ∑ j : Fin p₀.2.length, fVar (p₀.2.get j) i :=
          Finset.sum_le_sum fun j _ ↦ (hp₀w (p₀.2.get j) (List.get_mem _ _)).2.1 i
        rw [sum_univ_get_eq_list_sum (f := fun a ↦ fVar a i)] at hle1
        exact le_trans hle1 (hsumV p₀ (by simp) i)
      · rw [show Wire.gate k'.castSucc = (Wire.gate k').castSucc from rfl, spVarVec_gate_castSucc]
        exact hvarR k'
    · simp only [List.length_cons]
      omega
    · have h2 := hlen p₀ (by simp)
      simp only [prog', edgeCountProgram_gate, line, sigmaPiSignature, SigmaPiOp.arity,
        List.length_cons, Nat.succ_mul]
      omega

/-- Program of `m` nullary product gates (`.mul 0`, each computing `1`). -/
private def emptyProdProg (K : Type*) (n : ℕ) : (m : ℕ) → Program (sigmaPiSignature K) n m
  | 0 => .empty
  | m + 1 => (emptyProdProg K n m).gate ⟨.mul 0, Fin.elim0⟩

private theorem emptyProdProg_poly {K : Type*} [CommSemiring K] {n : ℕ} :
    ∀ (m : ℕ) (k : Fin m), spPoly (emptyProdProg K n m) (.gate k) = 1
  | 0, k => k.elim0
  | m + 1, k => by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp only [emptyProdProg, spPoly_gate_last, sigmaPiInterpretationWith_mul]; simp
    · rw [show Wire.gate k'.castSucc = (Wire.gate k').castSucc from rfl,
        emptyProdProg, spPoly_gate_castSucc]
      exact emptyProdProg_poly m k'

private theorem emptyProdProg_var {K : Type*} {n : ℕ} :
    ∀ (m : ℕ) (k : Fin m), spVarVec (emptyProdProg K n m) (.gate k) = 0
  | 0, k => k.elim0
  | m + 1, k => by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · funext i; simp only [emptyProdProg, spVarVec_gate_last, varOpSP_mul]; simp
    · rw [show Wire.gate k'.castSucc = (Wire.gate k').castSucc from rfl,
        emptyProdProg, spVarVec_gate_castSucc]
      exact emptyProdProg_var m k'

private theorem emptyProdProg_op {K : Type*} {n : ℕ} :
    ∀ (m : ℕ) (k : Fin m), ((emptyProdProg K n m).lines k).op = .mul 0
  | 0, k => k.elim0
  | m + 1, k => by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp only [emptyProdProg, Program.lines_gate_last]; rfl
    · simp only [emptyProdProg, Program.lines_gate_castSucc]
      exact emptyProdProg_op m k'

private theorem emptyProdProg_dep {K : Type*} {n : ℕ} (cost : SigmaPiOp K → ℕ) :
    ∀ (m : ℕ) (k : Fin m), (emptyProdProg K n m).depthsWith cost k = cost (.mul 0)
  | 0, k => k.elim0
  | m + 1, k => by
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · simp only [emptyProdProg, Program.depthsWith_gate_last, Line.depthWith_eq_sup]; simp
    · simp only [emptyProdProg, Program.depthsWith_gate_castSucc]
      exact emptyProdProg_dep cost m k'

private theorem emptyProdProg_edge {K : Type*} {n : ℕ} :
    ∀ (m : ℕ), edgeCountProgram (emptyProdProg K n m) = 0
  | 0 => edgeCountProgram_empty
  | m + 1 => by
    simp [emptyProdProg, edgeCountProgram_gate, sigmaPiSignature, SigmaPiOp.arity,
      emptyProdProg_edge m]

/-- Shared-subcircuit top-layer compiler: given a list of distinct bottom keys `W`, a family of
subcircuits `sub : α → SPCircuit K n` for `W`, and a sum-of-products list `terms` over `W`,
builds a single `SPCircuit` sharing one copy of `sub a` per `a ∈ W`, adding `terms.length` product
gates and `1` top sum gate. -/
noncomputable def composeSumProd {K : Type*} [CommSemiring K] {n : ℕ} {α : Type*} [DecidableEq α]
    (W : List α) (sub : α → SPCircuit K n) (fPoly : α → MvPolynomial (Fin n) K)
    (fVar : α → (Fin n → ℕ)) (V : Fin n → ℕ) (dP dD subG subE maxProdLen : ℕ)
    (terms : List (K × List α))
    (hsubPoly : ∀ a ∈ W, (sub a).polynomial = fPoly a)
    (hsubVar : ∀ a ∈ W, spVarVec (sub a).program ((sub a).outputs 0) ≤ fVar a)
    (hsubGateV : ∀ a ∈ W, ∀ k : Fin (sub a).size, spVarVec (sub a).program (.gate k) ≤ V)
    (hdP : ∀ a ∈ W, (sub a).productDepth ≤ dP)
    (hdD : ∀ a ∈ W, (sub a).depth ≤ dD)
    (hG : ∀ a ∈ W, (sub a).size ≤ subG)
    (hE : ∀ a ∈ W, edgeCount (sub a) ≤ subE)
    (hmemW : ∀ p ∈ terms, ∀ a ∈ p.2, a ∈ W)
    (hprodLen : ∀ p ∈ terms, p.2.length ≤ maxProdLen)
    (hsumV : ∀ p ∈ terms, ∀ i, (p.2.map fun a ↦ fVar a i).sum ≤ V i)
    (hOutAdd : ∀ a ∈ W, ∃ (k₀ : Fin (sub a).size) (bm : ℕ) (bc : Fin bm → K),
      (sub a).outputs 0 = .gate k₀ ∧ ((sub a).program.lines k₀).op = .add bm bc)
    (S : Set (MvPolynomial (Fin n) K)) (t : ℕ)
    (hInS : ∀ a ∈ W, fPoly a ∈ S ∧ varWeight (fVar a) ≤ t) :
    { C' : SPCircuit K n //
      C'.polynomial = (terms.map fun p ↦ C p.1 * (p.2.map fPoly).prod).sum ∧
      C'.productDepth ≤ dP + 1 ∧
      C'.depth ≤ dD + 2 ∧
      (∀ k : Fin C'.size, spVarVec C'.program (.gate k) ≤ V) ∧
      C'.size ≤ W.length * subG + terms.length + 1 ∧
      edgeCount C' ≤ W.length * subE + terms.length * maxProdLen + terms.length ∧
      (∃ (k₀ : Fin C'.size) (bm : ℕ) (bc : Fin bm → K),
        C'.outputs 0 = .gate k₀ ∧ (C'.program.lines k₀).op = .add bm bc) ∧
      (dP ≤ 1 → dD ≤ 2 → IsSPSPBounded t terms.length S C') } := by
  classical
  let rSub := appendSubList sub V dP dD subG subE W hsubGateV hdP hdD hG hE
  by_cases hW : W = []
  · have hemp : ∀ p ∈ terms, p.2 = [] := fun p hp ↦ by
      rcases hl : p.2 with _ | ⟨a, _⟩
      · rfl
      · exfalso
        have := hmemW p hp a (by rw [hl]; simp)
        rw [hW] at this; cases this
    let progProd := emptyProdProg K n terms.length
    let topC : Fin terms.length → K := fun ℓ ↦ (terms.get ℓ).1
    let topLine : Line (sigmaPiSignature K) n terms.length :=
      ⟨.add terms.length topC, fun ℓ ↦ .gate ℓ⟩
    let progFin := progProd.gate topLine
    let C' : SPCircuit K n :=
      { size := terms.length + 1
        program := progFin
        outputs := fun _ ↦ .gate (Fin.last terms.length) }
    have hpd : C'.productDepth ≤ dP + 1 := by
      change C'.depthWith SigmaPiOp.mulCost ≤ dP + 1
      rw [Circuit.depthWith_le_iff]
      intro j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      change progFin.wireDepthsWith SigmaPiOp.mulCost (.gate (Fin.last terms.length)) ≤ dP + 1
      rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
      simp only [topLine, SigmaPiOp.mulCost_add, add_zero, Program.wireDepthsWith_gateWire,
        progProd, emptyProdProg_dep, SigmaPiOp.mulCost_mul]
      exact Finset.sup_le fun _ _ ↦ by omega
    have hd : C'.depth ≤ dD + 2 := by
      rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
      intro j
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      change progFin.wireDepthsWith 1 (.gate (Fin.last terms.length)) ≤ dD + 2
      rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
      simp only [topLine, Pi.one_apply, Program.wireDepthsWith_gateWire, progProd,
        emptyProdProg_dep]
      have hsup : (Finset.univ.sup fun _ : Fin terms.length ↦ (1 : ℕ)) ≤ 1 :=
        Finset.sup_le fun _ _ ↦ le_rfl
      exact le_trans (Nat.add_le_add_right hsup 1) (by omega)
    refine ⟨C', ?_, hpd, hd, ?_, ?_, ?_,
      ⟨Fin.last terms.length, terms.length, topC, rfl,
        by simp [C', progFin, Program.lines_gate_last, topLine]⟩, ?_⟩
    · rw [spCircuit_polynomial_eq_spPoly]
      change spPoly (progProd.gate topLine) (.gate (Fin.last terms.length)) = _
      rw [spPoly_gate_last, sigmaPiInterpretationWith_add]
      simp only [topLine, topC, progProd, emptyProdProg_poly, mul_one]
      rw [sum_univ_get_eq_list_sum terms (fun p : K × List α ↦ MvPolynomial.C p.1)]
      congr 1
      refine List.map_congr_left fun p hp ↦ ?_
      rw [hemp p hp]; simp
    · intro k i
      refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · change spVarVec (progProd.gate topLine) (.gate (Fin.last terms.length)) i ≤ V i
        rw [spVarVec_gate_last]
        simp only [topLine, varOpSP_add, progProd, emptyProdProg_var, Pi.zero_apply]
        exact Finset.sup_le fun _ _ ↦ Nat.zero_le _
      · change spVarVec (progProd.gate topLine) (Wire.gate k').castSucc i ≤ V i
        rw [spVarVec_gate_castSucc, emptyProdProg_var, Pi.zero_apply]
        exact Nat.zero_le _
    · simp [C']
    · rw [edgeCount_eq]
      simp only [C', progFin, edgeCountProgram_gate, topLine, sigmaPiSignature, SigmaPiOp.arity,
        progProd, emptyProdProg_edge]
      omega
    · intro hdP1 hdD2
      refine ⟨by omega, by omega, Fin.last terms.length, topC, rfl,
        by simp [C', progFin, Program.lines_gate_last, topLine], ?_⟩
      intro i
      have hi : i.val < terms.length := by
        have := i.isLt
        simp only [C', progFin, Program.lines_gate_last, topLine, sigmaPiSignature,
          SigmaPiOp.arity] at this
        exact this
      let ℓ : Fin terms.length := ⟨i.val, hi⟩
      refine ⟨ℓ.castSucc, 0, ?_, ?_, ?_⟩
      · exact lines_gate_last_wires progProd topLine i
      · simp only [C', progFin, Program.lines_gate_castSucc, progProd]
        exact emptyProdProg_op terms.length ℓ
      · intro j
        exfalso
        have hop : (C'.program.lines ℓ.castSucc).op = .mul 0 := by
          simp only [C', progFin, Program.lines_gate_castSucc, progProd]
          exact emptyProdProg_op terms.length ℓ
        have hj0 : j.val < 0 := lt_of_lt_of_eq j.isLt (by rw [hop])
        omega
  · -- Nonempty `W = a₀ :: _`: pick default wire `wDef := rSub.1.2.2 a₀ _`
    rcases hWcons : W with _ | ⟨a₀, Wrest⟩
    · exact absurd hWcons hW
    · have ha₀W : a₀ ∈ W := by rw [hWcons]; simp
      let wDef : Wire n rSub.1.1 := rSub.1.2.2 a₀ ha₀W
      let wireOf : α → Wire n rSub.1.1 := fun a ↦
        if ha : a ∈ W then rSub.1.2.2 a ha else wDef
      have hwireSpec : ∀ a ∈ W,
          spPoly rSub.1.2.1 (wireOf a) = fPoly a ∧
          spVarVec rSub.1.2.1 (wireOf a) ≤ fVar a ∧
          rSub.1.2.1.wireDepthsWith SigmaPiOp.mulCost (wireOf a) ≤ dP ∧
          rSub.1.2.1.wireDepthsWith 1 (wireOf a) ≤ dD := fun a ha ↦ by
        simp only [wireOf, ha, ↓reduceDIte]
        have hs := rSub.2.1 a ha
        exact ⟨hs.1.trans (hsubPoly a ha), hs.2.1 ▸ hsubVar a ha, hs.2.2.1, hs.2.2.2.1⟩
      let rProd := pushProdList V dP dD maxProdLen rSub.1.2.1 rSub.2.2.1 wireOf fPoly fVar terms
        hprodLen (fun p hp a ha ↦ hwireSpec a (hmemW p hp a ha)) hsumV
      let topC : Fin terms.length → K := fun ℓ ↦ (terms.get ℓ).1
      let topLine : Line (sigmaPiSignature K) n rProd.size' :=
        ⟨.add terms.length topC, fun ℓ ↦ .gate (rProd.prodIdx ℓ)⟩
      let progFin := rProd.prog'.gate topLine
      let extTop := ProgExtends.gate rProd.prog' topLine
      let extAll := rProd.ext.trans extTop
      let C' : SPCircuit K n :=
        { size := rProd.size' + 1
          program := progFin
          outputs := fun _ ↦ .gate (Fin.last rProd.size') }
      have hpd : C'.productDepth ≤ dP + 1 := by
        change C'.depthWith SigmaPiOp.mulCost ≤ dP + 1
        rw [Circuit.depthWith_le_iff]
        intro j; have hj : j = 0 := Fin.eq_zero j; subst hj
        change progFin.wireDepthsWith SigmaPiOp.mulCost (.gate (Fin.last rProd.size')) ≤ dP + 1
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
        simp only [topLine, SigmaPiOp.mulCost_add, add_zero]
        exact Finset.sup_le fun ℓ _ ↦ rProd.mulDepth_le ℓ
      have hd : C'.depth ≤ dD + 2 := by
        rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
        intro j; have hj : j = 0 := Fin.eq_zero j; subst hj
        change progFin.wireDepthsWith 1 (.gate (Fin.last rProd.size')) ≤ dD + 2
        rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
        simp only [topLine, Pi.one_apply]
        have hsup : (Finset.univ.sup fun ℓ : Fin terms.length ↦
            rProd.prog'.wireDepthsWith 1 (.gate (rProd.prodIdx ℓ))) ≤ dD + 1 :=
          Finset.sup_le fun ℓ _ ↦ rProd.depth_le ℓ
        exact Nat.add_le_add_right hsup 1
      refine ⟨C', ?_, hpd, hd, ?_, ?_, ?_,
        ⟨Fin.last rProd.size', terms.length, topC, rfl,
          by simp [C', progFin, Program.lines_gate_last, topLine]⟩, ?_⟩
      · rw [spCircuit_polynomial_eq_spPoly]
        change spPoly (rProd.prog'.gate topLine) (.gate (Fin.last rProd.size')) = _
        rw [spPoly_gate_last, sigmaPiInterpretationWith_add]
        simp only [topLine, topC]
        have hcongr : (∑ ℓ : Fin terms.length,
            MvPolynomial.C (terms.get ℓ).1 * spPoly rProd.prog' (.gate (rProd.prodIdx ℓ))) =
            ∑ ℓ : Fin terms.length,
              MvPolynomial.C (terms.get ℓ).1 * ((terms.get ℓ).2.map fPoly).prod :=
          Finset.sum_congr rfl fun ℓ _ ↦
            congrArg (MvPolynomial.C (terms.get ℓ).1 * ·) (rProd.poly_eq ℓ)
        rw [hcongr]
        exact sum_univ_get_eq_list_sum terms fun p ↦ MvPolynomial.C p.1 * (p.2.map fPoly).prod
      · intro k i
        refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · change spVarVec (rProd.prog'.gate topLine) (.gate (Fin.last rProd.size')) i ≤ V i
          rw [spVarVec_gate_last]
          simp only [topLine, varOpSP_add]
          exact Finset.sup_le fun ℓ _ ↦ rProd.var_le (rProd.prodIdx ℓ) i
        · change spVarVec (rProd.prog'.gate topLine) (Wire.gate k').castSucc i ≤ V i
          rw [spVarVec_gate_castSucc]
          exact rProd.var_le k' i
      · have h1 := rSub.2.2.2.1
        have h2 := rProd.size_eq
        rw [← hWcons]
        simp only [C']; omega
      · rw [edgeCount_eq]
        have h1 := rSub.2.2.2.2
        have h2 := rProd.edge_le
        rw [← hWcons]
        simp only [C', progFin, edgeCountProgram_gate, topLine, sigmaPiSignature, SigmaPiOp.arity]
        omega
      · intro hdP1 hdD2
        refine ⟨by omega, by omega, Fin.last rProd.size', topC, rfl,
          by simp [C', progFin, Program.lines_gate_last, topLine], ?_⟩
        intro i
        have hi : i.val < terms.length := by
          have := i.isLt
          simp only [C', progFin, Program.lines_gate_last, topLine, sigmaPiSignature,
            SigmaPiOp.arity] at this
          exact this
        let ℓ : Fin terms.length := ⟨i.val, hi⟩
        have hLineFin : C'.program.lines (rProd.prodIdx ℓ).castSucc =
            { op := .mul (terms.get ℓ).2.length
              wires := fun j' ↦ liftWire extAll.le (wireOf ((terms.get ℓ).2.get j')) } := by
          simp only [C', progFin, Program.lines_gate_castSucc, rProd.lines_eq ℓ]
          refine Line.ext rfl ?_
          funext j'
          exact (liftWire_trans_succ rProd.ext.le _).symm
        refine ⟨(rProd.prodIdx ℓ).castSucc, (terms.get ℓ).2.length, ?_, ?_, ?_⟩
        · exact lines_gate_last_wires rProd.prog' topLine i
        · rw [hLineFin]
        · intro j
          have hjLine : ∃ a : α, a ∈ W ∧
              (C'.program.lines (rProd.prodIdx ℓ).castSucc).wires j =
                liftWire extAll.le (wireOf a) := by
            revert j
            generalize C'.program.lines (rProd.prodIdx ℓ).castSucc = line at hLineFin ⊢
            subst hLineFin
            intro j
            exact ⟨(terms.get ℓ).2.get j,
              hmemW (terms.get ℓ) (List.get_mem _ _) _ (List.get_mem _ _), rfl⟩
          rcases hjLine with ⟨a, haW, hwireJ⟩
          rcases hOutAdd a haW with ⟨k₀, bm, bc, hk₀out, hk₀op⟩
          rcases (rSub.2.1 a haW).2.2.2.2 k₀ hk₀out with ⟨kSub, hkSubWire, hkSubOp⟩
          let botK : Fin (rProd.size' + 1) := ⟨kSub.val, Nat.lt_of_lt_of_le kSub.isLt extAll.le⟩
          have hbw : Wire.gate botK = liftWire extAll.le (rSub.1.2.2 a haW) := by
            rw [hkSubWire, liftWire_gate]
          refine ⟨botK, bm, bc, ?_, ?_, ?_, ?_⟩
          · rw [hwireJ]
            simp only [wireOf, haW, ↓reduceDIte]
            exact hbw.symm
          · simp only [C', progFin]
            rw [extAll.lines_op kSub, hkSubOp, hk₀op]
          · rw [show C'.program = progFin from rfl, hbw, extAll.spVarVec_liftWire,
              (rSub.2.1 a haW).2.1]
            exact le_trans (varWeight_mono (hsubVar a haW)) (hInS a haW).2
          · rw [show C'.program = progFin from rfl, trace_eq_spPoly, hbw, extAll.spPoly_liftWire,
              (rSub.2.1 a haW).1, hsubPoly a haW]
            exact (hInS a haW).1

/-! ### Depth-2 monomial-expansion $\Sigma\Pi$ circuits (`buildBottomSigmaPi`) -/

/-- Push one `.mul` gate per monomial exponent vector in `ms`, computing `monomial e 1`. -/
private noncomputable def pushMonomialList {K : Type*} [CommSemiring K] {n : ℕ}
    (d : Fin n → ℕ) (t : ℕ) :
    (ms : List (Fin n →₀ ℕ)) →
    (∀ e ∈ ms, ∀ i, e i ≤ d i) →
    (∀ e ∈ ms, (∑ i : Fin n, e i) ≤ t) →
    { r : Σ g : ℕ, Program (sigmaPiSignature K) n g × (Fin ms.length → Fin g) //
      (∀ ℓ : Fin ms.length,
        spPoly r.2.1 (.gate (r.2.2 ℓ)) = MvPolynomial.monomial (ms.get ℓ) 1 ∧
        r.2.1.wireDepthsWith SigmaPiOp.mulCost (.gate (r.2.2 ℓ)) ≤ 1 ∧
        r.2.1.wireDepthsWith 1 (.gate (r.2.2 ℓ)) ≤ 1) ∧
      (∀ k : Fin r.1, spVarVec r.2.1 (.gate k) ≤ d) ∧
      r.1 = ms.length ∧
      edgeCountProgram r.2.1 ≤ ms.length * t }
  | [], _, _ =>
    ⟨⟨0, .empty, Fin.elim0⟩, fun ℓ ↦ ℓ.elim0, fun k ↦ k.elim0, rfl,
      by simp [edgeCountProgram_empty]⟩
  | e₀ :: rest, hdeg, hsum =>
    let rRest := pushMonomialList d t rest (fun e he ↦ hdeg e (by simp [he]))
      (fun e he ↦ hsum e (by simp [he]))
    let L := monomialList e₀
    let line : Line (sigmaPiSignature K) n rRest.1.1 :=
      ⟨.mul L.length, fun j ↦ .input (L.get j)⟩
    let prog' := rRest.1.2.1.gate line
    let idx : Fin (rest.length + 1) → Fin (rRest.1.1 + 1) :=
      Fin.cons (Fin.last rRest.1.1) (fun ℓ ↦ (rRest.1.2.2 ℓ).castSucc)
    ⟨⟨rRest.1.1 + 1, prog', idx⟩, by
      refine ⟨fun ℓ ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
      · refine Fin.cases ?_ (fun ℓ' ↦ ?_) ℓ
        · simp only [idx, Fin.cons_zero]
          refine ⟨?_, ?_, ?_⟩
          · rw [spPoly_gate_last, sigmaPiInterpretationWith_mul]
            simp only [line, spPoly_input]
            exact prod_monomialList_X e₀
          · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
              Line.depthWith_eq_sup]
            simp [line, Program.wireDepthsWith_input, SigmaPiOp.mulCost_mul]
          · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
              Line.depthWith_eq_sup]
            simp [line, Program.wireDepthsWith_input]
        · simp only [idx, Fin.cons_succ]
          have hℓ := rRest.2.1 ℓ'
          have hget : ((e₀ :: rest).get ℓ'.succ) = rest.get ℓ' := rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [show Wire.gate (rRest.1.2.2 ℓ').castSucc = (Wire.gate (rRest.1.2.2 ℓ')).castSucc
              from rfl, spPoly_gate_castSucc, hget]
            exact hℓ.1
          · rw [show Wire.gate (rRest.1.2.2 ℓ').castSucc = (Wire.gate (rRest.1.2.2 ℓ')).castSucc
              from rfl, Program.wireDepthsWith_gate_castSucc]
            exact hℓ.2.1
          · rw [show Wire.gate (rRest.1.2.2 ℓ').castSucc = (Wire.gate (rRest.1.2.2 ℓ')).castSucc
              from rfl, Program.wireDepthsWith_gate_castSucc]
            exact hℓ.2.2
      · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · intro i
          rw [spVarVec_gate_last]
          simp only [line, varOpSP_mul, spVarVec_input]
          rw [sum_monomialList_ind e₀ i]
          exact hdeg e₀ (by simp) i
        · rw [show Wire.gate k'.castSucc = (Wire.gate k').castSucc from rfl, spVarVec_gate_castSucc]
          exact rRest.2.2.1 k'
      · have := rRest.2.2.2.1; simp only [List.length_cons]; omega
      · have h1 := rRest.2.2.2.2
        have hlen : L.length ≤ t := by
          rw [length_monomialList]; exact hsum e₀ (by simp)
        simp only [prog', edgeCountProgram_gate, line, sigmaPiSignature, SigmaPiOp.arity,
          List.length_cons, Nat.succ_mul]
        omega⟩

/-- Direct depth-2 monomial-expansion $\Sigma\Pi$ circuit for any polynomial `f` whose individual
variable degrees satisfy `degreeOf i f ≤ d i` and `varWeight d ≤ t`. -/
noncomputable def buildBottomSigmaPi {K : Type*} [CommSemiring K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (d : Fin n → ℕ) (t : ℕ)
    (hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i f ≤ d i) (hwt : varWeight d ≤ t) :
    { C : SPCircuit K n //
      C.polynomial = f ∧
      C.productDepth ≤ 1 ∧
      C.depth ≤ 2 ∧
      (∀ k : Fin C.size, spVarVec C.program (.gate k) ≤ d) ∧
      C.size ≤ 2 ^ t + 1 ∧
      edgeCount C ≤ (t + 1) * 2 ^ t ∧
      ∃ (k₀ : Fin C.size) (bm : ℕ) (bc : Fin bm → K),
        C.outputs 0 = .gate k₀ ∧ (C.program.lines k₀).op = .add bm bc } := by
  classical
  let ms := f.support.toList
  have hdegMs : ∀ e ∈ ms, ∀ i, e i ≤ d i := fun e he i ↦
    le_trans ((MvPolynomial.degreeOf_le_iff.mp le_rfl) e (Finset.mem_toList.mp he)) (hdeg i)
  have hsumMs : ∀ e ∈ ms, (∑ i : Fin n, e i) ≤ t := fun e he ↦ by
    calc (∑ i : Fin n, e i) ≤ ∑ i : Fin n, d i := Finset.sum_le_sum fun i _ ↦ hdegMs e he i
      _ = varWeight d := (varWeight_eq_sum d).symm
      _ ≤ t := hwt
  let rM := pushMonomialList (K := K) d t ms hdegMs hsumMs
  let cs : Fin ms.length → K := fun ℓ ↦ f.coeff (ms.get ℓ)
  let topLine : Line (sigmaPiSignature K) n rM.1.1 :=
    ⟨.add ms.length cs, fun ℓ ↦ .gate (rM.1.2.2 ℓ)⟩
  let progFin := rM.1.2.1.gate topLine
  let C : SPCircuit K n :=
    { size := rM.1.1 + 1, program := progFin, outputs := fun _ ↦ .gate (Fin.last rM.1.1) }
  have hcard : ms.length ≤ 2 ^ t := by
    rw [Finset.length_toList]
    exact le_trans (card_support_le_two_pow_varWeight hdeg) (Nat.pow_le_pow_right (by omega) hwt)
  refine ⟨C, ?_, ?_, ?_, ?_, ?_, ?_,
    Fin.last rM.1.1, ms.length, cs, rfl, by simp [C, progFin, Program.lines_gate_last, topLine]⟩
  · rw [spCircuit_polynomial_eq_spPoly]
    change spPoly (rM.1.2.1.gate topLine) (.gate (Fin.last rM.1.1)) = f
    rw [spPoly_gate_last, sigmaPiInterpretationWith_add]
    simp only [topLine, cs]
    have hcongr : (∑ ℓ : Fin ms.length, MvPolynomial.C (f.coeff (ms.get ℓ)) *
        spPoly rM.1.2.1 (.gate (rM.1.2.2 ℓ))) =
        ∑ ℓ : Fin ms.length, MvPolynomial.monomial (ms.get ℓ) (f.coeff (ms.get ℓ)) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [(rM.2.1 ℓ).1, MvPolynomial.C_mul_monomial, mul_one]
    rw [hcongr, sum_univ_get_eq_list_sum (f := fun e ↦ MvPolynomial.monomial e (f.coeff e)),
      ← finset_sum_eq_toList_map_sum]
    exact (MvPolynomial.as_sum f).symm
  · change C.depthWith SigmaPiOp.mulCost ≤ 1
    rw [Circuit.depthWith_le_iff]
    intro j; have hj : j = 0 := Fin.eq_zero j; subst hj
    change progFin.wireDepthsWith SigmaPiOp.mulCost (.gate (Fin.last rM.1.1)) ≤ 1
    rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    simp only [topLine, SigmaPiOp.mulCost_add, add_zero]
    exact Finset.sup_le fun ℓ _ ↦ (rM.2.1 ℓ).2.1
  · rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
    intro j; have hj : j = 0 := Fin.eq_zero j; subst hj
    change progFin.wireDepthsWith 1 (.gate (Fin.last rM.1.1)) ≤ 2
    rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    simp only [topLine, Pi.one_apply]
    have hsup : (Finset.univ.sup fun ℓ : Fin ms.length ↦
        rM.1.2.1.wireDepthsWith 1 (.gate (rM.1.2.2 ℓ))) ≤ 1 :=
      Finset.sup_le fun ℓ _ ↦ (rM.2.1 ℓ).2.2
    exact Nat.add_le_add_right hsup 1
  · intro k i
    refine Fin.lastCases ?_ (fun k' ↦ ?_) k
    · change spVarVec (rM.1.2.1.gate topLine) (.gate (Fin.last rM.1.1)) i ≤ d i
      rw [spVarVec_gate_last]
      simp only [topLine, varOpSP_add]
      exact Finset.sup_le fun ℓ _ ↦ rM.2.2.1 (rM.1.2.2 ℓ) i
    · change spVarVec (rM.1.2.1.gate topLine) (Wire.gate k').castSucc i ≤ d i
      rw [spVarVec_gate_castSucc]
      exact rM.2.2.1 k' i
  · have := rM.2.2.2.1; simp only [C]; omega
  · rw [edgeCount_eq]
    have h1 := rM.2.2.2.2
    simp only [C, progFin, edgeCountProgram_gate, topLine, sigmaPiSignature, SigmaPiOp.arity]
    have hmul : ms.length * t + ms.length = (t + 1) * ms.length := by ring
    have hle : (t + 1) * ms.length ≤ (t + 1) * 2 ^ t := Nat.mul_le_mul_left (t + 1) hcard
    omega

/-! ### Depth-four reduction from balanced circuits -/

/-- Weight-parameterized depth-four reduction: any balanced `SPCircuit` `C` with
output weight `W = |\mathrm{Var}(out)|` and `s₁ = max 2 (1 + edgeCount C)` reduces for any `t ≥ 1`
to an
equivalent $\Sigma\Pi(\Sigma\Pi)_t$ circuit `C'` with top fan-in `≤ s₁ ^ (16 * W / t)`, gate count
`≤ 2 ^ t * s₁ ^ (16 * W / t + 3)`, total size `≤ 2 ^ (2 * t) * s₁ ^ (17 * W / t + 7)`, and
coordinatewise `spVarVec C'.program (.gate k) ≤ spVarVec C.program (C.outputs 0)`. -/
theorem from_balanced_to_depth_four_of_weight {K : Type*} [CommSemiring K] {n : ℕ}
    (C : SPCircuit K n) (hbal : IsBalancedSP C) {t : ℕ} (ht : 1 ≤ t) :
    let s₁ := max 2 (1 + edgeCount C)
    let W := varWeight (spVarVec C.program (C.outputs 0))
    ∃ (C' : SPCircuit K n) (topFanIn : ℕ),
      C'.polynomial = C.polynomial ∧
      IsSPSPBounded t topFanIn
        { f | ∃ w ∈ reachableWires C.program (C.outputs 0), f = spPoly C.program w } C' ∧
      topFanIn ≤ s₁ ^ (16 * W / t) ∧
      C'.size ≤ 2 ^ t * s₁ ^ (16 * W / t + 3) ∧
      C'.size + edgeCount C' ≤ 2 ^ (2 * t) * s₁ ^ (17 * W / t + 7) ∧
      (∀ k : Fin C'.size,
        spVarVec C'.program (.gate k) ≤ spVarVec C.program (C.outputs 0)) := by
  classical
  intro s₁ W
  let g₀ := C.outputs 0
  let R := reachableWires C.program g₀
  let D := 16 * W / t
  let decomp := balanced_top_layer_decomp C hbal g₀ ht
  let Rsmall := (R.filter fun w ↦ decide (varWeight (spVarVec C.program w) ≤ t)).toList
  have hRle : R.card ≤ s₁ := by
    have h1 := card_reachableWires_le C.program g₀
    rw [← edgeCount_eq] at h1
    exact le_trans h1 (le_max_right 2 _)
  have hs₁2 : 2 ≤ s₁ := le_max_left 2 _
  have hRsmallLen : Rsmall.length ≤ s₁ := by
    rw [Finset.length_toList]
    exact le_trans (Finset.card_filter_le _ _) hRle
  let subC : Wire n C.size → SPCircuit K n := fun w ↦
    (buildBottomSigmaPi (spPoly C.program w) (spVarVec C.program w)
      (max t (varWeight (spVarVec C.program w)))
      (degreeOf_spPoly_le C.program w) (le_max_right _ _)).1
  have hsubSpec : ∀ w ∈ Rsmall,
      (subC w).polynomial = spPoly C.program w ∧
      (subC w).productDepth ≤ 1 ∧
      (subC w).depth ≤ 2 ∧
      (∀ k : Fin (subC w).size, spVarVec (subC w).program (.gate k) ≤ spVarVec C.program w) ∧
      (subC w).size ≤ 2 ^ t + 1 ∧
      edgeCount (subC w) ≤ (t + 1) * 2 ^ t ∧
      ∃ (k₀ : Fin (subC w).size) (bm : ℕ) (bc : Fin bm → K),
        (subC w).outputs 0 = .gate k₀ ∧ ((subC w).program.lines k₀).op = .add bm bc := by
    intro w hw
    have hwf := Finset.mem_filter.mp (Finset.mem_toList.mp hw)
    have hwt : varWeight (spVarVec C.program w) ≤ t := of_decide_eq_true hwf.2
    have hmax : max t (varWeight (spVarVec C.program w)) = t := max_eq_left hwt
    have hres := (buildBottomSigmaPi (spPoly C.program w) (spVarVec C.program w)
      (max t (varWeight (spVarVec C.program w)))
      (degreeOf_spPoly_le C.program w) (le_max_right _ _)).2
    exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1,
      by rw [← hmax]; exact hres.2.2.2.2.1,
      by rw [← hmax]; exact hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩
  let S : Set (MvPolynomial (Fin n) K) := { f | ∃ w ∈ R, f = spPoly C.program w }
  let res := composeSumProd Rsmall subC (spPoly C.program) (spVarVec C.program)
    (spVarVec C.program g₀) 1 2 (2 ^ t + 1) ((t + 1) * 2 ^ t) (1 + 4 * D) decomp.terms
    (fun w hw ↦ (hsubSpec w hw).1)
    (fun w hw ↦ by
      rcases (hsubSpec w hw).2.2.2.2.2.2 with ⟨k₀, _, _, hk₀, _⟩
      rw [hk₀]; exact (hsubSpec w hw).2.2.2.1 k₀)
    (fun w hw k ↦ le_trans ((hsubSpec w hw).2.2.2.1 k)
      (spVarVec_le_of_mem_reachableWires C.program
        (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).1))
    (fun w hw ↦ (hsubSpec w hw).2.1)
    (fun w hw ↦ (hsubSpec w hw).2.2.1)
    (fun w hw ↦ (hsubSpec w hw).2.2.2.2.1)
    (fun w hw ↦ (hsubSpec w hw).2.2.2.2.2.1)
    (fun p hp w hw ↦ Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨decomp.mem_reachable p hp w hw, decide_eq_true (decomp.weight_le p hp w hw)⟩))
    decomp.prod_len_le
    decomp.varSum_le
    (fun w hw ↦ (hsubSpec w hw).2.2.2.2.2.2)
    S t
    (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).1, rfl⟩,
      of_decide_eq_true (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2⟩)
  have htopLe : decomp.terms.length ≤ s₁ ^ D := by
    have h1 := decomp.length_le
    have hB : max 1 R.card ≤ s₁ := max_le (by omega) hRle
    exact le_trans h1 (Nat.pow_le_pow_left hB D)
  have h1sD : 1 ≤ s₁ ^ D := Nat.one_le_pow D s₁ (by omega)
  have h12t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  refine ⟨res.1, decomp.terms.length, ?_, res.2.2.2.2.2.2.2.2 le_rfl le_rfl, htopLe, ?_, ?_,
    res.2.2.2.2.1⟩
  · rw [res.2.1, decomp.poly_eq, ← spCircuit_polynomial_eq_spPoly]
  · have hG := res.2.2.2.2.2.1
    have h1 : Rsmall.length * (2 ^ t + 1) ≤ s₁ * (2 * 2 ^ t) :=
      Nat.mul_le_mul hRsmallLen (by omega)
    have h2 : s₁ * (2 * 2 ^ t) + s₁ ^ D + 1 ≤ 2 ^ t * (2 * s₁ + 2 * s₁ ^ D) := by
      have : 1 ≤ 2 ^ t * s₁ ^ D := Nat.mul_pos h12t h1sD
      have : s₁ ^ D ≤ 2 ^ t * s₁ ^ D := Nat.le_mul_of_pos_left _ h12t
      nlinarith
    have h3 : 2 * s₁ + 2 * s₁ ^ D ≤ s₁ ^ (D + 3) := by
      have hs2 : 4 ≤ s₁ ^ 2 := by nlinarith
      have hs3 : 4 * s₁ ≤ s₁ ^ 3 := by
        calc 4 * s₁ = s₁ * 4 := by ring
          _ ≤ s₁ * s₁ ^ 2 := Nat.mul_le_mul_left s₁ hs2
          _ = s₁ ^ 3 := by ring
      have hpow : s₁ ^ (D + 3) = s₁ ^ D * s₁ ^ 3 := by rw [Nat.pow_add]
      rw [hpow]
      nlinarith
    calc res.1.size ≤ Rsmall.length * (2 ^ t + 1) + decomp.terms.length + 1 := hG
      _ ≤ s₁ * (2 * 2 ^ t) + s₁ ^ D + 1 := by omega
      _ ≤ 2 ^ t * (2 * s₁ + 2 * s₁ ^ D) := h2
      _ ≤ 2 ^ t * s₁ ^ (D + 3) := Nat.mul_le_mul_left (2 ^ t) h3
  · have hG := res.2.2.2.2.2.1
    have hE := res.2.2.2.2.2.2.1
    have h2t : 2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [two_mul, Nat.pow_add]
    have h12t2 : 1 ≤ 2 ^ (2 * t) := Nat.one_le_pow (2 * t) 2 (by omega)
    have h1 : Rsmall.length * (2 ^ t + 1) + Rsmall.length * ((t + 1) * 2 ^ t) ≤
        s₁ * (2 * 2 ^ (2 * t)) := by
      have hcomb : Rsmall.length * (2 ^ t + 1) + Rsmall.length * ((t + 1) * 2 ^ t) =
          Rsmall.length * ((t + 2) * 2 ^ t + 1) := by ring
      rw [hcomb]
      have hfac : (t + 2) * 2 ^ t + 1 ≤ 2 * 2 ^ (2 * t) := by
        have ht1 : t + 1 ≤ 2 ^ t := nat_add_one_le_two_pow t
        have h21 : 2 ≤ 2 ^ t := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
        rw [h2t]
        nlinarith
      exact Nat.mul_le_mul hRsmallLen hfac
    have hDdiv : D / 16 ≤ W / t := by
      dsimp only [D]
      rw [Nat.div_div_eq_div_mul, mul_comm t 16, ← Nat.div_div_eq_div_mul]
      have : 16 * W / 16 = W := Nat.mul_div_cancel_left W (by omega)
      rw [this]
    have hDlin : 3 + 4 * D ≤ 67 * 2 ^ (W / t) := by
      have h16 : D ≤ 16 * (D / 16) + 15 := by omega
      have hpow : D / 16 + 1 ≤ 2 ^ (D / 16) := nat_add_one_le_two_pow (D / 16)
      have hpow2 : 2 ^ (D / 16) ≤ 2 ^ (W / t) := Nat.pow_le_pow_right (by omega) hDdiv
      have h1p : 1 ≤ 2 ^ (W / t) := Nat.one_le_pow _ 2 (by omega)
      omega
    have hD17 : D + W / t ≤ 17 * W / t := by
      dsimp only [D]
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 := Nat.div_mul_le_self (16 * W) t
      have h2 := Nat.div_mul_le_self W t
      rw [Nat.add_mul]
      omega
    have h2 : decomp.terms.length * (1 + 4 * D) + 2 * decomp.terms.length + 1 ≤
        68 * s₁ ^ (17 * W / t) := by
      have hl : decomp.terms.length * (1 + 4 * D) + 2 * decomp.terms.length =
          decomp.terms.length * (3 + 4 * D) := by ring
      rw [hl]
      have h2s : 2 ^ (W / t) ≤ s₁ ^ (W / t) := Nat.pow_le_pow_left hs₁2 (W / t)
      have hmul : decomp.terms.length * (3 + 4 * D) ≤ s₁ ^ D * (67 * s₁ ^ (W / t)) :=
        Nat.mul_le_mul htopLe (le_trans hDlin (Nat.mul_le_mul_left 67 h2s))
      have hcomb : s₁ ^ D * (67 * s₁ ^ (W / t)) = 67 * s₁ ^ (D + W / t) := by
        rw [Nat.pow_add]; ring
      have hpowLe : s₁ ^ (D + W / t) ≤ s₁ ^ (17 * W / t) :=
        Nat.pow_le_pow_right (by omega) hD17
      have h1pow : 1 ≤ s₁ ^ (17 * W / t) := Nat.one_le_pow _ s₁ (by omega)
      omega
    have hs7 : 2 * s₁ + 68 * s₁ ^ (17 * W / t) ≤ s₁ ^ (17 * W / t + 7) := by
      have hs6 : 64 ≤ s₁ ^ 6 := by
        calc 64 = 2 ^ 6 := by norm_num
          _ ≤ s₁ ^ 6 := Nat.pow_le_pow_left hs₁2 6
      have hs7' : 128 ≤ s₁ ^ 7 := by
        calc 128 = 2 ^ 7 := by norm_num
          _ ≤ s₁ ^ 7 := Nat.pow_le_pow_left hs₁2 7
      have h1pow : 1 ≤ s₁ ^ (17 * W / t) := Nat.one_le_pow _ s₁ (by omega)
      have hs1p : 2 * s₁ ≤ 2 * s₁ * s₁ ^ (17 * W / t) := Nat.le_mul_of_pos_right _ h1pow
      have hpow : s₁ ^ (17 * W / t + 7) = s₁ ^ (17 * W / t) * s₁ ^ 7 := by rw [Nat.pow_add]
      have hs17 : 2 * s₁ + 68 ≤ s₁ ^ 7 := by
        have : s₁ ^ 7 = s₁ * s₁ ^ 6 := by rw [Nat.pow_succ']
        nlinarith
      rw [hpow]
      nlinarith
    have htot : res.1.size + edgeCount res.1 ≤
        2 ^ (2 * t) * (2 * s₁ + 68 * s₁ ^ (17 * W / t)) := by
      have : 68 * s₁ ^ (17 * W / t) ≤ 2 ^ (2 * t) * (68 * s₁ ^ (17 * W / t)) :=
        Nat.le_mul_of_pos_left _ h12t2
      nlinarith
    exact le_trans htot (Nat.mul_le_mul_left (2 ^ (2 * t)) hs7)

/-- Depth-four reduction from balanced syntactically multi-$k$-ic circuits: for any balanced
multi-$k$-ic `SPCircuit` `C` (`IsBalancedSP C`, `IsSPMultiKic k C`) and any positive integer
`t ≥ 1`, letting `s₁ = max 2 (1 + edgeCount C)`, there is an equivalent multi-$k$-ic
$\Sigma\Pi(\Sigma\Pi)_t$ circuit `C'` with top fan-in at most `s₁ ^ (16 * k * n / t)`, gate count
at most `2 ^ t * s₁ ^ (16 * k * n / t + 3)`, total size (gates + edges) at most
`2 ^ (2 * t) * s₁ ^ (17 * k * n / t + 7)`, and every bottom `+`-gate computing a polynomial of a
reachable wire in `C`. -/
theorem from_balanced_to_depth_four {K : Type*} [CommSemiring K] {n k : ℕ}
    (C : SPCircuit K n) (hbal : IsBalancedSP C) (hmk : IsSPMultiKic k C) {t : ℕ} (ht : 1 ≤ t) :
    let s₁ := max 2 (1 + edgeCount C)
    ∃ (C' : SPCircuit K n) (topFanIn : ℕ),
      C'.polynomial = C.polynomial ∧
      IsSPMultiKic k C' ∧
      IsSPSPBounded t topFanIn
        { f | ∃ w ∈ reachableWires C.program (C.outputs 0), f = spPoly C.program w } C' ∧
      topFanIn ≤ s₁ ^ (16 * k * n / t) ∧
      C'.size ≤ 2 ^ t * s₁ ^ (16 * k * n / t + 3) ∧
      C'.size + edgeCount C' ≤ 2 ^ (2 * t) * s₁ ^ (17 * k * n / t + 7) := by
  intro s₁
  obtain ⟨C', topFanIn, hpoly, hspsp, htop, hG, hGE, hvar⟩ :=
    from_balanced_to_depth_four_of_weight C hbal ht
  have hWle : varWeight (spVarVec C.program (C.outputs 0)) ≤ k * n := by
    rw [varWeight_eq_sum]
    calc (∑ i : Fin n, spVarVec C.program (C.outputs 0) i)
        ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦ (isSPMultiKic_iff k C).mp hmk _ i
      _ = n * k := by simp
      _ = k * n := Nat.mul_comm _ _
  have hs₁1 : 1 ≤ s₁ := le_trans (by omega) (le_max_left 2 _)
  have hD16 : 16 * varWeight (spVarVec C.program (C.outputs 0)) / t ≤ 16 * k * n / t :=
    Nat.div_le_div_right (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 16 hWle)
  have hD17 : 17 * varWeight (spVarVec C.program (C.outputs 0)) / t ≤ 17 * k * n / t :=
    Nat.div_le_div_right (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 17 hWle)
  refine ⟨C', topFanIn, hpoly, ?_, hspsp,
    le_trans htop (Nat.pow_le_pow_right hs₁1 hD16),
    le_trans hG (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs₁1 (by omega))),
    le_trans hGE (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs₁1 (by omega)))⟩
  rw [isSPMultiKic_iff]
  intro w i
  cases w with
  | input j =>
    simpa only [spVarVec_input] using (isSPMultiKic_iff k C).mp hmk (.input j) i
  | gate g' =>
    exact le_trans (hvar g' i) ((isSPMultiKic_iff k C).mp hmk (C.outputs 0) i)

end CslibFrontier.Circuits.Arithmetic.Multilinear
