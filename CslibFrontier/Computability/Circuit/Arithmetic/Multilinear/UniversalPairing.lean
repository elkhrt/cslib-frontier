/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.NonCrossingTree
public import CslibFrontier.Computability.Circuit.Arithmetic.Multilinear.PartialDerivMatrix
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Foundations.Data.List.BalancedFold
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Universal full-rank pairing polynomial family in `multilinear-NC^2`

This module constructs an explicit polynomial family `universalPairingFamily K` over any
commutative semiring `K` that belongs to `MultilinearNC2 K` (computed by polynomial-size,
`O((log m)^2)`-depth syntactically multilinear arithmetic circuits) and, over every field `K`,
achieves full partial-derivative matrix rank `2 ^ m` under every balanced bipartition of its
`2 * m` main variables after an appropriate `{0, 1}`-assignment to its auxiliary selector
variables.

The construction maintains one wire per canonical 0-hole or 1-hole region `R ⊆ Fin (2 * m)` across
`D(m) = 5 * splitLevels (2 * m) = O(log m)` rounds. At round `0`, each size-`2` region `{u, v}`
produces `1 + X u * X v`; at each subsequent round `d + 1`, each region forms a selector-weighted
sum of a pass-through term and all valid binary region splits, summed along a balanced binary
addition tree of depth `O(log m)`.

## Main definitions

* `Cslib.Circuits.Arithmetic.universalPairingVars`: the variable count of the `m`-th universal
  pairing polynomial (main variables `Fin (2 * m)` plus auxiliary selector variables).
* `Cslib.Circuits.Arithmetic.mainVars`: the `2 * m`-element set of main variables.
* `Cslib.Circuits.Arithmetic.layerPoly`: the recursive multilinear polynomial computed at round `d`
  for a canonical region `R`.
* `Cslib.Circuits.Arithmetic.universalPairingPoly`,
  `Cslib.Circuits.Arithmetic.universalPairingFamily`: the full-rank universal pairing polynomial
  and its polynomial family.
* `Cslib.Circuits.Arithmetic.universalPairingCircuit`: an explicit polynomial-size,
  `O((log m)^2)`-depth syntactically multilinear arithmetic circuit computing
  `universalPairingPoly K m`.

## Main results

* `Cslib.Circuits.Arithmetic.polynomiallyBounded_universalPairingVars`: the number of variables is
  polynomially bounded in `m`.
* `Cslib.Circuits.Arithmetic.exists_partialEvalX_fullRank_universalPairingPoly`: over every field
  `K`, for every `m` and every balanced subset `Y ∈ (mainVars m).powersetCard m`, there exists an
  auxiliary assignment `α` such that `partialDerivMatrix Y (mainVars m \ Y)` of
  `partialEvalX (mainVars m) α (universalPairingPoly K m)` has full rank `2 ^ m`.
* `Cslib.Circuits.Arithmetic.universalPairingFamily_mem_multilinearNC2`: over every commutative
  semiring `K`, `universalPairingFamily K ∈ MultilinearNC2 K`.
* `Cslib.Circuits.Arithmetic.universalPairingFamily_isPFamily`: `universalPairingFamily K` is a
  p-family.
-/

@[expose] public section

universe u

/-! ### Substitution-aware syntactic multilinearity for composed circuits -/

namespace Cslib.Circuits

open Finset

section SubstMultilinear

variable {K : Type u}

/-- `Program.wireVarSet` agrees with `Program.wireSupport` on every wire. -/
theorem Program.wireVarSet_eq_wireSupport {σ : Signature} {n g : ℕ} (p : Program σ n g)
    (w : Wire n g) : p.wireVarSet w = p.wireSupport w := by
  induction p with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | @gate g p line ih =>
    induction w using Wire.lastCases with
    | last =>
      rw [Program.wireVarSet_gate_last, Program.wireSupport_gate_last, Line.inputSupport]
      refine Finset.biUnion_congr rfl fun a _ => ih (line.wires a)
    | castSucc w =>
      rw [Program.wireVarSet_gate_castSucc, Program.wireSupport_gate_castSucc]
      exact ih w

/-- Continuing a program does not change the variable sets of earlier wires. -/
theorem Program.wireVarSet_append_castAdd {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (w : Wire n g₁) :
    (p.append feed q).wireVarSet (w.castAdd g₂) = p.wireVarSet w := by
  rw [Program.wireVarSet_eq_wireSupport, Program.wireVarSet_eq_wireSupport]
  exact p.trace_append_castAdd feed (supportInterpretation σ n) (fun i => {i}) q w

/-- The variable set of an appended wire in `p.append feed q` is the union of
`p.wireVarSet (feed i)` over all inputs `i` in `q.wireVarSet w`. -/
theorem Program.wireVarSet_append_appendedWire {σ : Signature} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (w : Wire k g₂) :
    (p.append feed q).wireVarSet (Program.appendedWire feed w) =
      (q.wireVarSet w).biUnion fun i => p.wireVarSet (feed i) := by
  rw [Program.wireVarSet_eq_wireSupport, Program.wireVarSet_eq_wireSupport]
  let S : Fin k → Finset (Fin n) := fun i => p.wireSupport (feed i)
  have hS : (fun i => p.wireVarSet (feed i)) = S :=
    funext fun i => p.wireVarSet_eq_wireSupport (feed i)
  rw [hS]
  let hom : Homomorphism (supportInterpretation σ k) (supportInterpretation σ n) :=
    ⟨fun s => s.biUnion S, fun _ args => by
      ext x
      simp only [supportInterpretation, Function.comp_apply, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨i, ⟨a, hi⟩, hx⟩; exact ⟨a, i, hi, hx⟩
      · rintro ⟨a, i, hi, hx⟩; exact ⟨i, ⟨a, hi⟩, hx⟩⟩
  have h1 := p.trace_append_appendedWire feed (supportInterpretation σ n) (fun j => {j}) q w
  have h2 := congrFun (q.map_trace hom (fun i => {i})) w
  simp only [Function.comp_apply, hom] at h2
  have h3 : ((fun s : Finset (Fin k) => s.biUnion S) ∘ fun i => ({i} : Finset (Fin k))) = S := by
    funext i; simp
  rw [h3] at h2
  exact h1.trans h2.symm

/-- Output `o` of `D.comp C` has variable set equal to the union of `C`'s output variable sets
over the inputs read by `D`'s output `o`. -/
theorem Circuit.wireVarSet_comp {σ : Signature} {n k m : ℕ}
    (D : Circuit σ k m) (C : Circuit σ n k) (o : Fin m) :
    (D.comp C).program.wireVarSet ((D.comp C).outputs o) =
      (D.program.wireVarSet (D.outputs o)).biUnion fun i => C.program.wireVarSet (C.outputs i) :=
  Program.wireVarSet_append_appendedWire C.program C.outputs D.program (D.outputs o)

/-- Output `o` in the left block of `C.append D` keeps `C`'s variable set. -/
theorem Circuit.wireVarSet_append_castAdd {σ : Signature} {n m p : ℕ}
    (C : Circuit σ n m) (D : Circuit σ n p) (o : Fin m) :
    (C.append D).program.wireVarSet ((C.append D).outputs (Fin.castAdd p o)) =
      C.program.wireVarSet (C.outputs o) := by
  rw [Circuit.outputs_append_castAdd]
  exact Program.wireVarSet_append_castAdd C.program Wire.input D.program (C.outputs o)

/-- Output `o` in the right block of `C.append D` keeps `D`'s variable set. -/
theorem Circuit.wireVarSet_append_natAdd {σ : Signature} {n m p : ℕ}
    (C : Circuit σ n m) (D : Circuit σ n p) (o : Fin p) :
    (C.append D).program.wireVarSet ((C.append D).outputs (Fin.natAdd m o)) =
      D.program.wireVarSet (D.outputs o) := by
  rw [Circuit.outputs_append_natAdd]
  have h : (C.program.append Wire.input D.program).wireVarSet
      (Program.appendedWire Wire.input (D.outputs o)) = D.program.wireVarSet (D.outputs o) := by
    simpa using Program.wireVarSet_append_appendedWire C.program Wire.input D.program (D.outputs o)
  exact h

/-- A program `q` is *syntactically multilinear under substitution `S`* when every multiplication
gate multiplies wires whose substituted variable sets `biUnion S` are disjoint. -/
def Program.IsSubstMultilinear {k n : ℕ} (S : Fin k → Finset (Fin n)) :
    {g : ℕ} → Program (arithSignature K) k g → Prop
  | _, .empty => True
  | _, .gate q line =>
    q.IsSubstMultilinear S ∧
      match line with
      | ⟨.mul, wires⟩ =>
        Disjoint ((q.wireVarSet (wires 0)).biUnion S) ((q.wireVarSet (wires 1)).biUnion S)
      | ⟨.add, _⟩ | ⟨.const _, _⟩ => True

/-- Continuing a program preserves substitution-aware syntactic multilinearity. -/
theorem Program.IsSubstMultilinear.append {n k m g₁ g₂ : ℕ}
    {S : Fin n → Finset (Fin m)} {T : Fin k → Finset (Fin m)}
    {p : Program (arithSignature K) n g₁} {feed : Fin k → Wire n g₁}
    {q : Program (arithSignature K) k g₂}
    (hp : p.IsSubstMultilinear S) (hfeed : ∀ i, (p.wireVarSet (feed i)).biUnion S ⊆ T i)
    (hq : q.IsSubstMultilinear T) : (p.append feed q).IsSubstMultilinear S := by
  induction q with
  | empty => exact hp
  | @gate g₂ q line ih =>
    obtain ⟨hq', hline⟩ := hq
    refine ⟨ih hq', ?_⟩
    cases line with
    | mk op wires =>
      cases op with
      | const _ | add => exact trivial
      | mul =>
        dsimp only [Line.mapWires] at ⊢
        have hsub : ∀ a : Fin 2,
            ((p.append feed q).wireVarSet (Program.appendedWire feed (wires a))).biUnion S ⊆
              (q.wireVarSet (wires a)).biUnion T := by
          intro a x hx
          rw [Program.wireVarSet_append_appendedWire] at hx
          simp only [Finset.mem_biUnion] at hx ⊢
          rcases hx with ⟨j, ⟨i, hi, hj⟩, hx⟩
          exact ⟨i, hi, hfeed i (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩)⟩
        exact hline.mono (hsub 0) (hsub 1)

/-- Substitution-aware syntactic multilinearity with singleton sets `{i}` coincides with
`Program.IsSyntacticMultilinear`. -/
theorem Program.isSubstMultilinear_singleton_iff {n g : ℕ}
    (p : Program (arithSignature K) n g) :
    p.IsSubstMultilinear (fun i : Fin n => ({i} : Finset (Fin n))) ↔
      p.IsSyntacticMultilinear := by
  induction p with
  | empty => exact Iff.rfl
  | gate p line ih =>
    unfold Program.IsSubstMultilinear Program.IsSyntacticMultilinear
    rw [ih]
    cases line with
    | mk op wires =>
      cases op with
      | const _ | add => exact Iff.rfl
      | mul =>
        have hbi : ∀ s : Finset (Fin n), s.biUnion (fun i => ({i} : Finset (Fin n))) = s := by
          intro s; ext x; simp
        simp only [hbi]

/-- Composing a substitution-multilinear circuit `D` after a syntactically multilinear circuit `C`
preserves syntactic multilinearity whenever `C`'s output variable sets lie inside `S`. -/
theorem Circuit.IsSyntacticMultilinear.comp_of_subst {n k m : ℕ}
    {S : Fin k → Finset (Fin n)} {C : Circuit (arithSignature K) n k}
    {D : Circuit (arithSignature K) k m}
    (hC : C.IsSyntacticMultilinear) (hS : ∀ i, C.program.wireVarSet (C.outputs i) ⊆ S i)
    (hD : D.program.IsSubstMultilinear S) : (D.comp C).IsSyntacticMultilinear := by
  rw [Circuit.IsSyntacticMultilinear, ← Program.isSubstMultilinear_singleton_iff]
  refine Program.IsSubstMultilinear.append
    ((Program.isSubstMultilinear_singleton_iff C.program).mpr hC) (fun i x hx => ?_) hD
  have hx' : x ∈ C.program.wireVarSet (C.outputs i) := by simpa using hx
  exact hS i hx'

/-- Parallel composition `C.append D` preserves substitution-aware syntactic multilinearity. -/
theorem Circuit.IsSubstMultilinear.append {n m p r : ℕ} {S : Fin n → Finset (Fin r)}
    {C : Circuit (arithSignature K) n m} {D : Circuit (arithSignature K) n p}
    (hC : C.program.IsSubstMultilinear S) (hD : D.program.IsSubstMultilinear S) :
    (C.append D).program.IsSubstMultilinear S :=
  Program.IsSubstMultilinear.append hC (fun i => by simp) hD

/-- Parallel composition `C.append D` preserves syntactic multilinearity. -/
theorem Circuit.IsSyntacticMultilinear.append {n m p : ℕ}
    {C : Circuit (arithSignature K) n m} {D : Circuit (arithSignature K) n p}
    (hC : C.IsSyntacticMultilinear) (hD : D.IsSyntacticMultilinear) :
    (C.append D).IsSyntacticMultilinear := by
  rw [Circuit.IsSyntacticMultilinear, ← Program.isSubstMultilinear_singleton_iff]
  exact Circuit.IsSubstMultilinear.append
    ((Program.isSubstMultilinear_singleton_iff C.program).mpr hC)
    ((Program.isSubstMultilinear_singleton_iff D.program).mpr hD)

/-- `Circuit.wiring` has no gates, so it is always syntactically multilinear. -/
theorem Circuit.isSyntacticMultilinear_wiring {n m : ℕ} (f : Fin m → Fin n) :
    (Circuit.wiring (arithSignature K) f).IsSyntacticMultilinear :=
  trivial

/-- `Circuit.pi` preserves substitution-aware syntactic multilinearity. -/
theorem Circuit.IsSubstMultilinear.pi {n m r : ℕ} {S : Fin n → Finset (Fin r)}
    {cs : Fin m → Circuit (arithSignature K) n 1}
    (h : ∀ j, (cs j).program.IsSubstMultilinear S) :
    (Circuit.pi cs).program.IsSubstMultilinear S := by
  induction m with
  | zero => exact trivial
  | succ m ih =>
    exact Circuit.IsSubstMultilinear.append (ih fun j => h j.castSucc) (h (Fin.last m))

/-- Output `j` of `Circuit.pi cs` has the same variable set as output `0` of `cs j`. -/
theorem Circuit.wireVarSet_pi {σ : Signature} {n m : ℕ} (cs : Fin m → Circuit σ n 1) (j : Fin m) :
    (Circuit.pi cs).program.wireVarSet ((Circuit.pi cs).outputs j) =
      (cs j).program.wireVarSet ((cs j).outputs 0) := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [Circuit.pi]
    induction j using Fin.lastCases with
    | last =>
      rw [show (Fin.last m) = Fin.natAdd m (0 : Fin 1) from rfl, Circuit.wireVarSet_append_natAdd]
    | cast j =>
      have h1 := Circuit.wireVarSet_append_castAdd (Circuit.pi fun i => cs i.castSucc)
        (cs (Fin.last m)) j
      exact h1.trans (ih _ j)

/-- A formula is *syntactically multilinear under substitution `S`* when every multiplication gate
multiplies subformulas whose substituted variable sets `biUnion S` are disjoint. -/
def Formula.IsSubstMultilinear {k n : ℕ} (S : Fin k → Finset (Fin n)) :
    Formula (arithSignature K) k → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate .add args =>
    (args 0).IsSubstMultilinear S ∧ (args 1).IsSubstMultilinear S
  | .gate .mul args =>
    (args 0).IsSubstMultilinear S ∧ (args 1).IsSubstMultilinear S ∧
      Disjoint ((args 0).varSet.biUnion S) ((args 1).varSet.biUnion S)

/-- The output wire of `F.toCircuit` has syntactic variable set equal to `F.varSet`. -/
theorem Formula.wireVarSet_toCircuit {σ : Signature} {n : ℕ} (F : Formula σ n) :
    F.toCircuit.program.wireVarSet (F.toCircuit.outputs 0) = F.varSet := by
  induction F with
  | input i => rfl
  | gate op args ih =>
    rw [Formula.toCircuit, Circuit.wireVarSet_comp]
    have h1 : (Circuit.oneGate op id).program.wireVarSet ((Circuit.oneGate op id).outputs 0) =
        Finset.univ := by
      ext a
      change a ∈ (Program.empty.gate _).wireVarSet (.gate (Fin.last 0)) ↔ _
      rw [Program.wireVarSet_gate_last]
      simp
    rw [h1, Formula.varSet_gate]
    refine Finset.biUnion_congr rfl fun a _ => ?_
    rw [Circuit.wireVarSet_pi, ih a]

/-- Compiling a substitution-multilinear formula into a circuit yields a substitution-multilinear
program. -/
theorem Formula.IsSubstMultilinear.toCircuit {k n : ℕ} {S : Fin k → Finset (Fin n)}
    {F : Formula (arithSignature K) k} (hF : F.IsSubstMultilinear S) :
    F.toCircuit.program.IsSubstMultilinear S := by
  induction F with
  | input i => exact trivial
  | gate op args ih =>
    rw [Formula.toCircuit, Circuit.program_comp]
    cases op with
    | const c =>
      exact Program.IsSubstMultilinear.append (T := Fin.elim0)
        (Circuit.IsSubstMultilinear.pi fun a => a.elim0)
        (fun a => a.elim0) ⟨trivial, trivial⟩
    | add =>
      refine Program.IsSubstMultilinear.append
        (Circuit.IsSubstMultilinear.pi fun a => by
          fin_cases a
          · exact ih 0 hF.1
          · exact ih 1 hF.2)
        (fun a => subset_rfl) ⟨trivial, trivial⟩
    | mul =>
      refine Program.IsSubstMultilinear.append
        (Circuit.IsSubstMultilinear.pi fun a => by
          fin_cases a
          · exact ih 0 hF.1
          · exact ih 1 hF.2.1)
        (fun a => subset_rfl) ⟨trivial, ?_⟩
      change Disjoint
        (({(0 : Fin 2)} : Finset (Fin 2)).biUnion fun a =>
          ((Circuit.pi fun j => (args j).toCircuit).program.wireVarSet
            ((Circuit.pi fun j => (args j).toCircuit).outputs a)).biUnion S)
        (({(1 : Fin 2)} : Finset (Fin 2)).biUnion fun a =>
          ((Circuit.pi fun j => (args j).toCircuit).program.wireVarSet
            ((Circuit.pi fun j => (args j).toCircuit).outputs a)).biUnion S)
      simp only [Finset.singleton_biUnion, Circuit.wireVarSet_pi, Formula.wireVarSet_toCircuit]
      exact hF.2.2

end SubstMultilinear

end Cslib.Circuits

/-! ### Universal pairing polynomial family -/

namespace Cslib.Circuits.Arithmetic

open MvPolynomial Finset Cslib.Circuits

section Variables

/-- Auxiliary selector variable key: round `d < depthLevels m`, region `R : Region m`, and either
`none` (pass-through selector) or `some (c, d')` (binary split selector). -/
abbrev WKey (m : ℕ) :=
  Fin (depthLevels m) × Region m × Option (Fin (2 * m + 1) × Fin (2 * m + 1))

/-- Full variable index type for the `m`-th universal pairing polynomial: `2 * m` main variables
followed by auxiliary selector variables. -/
abbrev VarIndex (m : ℕ) :=
  Fin (2 * m) ⊕ WKey m

/-- Number of variables of the `m`-th universal pairing polynomial. -/
noncomputable def universalPairingVars (m : ℕ) : ℕ :=
  Fintype.card (VarIndex m)

/-- Equivalence indexing `VarIndex m` by `Fin (universalPairingVars m)`. -/
noncomputable def varEquiv (m : ℕ) : VarIndex m ≃ Fin (universalPairingVars m) :=
  Fintype.equivFin (VarIndex m)

/-- The `k`-th main variable (`k : Fin (2 * m)`). -/
noncomputable def xVar (m : ℕ) (k : Fin (2 * m)) : Fin (universalPairingVars m) :=
  varEquiv m (Sum.inl k)

/-- The pass-through selector variable at round `d` for region `R`. -/
noncomputable def wPassVar (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    Fin (universalPairingVars m) :=
  varEquiv m (Sum.inr (d, R, none))

/-- The split selector variable at round `d` for region `R` and valid split `sp`. -/
noncomputable def wSplitVar (m : ℕ) (d : Fin (depthLevels m)) (R : Region m)
    (sp : ValidSplit m R) : Fin (universalPairingVars m) :=
  varEquiv m (Sum.inr (d, R, some sp.1))

theorem xVar_injective (m : ℕ) : Function.Injective (xVar m) :=
  (varEquiv m).injective.comp Sum.inl_injective

/-- The `2 * m`-element set of main variables of `universalPairingPoly K m`. -/
noncomputable def mainVars (m : ℕ) : Finset (Fin (universalPairingVars m)) :=
  Finset.univ.image (xVar m)

@[simp] theorem card_mainVars (m : ℕ) : (mainVars m).card = 2 * m := by
  rw [mainVars, Finset.card_image_of_injective _ (xVar_injective m), Finset.card_univ,
    Fintype.card_fin]

theorem xVar_mem_mainVars (m : ℕ) (k : Fin (2 * m)) : xVar m k ∈ mainVars m :=
  Finset.mem_image_of_mem _ (Finset.mem_univ k)

theorem wPassVar_notMem_mainVars (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    wPassVar m d R ∉ mainVars m := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
  have := (varEquiv m).injective hk
  cases this

theorem wSplitVar_notMem_mainVars (m : ℕ) (d : Fin (depthLevels m)) (R : Region m)
    (sp : ValidSplit m R) : wSplitVar m d R sp ∉ mainVars m := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
  have := (varEquiv m).injective hk
  cases this

/-- Explicit degree-`7` polynomial upper bound on `universalPairingVars m`. -/
theorem universalPairingVars_le (m : ℕ) :
    universalPairingVars m ≤ 15000 * (m + 1) ^ 7 := by
  have hcard : universalPairingVars m =
      2 * m + depthLevels m * (Fintype.card (Region m) * (1 + (2 * m + 1) ^ 2)) := by
    unfold universalPairingVars VarIndex WKey
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, sq]
    ring
  have hD : depthLevels m ≤ 10 * (m + 1) := by
    have := depthLevels_le_linear m; omega
  have hR : Fintype.card (Region m) ≤ (3 * (m + 1)) ^ 4 :=
    (Region.card_le m).trans (Nat.pow_le_pow_left (by omega) 4)
  have hS : 1 + (2 * m + 1) ^ 2 ≤ 2 * (3 * (m + 1)) ^ 2 := by
    have h1 : (2 * m + 1) ^ 2 ≤ (3 * (m + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 1 ≤ (3 * (m + 1)) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have hprod : depthLevels m * (Fintype.card (Region m) * (1 + (2 * m + 1) ^ 2)) ≤
      10 * (m + 1) * ((3 * (m + 1)) ^ 4 * (2 * (3 * (m + 1)) ^ 2)) :=
    Nat.mul_le_mul hD (Nat.mul_le_mul hR hS)
  have hlin : 2 * m ≤ 2 * (m + 1) ^ 7 := by
    have hpow : m + 1 ≤ (m + 1) ^ 7 := Nat.le_self_pow (by decide : 7 ≠ 0) (m + 1)
    omega
  have hrhs : 10 * (m + 1) * ((3 * (m + 1)) ^ 4 * (2 * (3 * (m + 1)) ^ 2)) =
      14580 * (m + 1) ^ 7 := by
    ring
  omega

/-- The variable count `universalPairingVars` is polynomially bounded in `m`. -/
theorem polynomiallyBounded_universalPairingVars : PolynomiallyBounded universalPairingVars := by
  rw [polynomiallyBounded_iff_le]
  exact ⟨15000, 7, universalPairingVars_le⟩

/-- The set of variables permitted to appear in `layerPoly K m d hd R`: main variables in
`R.regionSet` and selector variables from strictly earlier rounds `d' < d` on subregions
`R'.regionSet ⊆ R.regionSet`. -/
noncomputable def regionWVars (m : ℕ) (d : ℕ) (R : Region m) :
    Finset (Fin (universalPairingVars m)) := by
  classical
  exact Finset.univ.filter fun v =>
    match (varEquiv m).symm v with
    | Sum.inl k => k ∈ R.regionSet
    | Sum.inr (d', R', _) => d'.1 < d ∧ R'.regionSet ⊆ R.regionSet

theorem mem_regionWVars_iff (m d : ℕ) (R : Region m) (v : Fin (universalPairingVars m)) :
    v ∈ regionWVars m d R ↔
      match (varEquiv m).symm v with
      | Sum.inl k => k ∈ R.regionSet
      | Sum.inr (d', R', _) => d'.1 < d ∧ R'.regionSet ⊆ R.regionSet := by
  classical
  simp [regionWVars]

theorem xVar_mem_regionWVars_iff (m d : ℕ) (R : Region m) (k : Fin (2 * m)) :
    xVar m k ∈ regionWVars m d R ↔ k ∈ R.regionSet := by
  rw [mem_regionWVars_iff, xVar, Equiv.symm_apply_apply]

theorem wPassVar_notMem_regionWVars (m : ℕ) (d : Fin (depthLevels m)) (R R' : Region m) :
    wPassVar m d R ∉ regionWVars m d.1 R' := by
  rw [mem_regionWVars_iff, wPassVar, Equiv.symm_apply_apply]
  intro h
  omega

theorem wSplitVar_notMem_regionWVars (m : ℕ) (d : Fin (depthLevels m)) (R : Region m)
    (sp : ValidSplit m R) (R' : Region m) : wSplitVar m d R sp ∉ regionWVars m d.1 R' := by
  rw [mem_regionWVars_iff, wSplitVar, Equiv.symm_apply_apply]
  intro h
  omega

theorem wPassVar_mem_regionWVars_succ (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    wPassVar m d R ∈ regionWVars m (d.1 + 1) R := by
  rw [mem_regionWVars_iff, wPassVar, Equiv.symm_apply_apply]
  exact ⟨Nat.lt_succ_self _, subset_rfl⟩

theorem wSplitVar_mem_regionWVars_succ (m : ℕ) (d : Fin (depthLevels m)) (R : Region m)
    (sp : ValidSplit m R) : wSplitVar m d R sp ∈ regionWVars m (d.1 + 1) R := by
  rw [mem_regionWVars_iff, wSplitVar, Equiv.symm_apply_apply]
  exact ⟨Nat.lt_succ_self _, subset_rfl⟩

theorem regionWVars_mono {m d₁ d₂ : ℕ} {R₁ R₂ : Region m}
    (hd : d₁ ≤ d₂) (hR : R₁.regionSet ⊆ R₂.regionSet) :
    regionWVars m d₁ R₁ ⊆ regionWVars m d₂ R₂ := by
  intro v hv
  rw [mem_regionWVars_iff] at hv ⊢
  cases h : (varEquiv m).symm v with
  | inl k =>
    rw [h] at hv
    exact hR hv
  | inr key =>
    rw [h] at hv
    exact ⟨lt_of_lt_of_le hv.1 hd, hv.2.trans hR⟩

/-- Disjoint regions have disjoint permitted variable sets at every round (because every region is
nonempty). -/
theorem regionWVars_disjoint {m d : ℕ} {R₁ R₂ : Region m}
    (hdisj : Disjoint R₁.regionSet R₂.regionSet) :
    Disjoint (regionWVars m d R₁) (regionWVars m d R₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_regionWVars_iff] at hv1 hv2
  cases h : (varEquiv m).symm v with
  | inl k =>
    rw [h] at hv1 hv2
    exact Finset.disjoint_left.mp hdisj hv1 hv2
  | inr key =>
    rw [h] at hv1 hv2
    obtain ⟨k, hk⟩ := key.2.1.regionSet_nonempty
    exact Finset.disjoint_left.mp hdisj (hv1.2 hk) (hv2.2 hk)

end Variables

/-! ### Recursive universal pairing polynomials and full-rank evaluation -/

section Polynomials

variable (K : Type u) [CommSemiring K]

/-- The layered multilinear polynomial at round `d ≤ depthLevels m` for region `R`. -/
noncomputable def layerPoly (m : ℕ) :
    (d : ℕ) → d ≤ depthLevels m → Region m → MvPolynomial (Fin (universalPairingVars m)) K
  | 0, _, R =>
    if R.size = 2 then
      1 + MvPolynomial.X (xVar m R.minElem) * MvPolynomial.X (xVar m R.maxElem)
    else 0
  | d + 1, hd, R =>
    have hd' : d < depthLevels m := by omega
    MvPolynomial.X (wPassVar m ⟨d, hd'⟩ R) * layerPoly m d (le_of_lt hd') R +
      ∑ sp : ValidSplit m R,
        MvPolynomial.X (wSplitVar m ⟨d, hd'⟩ R sp) *
          (layerPoly m d (le_of_lt hd') sp.left * layerPoly m d (le_of_lt hd') sp.right)

/-- The `m`-th universal pairing polynomial: `layerPoly` at the top round for `[0, 2 * m)` when
`m ≥ 1`, and `1` for `m = 0`. -/
noncomputable def universalPairingPoly (m : ℕ) :
    MvPolynomial (Fin (universalPairingVars m)) K :=
  if hm : 1 ≤ m then
    layerPoly K m (depthLevels m) le_rfl (Region.fullRegion m hm)
  else 1

/-- The universal pairing polynomial family over `K`. -/
noncomputable def universalPairingFamily : PolynomialFamily K where
  vars := universalPairingVars
  poly := universalPairingPoly K

variable {K}

/-- Every `layerPoly K m d hd R` is multilinear on `regionWVars m d R`. -/
theorem isMultilinearOn_layerPoly {m d : ℕ} (hd : d ≤ depthLevels m) (R : Region m) :
    IsMultilinearOn (regionWVars m d R) (layerPoly K m d hd R) := by
  induction d generalizing R with
  | zero =>
    unfold layerPoly
    split_ifs with hsz
    · have hspec := Region.size_two_spec hsz
      have hne : xVar m R.minElem ≠ xVar m R.maxElem := fun h => by
        have := congrArg Fin.val (xVar_injective m h)
        omega
      have hmul : IsMultilinearOn ({xVar m R.minElem} ∪ {xVar m R.maxElem})
          (MvPolynomial.X (xVar m R.minElem) * MvPolynomial.X (xVar m R.maxElem) :
            MvPolynomial (Fin (universalPairingVars m)) K) :=
        (isMultilinearOn_X (Finset.mem_singleton_self _)).mul
          (isMultilinearOn_X (Finset.mem_singleton_self _))
          (Finset.disjoint_singleton.mpr hne)
      have hsub : {xVar m R.minElem} ∪ {xVar m R.maxElem} ⊆ regionWVars m 0 R := by
        intro v hv
        simp only [Finset.mem_union, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (xVar_mem_regionWVars_iff m 0 R R.minElem).mpr R.minElem_mem
        · exact (xVar_mem_regionWVars_iff m 0 R R.maxElem).mpr R.maxElem_mem
      exact (isMultilinearOn_one _).add (hmul.mono hsub)
    · exact isMultilinearOn_zero _
  | succ d ih =>
    unfold layerPoly
    have hd' : d < depthLevels m := by omega
    have hpass : IsMultilinearOn (regionWVars m (d + 1) R)
        (MvPolynomial.X (wPassVar m ⟨d, hd'⟩ R) * layerPoly K m d (le_of_lt hd') R) := by
      have hdisj : Disjoint ({wPassVar m ⟨d, hd'⟩ R} : Finset _) (regionWVars m d R) :=
        Finset.disjoint_singleton_left.mpr (wPassVar_notMem_regionWVars m ⟨d, hd'⟩ R R)
      have hsub : {wPassVar m ⟨d, hd'⟩ R} ∪ regionWVars m d R ⊆ regionWVars m (d + 1) R :=
        Finset.union_subset
          (Finset.singleton_subset_iff.mpr (wPassVar_mem_regionWVars_succ m ⟨d, hd'⟩ R))
          (regionWVars_mono (Nat.le_succ d) subset_rfl)
      exact ((isMultilinearOn_X (Finset.mem_singleton_self _)).mul (ih (le_of_lt hd') R)
        hdisj).mono hsub
    refine hpass.add (IsMultilinearOn.sum fun sp _ => ?_)
    have hlr : IsMultilinearOn (regionWVars m d sp.left ∪ regionWVars m d sp.right)
        (layerPoly K m d (le_of_lt hd') sp.left * layerPoly K m d (le_of_lt hd') sp.right) :=
      (ih (le_of_lt hd') sp.left).mul (ih (le_of_lt hd') sp.right)
        (regionWVars_disjoint sp.disjoint)
    have hlr_sub : regionWVars m d sp.left ∪ regionWVars m d sp.right ⊆ regionWVars m d R :=
      Finset.union_subset (regionWVars_mono le_rfl sp.left_subset)
        (regionWVars_mono le_rfl sp.right_subset)
    have hdisj : Disjoint ({wSplitVar m ⟨d, hd'⟩ R sp} : Finset _) (regionWVars m d R) :=
      Finset.disjoint_singleton_left.mpr (wSplitVar_notMem_regionWVars m ⟨d, hd'⟩ R sp R)
    have hsub : {wSplitVar m ⟨d, hd'⟩ R sp} ∪ regionWVars m d R ⊆ regionWVars m (d + 1) R :=
      Finset.union_subset
        (Finset.singleton_subset_iff.mpr (wSplitVar_mem_regionWVars_succ m ⟨d, hd'⟩ R sp))
        (regionWVars_mono (Nat.le_succ d) subset_rfl)
    exact ((isMultilinearOn_X (Finset.mem_singleton_self _)).mul (hlr.mono hlr_sub) hdisj).mono
      hsub

/-- `partialEvalX` depends only on the values of `α` on variables in `V \ X` for any polynomial
multilinear on `V`. -/
theorem partialEvalX_congr_of_isMultilinearOn {σ : Type*} [DecidableEq σ] {X V : Finset σ}
    {α₁ α₂ : σ → K} {f : MvPolynomial σ K} (hf : IsMultilinearOn V f)
    (hagree : ∀ v ∈ V, v ∉ X → α₁ v = α₂ v) :
    partialEvalX X α₁ f = partialEvalX X α₂ f := by
  classical
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, partialEvalX_C, partialEvalX_C,
    Finsupp.prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [map_pow, map_pow]
  congr 1
  by_cases hiX : i ∈ X
  · rw [partialEvalX_X_of_mem X α₁ hiX, partialEvalX_X_of_mem X α₂ hiX]
  · rw [partialEvalX_X_of_notMem X α₁ hiX, partialEvalX_X_of_notMem X α₂ hiX,
      hagree i ((hf m hm).2 hi) hiX]

/-- The target pairing polynomial on a region `R` for a non-crossing matching `π`: the product of
`1 + X (xVar m x) * X (xVar m (π x))` over all left endpoints `x ∈ R.regionSet` with `x < π x`. -/
noncomputable def regionPairingPoly (K : Type u) [CommSemiring K] (m : ℕ)
    (π : Fin (2 * m) → Fin (2 * m)) (R : Region m) :
    MvPolynomial (Fin (universalPairingVars m)) K :=
  ∏ x ∈ R.regionSet.filter (fun x => x.1 < (π x).1),
    (1 + MvPolynomial.X (xVar m x) * MvPolynomial.X (xVar m (π x)))

theorem regionPairingPoly_split {m : ℕ} {π : Fin (2 * m) → Fin (2 * m)} {R : Region m}
    (sp : ValidSplit m R) :
    regionPairingPoly K m π sp.left * regionPairingPoly K m π sp.right =
      regionPairingPoly K m π R := by
  unfold regionPairingPoly
  rw [← Finset.prod_union]
  · congr 1
    rw [← sp.union_eq, Finset.filter_union]
  · exact sp.disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- Auxiliary selector assignment on `WKey m` induced by a split tree `t`. -/
def treeAssignKey (K : Type u) [CommSemiring K] {m : ℕ} {π : Fin (2 * m) → Fin (2 * m)} :
    {d : ℕ} → {R : Region m} → SplitTree m π d R → WKey m → K
  | _, _, .base _ _ _ => fun _ => 0
  | _, _, .pass (d := d) (R := R) t => fun key =>
    if key.1.1 = d ∧ key.2.1 = R ∧ key.2.2 = none then 1 else treeAssignKey K t key
  | _, _, .split (d := d) (R := R) sp t₁ t₂ => fun key =>
    if key.1.1 = d ∧ key.2.1 = R ∧ key.2.2 = some sp.1 then 1
    else treeAssignKey K t₁ key + treeAssignKey K t₂ key

/-- `treeAssignKey t` vanishes outside strictly lower rounds `d' < d` and subregions
`R'.regionSet ⊆ R.regionSet`. -/
theorem treeAssignKey_eq_zero_of_outside {m d : ℕ} {π : Fin (2 * m) → Fin (2 * m)} {R : Region m}
    (t : SplitTree m π d R) (key : WKey m)
    (hout : ¬ (key.1.1 < d ∧ key.2.1.regionSet ⊆ R.regionSet)) :
    treeAssignKey K t key = 0 := by
  induction t with
  | base _ _ _ => rfl
  | @pass d R t ih =>
    unfold treeAssignKey
    split_ifs with h
    · exfalso
      exact hout ⟨by omega, by rw [h.2.1]⟩
    · exact ih fun hlt => hout ⟨Nat.lt_succ_of_lt hlt.1, hlt.2⟩
  | @split d R sp t₁ t₂ ih₁ ih₂ =>
    unfold treeAssignKey
    split_ifs with h
    · exfalso
      exact hout ⟨by omega, by rw [h.2.1]⟩
    · rw [ih₁ (fun hlt => hout ⟨Nat.lt_succ_of_lt hlt.1, hlt.2.trans sp.left_subset⟩),
        ih₂ (fun hlt => hout ⟨Nat.lt_succ_of_lt hlt.1, hlt.2.trans sp.right_subset⟩), add_zero]

/-- Lift `treeAssignKey` to all variables `Fin (universalPairingVars m)`. -/
noncomputable def treeAssign (K : Type u) [CommSemiring K] {m d : ℕ}
    {π : Fin (2 * m) → Fin (2 * m)} {R : Region m} (t : SplitTree m π d R) :
    Fin (universalPairingVars m) → K := fun v =>
  match (varEquiv m).symm v with
  | Sum.inl _ => 0
  | Sum.inr key => treeAssignKey K t key

/-- Substituting `treeAssign K t` into `layerPoly K m d hd R` yields `regionPairingPoly K m π R`. -/
theorem partialEvalX_layerPoly_treeAssign {m d : ℕ} {π : Fin (2 * m) → Fin (2 * m)}
    (hM : IsNonCrossingMatching Finset.univ π) {R : Region m}
    (t : SplitTree m π d R) (hd : d ≤ depthLevels m) :
    partialEvalX (mainVars m) (treeAssign K t) (layerPoly K m d hd R) =
      regionPairingPoly K m π R := by
  induction t with
  | base R hsz hpair =>
    unfold layerPoly
    rw [ite_eq_left hsz, map_add, map_one, map_mul,
      partialEvalX_X_of_mem _ _ (xVar_mem_mainVars m R.minElem),
      partialEvalX_X_of_mem _ _ (xVar_mem_mainVars m R.maxElem)]
    have hspec := Region.size_two_spec hsz
    have hpair_symm : π R.maxElem = R.minElem := by
      rw [← hpair, hM.invol R.minElem (Finset.mem_univ _)]
    have hfilter : R.regionSet.filter (fun x => x.1 < (π x).1) = {R.minElem} := by
      ext x
      rw [Finset.mem_filter, hspec.2, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hlt⟩
        · rfl
        · rw [hpair_symm] at hlt; omega
      · rintro rfl
        exact ⟨Or.inl rfl, by rw [hpair]; exact hspec.1⟩
    rw [regionPairingPoly, hfilter, Finset.prod_singleton, hpair]
  | @pass d R t ih =>
    have hd' : d < depthLevels m := by omega
    unfold layerPoly
    rw [map_add, map_mul, map_sum,
      partialEvalX_X_of_notMem _ _ (wPassVar_notMem_mainVars m ⟨d, hd'⟩ R)]
    have hpass_val : treeAssign K (SplitTree.pass t) (wPassVar m ⟨d, hd'⟩ R) = 1 := by
      simp [treeAssign, wPassVar, treeAssignKey]
    have hsplit_zero : ∀ sp : ValidSplit m R,
        treeAssign K (SplitTree.pass t) (wSplitVar m ⟨d, hd'⟩ R sp) = 0 := by
      intro sp
      simp only [treeAssign, wSplitVar, Equiv.symm_apply_apply, treeAssignKey]
      rw [ite_eq_right (by intro h; cases h.2.2)]
      exact treeAssignKey_eq_zero_of_outside t _ (fun h => by dsimp only at h; omega)
    have hsum0 : ∑ sp : ValidSplit m R,
        partialEvalX (mainVars m) (treeAssign K (SplitTree.pass t))
          (MvPolynomial.X (wSplitVar m ⟨d, hd'⟩ R sp) *
            (layerPoly K m d (le_of_lt hd') sp.left *
              layerPoly K m d (le_of_lt hd') sp.right)) = 0 := by
      refine Finset.sum_eq_zero fun sp _ => ?_
      rw [map_mul, partialEvalX_X_of_notMem _ _ (wSplitVar_notMem_mainVars m ⟨d, hd'⟩ R sp),
        hsplit_zero sp, map_zero, zero_mul]
    have hcongr : partialEvalX (mainVars m) (treeAssign K (SplitTree.pass t))
        (layerPoly K m d (le_of_lt hd') R) =
        partialEvalX (mainVars m) (treeAssign K t) (layerPoly K m d (le_of_lt hd') R) := by
      refine partialEvalX_congr_of_isMultilinearOn (isMultilinearOn_layerPoly (le_of_lt hd') R)
        fun v hv _ => ?_
      rw [mem_regionWVars_iff] at hv
      unfold treeAssign
      cases h : (varEquiv m).symm v with
      | inl _ => rfl
      | inr key =>
        rw [h] at hv
        dsimp only at hv ⊢
        rw [treeAssignKey]
        dsimp only
        rw [ite_eq_right (by intro heq; omega)]
    rw [hpass_val, map_one, one_mul, hsum0, add_zero, hcongr, ih (le_of_lt hd')]
  | @split d R sp t₁ t₂ ih₁ ih₂ =>
    have hd' : d < depthLevels m := by omega
    unfold layerPoly
    rw [map_add, map_mul, map_sum,
      partialEvalX_X_of_notMem _ _ (wPassVar_notMem_mainVars m ⟨d, hd'⟩ R)]
    have hpass_val : treeAssign K (SplitTree.split sp t₁ t₂) (wPassVar m ⟨d, hd'⟩ R) = 0 := by
      simp only [treeAssign, wPassVar, Equiv.symm_apply_apply, treeAssignKey]
      rw [ite_eq_right (by intro h; cases h.2.2),
        treeAssignKey_eq_zero_of_outside t₁ _ (fun h => by dsimp only at h; omega),
        treeAssignKey_eq_zero_of_outside t₂ _ (fun h => by dsimp only at h; omega), add_zero]
    have hsplit_val : ∀ sp' : ValidSplit m R,
        treeAssign K (SplitTree.split sp t₁ t₂) (wSplitVar m ⟨d, hd'⟩ R sp') =
          if sp' = sp then 1 else 0 := by
      intro sp'
      simp only [treeAssign, wSplitVar, Equiv.symm_apply_apply, treeAssignKey]
      by_cases heq : sp' = sp
      · subst heq
        simp
      · have hne : sp'.1 ≠ sp.1 := fun h => heq (Subtype.ext h)
        rw [ite_eq_right (by intro h; exact hne (Option.some.inj h.2.2)),
          ite_eq_right heq,
          treeAssignKey_eq_zero_of_outside t₁ _ (fun h => by dsimp only at h; omega),
          treeAssignKey_eq_zero_of_outside t₂ _ (fun h => by dsimp only at h; omega), add_zero]
    have hcongr₁ : partialEvalX (mainVars m) (treeAssign K (SplitTree.split sp t₁ t₂))
        (layerPoly K m d (le_of_lt hd') sp.left) =
        partialEvalX (mainVars m) (treeAssign K t₁)
          (layerPoly K m d (le_of_lt hd') sp.left) := by
      refine partialEvalX_congr_of_isMultilinearOn
        (isMultilinearOn_layerPoly (le_of_lt hd') sp.left) fun v hv _ => ?_
      rw [mem_regionWVars_iff] at hv
      unfold treeAssign
      cases h : (varEquiv m).symm v with
      | inl _ => rfl
      | inr key =>
        rw [h] at hv
        dsimp only at hv ⊢
        rw [treeAssignKey]
        dsimp only
        rw [ite_eq_right (by intro heq; omega)]
        have hzero₂ : treeAssignKey K t₂ key = 0 := by
          refine treeAssignKey_eq_zero_of_outside t₂ key fun hsub => ?_
          obtain ⟨x, hx⟩ := key.2.1.regionSet_nonempty
          exact Finset.disjoint_left.mp sp.disjoint (hv.2 hx) (hsub.2 hx)
        rw [hzero₂, add_zero]
    have hcongr₂ : partialEvalX (mainVars m) (treeAssign K (SplitTree.split sp t₁ t₂))
        (layerPoly K m d (le_of_lt hd') sp.right) =
        partialEvalX (mainVars m) (treeAssign K t₂)
          (layerPoly K m d (le_of_lt hd') sp.right) := by
      refine partialEvalX_congr_of_isMultilinearOn
        (isMultilinearOn_layerPoly (le_of_lt hd') sp.right) fun v hv _ => ?_
      rw [mem_regionWVars_iff] at hv
      unfold treeAssign
      cases h : (varEquiv m).symm v with
      | inl _ => rfl
      | inr key =>
        rw [h] at hv
        dsimp only at hv ⊢
        rw [treeAssignKey]
        dsimp only
        rw [ite_eq_right (by intro heq; omega)]
        have hzero₁ : treeAssignKey K t₁ key = 0 := by
          refine treeAssignKey_eq_zero_of_outside t₁ key fun hsub => ?_
          obtain ⟨x, hx⟩ := key.2.1.regionSet_nonempty
          exact Finset.disjoint_left.mp sp.disjoint (hsub.2 hx) (hv.2 hx)
        rw [hzero₁, zero_add]
    rw [hpass_val, map_zero, zero_mul, zero_add, Finset.sum_eq_single sp]
    · rw [map_mul, map_mul,
        partialEvalX_X_of_notMem _ _ (wSplitVar_notMem_mainVars m ⟨d, hd'⟩ R sp),
        hsplit_val sp, ite_eq_left rfl, map_one, one_mul, hcongr₁, hcongr₂,
        ih₁ (le_of_lt hd'), ih₂ (le_of_lt hd'), regionPairingPoly_split sp]
    · intro sp' _ hne
      rw [map_mul, partialEvalX_X_of_notMem _ _ (wSplitVar_notMem_mainVars m ⟨d, hd'⟩ R sp'),
        hsplit_val sp', ite_eq_right hne, map_zero, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ sp) hnot

/-- **Full-Rank Universal Pairing Theorem**: over every field `K`, for every `m : ℕ` and every
balanced bipartition `Y ∈ (mainVars m).powersetCard m`, there exists an assignment `α` to the
auxiliary variables such that `partialDerivMatrix Y (mainVars m \ Y)` of
`partialEvalX (mainVars m) α (universalPairingPoly K m)` has full rank `2 ^ m`. -/
theorem exists_partialEvalX_fullRank_universalPairingPoly (K : Type u) [Field K] (m : ℕ) :
    ∀ Y ∈ (mainVars m).powersetCard m, ∃ α : Fin (universalPairingVars m) → K,
      (partialDerivMatrix Y (mainVars m \ Y)
        (partialEvalX (mainVars m) α (universalPairingPoly K m))).rank = 2 ^ m := by
  intro Y hY
  rw [Finset.mem_powersetCard] at hY
  rcases hY with ⟨hYsub, hYcard⟩
  by_cases hm : 1 ≤ m
  · -- Pull `Y` back to `Y₀ ⊆ Fin (2 * m)` via the injection `xVar m`.
    let Y₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun k => xVar m k ∈ Y
    have hY_eq : Y₀.image (xVar m) = Y := by
      ext v
      simp only [Y₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hv
        rcases Finset.mem_image.mp (hYsub hv) with ⟨k, _, rfl⟩
        exact ⟨k, hv, rfl⟩
    have hY₀_card : Y₀.card = m := by
      rw [← Finset.card_image_of_injective Y₀ (xVar_injective m), hY_eq, hYcard]
    obtain ⟨π, hM, hflip⟩ := exists_dyck_nonCrossingMatching hY₀_card
    obtain ⟨t⟩ := exists_splitTree_fullRegion hm hM
    refine ⟨treeAssign K t, ?_⟩
    have heval : partialEvalX (mainVars m) (treeAssign K t) (universalPairingPoly K m) =
        regionPairingPoly K m π (Region.fullRegion m hm) := by
      unfold universalPairingPoly
      rw [dite_eq_left hm]
      exact partialEvalX_layerPoly_treeAssign hM t le_rfl
    rw [heval]
    -- Identify `regionPairingPoly K m π (fullRegion m hm)` with `pairingPoly Y (mainVars m \ Y) e`.
    let invX : ∀ v ∈ mainVars m, Fin (2 * m) := fun v hv => (Finset.mem_image.mp hv).choose
    have hinvX_spec : ∀ v (hv : v ∈ mainVars m), xVar m (invX v hv) = v := fun v hv =>
      (Finset.mem_image.mp hv).choose_spec.2
    have hinvX_xVar : ∀ k (hv : xVar m k ∈ mainVars m), invX (xVar m k) hv = k := fun k hv =>
      xVar_injective m (hinvX_spec (xVar m k) hv)
    let eFun : Y → (mainVars m \ Y : Finset _) := fun y =>
      let k := invX y.1 (hYsub y.2)
      ⟨xVar m (π k), by
        rw [Finset.mem_sdiff]
        refine ⟨xVar_mem_mainVars m (π k), fun hmem => ?_⟩
        have hkY₀ : k ∈ Y₀ := by
          simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and, k, hinvX_spec]
          exact y.2
        have hpkY₀ : π k ∈ Y₀ := by
          simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hmem
        exact (hflip k).mp hkY₀ hpkY₀⟩
    let eInv : (mainVars m \ Y : Finset _) → Y := fun z =>
      let k := invX z.1 (Finset.mem_sdiff.mp z.2).1
      ⟨xVar m (π k), by
        have hkNot : k ∉ Y₀ := by
          simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and, k, hinvX_spec]
          exact (Finset.mem_sdiff.mp z.2).2
        have hpkY₀ : π k ∈ Y₀ := by
          by_contra hnot
          exact hkNot ((hflip k).mpr hnot)
        simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and] at hpkY₀
        exact hpkY₀⟩
    let e : Y ≃ (mainVars m \ Y : Finset _) :=
      { toFun := eFun
        invFun := eInv
        left_inv := fun y => by
          apply Subtype.ext
          dsimp only [eFun, eInv]
          rw [hinvX_xVar _ (xVar_mem_mainVars m _), hM.invol _ (Finset.mem_univ _),
            hinvX_spec _ (hYsub y.2)]
        right_inv := fun z => by
          apply Subtype.ext
          dsimp only [eFun, eInv]
          rw [hinvX_xVar _ (xVar_mem_mainVars m _), hM.invol _ (Finset.mem_univ _),
            hinvX_spec _ (Finset.mem_sdiff.mp z.2).1] }
    have hpoly_eq : regionPairingPoly K m π (Region.fullRegion m hm) =
        (pairingPoly Y (mainVars m \ Y) e : MvPolynomial _ K) := by
      unfold regionPairingPoly pairingPoly
      rw [Region.regionSet_fullRegion]
      refine Finset.prod_bij (fun x _ =>
        if hx : x ∈ Y₀ then
          ⟨xVar m x, by
            simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx⟩
        else
          ⟨xVar m (π x), by
            have hpx : π x ∈ Y₀ := by
              by_contra hnot
              exact hx ((hflip x).mpr hnot)
            simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and] at hpx
            exact hpx⟩) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        by_cases h1 : x₁ ∈ Y₀ <;> by_cases h2 : x₂ ∈ Y₀
        · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
          exact xVar_injective m heq
        · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
          have hx12 : x₁ = π x₂ := xVar_injective m heq
          have hpx1 : π x₁ = x₂ := by rw [hx12, hM.invol x₂ (Finset.mem_univ _)]
          rw [hpx1, hx12] at hx₁
          omega
        · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
          have hx12 : π x₁ = x₂ := xVar_injective m heq
          have hpx2 : π x₂ = x₁ := by rw [← hx12, hM.invol x₁ (Finset.mem_univ _)]
          rw [hpx2, ← hx12] at hx₂
          omega
        · simp only [h1, h2, ↓reduceDIte, Subtype.mk.injEq] at heq
          have hpx : π x₁ = π x₂ := xVar_injective m heq
          have := congrArg π hpx
          rwa [hM.invol x₁ (Finset.mem_univ _), hM.invol x₂ (Finset.mem_univ _)] at this
      · intro y _
        let k := invX y.1 (hYsub y.2)
        have hk : xVar m k = y.1 := hinvX_spec y.1 (hYsub y.2)
        have hkY₀ : k ∈ Y₀ := by
          simp only [Y₀, Finset.mem_filter, Finset.mem_univ, true_and, hk]; exact y.2
        have hne : k.1 ≠ (π k).1 := fun h => hM.noFix k (Finset.mem_univ _) (Fin.ext h).symm
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
          simp only [hkY₀, ↓reduceDIte]
          exact Subtype.ext hk
        · have hpkNot : π k ∉ Y₀ := (hflip k).mp hkY₀
          refine ⟨π k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [hM.invol k (Finset.mem_univ _)]; exact hgt⟩, ?_⟩
          simp only [hpkNot, ↓reduceDIte]
          apply Subtype.ext
          dsimp only
          rw [hM.invol k (Finset.mem_univ _), hk]
      · intro x _
        by_cases hx : x ∈ Y₀
        · simp only [hx, ↓reduceDIte]
          change 1 + X (xVar m x) * X (xVar m (π x)) =
            1 + X (xVar m x) * X (xVar m (π (invX (xVar m x) (xVar_mem_mainVars m x))))
          rw [hinvX_xVar x (xVar_mem_mainVars m x)]
        · simp only [hx, ↓reduceDIte]
          change 1 + X (xVar m x) * X (xVar m (π x)) =
            1 + X (xVar m (π x)) *
              X (xVar m (π (invX (xVar m (π x)) (xVar_mem_mainVars m (π x)))))
          rw [hinvX_xVar (π x) (xVar_mem_mainVars m (π x)), hM.invol x (Finset.mem_univ _),
            mul_comm]
    rw [hpoly_eq, rank_partialDerivMatrix_pairingPoly Finset.disjoint_sdiff e, hYcard]
  · -- `m = 0`: `universalPairingPoly K 0 = 1`, and `Y = ∅`, `mainVars 0 \ Y = ∅`.
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨fun _ => 0, ?_⟩
    have hY0 : Y = ∅ := Finset.card_eq_zero.mp hYcard
    have hM0 : mainVars 0 = ∅ := Finset.card_eq_zero.mp (by simp)
    subst hY0
    rw [hM0, Finset.empty_sdiff]
    have hpoly : partialEvalX (∅ : Finset _) (fun _ => (0 : K)) (universalPairingPoly K 0) =
        (pairingPoly ∅ ∅ (Equiv.refl _) : MvPolynomial _ K) := by
      unfold universalPairingPoly pairingPoly
      rw [dite_eq_right (by omega), map_one]
      simp
    rw [hpoly, rank_partialDerivMatrix_pairingPoly (Finset.disjoint_empty_left _) (Equiv.refl _)]
    simp

end Polynomials

/-! ### Layered polynomial-size `O((log m)^2)`-depth syntactically multilinear circuit -/

section LayeredCircuit

variable (K : Type u) [CommSemiring K]

omit [CommSemiring K] in
/-- Depth of a binary addition gate on two formulas `F, G`. -/
private theorem depth_gate_add {n : ℕ} (F G : Formula (arithSignature K) n) :
    (Formula.gate (σ := arithSignature K) ArithOp.add ![F, G]).depth = max F.depth G.depth + 1 := by
  rw [Formula.depth_gate]
  have hsup : (Finset.univ.sup fun j : Fin 2 => ((![F, G]) j).depth) = max F.depth G.depth := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine max_le ?_ ?_
      · exact Finset.le_sup (f := fun j : Fin 2 => ((![F, G]) j).depth) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun j : Fin 2 => ((![F, G]) j).depth) (Finset.mem_univ 1)
  rw [hsup]

omit [CommSemiring K] in
/-- Depth of a binary multiplication gate on two formulas `F, G`. -/
private theorem depth_gate_mul {n : ℕ} (F G : Formula (arithSignature K) n) :
    (Formula.gate (σ := arithSignature K) ArithOp.mul ![F, G]).depth = max F.depth G.depth + 1 := by
  rw [Formula.depth_gate]
  have hsup : (Finset.univ.sup fun j : Fin 2 => ((![F, G]) j).depth) = max F.depth G.depth := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine max_le ?_ ?_
      · exact Finset.le_sup (f := fun j : Fin 2 => ((![F, G]) j).depth) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun j : Fin 2 => ((![F, G]) j).depth) (Finset.mem_univ 1)
  rw [hsup]

/-- Balanced binary addition tree of arithmetic formulas over a nonempty list. -/
def balancedAddFormula {n : ℕ} (l : List (Formula (arithSignature K) n)) :
    Formula (arithSignature K) n :=
  l.balancedFold (fun F G => Formula.gate ArithOp.add ![F, G])
    (Formula.gate (ArithOp.const 0) Fin.elim0) id

theorem balancedAddFormula_eval {n m : ℕ} (l : List (Formula (arithSignature K) n))
    (x : Fin n → MvPolynomial (Fin (universalPairingVars m)) K) :
    (balancedAddFormula K l).eval (arithInterpretationWith K MvPolynomial.C) x =
      (l.map fun F => F.eval (arithInterpretationWith K MvPolynomial.C) x).sum := by
  let I :=
    arithInterpretationWith K (MvPolynomial.C : K → MvPolynomial (Fin (universalPairingVars m)) K)
  unfold balancedAddFormula
  refine List.balancedFold_induction
    (op := fun F G => Formula.gate (σ := arithSignature K) ArithOp.add ![F, G])
    (e := Formula.gate (σ := arithSignature K) (ArithOp.const 0) Fin.elim0) (f := id)
    (p := fun l (F : Formula (arithSignature K) n) =>
      F.eval I x = (l.map fun G => G.eval I x).sum)
    (by simp [I]) (fun F => by simp [I]) (fun l₁ l₂ F G _ _ hF hG => ?_) l
  simp only [Formula.eval_gate, I, arithInterpretationWith_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, List.map_append, List.sum_append, hF, hG]

theorem balancedAddFormula_varSet {n : ℕ} (l : List (Formula (arithSignature K) n))
    {V : Finset (Fin n)} (hV : ∀ F ∈ l, F.varSet ⊆ V) :
    (balancedAddFormula K l).varSet ⊆ V := by
  unfold balancedAddFormula
  refine List.balancedFold_induction
    (op := fun F G => Formula.gate (σ := arithSignature K) ArithOp.add ![F, G])
    (e := Formula.gate (σ := arithSignature K) (ArithOp.const 0) Fin.elim0) (f := id)
    (p := fun l (F : Formula (arithSignature K) n) => (∀ G ∈ l, G.varSet ⊆ V) → F.varSet ⊆ V)
    (fun _ => by rw [Formula.varSet_const]; exact Finset.empty_subset _)
    (fun F h => h F List.mem_cons_self)
    (fun l₁ l₂ F G _ _ hF hG h => by
      rw [Formula.varSet_add]
      exact Finset.union_subset
        (hF fun H hH => h H (List.mem_append_left _ hH))
        (hG fun H hH => h H (List.mem_append_right _ hH))) l hV

theorem balancedAddFormula_isSubstMultilinear {n r : ℕ} {S : Fin n → Finset (Fin r)}
    (l : List (Formula (arithSignature K) n)) (h : ∀ F ∈ l, F.IsSubstMultilinear S) :
    (balancedAddFormula K l).IsSubstMultilinear S := by
  unfold balancedAddFormula
  refine List.balancedFold_induction
    (op := fun F G => Formula.gate (σ := arithSignature K) ArithOp.add ![F, G])
    (e := Formula.gate (σ := arithSignature K) (ArithOp.const 0) Fin.elim0) (f := id)
    (p := fun l (F : Formula (arithSignature K) n) =>
      (∀ G ∈ l, G.IsSubstMultilinear S) → F.IsSubstMultilinear S)
    (fun _ => trivial)
    (fun F hF => hF F List.mem_cons_self)
    (fun l₁ l₂ F G _ _ hF hG h' =>
      ⟨hF fun H hH => h' H (List.mem_append_left _ hH),
       hG fun H hH => h' H (List.mem_append_right _ hH)⟩) l h

theorem balancedAddFormula_size_le {n : ℕ} (l : List (Formula (arithSignature K) n))
    {B : ℕ} (hB : ∀ F ∈ l, F.size ≤ B) :
    (balancedAddFormula K l).size ≤ l.length * (B + 1) + 1 := by
  have h1 : ∀ (l : List (Formula (arithSignature K) n)),
      (∀ F ∈ l, F.size ≤ B) →
      (balancedAddFormula K l).size ≤
        if l = [] then 1 else l.length * (B + 1) - 1 := by
    intro l
    unfold balancedAddFormula
    refine List.balancedFold_induction
      (op := fun F G => Formula.gate (σ := arithSignature K) ArithOp.add ![F, G])
      (e := Formula.gate (σ := arithSignature K) (ArithOp.const 0) Fin.elim0) (f := id)
      (p := fun l (F : Formula (arithSignature K) n) => (∀ G ∈ l, G.size ≤ B) →
        F.size ≤ if l = [] then 1 else l.length * (B + 1) - 1)
      (fun _ => by simp)
      (fun F h => by
        simp only [List.cons_ne_self, ↓reduceIte, List.length_singleton, one_mul,
          Nat.add_sub_cancel]
        exact h F List.mem_cons_self)
      (fun l₁ l₂ F G h₁ h₂ hF hG h => ?_) l
    have hF' := hF fun H hH => h H (List.mem_append_left _ hH)
    have hG' := hG fun H hH => h H (List.mem_append_right _ hH)
    rw [ite_eq_right h₁] at hF'
    rw [ite_eq_right h₂] at hG'
    have hne : l₁ ++ l₂ ≠ [] := fun h0 => h₁ (List.append_eq_nil_iff.mp h0).1
    rw [ite_eq_right hne, Formula.size_gate, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      List.length_append]
    have hlen1 : 1 ≤ l₁.length := List.length_pos_iff.mpr h₁
    have hlen2 : 1 ≤ l₂.length := List.length_pos_iff.mpr h₂
    have hmul1 : 1 ≤ l₁.length * (B + 1) := Nat.mul_pos hlen1 (Nat.succ_pos B)
    have hmul2 : 1 ≤ l₂.length * (B + 1) := Nat.mul_pos hlen2 (Nat.succ_pos B)
    rw [add_mul]
    omega
  have := h1 l hB
  split_ifs at this <;> omega

theorem balancedAddFormula_depth_le {n : ℕ} (l : List (Formula (arithSignature K) n))
    {D : ℕ} (hl : ∀ F ∈ l, F.depth ≤ D) (hD : 1 ≤ D) :
    (balancedAddFormula K l).depth ≤ D + Nat.clog 2 l.length := by
  have h := List.apply_balancedFold_le (d := Formula.depth) (c := 1) (D := D)
    (op := fun F G : Formula (arithSignature K) n => Formula.gate ArithOp.add ![F, G])
    (e := Formula.gate (ArithOp.const 0) Fin.elim0) (f := id)
    (fun F G => (depth_gate_add K F G).le)
    hl (fun _ => by simpa using hD)
  simpa only [balancedAddFormula, one_mul] using h

/-- Indexing canonical regions of `Fin (2 * m)` by `Fin (Fintype.card (Region m))`. -/
noncomputable def regEquiv (m : ℕ) : Region m ≃ Fin (Fintype.card (Region m)) :=
  Fintype.equivFin (Region m)

/-- Base-layer formula for region `R`: `1 + X minElem * X maxElem` if `R.size = 2`, else `0`. -/
noncomputable def baseFormula (m : ℕ) (R : Region m) :
    Formula (arithSignature K) (universalPairingVars m) :=
  if R.size = 2 then
    Formula.gate ArithOp.add
      ![Formula.gate (ArithOp.const 1) Fin.elim0,
        Formula.gate ArithOp.mul
          ![Formula.input (xVar m R.minElem), Formula.input (xVar m R.maxElem)]]
  else
    Formula.gate (ArithOp.const 0) Fin.elim0

theorem baseFormula_arithPoly (m : ℕ) (R : Region m) :
    (baseFormula K m R).arithPoly = layerPoly K m 0 (Nat.zero_le _) R := by
  unfold baseFormula layerPoly
  split_ifs <;> simp [Formula.arithPoly]

theorem baseFormula_isSyntacticMultilinear (m : ℕ) (R : Region m) :
    (baseFormula K m R).IsSyntacticMultilinear := by
  unfold baseFormula
  split_ifs with hsz
  · have hspec := Region.size_two_spec hsz
    refine ⟨trivial, trivial, trivial, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Formula.varSet_input, Finset.disjoint_singleton]
    intro h
    have := congrArg Fin.val (xVar_injective m h)
    omega
  · exact trivial

theorem baseFormula_varSet_subset (m : ℕ) (R : Region m) :
    (baseFormula K m R).varSet ⊆ regionWVars m 0 R := by
  unfold baseFormula
  split_ifs
  · intro v hv
    rw [Formula.varSet_add] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Formula.varSet_const, Finset.empty_union] at hv
    rw [Formula.varSet_mul] at hv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Formula.varSet_input, Finset.mem_union, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (xVar_mem_regionWVars_iff m 0 R R.minElem).mpr R.minElem_mem
    · exact (xVar_mem_regionWVars_iff m 0 R R.maxElem).mpr R.maxElem_mem
  · rw [Formula.varSet_const]
    exact Finset.empty_subset _

theorem baseFormula_size_le (m : ℕ) (R : Region m) : (baseFormula K m R).size ≤ 3 := by
  unfold baseFormula
  split_ifs <;> simp [Fin.sum_univ_two]

theorem baseFormula_depth_le (m : ℕ) (R : Region m) : (baseFormula K m R).depth ≤ 2 := by
  unfold baseFormula
  split_ifs
  · rw [depth_gate_add K, depth_gate_mul K]
    simp
  · simp

/-- Single-layer step formula computing round `d + 1` for region `R` from the original variables
(left block of inputs) and the round-`d` region values (right block of inputs). -/
noncomputable def stepFormula (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    Formula (arithSignature K) (universalPairingVars m + Fintype.card (Region m)) :=
  let N := universalPairingVars m
  let M := Fintype.card (Region m)
  let inVar (v : Fin N) : Formula (arithSignature K) (N + M) :=
    Formula.input (Fin.castAdd M v)
  let inReg (R' : Region m) : Formula (arithSignature K) (N + M) :=
    Formula.input (Fin.natAdd N (regEquiv m R'))
  let passTerm : Formula (arithSignature K) (N + M) :=
    Formula.gate ArithOp.mul ![inVar (wPassVar m d R), inReg R]
  let splitTerms : List (Formula (arithSignature K) (N + M)) :=
    (Finset.univ : Finset (ValidSplit m R)).toList.map fun sp =>
      Formula.gate ArithOp.mul
        ![inVar (wSplitVar m d R sp),
          Formula.gate ArithOp.mul ![inReg sp.left, inReg sp.right]]
  balancedAddFormula K (passTerm :: splitTerms)

/-- Substitution map assigning each left input `v` to `{v}` and each right input `regEquiv R` to
`regionWVars m d R`. -/
noncomputable def layerSubst (m d : ℕ) :
    Fin (universalPairingVars m + Fintype.card (Region m)) →
      Finset (Fin (universalPairingVars m)) :=
  Fin.append (fun v => {v}) (fun idx => regionWVars m d ((regEquiv m).symm idx))

theorem stepFormula_eval (m : ℕ) (d : Fin (depthLevels m)) (R : Region m)
    (prev : Region m → MvPolynomial (Fin (universalPairingVars m)) K) :
    (stepFormula K m d R).eval (arithInterpretationWith K MvPolynomial.C)
        (Fin.append MvPolynomial.X (fun idx => prev ((regEquiv m).symm idx))) =
      MvPolynomial.X (wPassVar m d R) * prev R +
        ∑ sp : ValidSplit m R,
          MvPolynomial.X (wSplitVar m d R sp) * (prev sp.left * prev sp.right) := by
  unfold stepFormula
  dsimp only
  rw [balancedAddFormula_eval]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Formula.eval_gate,
    arithInterpretationWith_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Formula.eval_input, Fin.append_left, Fin.append_right,
    Equiv.symm_apply_apply]
  congr 1
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

theorem stepFormula_isSubstMultilinear (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    (stepFormula K m d R).IsSubstMultilinear (layerSubst m d.1) := by
  unfold stepFormula
  dsimp only
  refine balancedAddFormula_isSubstMultilinear K _ fun F hF => ?_
  simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hF
  rcases hF with rfl | ⟨sp, rfl⟩
  · refine ⟨trivial, trivial, ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Formula.varSet_input, Finset.singleton_biUnion, layerSubst, Fin.append_left,
      Fin.append_right, Equiv.symm_apply_apply, Finset.disjoint_singleton_left]
    exact wPassVar_notMem_regionWVars m d R R
  · refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Formula.varSet_input, Finset.singleton_biUnion, layerSubst, Fin.append_right,
        Equiv.symm_apply_apply]
      exact regionWVars_disjoint sp.disjoint
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Formula.varSet_input]
      rw [Formula.varSet_mul]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Formula.varSet_input, Finset.singleton_biUnion, layerSubst, Fin.append_left,
        Finset.disjoint_singleton_left, Finset.mem_biUnion, Finset.mem_union,
        Finset.mem_singleton]
      rintro ⟨idx, rfl | rfl, hv⟩
      · simp only [Fin.append_right, Equiv.symm_apply_apply] at hv
        exact wSplitVar_notMem_regionWVars m d R sp sp.left hv
      · simp only [Fin.append_right, Equiv.symm_apply_apply] at hv
        exact wSplitVar_notMem_regionWVars m d R sp sp.right hv

theorem stepFormula_varSet_biUnion_subset (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    (stepFormula K m d R).varSet.biUnion (layerSubst m d.1) ⊆ regionWVars m (d.1 + 1) R := by
  intro v hv
  simp only [Finset.mem_biUnion] at hv
  rcases hv with ⟨idx, hidx, hv⟩
  have hsub : (stepFormula K m d R).varSet ⊆
      Finset.univ.filter fun j => layerSubst m d.1 j ⊆ regionWVars m (d.1 + 1) R := by
    unfold stepFormula
    dsimp only
    refine balancedAddFormula_varSet K _ fun F hF => ?_
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hF
    rcases hF with rfl | ⟨sp, rfl⟩
    · intro j hj
      rw [Formula.varSet_mul] at hj
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Formula.varSet_input, Finset.mem_union, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl
      · simp only [layerSubst, Fin.append_left, Finset.singleton_subset_iff]
        exact wPassVar_mem_regionWVars_succ m d R
      · simp only [layerSubst, Fin.append_right, Equiv.symm_apply_apply]
        exact regionWVars_mono (Nat.le_succ _) subset_rfl
    · intro j hj
      rw [Formula.varSet_mul] at hj
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Formula.varSet_input, Finset.mem_union, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | hj
      · simp only [layerSubst, Fin.append_left, Finset.singleton_subset_iff]
        exact wSplitVar_mem_regionWVars_succ m d R sp
      · rw [Formula.varSet_mul] at hj
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Formula.varSet_input, Finset.mem_union, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp only [layerSubst, Fin.append_right, Equiv.symm_apply_apply]
          exact regionWVars_mono (Nat.le_succ _) sp.left_subset
        · simp only [layerSubst, Fin.append_right, Equiv.symm_apply_apply]
          exact regionWVars_mono (Nat.le_succ _) sp.right_subset
  exact (Finset.mem_filter.mp (hsub hidx)).2 hv

theorem stepFormula_size_le (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    (stepFormula K m d R).size ≤ 3 * (1 + (2 * m + 1) ^ 2) + 1 := by
  unfold stepFormula
  dsimp only
  refine (balancedAddFormula_size_le K (B := 2) _ fun F hF => ?_).trans ?_
  · simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hF
    rcases hF with rfl | ⟨sp, rfl⟩ <;>
      simp [Formula.size_gate, Formula.size_input, Fin.sum_univ_two]
  · have hlen : (1 + (Finset.univ : Finset (ValidSplit m R)).toList.length) ≤
        1 + (2 * m + 1) ^ 2 := by
      rw [Finset.length_toList, Finset.card_univ]
      exact Nat.add_le_add_left (ValidSplit.card_le m R) 1
    simp only [List.length_cons, List.length_map]
    omega

theorem stepFormula_depth_le (m : ℕ) (d : Fin (depthLevels m)) (R : Region m) :
    (stepFormula K m d R).depth ≤ 2 + Nat.clog 2 (1 + (2 * m + 1) ^ 2) := by
  unfold stepFormula
  dsimp only
  refine (balancedAddFormula_depth_le K (D := 2) _ (fun F hF => ?_) (by omega)).trans ?_
  · simp only [List.mem_cons, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hF
    rcases hF with rfl | ⟨sp, rfl⟩
    · rw [depth_gate_mul K]; simp
    · rw [depth_gate_mul K, depth_gate_mul K]; simp
  · have hlen : (1 + (Finset.univ : Finset (ValidSplit m R)).toList.length) ≤
        1 + (2 * m + 1) ^ 2 := by
      rw [Finset.length_toList, Finset.card_univ]
      exact Nat.add_le_add_left (ValidSplit.card_le m R) 1
    simp only [List.length_cons, List.length_map]
    exact Nat.add_le_add_left (Nat.clog_mono_right 2 (by omega)) 2

/-- The multi-output layered circuit computing `layerPoly K m d hd R` simultaneously for every
canonical region `R : Region m`. -/
noncomputable def layerCircuit (m : ℕ) :
    (d : ℕ) → d ≤ depthLevels m →
      Circuit (arithSignature K) (universalPairingVars m) (Fintype.card (Region m))
  | 0, _ =>
    Circuit.pi fun idx => (baseFormula K m ((regEquiv m).symm idx)).toCircuit
  | d + 1, hd =>
    have hd' : d < depthLevels m := by omega
    let prev := layerCircuit m d (le_of_lt hd')
    let step := Circuit.pi fun idx =>
      (stepFormula K m ⟨d, hd'⟩ ((regEquiv m).symm idx)).toCircuit
    step.comp ((Circuit.wiring (arithSignature K) id).append prev)

/-- Combined correctness, syntactic multilinearity, and variable-set invariant of `layerCircuit`. -/
theorem layerCircuit_spec (m : ℕ) :
    ∀ (d : ℕ) (hd : d ≤ depthLevels m),
      (layerCircuit K m d hd).IsSyntacticMultilinear ∧
      (∀ R : Region m,
        (layerCircuit K m d hd).polynomial (regEquiv m R) = layerPoly K m d hd R) ∧
      (∀ R : Region m,
        (layerCircuit K m d hd).program.wireVarSet
          ((layerCircuit K m d hd).outputs (regEquiv m R)) ⊆ regionWVars m d R) := by
  intro d
  induction d with
  | zero =>
    intro hd
    refine ⟨?_, ?_, ?_⟩
    · rw [Circuit.IsSyntacticMultilinear, ← Program.isSubstMultilinear_singleton_iff]
      refine Circuit.IsSubstMultilinear.pi fun idx => ?_
      rw [Program.isSubstMultilinear_singleton_iff]
      exact (baseFormula_isSyntacticMultilinear K m ((regEquiv m).symm idx)).toCircuit
    · intro R
      unfold layerCircuit Circuit.polynomial
      rw [Circuit.eval_pi]
      dsimp only
      rw [Formula.eval_toCircuit, Equiv.symm_apply_apply]
      exact baseFormula_arithPoly K m R
    · intro R
      dsimp only [layerCircuit]
      rw [Circuit.wireVarSet_pi, Formula.wireVarSet_toCircuit, Equiv.symm_apply_apply]
      exact baseFormula_varSet_subset K m R
  | succ d ih =>
    intro hd
    have hd' : d < depthLevels m := by omega
    obtain ⟨hml_prev, hpoly_prev, hvar_prev⟩ := ih (le_of_lt hd')
    let prev := layerCircuit K m d (le_of_lt hd')
    let idApp := (Circuit.wiring (arithSignature K) id).append prev
    let step := Circuit.pi fun idx =>
      (stepFormula K m ⟨d, hd'⟩ ((regEquiv m).symm idx)).toCircuit
    have hidApp_ml : idApp.IsSyntacticMultilinear :=
      Circuit.IsSyntacticMultilinear.append (Circuit.isSyntacticMultilinear_wiring id) hml_prev
    have hidApp_sub : ∀ j, idApp.program.wireVarSet (idApp.outputs j) ⊆ layerSubst m d j := by
      intro j
      induction j using Fin.addCases with
      | left v =>
        simp only [idApp, Circuit.wireVarSet_append_castAdd, layerSubst, Fin.append_left]
        exact subset_rfl
      | right idx =>
        simp only [idApp, Circuit.wireVarSet_append_natAdd, layerSubst, Fin.append_right]
        simpa [prev] using hvar_prev ((regEquiv m).symm idx)
    have hstep_sub : step.program.IsSubstMultilinear (layerSubst m d) :=
      Circuit.IsSubstMultilinear.pi fun idx =>
        (stepFormula_isSubstMultilinear K m ⟨d, hd'⟩ ((regEquiv m).symm idx)).toCircuit
    refine ⟨?_, ?_, ?_⟩
    · exact Circuit.IsSyntacticMultilinear.comp_of_subst hidApp_ml hidApp_sub hstep_sub
    · intro R
      change (step.comp idApp).polynomial (regEquiv m R) = layerPoly K m (d + 1) hd R
      unfold Circuit.polynomial
      rw [Circuit.eval_comp, Circuit.eval_pi]
      dsimp only
      rw [Formula.eval_toCircuit, Equiv.symm_apply_apply]
      have harg : idApp.eval (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X =
          Fin.append MvPolynomial.X
            (fun idx => layerPoly K m d (le_of_lt hd') ((regEquiv m).symm idx)) := by
        unfold idApp
        rw [Circuit.eval_append]
        congr 1
        funext idx
        have := hpoly_prev ((regEquiv m).symm idx)
        simpa [prev, Circuit.polynomial] using this
      rw [harg, stepFormula_eval K m ⟨d, hd'⟩ R (layerPoly K m d (le_of_lt hd'))]
      rfl
    · intro R
      change (step.comp idApp).program.wireVarSet ((step.comp idApp).outputs (regEquiv m R)) ⊆
        regionWVars m (d + 1) R
      rw [Circuit.wireVarSet_comp, Circuit.wireVarSet_pi,
        Formula.wireVarSet_toCircuit, Equiv.symm_apply_apply]
      refine (Finset.biUnion_subset.mpr fun j hj =>
        (hidApp_sub j).trans (Finset.subset_biUnion_of_mem (layerSubst m d) hj)).trans ?_
      exact stepFormula_varSet_biUnion_subset K m ⟨d, hd'⟩ R

/-- Gate count bound for `layerCircuit K m d hd`. -/
theorem layerCircuit_size_le (m d : ℕ) (hd : d ≤ depthLevels m) :
    (layerCircuit K m d hd).size ≤
      Fintype.card (Region m) * (3 + d * (3 * (1 + (2 * m + 1) ^ 2) + 1)) := by
  induction d with
  | zero =>
    unfold layerCircuit
    rw [Circuit.size_pi]
    calc ∑ idx : Fin (Fintype.card (Region m)),
          ((baseFormula K m ((regEquiv m).symm idx)).toCircuit).size
        ≤ ∑ _idx : Fin (Fintype.card (Region m)), 3 :=
          Finset.sum_le_sum fun idx _ => by
            rw [Formula.size_toCircuit]; exact baseFormula_size_le K m _
      _ = Fintype.card (Region m) * (3 + 0 * (3 * (1 + (2 * m + 1) ^ 2) + 1)) := by
          simp
  | succ d ih =>
    have hd' : d < depthLevels m := by omega
    unfold layerCircuit
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, zero_add, Circuit.size_pi]
    have hstep : ∑ idx : Fin (Fintype.card (Region m)),
        ((stepFormula K m ⟨d, hd'⟩ ((regEquiv m).symm idx)).toCircuit).size ≤
        Fintype.card (Region m) * (3 * (1 + (2 * m + 1) ^ 2) + 1) := by
      calc ∑ idx : Fin (Fintype.card (Region m)),
            ((stepFormula K m ⟨d, hd'⟩ ((regEquiv m).symm idx)).toCircuit).size
          ≤ ∑ _idx : Fin (Fintype.card (Region m)), (3 * (1 + (2 * m + 1) ^ 2) + 1) :=
            Finset.sum_le_sum fun idx _ => by
              rw [Formula.size_toCircuit]; exact stepFormula_size_le K m ⟨d, hd'⟩ _
        _ = Fintype.card (Region m) * (3 * (1 + (2 * m + 1) ^ 2) + 1) := by simp
    have hprev := ih (le_of_lt hd')
    have hmul : Fintype.card (Region m) * (3 + (d + 1) * (3 * (1 + (2 * m + 1) ^ 2) + 1)) =
        Fintype.card (Region m) * (3 + d * (3 * (1 + (2 * m + 1) ^ 2) + 1)) +
          Fintype.card (Region m) * (3 * (1 + (2 * m + 1) ^ 2) + 1) := by ring
    omega

/-- Depth bound for `layerCircuit K m d hd`. -/
theorem layerCircuit_depth_le (m d : ℕ) (hd : d ≤ depthLevels m) :
    (layerCircuit K m d hd).depth ≤
      2 + d * (2 + Nat.clog 2 (1 + (2 * m + 1) ^ 2)) := by
  induction d with
  | zero =>
    unfold layerCircuit
    simpa using Circuit.depth_pi_le
      (fun idx => (baseFormula K m ((regEquiv m).symm idx)).toCircuit)
      fun idx => (Formula.depth_toCircuit_le _).trans (baseFormula_depth_le K m _)
  | succ d ih =>
    have hd' : d < depthLevels m := by omega
    unfold layerCircuit
    dsimp only
    have hstep : (Circuit.pi fun idx =>
        (stepFormula K m ⟨d, hd'⟩ ((regEquiv m).symm idx)).toCircuit).depth ≤
        2 + Nat.clog 2 (1 + (2 * m + 1) ^ 2) :=
      Circuit.depth_pi_le _ fun idx =>
        (Formula.depth_toCircuit_le _).trans (stepFormula_depth_le K m ⟨d, hd'⟩ _)
    have happ : ((Circuit.wiring (arithSignature K) id).append
        (layerCircuit K m d (le_of_lt hd'))).depth ≤ (layerCircuit K m d (le_of_lt hd')).depth := by
      have := Circuit.depth_append_le (Circuit.wiring (arithSignature K) id)
        (layerCircuit K m d (le_of_lt hd'))
      simpa using this
    have hcomp := Circuit.depth_comp_le
      (Circuit.pi fun idx => (stepFormula K m ⟨d, hd'⟩ ((regEquiv m).symm idx)).toCircuit)
      ((Circuit.wiring (arithSignature K) id).append (layerCircuit K m d (le_of_lt hd')))
    have hprev := ih (le_of_lt hd')
    have hring : 2 + (d + 1) * (2 + Nat.clog 2 (1 + (2 * m + 1) ^ 2)) =
        (2 + Nat.clog 2 (1 + (2 * m + 1) ^ 2)) +
          (2 + d * (2 + Nat.clog 2 (1 + (2 * m + 1) ^ 2))) := by ring
    omega

/-- Explicit single-output syntactically multilinear arithmetic circuit computing
`universalPairingPoly K m`. -/
noncomputable def universalPairingCircuit (m : ℕ) :
    Circuit (arithSignature K) (universalPairingVars m) 1 :=
  if hm : 1 ≤ m then
    let C := layerCircuit K m (depthLevels m) le_rfl
    ⟨C.program, fun _ => C.outputs (regEquiv m (Region.fullRegion m hm))⟩
  else
    Circuit.oneGate (ArithOp.const 1) Fin.elim0

theorem universalPairingCircuit_isSyntacticMultilinear (m : ℕ) :
    (universalPairingCircuit K m).IsSyntacticMultilinear := by
  unfold universalPairingCircuit
  split_ifs with hm
  · exact (layerCircuit_spec K m (depthLevels m) le_rfl).1
  · exact ⟨trivial, trivial⟩

theorem universalPairingCircuit_polynomial (m : ℕ) :
    (universalPairingCircuit K m).polynomial 0 = universalPairingPoly K m := by
  unfold universalPairingCircuit universalPairingPoly
  split_ifs with hm
  · exact (layerCircuit_spec K m (depthLevels m) le_rfl).2.1 (Region.fullRegion m hm)
  · simp [Circuit.polynomial]

theorem universalPairingCircuit_size_le (m : ℕ) :
    (universalPairingCircuit K m).size ≤ 60000 * (m + 1) ^ 7 := by
  unfold universalPairingCircuit
  split_ifs with hm
  · change (layerCircuit K m (depthLevels m) le_rfl).size ≤ _
    have h1 := layerCircuit_size_le K m (depthLevels m) le_rfl
    have hR : Fintype.card (Region m) ≤ (3 * (m + 1)) ^ 4 :=
      (Region.card_le m).trans (Nat.pow_le_pow_left (by omega) 4)
    have hD : depthLevels m ≤ 10 * (m + 1) := by
      have := depthLevels_le_linear m; omega
    have hS : 3 * (1 + (2 * m + 1) ^ 2) + 1 ≤ 7 * (3 * (m + 1)) ^ 2 := by
      have hsq : (2 * m + 1) ^ 2 ≤ (3 * (m + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h1' : 1 ≤ (3 * (m + 1)) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      omega
    have hinner : 3 + depthLevels m * (3 * (1 + (2 * m + 1) ^ 2) + 1) ≤
        73 * ((3 * (m + 1)) ^ 2 * (m + 1)) := by
      have hmul := Nat.mul_le_mul hD hS
      have hpos : 1 ≤ (3 * (m + 1)) ^ 2 * (m + 1) :=
        Nat.mul_pos (Nat.one_le_pow 2 _ (by omega)) (Nat.succ_pos m)
      have heq : 10 * (m + 1) * (7 * (3 * (m + 1)) ^ 2) =
          70 * ((3 * (m + 1)) ^ 2 * (m + 1)) := by ring
      omega
    have htot := Nat.mul_le_mul hR hinner
    have hrhs : (3 * (m + 1)) ^ 4 * (73 * ((3 * (m + 1)) ^ 2 * (m + 1))) =
        53217 * (m + 1) ^ 7 := by ring
    omega
  · simp only [Circuit.size_oneGate]
    have hpos : 1 ≤ (m + 1) ^ 7 := Nat.one_le_pow 7 _ (Nat.succ_pos m)
    omega

theorem universalPairingCircuit_depth_le (m : ℕ) :
    (universalPairingCircuit K m).depth ≤ 160 * (Nat.log 2 (m + 2)) ^ 2 + 120 := by
  unfold universalPairingCircuit
  split_ifs with hm
  · dsimp only
    have hout : (⟨(layerCircuit K m (depthLevels m) le_rfl).program,
        fun _ => (layerCircuit K m (depthLevels m) le_rfl).outputs
          (regEquiv m (Region.fullRegion m hm))⟩ :
        Circuit (arithSignature K) (universalPairingVars m) 1).depth ≤
        (layerCircuit K m (depthLevels m) le_rfl).depth := by
      rw [Circuit.depth_le_iff]
      intro _
      exact (layerCircuit K m (depthLevels m) le_rfl).outputDepths_le_depth _
    have h1 := hout.trans (layerCircuit_depth_le K m (depthLevels m) le_rfl)
    have hD := depthLevels_le_log m
    have hclog : Nat.clog 2 (1 + (2 * m + 1) ^ 2) ≤ 2 * Nat.log 2 (m + 2) + 8 := by
      have hpow : 1 + (2 * m + 1) ^ 2 ≤ 2 ^ (2 * Nat.log 2 (m + 2) + 8) := by
        have hm2 : m + 2 < 2 ^ (Nat.log 2 (m + 2) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m + 2)
        have hsq : (m + 2) ^ 2 ≤ (2 ^ (Nat.log 2 (m + 2) + 1)) ^ 2 :=
          Nat.pow_le_pow_left (le_of_lt hm2) 2
        have hbase : 1 + (2 * m + 1) ^ 2 ≤ 64 * (m + 2) ^ 2 := by nlinarith
        calc 1 + (2 * m + 1) ^ 2
            ≤ 64 * (m + 2) ^ 2 := hbase
          _ ≤ 64 * (2 ^ (Nat.log 2 (m + 2) + 1)) ^ 2 := Nat.mul_le_mul_left 64 hsq
          _ = 2 ^ (2 * Nat.log 2 (m + 2) + 8) := by
              rw [← pow_mul, show 64 = 2 ^ 6 by norm_num, ← pow_add]
              congr 1; omega
      exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hpow
    set L := Nat.log 2 (m + 2)
    have hmul : depthLevels m * (2 + Nat.clog 2 (1 + (2 * m + 1) ^ 2)) ≤
        (10 * L + 10) * (2 * L + 10) :=
      Nat.mul_le_mul hD (by omega)
    have hL2 : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_self L
    have hexpand : (10 * L + 10) * (2 * L + 10) = 20 * L ^ 2 + 120 * L + 100 := by ring
    omega
  · simp

/-- **`multilinear-NC^2` membership**: over every commutative semiring `K`, the universal pairing
family belongs to `MultilinearNC2 K`. -/
theorem universalPairingFamily_mem_multilinearNC2 :
    universalPairingFamily K ∈ MultilinearNC2 K := by
  refine ⟨fun m => 60000 * (m + 1) ^ 7, 160, 120, ?_, fun m => ?_⟩
  · rw [polynomiallyBounded_iff_le]
    exact ⟨60000, 7, fun _ => le_rfl⟩
  · exact ⟨universalPairingCircuit K m,
      universalPairingCircuit_isSyntacticMultilinear K m,
      universalPairingCircuit_polynomial K m,
      universalPairingCircuit_size_le K m,
      universalPairingCircuit_depth_le K m⟩

/-- Every `universalPairingPoly K m` is multilinear on all its variables, hence has total degree at
most `universalPairingVars m`. -/
theorem totalDegree_universalPairingPoly_le (m : ℕ) :
    (universalPairingPoly K m).totalDegree ≤ universalPairingVars m := by
  have hml : IsMultilinearOn Finset.univ (universalPairingPoly K m) := by
    unfold universalPairingPoly
    split_ifs with hm
    · exact (isMultilinearOn_layerPoly le_rfl (Region.fullRegion m hm)).mono (Finset.subset_univ _)
    · exact isMultilinearOn_one _
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd => ?_
  calc d.sum (fun _ e => e)
      = ∑ x ∈ d.support, d x := rfl
    _ ≤ ∑ _x ∈ d.support, 1 := Finset.sum_le_sum fun x _ => (hml d hd).1 x
    _ = d.support.card := by simp
    _ ≤ (Finset.univ : Finset (Fin (universalPairingVars m))).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = universalPairingVars m := by simp

/-- `universalPairingFamily K` is a p-family over every commutative semiring `K`. -/
theorem universalPairingFamily_isPFamily : (universalPairingFamily K).IsPFamily := by
  refine ⟨polynomiallyBounded_universalPairingVars, ?_⟩
  rw [polynomiallyBounded_iff_le]
  exact ⟨15000, 7, fun m =>
    (totalDegree_universalPairingPoly_le K m).trans (universalPairingVars_le m)⟩

end LayeredCircuit

end Cslib.Circuits.Arithmetic
