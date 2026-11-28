module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Circuit.OutputDistribution
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle-Circuit Decision-Tree Compilation, Input Pruning, and Counting

This module provides structural compilation and counting tools for Boolean oracle circuits over
`Cslib.Circuits.Boolean.oracleSignature` queried by a fixed-length Boolean oracle
`O : BitString r → Bool`:

* Compiling any size-`s` Boolean oracle circuit on a fixed input into an equivalent depth-`≤ s`
  `Cslib.DecisionTree`.
* Bijective pushforward invariance of total variation distance (`tvDist_map_equiv`).
* Input-pruned, fixed-arity canonicalization (`CanonCircuitSpace`) showing that every size-`≤ s`
  oracle circuit (with arbitrary input randomness width `l`) has a distributionally equivalent
  canonical representative on at most `s * max 2 r + N + 1` input wires, together with an explicit
  cardinality upper bound.

## Main definitions

* `CslibFrontier.Circuits.Boolean.Oracle.fixedOracleInterp`: fixed-arity oracle interpretation.
* `CslibFrontier.Circuits.Boolean.Oracle.oracleCircuitToTree`: depth-`≤ s` decision-tree compiler.
* `CslibFrontier.Circuits.Boolean.Oracle.fixedArityOracleSig`: De Morgan basis plus one arity-`r`
  oracle gate.
* `CslibFrontier.Circuits.Boolean.Oracle.CanonCircuitSpace`: finite space of input-pruned
  fixed-arity oracle circuits of size at most `s`.

## Main results

* `CslibFrontier.Circuits.Boolean.Oracle.eval_oracleCircuitToTree`,
  `CslibFrontier.Circuits.Boolean.Oracle.depth_oracleCircuitToTree_le`: decision-tree equivalence
  and depth bound.
* `CslibFrontier.Circuits.Boolean.Oracle.exists_canonical_circuit_equiv`: input-pruning and
  fixed-arity canonicalization preserving output distributions for every `r`-bit oracle.
* `CslibFrontier.Circuits.Boolean.Oracle.card_canonCircuitSpace_le`: explicit cardinality bound
  `(s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s * (s * max 2 r + N + s + 2) ^ N`.
-/

public section

namespace CslibFrontier.Circuits.Boolean.Oracle

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal NNReal

/-! ### 1. Decision-tree compilation for fixed-length Boolean oracle circuits -/

section DecisionTreeCompilation

/-- Replace each leaf of a decision tree with a continuation tree. -/
def bindLeaves {κ β γ : Type*} :
    DecisionTree κ β → (β → DecisionTree κ γ) → DecisionTree κ γ
  | .leaf b, k => k b
  | .node a t₀ t₁, k => .node a (bindLeaves t₀ k) (bindLeaves t₁ k)

theorem eval_bindLeaves {κ β γ : Type*} (T : DecisionTree κ β) (k : β → DecisionTree κ γ)
    (O : κ → Bool) :
    (bindLeaves T k).eval O = (k (T.eval O)).eval O := by
  induction T with
  | leaf b => rfl
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [bindLeaves, DecisionTree.eval_node]
    cases O a <;> simpa using ‹_›

theorem depth_bindLeaves_le {κ β γ : Type*} (T : DecisionTree κ β) (k : β → DecisionTree κ γ)
    {d : ℕ} (hk : ∀ b, (k b).depth ≤ d) :
    (bindLeaves T k).depth ≤ T.depth + d := by
  induction T with
  | leaf b => simpa [bindLeaves] using hk b
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [bindLeaves, DecisionTree.depth_node]
    omega


/-- Fixed-input-length Boolean oracle interpretation of `Cslib.Circuits.Boolean.oracleSignature`:
an oracle gate of arity `r` queries `O : BitString r → Bool`, while oracle gates of other arities
return `false`. -/
def fixedOracleInterp (r : ℕ) (O : BitString r → Bool) : Interpretation oracleSignature Bool
  | .base op, x => interpretation op x
  | .query q, x => if h : q = r then O (x ∘ Fin.cast h.symm) else false

theorem fixedOracleInterp_base (r : ℕ) (O : BitString r → Bool) (op : Op)
    (x : Fin (signature.Arity op) → Bool) :
    fixedOracleInterp r O (.base op) x = interpretation op x := by rfl

theorem fixedOracleInterp_query (r : ℕ) (O : BitString r → Bool) (q : ℕ) (x : Fin q → Bool) :
    fixedOracleInterp r O (.query q) x =
      if h : q = r then O (x ∘ Fin.cast h.symm) else false := by rfl

/-- The language corresponding to a fixed-length Boolean oracle `O : BitString r → Bool`. -/
def fixedLenLanguage (r : ℕ) (O : BitString r → Bool) : Language Bool :=
  {w : List Bool | ∃ h : w.length = r, O (fun i => w[i.val]'(h ▸ i.isLt)) = true}

/-- `fixedOracleInterp r O` coincides with `Cslib.Circuits.Boolean.oracleInterpretation` on
`fixedLenLanguage r O`. -/
theorem fixedOracleInterp_eq_oracleInterpretation (r : ℕ) (O : BitString r → Bool) :
    fixedOracleInterp r O = oracleInterpretation (fixedLenLanguage r O) := by
  classical
  funext op x
  cases op with
  | base op => rfl
  | query q =>
    simp only [fixedOracleInterp, oracleInterpretation_query, Language.slice]
    by_cases h : q = r
    · subst h
      simp only [↓reduceDIte]
      have hmem : List.ofFn x ∈ fixedLenLanguage q O ↔ O x = true := by
        constructor
        · rintro ⟨_, ho⟩
          simpa [List.getElem_ofFn] using ho
        · intro ho
          exact ⟨List.length_ofFn, by simpa [List.getElem_ofFn] using ho⟩
      cases hOx : O x
      · have hnot : List.ofFn x ∉ fixedLenLanguage q O := by simp [hmem, hOx]
        simp [hnot, hOx]
      · have hyes : List.ofFn x ∈ fixedLenLanguage q O := hmem.mpr hOx
        simp [hyes, hOx]
    · simp only [h, ↓reduceDIte]
      have hnot : List.ofFn x ∉ fixedLenLanguage r O := by
        rintro ⟨hl, -⟩
        exact h (List.length_ofFn.symm.trans hl)
      simp [hnot]

/-- Compile a straight-line oracle program on fixed input `x : BitString l` into a decision tree
returning all gate values. -/
def programToTree (r : ℕ) {l : ℕ} :
    {g : ℕ} → Program oracleSignature l g → BitString l → DecisionTree (BitString r) (Fin g → Bool)
  | _, .empty, _ => .leaf Fin.elim0
  | _, .gate p line, x =>
    bindLeaves (programToTree r p x) fun prior =>
      match line.op, line.wires with
      | .base op, w =>
        .leaf (Fin.lastCases (interpretation op (Wire.elim x prior ∘ w)) prior)
      | .query q, w =>
        if h : q = r then
          .node (Wire.elim x prior ∘ w ∘ Fin.cast h.symm)
            (.leaf (Fin.lastCases false prior))
            (.leaf (Fin.lastCases true prior))
        else
          .leaf (Fin.lastCases false prior)

/-- `programToTree r p x` evaluates to `p.eval (fixedOracleInterp r O) x` for every oracle `O`. -/
theorem eval_programToTree (r : ℕ) {l g : ℕ} (p : Program oracleSignature l g)
    (x : BitString l) (O : BitString r → Bool) :
    (programToTree r p x).eval O = p.eval (fixedOracleInterp r O) x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [programToTree, eval_bindLeaves, ih, Program.eval]
    rcases line with ⟨op, w⟩
    cases op with
    | base op => rfl
    | query q =>
      dsimp only
      split_ifs with h
      · simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, Line.eval, fixedOracleInterp,
          h, ↓reduceDIte]
        have hcomp : Wire.elim x (p.eval (fixedOracleInterp r O) x) ∘ w ∘ Fin.cast h.symm =
            (Wire.elim x (p.eval (fixedOracleInterp r O) x) ∘ w) ∘ Fin.cast h.symm := rfl
        rw [hcomp]
        cases O ((Wire.elim x (p.eval (fixedOracleInterp r O) x) ∘ w) ∘ Fin.cast h.symm) <;> rfl
      · simp only [DecisionTree.eval_leaf, Line.eval, fixedOracleInterp, h, ↓reduceDIte]

/-- The depth of `programToTree r p x` is at most the number of gates `g`. -/
theorem depth_programToTree_le (r : ℕ) {l g : ℕ} (p : Program oracleSignature l g)
    (x : BitString l) :
    (programToTree r p x).depth ≤ g := by
  induction p with
  | empty => exact le_rfl
  | gate p line ih =>
    simp only [programToTree]
    refine (depth_bindLeaves_le _ _ (d := 1) fun prior => ?_).trans (Nat.add_le_add_right ih 1)
    rcases line with ⟨op, w⟩
    cases op with
    | base op => simp
    | query q =>
      dsimp only
      split_ifs <;> simp

/-- Compile any size-`s` Boolean oracle circuit `G` on fixed input `x` into a depth-`≤ s`
decision tree computing `G^O(x)` for every fixed-length oracle `O : BitString r → Bool`. -/
def oracleCircuitToTree (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N) (x : BitString l) :
    DecisionTree (BitString r) (BitString N) :=
  (programToTree r G.program x).map fun gates => Wire.elim x gates ∘ G.outputs

/-- `oracleCircuitToTree r G x` agrees with `G` on every fixed-length oracle `O`. -/
theorem eval_oracleCircuitToTree (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N)
    (x : BitString l) (O : BitString r → Bool) :
    (oracleCircuitToTree r G x).eval O = G.eval (fixedOracleInterp r O) x := by
  simp only [oracleCircuitToTree, DecisionTree.eval_map, eval_programToTree, Circuit.eval,
    Program.trace]

/-- `oracleCircuitToTree r G x` has depth at most `G.size`. -/
theorem depth_oracleCircuitToTree_le (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N)
    (x : BitString l) :
    (oracleCircuitToTree r G x).depth ≤ G.size := by
  rw [oracleCircuitToTree, DecisionTree.depth_map]
  exact depth_programToTree_le r G.program x


end DecisionTreeCompilation

/-- Pushing forward two distributions along a bijection preserves TV distance. -/
theorem tvDist_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p q : PMF α) :
    dist (p.map e) (q.map e) = dist p q := by
  classical
  have h1 : ENNReal.ofReal (dist (p.map e) (q.map e)) =
      ENNReal.ofReal (dist p q) := by
    rw [Cslib.Probability.PMF.ofReal_dist, Cslib.Probability.PMF.ofReal_dist]
    rw [tsum_fintype, tsum_fintype, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpe : (p.map e) (e a) = p a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro a' hne
        simp [e.injective.ne hne.symm]
    have hqe : (q.map e) (e a) = q a := by
      rw [PMF.map_apply, tsum_eq_single a]
      · simp
      · intro a' hne
        simp [e.injective.ne hne.symm]
    rw [hpe, hqe]
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg dist_nonneg).mp h1

/-- Pushing forward `Unif(B → Bool)` along coordinate restriction `y ↦ y ∘ ι` for an injection
`ι : A → B` yields `Unif(A → Bool)`. -/
private theorem uniform_map_comp_injective {A B : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {ι : A → B} (hι : Function.Injective ι) :
    (Cslib.Probability.PMF.uniformOfFintype (B → Bool)).map (fun y a => y (ι a)) =
      Cslib.Probability.PMF.uniformOfFintype (A → Bool) := by
  classical
  ext u
  rw [PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
  let rest := {b : B // b ∉ Set.range ι}
  have hfib_card : (Finset.univ.filter fun y : B → Bool => u = fun a => y (ι a)).card =
      Fintype.card (rest → Bool) := by
    refine Finset.card_bij (fun y _ b => y b.1) (fun _ _ => Finset.mem_univ _)
      (fun y₁ hy₁ y₂ hy₂ heq => ?_) (fun z _ => ?_)
    · have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      funext b
      by_cases hb : b ∈ Set.range ι
      · rcases hb with ⟨a, rfl⟩
        exact (congrFun h1 a).symm.trans (congrFun h2 a)
      · exact congrFun heq ⟨b, hb⟩
    · refine ⟨fun b => if h : ∃ a : A, ι a = b then u h.choose else z ⟨b, fun hr => h hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · funext a
        have h : ∃ a' : A, ι a' = ι a := ⟨a, rfl⟩
        simp only [h, ↓reduceDIte]
        exact congrArg u (hι h.choose_spec).symm
      · funext ⟨b, hb⟩
        have h : ¬∃ a : A, ι a = b := hb
        simp only [h, ↓reduceDIte]
  rw [hfib_card]
  have hcardB : Fintype.card B = Fintype.card A + Fintype.card rest := by
    have hle : Fintype.card A ≤ Fintype.card B := Fintype.card_le_of_injective ι hι
    have h1 := Fintype.card_subtype_compl (p := fun b : B => b ∈ Set.range ι)
    have h2 : Fintype.card {b : B // b ∈ Set.range ι} = Fintype.card A := by
      exact (Fintype.card_of_bijective (f := fun a : A => (⟨ι a, a, rfl⟩ : {b // b ∈ Set.range ι}))
        ⟨fun a₁ a₂ h => hι (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩).symm
    change Fintype.card B = Fintype.card A + Fintype.card {b : B // b ∉ Set.range ι}
    omega
  have hmul_card : Fintype.card (B → Bool) =
      Fintype.card (A → Bool) * Fintype.card (rest → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, hcardB, pow_add]
  rw [hmul_card, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  rw [mul_comm ((Fintype.card (A → Bool) : ℝ≥0∞)⁻¹), ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]


/-! ### 2. Fixed-arity canonicalization, input pruning, and oracle circuit counting -/

section CanonicalCircuits

/-- De Morgan basis augmented with a single oracle gate of fixed arity `r`. -/
abbrev fixedArityOracleSig (r : ℕ) : Signature :=
  ⟨Op ⊕ Unit, fun
    | .inl op => signature.Arity op
    | .inr () => r⟩

private def fixedArityInterp (r : ℕ) (O : BitString r → Bool) :
    Interpretation (fixedArityOracleSig r) Bool
  | .inl op, x => interpretation op x
  | .inr (), x => O x

private def fixedArityToOracleLine (r : ℕ) {l k : ℕ}
    (line : Line (fixedArityOracleSig r) l k) : Line oracleSignature l k :=
  match line.op, line.wires with
  | .inl op, w => ⟨.base op, w⟩
  | .inr (), w => ⟨.query r, w⟩

private def fixedArityToOracleProgram (r : ℕ) {l g : ℕ} :
    Program (fixedArityOracleSig r) l g → Program oracleSignature l g
  | .empty => .empty
  | .gate p line => .gate (fixedArityToOracleProgram r p) (fixedArityToOracleLine r line)

private def fixedArityToOracleCircuit (r : ℕ) {l N : ℕ}
    (C : Circuit (fixedArityOracleSig r) l N) : Circuit oracleSignature l N where
  size := C.size
  program := fixedArityToOracleProgram r C.program
  outputs := C.outputs

private theorem eval_fixedArityToOracleProgram (r : ℕ) {l g : ℕ}
    (p : Program (fixedArityOracleSig r) l g) (O : BitString r → Bool) (x : BitString l) :
    (fixedArityToOracleProgram r p).eval (fixedOracleInterp r O) x =
      p.eval (fixedArityInterp r O) x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [fixedArityToOracleProgram, Program.eval, ih]
    rcases line with ⟨op, w⟩
    cases op with
    | inl op =>
      funext i
      refine Fin.lastCases ?_ (fun _ => by simp) i
      simp [fixedArityToOracleLine, Line.eval, fixedOracleInterp_base, fixedArityInterp]
    | inr u =>
      cases u
      funext i
      refine Fin.lastCases ?_ (fun _ => by simp) i
      simp [fixedArityToOracleLine, Line.eval, fixedOracleInterp_query, fixedArityInterp]

private theorem eval_fixedArityToOracleCircuit (r : ℕ) {l N : ℕ}
    (C : Circuit (fixedArityOracleSig r) l N) (O : BitString r → Bool) (x : BitString l) :
    (fixedArityToOracleCircuit r C).eval (fixedOracleInterp r O) x =
      C.eval (fixedArityInterp r O) x := by
  simp only [Circuit.eval, Program.trace, fixedArityToOracleCircuit,
    eval_fixedArityToOracleProgram]

private def canonLine (r : ℕ) {l k : ℕ} (line : Line oracleSignature l k) :
    Line (fixedArityOracleSig r) l k :=
  match line.op, line.wires with
  | .base op, w => ⟨.inl op, w⟩
  | .query q, w =>
    if h : q = r then ⟨.inr (), w ∘ Fin.cast h.symm⟩
    else ⟨.inl (.const false), Fin.elim0⟩

private def canonProgram (r : ℕ) {l g : ℕ} :
    Program oracleSignature l g → Program (fixedArityOracleSig r) l g
  | .empty => .empty
  | .gate p line => .gate (canonProgram r p) (canonLine r line)

private def canonCircuit (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N) :
    Circuit (fixedArityOracleSig r) l N where
  size := G.size
  program := canonProgram r G.program
  outputs := G.outputs

private theorem eval_canonProgram (r : ℕ) {l g : ℕ} (p : Program oracleSignature l g)
    (O : BitString r → Bool) (x : BitString l) :
    (canonProgram r p).eval (fixedArityInterp r O) x = p.eval (fixedOracleInterp r O) x := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [canonProgram, Program.eval, ih]
    rcases line with ⟨op, w⟩
    cases op with
    | base op =>
      funext i
      refine Fin.lastCases ?_ (fun _ => by simp) i
      simp [canonLine, Line.eval, fixedArityInterp, fixedOracleInterp_base]
    | query q =>
      simp only [canonLine]
      split_ifs with h
      · funext i
        refine Fin.lastCases ?_ (fun _ => by simp) i
        simp [Line.eval, fixedArityInterp, fixedOracleInterp_query, h, Function.comp_assoc]
      · funext i
        refine Fin.lastCases ?_ (fun _ => by simp) i
        simp [Line.eval, fixedArityInterp, fixedOracleInterp_query, h, interpretation]

private theorem eval_canonCircuit (r : ℕ) {l N : ℕ} (G : Circuit oracleSignature l N)
    (O : BitString r → Bool) (x : BitString l) :
    (canonCircuit r G).eval (fixedArityInterp r O) x = G.eval (fixedOracleInterp r O) x := by
  simp only [Circuit.eval, Program.trace, canonCircuit, eval_canonProgram]

private theorem arity_fixedArityOracleSig_le (r : ℕ) (op : (fixedArityOracleSig r).Op) :
    (fixedArityOracleSig r).Arity op ≤ max 2 r := by
  cases op with
  | inl o => cases o <;> simp
  | inr u => cases u; simp

private def lineInputs {r l k : ℕ} (line : Line (fixedArityOracleSig r) l k) : Finset (Fin l) :=
  Finset.univ.biUnion fun a => match line.wires a with
    | .input i => {i}
    | .gate _ => ∅

private theorem card_lineInputs_le {r l k : ℕ} (line : Line (fixedArityOracleSig r) l k) :
    (lineInputs line).card ≤ max 2 r := by
  unfold lineInputs
  calc (Finset.univ.biUnion fun a =>
          match line.wires a with | .input i => ({i} : Finset (Fin l)) | .gate _ => ∅).card
      ≤ ∑ a : Fin ((fixedArityOracleSig r).Arity line.op),
          (match line.wires a with | .input i => ({i} : Finset (Fin l)) | .gate _ => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin ((fixedArityOracleSig r).Arity line.op), 1 := by
        refine Finset.sum_le_sum fun a _ => ?_
        cases line.wires a <;> simp
    _ = (fixedArityOracleSig r).Arity line.op := by simp
    _ ≤ max 2 r := arity_fixedArityOracleSig_le r line.op

private def programInputs {r l : ℕ} : {g : ℕ} → Program (fixedArityOracleSig r) l g → Finset (Fin l)
  | _, .empty => ∅
  | _, .gate p line => programInputs p ∪ lineInputs line

private theorem card_programInputs_le {r l g : ℕ} (p : Program (fixedArityOracleSig r) l g) :
    (programInputs p).card ≤ g * max 2 r := by
  induction p with
  | empty => simp [programInputs]
  | gate p line ih =>
    simp only [programInputs]
    calc (programInputs p ∪ lineInputs line).card
        ≤ (programInputs p).card + (lineInputs line).card := Finset.card_union_le _ _
      _ ≤ _ * max 2 r + max 2 r := Nat.add_le_add ih (card_lineInputs_le line)
      _ = (_ + 1) * max 2 r := by ring

private def circuitInputs {r l N : ℕ} (C : Circuit (fixedArityOracleSig r) l N) : Finset (Fin l) :=
  programInputs C.program ∪
    Finset.univ.biUnion fun j : Fin N => match C.outputs j with
      | .input i => {i}
      | .gate _ => ∅

private theorem card_circuitInputs_le {r l N : ℕ} (C : Circuit (fixedArityOracleSig r) l N) :
    (circuitInputs C).card ≤ C.size * max 2 r + N := by
  unfold circuitInputs
  let fOut : Fin N → Finset (Fin l) := fun j =>
    match C.outputs j with | .input i => {i} | .gate _ => ∅
  have hout : (Finset.univ.biUnion fOut).card ≤ N := by
    calc (Finset.univ.biUnion fOut).card
        ≤ ∑ j : Fin N, (fOut j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin N, 1 := Finset.sum_le_sum fun j _ => by
            dsimp only [fOut]
            cases C.outputs j <;> simp
      _ = N := by simp
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (card_programInputs_le C.program) hout)

private theorem eval_program_congr_inputs {r l g : ℕ} (p : Program (fixedArityOracleSig r) l g)
    (I : Interpretation (fixedArityOracleSig r) Bool) {x₁ x₂ : BitString l}
    (h : ∀ i ∈ programInputs p, x₁ i = x₂ i) :
    p.eval I x₁ = p.eval I x₂ := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    have hp : p.eval I x₁ = p.eval I x₂ :=
      ih fun i hi => h i (Finset.mem_union_left _ hi)
    simp only [Program.eval, hp]
    funext idx
    refine Fin.lastCases ?_ (fun _ => by simp) idx
    simp only [Fin.lastCases_last, Line.eval]
    congr 1
    funext a
    cases hw : line.wires a with
    | gate j => simp [Wire.elim, hw]
    | input i =>
      simp only [Function.comp_apply, Wire.elim, hw]
      refine h i (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
      simp [hw]

private theorem eval_circuit_congr_inputs {r l N : ℕ} (C : Circuit (fixedArityOracleSig r) l N)
    (I : Interpretation (fixedArityOracleSig r) Bool) {x₁ x₂ : BitString l}
    (h : ∀ i ∈ circuitInputs C, x₁ i = x₂ i) :
    C.eval I x₁ = C.eval I x₂ := by
  have hp : C.program.eval I x₁ = C.program.eval I x₂ :=
    eval_program_congr_inputs C.program I fun i hi => h i (Finset.mem_union_left _ hi)
  funext j
  simp only [Circuit.eval, Program.trace, Function.comp_apply, hp]
  cases ho : C.outputs j with
  | gate k => simp [Wire.elim]
  | input i =>
    simp only [Wire.elim]
    refine h i (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
    simp [ho]

/-- Finite space of input-pruned, fixed-arity oracle circuits of size at most `s`. -/
abbrev CanonCircuitSpace (r s N : ℕ) : Type :=
  Σ g : Fin (s + 1),
    Program (fixedArityOracleSig r) (s * max 2 r + N + 1) g.val ×
      (Fin N → Wire (s * max 2 r + N + 1) g.val)

/-- Interpret an element of `CanonCircuitSpace r s N` as an oracle circuit. -/
def canonSpaceToOracleCircuit {r s N : ℕ} (c : CanonCircuitSpace r s N) :
    Circuit oracleSignature (s * max 2 r + N + 1) N :=
  fixedArityToOracleCircuit r { size := c.1.val, program := c.2.1, outputs := c.2.2 }

theorem size_canonSpaceToOracleCircuit_le {r s N : ℕ} (c : CanonCircuitSpace r s N) :
    (canonSpaceToOracleCircuit c).size ≤ s :=
  Nat.le_of_lt_succ c.1.isLt

/-- **Input pruning & arity canonicalization**: every size-`≤ s` oracle circuit
`G : Circuit oracleSignature l N` (for any `l : ℕ`) has a representative
`c : CanonCircuitSpace r s N` inducing the same output distribution under every `r`-bit oracle. -/
theorem exists_canonical_circuit_equiv {r l N s : ℕ}
    (G : Circuit oracleSignature l N) (hG : G.size ≤ s) :
    ∃ c : CanonCircuitSpace r s N, ∀ O : BitString r → Bool,
      (canonSpaceToOracleCircuit c).outputDist (fixedOracleInterp r O) =
        G.outputDist (fixedOracleInterp r O) := by
  classical
  let C₀ : Circuit (fixedArityOracleSig r) l N := canonCircuit r G
  let U : Finset (Fin l) := circuitInputs C₀
  let l₀ : ℕ := s * max 2 r + N + 1
  have hC₀_size : C₀.size = G.size := rfl
  have hU_le : U.card ≤ l₀ := by
    have h1 := card_circuitInputs_le C₀
    have h2 : C₀.size * max 2 r ≤ s * max 2 r := Nat.mul_le_mul_right _ (hC₀_size ▸ hG)
    change (circuitInputs C₀).card ≤ s * max 2 r + N + 1
    omega
  let e : U ≃ Fin U.card := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
  let ρ : Fin l → Fin l₀ := fun i =>
    if hi : i ∈ U then Fin.castLE hU_le (e ⟨i, hi⟩) else ⟨0, by omega⟩
  have hρ_inj : Function.Injective fun u : U => ρ u.1 := by
    intro u₁ u₂ heq
    simp only [ρ, u₁.2, u₂.2, ↓reduceDIte] at heq
    exact e.injective (Fin.castLE_injective hU_le heq)
  let C₁ : Circuit (fixedArityOracleSig r) l₀ N := C₀.mapInputs ρ
  have hC₁_size : C₁.size = G.size := rfl
  refine ⟨⟨⟨C₁.size, Nat.lt_succ_of_le (hC₁_size ▸ hG)⟩, C₁.program, C₁.outputs⟩, fun O => ?_⟩
  have hC₁_dist : (fixedArityToOracleCircuit r C₁).outputDist (fixedOracleInterp r O) =
      (Cslib.Probability.PMF.uniformOfFintype (BitString l₀)).map
        (C₁.eval (fixedArityInterp r O)) := by
    simp only [Circuit.outputDist]
    congr 1
    funext y
    exact eval_fixedArityToOracleCircuit r C₁ O y
  have hG_dist : G.outputDist (fixedOracleInterp r O) =
      (Cslib.Probability.PMF.uniformOfFintype (BitString l)).map
        (C₀.eval (fixedArityInterp r O)) := by
    simp only [Circuit.outputDist]
    congr 1
    funext x
    exact (eval_canonCircuit r G O x).symm
  change (fixedArityToOracleCircuit r C₁).outputDist (fixedOracleInterp r O) = _
  rw [hC₁_dist, hG_dist]
  let f : (U → Bool) → BitString N := fun u =>
    C₀.eval (fixedArityInterp r O) (fun i => if hi : i ∈ U then u ⟨i, hi⟩ else false)
  have hf_l : C₀.eval (fixedArityInterp r O) = fun x => f (fun u => x u.1) := by
    funext x
    refine eval_circuit_congr_inputs C₀ _ fun i hi => ?_
    have hiU : i ∈ U := hi
    simp [hiU]
  have hf_l₀ : C₁.eval (fixedArityInterp r O) = fun y => f (fun u => y (ρ u.1)) := by
    funext y
    rw [Circuit.eval_mapInputs]
    refine eval_circuit_congr_inputs C₀ _ fun i hi => ?_
    have hiU : i ∈ U := hi
    simp [hiU]
  rw [hf_l, hf_l₀]
  have h1 : (Cslib.Probability.PMF.uniformOfFintype (BitString l)).map
      (fun x => f (fun u => x u.1)) =
      (Cslib.Probability.PMF.uniformOfFintype (U → Bool)).map f := by
    change (Cslib.Probability.PMF.uniformOfFintype (Fin l → Bool)).map
      (f ∘ fun x (u : U) => x u.1) = _
    rw [← PMF.map_comp, uniform_map_comp_injective Subtype.val_injective]
  have h2 : (Cslib.Probability.PMF.uniformOfFintype (BitString l₀)).map
      (fun y => f (fun u => y (ρ u.1))) =
      (Cslib.Probability.PMF.uniformOfFintype (U → Bool)).map f := by
    change (Cslib.Probability.PMF.uniformOfFintype (Fin l₀ → Bool)).map
      (f ∘ fun y (u : U) => y (ρ u.1)) = _
    rw [← PMF.map_comp, uniform_map_comp_injective hρ_inj]
  rw [h1, h2]

@[instance_reducible]
private noncomputable def instFintypeLineFixed (r l k : ℕ) :
    Fintype (Line (fixedArityOracleSig r) l k) :=
  Fintype.ofEquiv _ (Line.equiv (fixedArityOracleSig r) l k).symm

@[instance_reducible]
private noncomputable def instFintypeProgramFixed (r l : ℕ) :
    (g : ℕ) → Fintype (Program (fixedArityOracleSig r) l g)
  | 0 => Fintype.ofEquiv _ (Program.emptyEquiv (fixedArityOracleSig r) l).symm
  | g + 1 =>
    let _ := instFintypeProgramFixed r l g
    let _ := instFintypeLineFixed r l g
    Fintype.ofEquiv _ (Program.gateEquiv (fixedArityOracleSig r) l g).symm

private theorem card_lineFixed_le (r l k : ℕ) :
    @Fintype.card (Line (fixedArityOracleSig r) l k) (instFintypeLineFixed r l k) ≤
      6 * (l + k + 1) ^ max 2 r := by
  let _ := instFintypeLineFixed r l k
  rw [Fintype.card_congr (Line.equiv (fixedArityOracleSig r) l k), Fintype.card_sigma]
  have hsum : ∀ op : Op ⊕ Unit,
      Fintype.card (Fin ((fixedArityOracleSig r).Arity op) → Wire l k) ≤
        (l + k + 1) ^ max 2 r := by
    intro op
    rw [Fintype.card_fun, Wire.card, Fintype.card_fin]
    have har := arity_fixedArityOracleSig_le r op
    calc (l + k) ^ (fixedArityOracleSig r).Arity op
        ≤ (l + k + 1) ^ (fixedArityOracleSig r).Arity op := Nat.pow_le_pow_left (by omega) _
      _ ≤ (l + k + 1) ^ max 2 r := Nat.pow_le_pow_right (by omega) har
  calc ∑ op : Op ⊕ Unit, Fintype.card (Fin ((fixedArityOracleSig r).Arity op) → Wire l k)
      ≤ ∑ _op : Op ⊕ Unit, (l + k + 1) ^ max 2 r := Finset.sum_le_sum fun op _ => hsum op
    _ = Fintype.card (Op ⊕ Unit) * (l + k + 1) ^ max 2 r := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 6 * (l + k + 1) ^ max 2 r := by
        rw [Fintype.card_sum, Op.card, Fintype.card_unit]

private theorem card_programFixed_le (r l g : ℕ) :
    @Fintype.card (Program (fixedArityOracleSig r) l g) (instFintypeProgramFixed r l g) ≤
      (6 * (l + g + 1) ^ max 2 r) ^ g := by
  induction g with
  | zero =>
    let _ := instFintypeProgramFixed r l 0
    rw [Fintype.card_congr (Program.emptyEquiv (fixedArityOracleSig r) l), Fintype.card_punit,
      pow_zero]
  | succ g ih =>
    let _ := instFintypeProgramFixed r l (g + 1)
    let _ := instFintypeProgramFixed r l g
    let _ := instFintypeLineFixed r l g
    rw [Fintype.card_congr (Program.gateEquiv (fixedArityOracleSig r) l g), Fintype.card_prod,
      pow_succ]
    have h1 : Fintype.card (Program (fixedArityOracleSig r) l g) ≤
        (6 * (l + (g + 1) + 1) ^ max 2 r) ^ g :=
      ih.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) _)) g)
    have h2 : Fintype.card (Line (fixedArityOracleSig r) l g) ≤
        6 * (l + (g + 1) + 1) ^ max 2 r :=
      (card_lineFixed_le r l g).trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) _))
    exact Nat.mul_le_mul h1 h2

/-- Finite enumeration of `CanonCircuitSpace r s N`. -/
@[instance_reducible]
noncomputable def instFintypeCanonCircuitSpace (r s N : ℕ) :
    Fintype (CanonCircuitSpace r s N) :=
  let _ : ∀ g : Fin (s + 1), Fintype (Program (fixedArityOracleSig r)
      (s * max 2 r + N + 1) g.val) := fun g => instFintypeProgramFixed r _ g.val
  inferInstance

/-- Upper bound on the number of input-pruned fixed-arity oracle circuits of size at most `s`. -/
theorem card_canonCircuitSpace_le (r s N : ℕ) :
    @Fintype.card (CanonCircuitSpace r s N) (instFintypeCanonCircuitSpace r s N) ≤
      (s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s *
        (s * max 2 r + N + s + 2) ^ N := by
  let _ : ∀ g : Fin (s + 1),
      Fintype (Program (fixedArityOracleSig r) (s * max 2 r + N + 1) g.val) :=
    fun g => instFintypeProgramFixed r _ g.val
  let l₀ := s * max 2 r + N + 1
  change Fintype.card (Σ g : Fin (s + 1),
    Program (fixedArityOracleSig r) l₀ g.val × (Fin N → Wire l₀ g.val)) ≤ _
  rw [Fintype.card_sigma]
  have hterm : ∀ g : Fin (s + 1),
      @Fintype.card (Program (fixedArityOracleSig r) l₀ g.val × (Fin N → Wire l₀ g.val))
          (let _ := instFintypeProgramFixed r l₀ g.val; inferInstance) ≤
        (6 * (l₀ + s + 1) ^ max 2 r) ^ s * (l₀ + s + 1) ^ N := by
    intro g
    let _ := instFintypeProgramFixed r l₀ g.val
    rw [Fintype.card_prod, Fintype.card_fun, Wire.card, Fintype.card_fin]
    have hg : g.val ≤ s := Nat.le_of_lt_succ g.isLt
    have hp1 : Fintype.card (Program (fixedArityOracleSig r) l₀ g.val) ≤
        (6 * (l₀ + s + 1) ^ max 2 r) ^ s := by
      calc Fintype.card (Program (fixedArityOracleSig r) l₀ g.val)
          ≤ (6 * (l₀ + g.val + 1) ^ max 2 r) ^ g.val := card_programFixed_le r l₀ g.val
        _ ≤ (6 * (l₀ + s + 1) ^ max 2 r) ^ g.val :=
            Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) _)) _
        _ ≤ (6 * (l₀ + s + 1) ^ max 2 r) ^ s :=
            Nat.pow_le_pow_right (by positivity) hg
    have hp2 : (l₀ + g.val) ^ N ≤ (l₀ + s + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    exact Nat.mul_le_mul hp1 hp2
  have hl0 : l₀ + s + 1 = s * max 2 r + N + s + 2 := by omega
  calc ∑ g : Fin (s + 1),
          @Fintype.card (Program (fixedArityOracleSig r) l₀ g.val × (Fin N → Wire l₀ g.val))
            (let _ := instFintypeProgramFixed r l₀ g.val; inferInstance)
      ≤ ∑ _g : Fin (s + 1), (6 * (l₀ + s + 1) ^ max 2 r) ^ s * (l₀ + s + 1) ^ N :=
        Finset.sum_le_sum fun g _ => hterm g
    _ = (s + 1) * ((6 * (l₀ + s + 1) ^ max 2 r) ^ s * (l₀ + s + 1) ^ N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = (s + 1) * (6 * (s * max 2 r + N + s + 2) ^ max 2 r) ^ s *
          (s * max 2 r + N + s + 2) ^ N := by rw [hl0, mul_assoc]

end CanonicalCircuits


end CslibFrontier.Circuits.Boolean.Oracle
