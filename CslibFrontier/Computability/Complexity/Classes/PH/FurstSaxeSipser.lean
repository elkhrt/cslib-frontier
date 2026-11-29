/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.DecisionTree.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Furst–Saxe–Sipser Translation from Alternating Oracle Programs to Unbounded Fan-In Circuits

This module formalizes the Furst–Saxe–Sipser translation mapping bounded-query alternating oracle
computations to constant-depth unbounded fan-in Boolean circuits (`AC⁰`):

## Main definitions

* `CslibFrontier.Complexity.PH.bitStringEquivFin`: canonical bijection `BitString m ≃ Fin (2 ^ m)`.
* `CslibFrontier.Complexity.PH.patchOracle`: patches an oracle language `S` at a single word
  length `n + 1` with a Boolean truth table `x : BitString (n + 1) → Bool`.
* `CslibFrontier.Complexity.PH.wordQueryCompToTree`: compiles a deterministic `q`-query oracle
  program into a Boolean decision tree of depth at most `q`.
* `CslibFrontier.Complexity.PH.decisionTreeToFormula`: compiles a decision tree of depth `d` into
  a depth-`≤ 3` unbounded fan-in DNF formula of size `≤ 2^d (d + 1) + 1`.
* `CslibFrontier.Complexity.PH.alternationToFormula`: compiles an alternating quantifier prefix
  `Alternation qFlag ns` over witness-indexed formulas into a single unbounded fan-in formula.

## Main results

* `CslibFrontier.Complexity.PH.alternation_oracle_to_circuit`: any `k`-level alternating
  bounded-query oracle computation with witness lengths `ns` and per-path query budget `q`
  translates into an unbounded fan-in Boolean circuit on `2 ^ (n + 1)` inputs of depth
  `≤ k + 3` and size `≤ 2 ^ (ns.sum + k) * (2 ^ q * (q + 1) + 2)`.
-/

public section

namespace CslibFrontier.Complexity.PH

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open scoped BigOperators

/-- Canonical equivalence `BitString m ≃ Fin (2 ^ m)`. -/
noncomputable def bitStringEquivFin (m : ℕ) : BitString m ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Patch an arbitrary background oracle `S` at length `n + 1` with a Boolean truth table
`x : BitString (n + 1) → Bool`. -/
@[expose]
def patchOracle (S : Set (List Bool)) (n : ℕ) (x : BitString (n + 1) → Bool) : Set (List Bool) :=
  {w | if h : w.length = n + 1 then x (fun i ↦ w[i.1]'(by omega)) = true else w ∈ S}

/-- Translate a deterministic word-query program `prog` into a decision tree of depth `≤ q`
querying the length-`(n + 1)` slice `x : BitString (n + 1) → Bool` (indexed via
`bitStringEquivFin (n + 1)`), with all other lengths answered by the fixed background oracle `S`. -/
noncomputable def wordQueryCompToTree (S : Set (List Bool)) (n : ℕ) :
    ℕ → WordQueryComp Unit Bool → DecisionTree (Fin (2 ^ (n + 1))) Bool
  | 0, .pure b => .leaf b
  | 0, .liftBind _ _ => .leaf false
  | _ + 1, .pure b => .leaf b
  | q + 1, .liftBind (_, w) cont =>
    if hw : w.length = n + 1 then
      .node (bitStringEquivFin (n + 1) (fun i ↦ w[i.1]'(by omega)))
        (wordQueryCompToTree S n q (cont [false]))
        (wordQueryCompToTree S n q (cont [true]))
    else
      wordQueryCompToTree S n q (cont [@decide (w ∈ S) (Classical.propDecidable _)])

/-- The decision tree constructed by `wordQueryCompToTree S n q prog` has depth at most `q`. -/
theorem depth_wordQueryCompToTree_le (S : Set (List Bool)) (n : ℕ) :
    ∀ (q : ℕ) (prog : WordQueryComp Unit Bool),
      (wordQueryCompToTree S n q prog).depth ≤ q := by
  intro q
  induction q with
  | zero =>
    intro prog
    cases prog <;> simp [wordQueryCompToTree]
  | succ q ih =>
    intro prog
    cases prog with
    | pure b => simp [wordQueryCompToTree]
    | liftBind u cont =>
      rcases u with ⟨_, w⟩
      simp only [wordQueryCompToTree]
      split_ifs
      · simp only [DecisionTree.depth_node]
        exact Nat.succ_le_succ (max_le (ih _) (ih _))
      · exact (ih _).trans (Nat.le_succ q)

/-- On any table `x : BitString (n + 1) → Bool` against which `prog` makes at most `q` queries,
`wordQueryCompToTree S n q prog` evaluates identically to `prog` under `patchOracle S n x`. -/
theorem eval_wordQueryCompToTree (S : Set (List Bool)) (n : ℕ) :
    ∀ (q : ℕ) (prog : WordQueryComp Unit Bool) (x : BitString (n + 1) → Bool),
      (OracleComp.queriesWith (languageOracle (patchOracle S n x)) prog).length ≤ q →
      (wordQueryCompToTree S n q prog).eval (x ∘ (bitStringEquivFin (n + 1)).symm) =
        OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x)) prog := by
  intro q
  induction q with
  | zero =>
    intro prog x hlen
    cases prog with
    | pure b => rfl
    | liftBind u cont =>
      simp [OracleComp.queriesWith] at hlen
  | succ q ih =>
    intro prog x hlen
    cases prog with
    | pure b => rfl
    | liftBind u cont =>
      rcases u with ⟨u₀, w⟩
      simp only [OracleComp.queriesWith, List.length_cons] at hlen
      have hq' : (OracleComp.queriesWith (languageOracle (patchOracle S n x))
          (cont (languageOracle (patchOracle S n x) (u₀, w)))).length ≤ q :=
        Nat.le_of_succ_le_succ hlen
      simp only [wordQueryCompToTree]
      by_cases hw : w.length = n + 1
      · simp only [hw, ↓reduceDIte, DecisionTree.eval_node, Function.comp_apply,
          Equiv.symm_apply_apply]
        have hans : languageOracle (patchOracle S n x) (u₀, w) =
            [x (fun i ↦ w[i.1]'(by omega))] := by
          simp [languageOracle, patchOracle, hw]
        change cond (x (fun i ↦ w[i.1]'(by omega))) _ _ =
          OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x))
            (cont (languageOracle (patchOracle S n x) (u₀, w)))
        rw [hans] at hq' ⊢
        cases hbit : x (fun i ↦ w[i.1]'(by omega))
        · simp only [Bool.cond_false]
          rw [hbit] at hq'
          exact ih _ x hq'
        · simp only [Bool.cond_true]
          rw [hbit] at hq'
          exact ih _ x hq'
      · simp only [hw, ↓reduceDIte]
        have hans : languageOracle (patchOracle S n x) (u₀, w) =
            [@decide (w ∈ S) (Classical.propDecidable _)] := by
          classical
          simp [languageOracle, patchOracle, hw]
        change _ = OracleComp.interpret (m := Id) (languageOracle (patchOracle S n x))
          (cont (languageOracle (patchOracle S n x) (u₀, w)))
        rw [hans] at hq' ⊢
        exact ih _ x hq'

private def dtPaths {M : ℕ} : DecisionTree (Fin M) Bool → List (List (Fin M × Bool))
  | .leaf true => [[]]
  | .leaf false => []
  | .node i t₀ t₁ => (dtPaths t₀).map ((i, false) :: ·) ++ (dtPaths t₁).map ((i, true) :: ·)

private lemma length_dtPaths_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    (dtPaths t).length ≤ 2 ^ t.depth := by
  induction t with
  | leaf b => cases b <;> simp [dtPaths]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtPaths, List.length_append, List.length_map, DecisionTree.depth_node, pow_succ]
    have h0 : 2 ^ t₀.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h1 : 2 ^ t₁.depth ≤ 2 ^ max t₀.depth t₁.depth :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega

private lemma mem_dtPaths_length_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    ∀ c ∈ dtPaths t, c.length ≤ t.depth := by
  induction t with
  | leaf b => cases b <;> simp [dtPaths]
  | node i t₀ t₁ ih₀ ih₁ =>
    intro c hc
    simp only [dtPaths, List.mem_append, List.mem_map, DecisionTree.depth_node] at hc ⊢
    rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩
    · simp only [List.length_cons]
      exact Nat.succ_le_succ ((ih₀ c₀ hc₀).trans (le_max_left _ _))
    · simp only [List.length_cons]
      exact Nat.succ_le_succ ((ih₁ c₁ hc₁).trans (le_max_right _ _))

private lemma eval_eq_true_iff_dtPaths {M : ℕ} (t : DecisionTree (Fin M) Bool) (y : BitString M) :
    t.eval y = true ↔ ∃ c ∈ dtPaths t, ∀ p ∈ c, y p.1 = p.2 := by
  induction t with
  | leaf b => cases b <;> simp [dtPaths]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval_node, dtPaths, List.mem_append, List.mem_map]
    cases hy : y i
    · simp only [Bool.cond_false, ih₀]
      constructor
      · rintro ⟨c, hc, hall⟩
        exact ⟨(i, false) :: c, Or.inl ⟨c, hc, rfl⟩, fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hy
          · exact hall p hp'⟩
      · rintro ⟨c, ⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩, hall⟩
        · exact ⟨c₀, hc₀, fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)⟩
        · have := hall (i, true) (List.mem_cons_self ..)
          simp [hy] at this
    · simp only [Bool.cond_true, ih₁]
      constructor
      · rintro ⟨c, hc, hall⟩
        exact ⟨(i, true) :: c, Or.inr ⟨c, hc, rfl⟩, fun p hp ↦ by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hy
          · exact hall p hp'⟩
      · rintro ⟨c, ⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩, hall⟩
        · have := hall (i, false) (List.mem_cons_self ..)
          simp [hy] at this
        · exact ⟨c₁, hc₁, fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)⟩

private def litFormula {M : ℕ} (p : Fin M × Bool) : Formula Unbounded.signature M :=
  if p.2 then Formula.input p.1 else Formula.gate .not (fun _ ↦ Formula.input p.1)

private lemma eval_litFormula {M : ℕ} (p : Fin M × Bool) (y : BitString M) :
    (litFormula p).eval Unbounded.interpretation y = true ↔ y p.1 = p.2 := by
  unfold litFormula
  cases hp : p.2
  · simp [Formula.eval_gate, Formula.eval_input]
  · simp [Formula.eval_input]

private lemma size_litFormula_le {M : ℕ} (p : Fin M × Bool) : (litFormula p).size ≤ 1 := by
  unfold litFormula
  cases p.2 <;> simp [Formula.size_gate, Formula.size_input]

private lemma depth_litFormula_le {M : ℕ} (p : Fin M × Bool) : (litFormula p).depth ≤ 1 := by
  unfold litFormula
  cases p.2 <;> simp [Formula.depth_gate, Formula.depth_input]

private def clauseFormula {M : ℕ} (c : List (Fin M × Bool)) : Formula Unbounded.signature M :=
  Formula.gate (.and c.length) (fun j ↦ litFormula (c[j.1]'j.isLt))

private lemma eval_clauseFormula {M : ℕ} (c : List (Fin M × Bool)) (y : BitString M) :
    (clauseFormula c).eval Unbounded.interpretation y = true ↔ ∀ p ∈ c, y p.1 = p.2 := by
  simp only [clauseFormula, Formula.eval_gate, Unbounded.interpretation_and, decide_eq_true_eq,
    eval_litFormula]
  constructor
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    exact h ⟨j, hj⟩
  · intro h j
    exact h _ (List.getElem_mem j.isLt)

private lemma size_clauseFormula_le {M : ℕ} (c : List (Fin M × Bool)) :
    (clauseFormula c).size ≤ c.length + 1 := by
  simp only [clauseFormula, Formula.size_gate]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ j : Fin c.length, (litFormula (c[j.1]'j.isLt)).size
      ≤ ∑ _j : Fin c.length, 1 := Finset.sum_le_sum fun j _ ↦ size_litFormula_le _
    _ = c.length := by simp

private lemma depth_clauseFormula_le {M : ℕ} (c : List (Fin M × Bool)) :
    (clauseFormula c).depth ≤ 2 := by
  simp only [clauseFormula, Formula.depth_gate]
  exact Nat.add_le_add_right
    (Finset.sup_le fun j _ ↦ depth_litFormula_le (c[j.1]'j.isLt)) 1

/-- DNF `Formula Unbounded.signature M` computing a decision tree with depth `≤ 3` and size
`≤ 2 ^ t.depth * (t.depth + 1) + 1`. -/
def decisionTreeToFormula {M : ℕ} (t : DecisionTree (Fin M) Bool) : Formula Unbounded.signature M :=
  let ps := dtPaths t
  Formula.gate (.or ps.length) (fun j ↦ clauseFormula (ps[j.1]'j.isLt))

/-- `decisionTreeToFormula t` computes the same Boolean function as `t`. -/
theorem eval_decisionTreeToFormula {M : ℕ} (t : DecisionTree (Fin M) Bool) (y : BitString M) :
    (decisionTreeToFormula t).eval Unbounded.interpretation y = t.eval y := by
  rw [Bool.eq_iff_iff, eval_eq_true_iff_dtPaths]
  simp only [decisionTreeToFormula, Formula.eval_gate, Unbounded.interpretation_or,
    decide_eq_true_eq, eval_clauseFormula]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨_, List.getElem_mem j.isLt, hj⟩
  · rintro ⟨c, hc, hall⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    exact ⟨⟨j, hj⟩, hall⟩

/-- `decisionTreeToFormula t` has depth at most `3`. -/
theorem depth_decisionTreeToFormula_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    (decisionTreeToFormula t).depth ≤ 3 := by
  simp only [decisionTreeToFormula, Formula.depth_gate]
  exact Nat.add_le_add_right
    (Finset.sup_le fun j _ ↦ depth_clauseFormula_le ((dtPaths t)[j.1]'j.isLt)) 1

/-- `decisionTreeToFormula t` has size at most `2 ^ t.depth * (t.depth + 1) + 1`. -/
theorem size_decisionTreeToFormula_le {M : ℕ} (t : DecisionTree (Fin M) Bool) :
    (decisionTreeToFormula t).size ≤ 2 ^ t.depth * (t.depth + 1) + 1 := by
  simp only [decisionTreeToFormula, Formula.size_gate]
  refine Nat.add_le_add_right ?_ 1
  calc ∑ j : Fin (dtPaths t).length, (clauseFormula ((dtPaths t)[j.1]'j.isLt)).size
      ≤ ∑ _j : Fin (dtPaths t).length, (t.depth + 1) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 := size_clauseFormula_le ((dtPaths t)[j.1]'j.isLt)
        have h2 := mem_dtPaths_length_le t _ (List.getElem_mem j.isLt)
        omega
    _ = (dtPaths t).length * (t.depth + 1) := by simp
    _ ≤ 2 ^ t.depth * (t.depth + 1) := Nat.mul_le_mul_right _ (length_dtPaths_le t)

/-- Wrap a family of unbounded fan-in formulas indexed by witness strings `w : List Bool` into a
single formula computing `Alternation qFlag ns (fun w ↦ (F w).eval y = true)`. -/
noncomputable def alternationToFormula {M : ℕ} :
    Bool → List ℕ → (List Bool → Formula Unbounded.signature M) → Formula Unbounded.signature M
  | _, [], F => F []
  | true, m :: ms, F =>
    Formula.gate (.or (2 ^ m)) fun idx ↦
      alternationToFormula false ms fun v ↦
        F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)
  | false, m :: ms, F =>
    Formula.gate (.and (2 ^ m)) fun idx ↦
      alternationToFormula true ms fun v ↦
        F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)

/-- `alternationToFormula` evaluates to `true` iff the alternating quantifier predicate holds. -/
theorem eval_alternationToFormula {M : ℕ} (y : BitString M) :
    ∀ (qFlag : Bool) (ns : List ℕ) (F : List Bool → Formula Unbounded.signature M),
      (alternationToFormula qFlag ns F).eval Unbounded.interpretation y = true ↔
        Alternation qFlag ns fun w ↦ (F w).eval Unbounded.interpretation y = true := by
  intro qFlag ns
  induction ns generalizing qFlag with
  | nil =>
    intro F
    cases qFlag <;> simp [alternationToFormula]
  | cons m ms ih =>
    intro F
    cases qFlag
    · simp only [alternationToFormula, Formula.eval_gate, Unbounded.interpretation_and,
        decide_eq_true_eq, alternation_false_cons]
      constructor
      · intro h w hw
        let bs : BitString m := fun i ↦ w[i.1]'(by omega)
        have hlist : List.ofFn bs = w := by
          apply List.ext_getElem
          · simp [hw]
          · intro i hi1 hi2; simp [bs]
        have hidx := (ih true _).mp (h (bitStringEquivFin m bs))
        simpa [hlist] using hidx
      · intro h idx
        exact (ih true _).mpr (h _ (List.length_ofFn))
    · simp only [alternationToFormula, Formula.eval_gate, Unbounded.interpretation_or,
        decide_eq_true_eq, alternation_true_cons]
      constructor
      · rintro ⟨idx, hidx⟩
        exact ⟨List.ofFn ((bitStringEquivFin m).symm idx), List.length_ofFn, (ih false _).mp hidx⟩
      · rintro ⟨w, hw, h⟩
        let bs : BitString m := fun i ↦ w[i.1]'(by omega)
        have hlist : List.ofFn bs = w := by
          apply List.ext_getElem
          · simp [hw]
          · intro i hi1 hi2; simp [bs]
        refine ⟨bitStringEquivFin m bs, (ih false _).mpr ?_⟩
        simpa [hlist] using h

/-- `alternationToFormula` adds at most `ns.length` to the depth bound of the leaf formulas. -/
theorem depth_alternationToFormula_le {M : ℕ} :
    ∀ (qFlag : Bool) (ns : List ℕ) (F : List Bool → Formula Unbounded.signature M) (D : ℕ),
      (∀ w, (F w).depth ≤ D) → (alternationToFormula qFlag ns F).depth ≤ ns.length + D := by
  intro qFlag ns
  induction ns generalizing qFlag with
  | nil =>
    intro F D hD
    cases qFlag <;> simpa [alternationToFormula] using hD []
  | cons m ms ih =>
    intro F D hD
    cases qFlag
    · simp only [alternationToFormula, Formula.depth_gate, List.length_cons]
      have hsup : Finset.univ.sup (fun idx : Fin (2 ^ m) ↦
          (alternationToFormula true ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).depth) ≤ ms.length + D :=
        Finset.sup_le fun idx _ ↦ ih true _ D (fun v ↦ hD _)
      exact (Nat.add_le_add_right hsup 1).trans (by omega)
    · simp only [alternationToFormula, Formula.depth_gate, List.length_cons]
      have hsup : Finset.univ.sup (fun idx : Fin (2 ^ m) ↦
          (alternationToFormula false ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).depth) ≤ ms.length + D :=
        Finset.sup_le fun idx _ ↦ ih false _ D (fun v ↦ hD _)
      exact (Nat.add_le_add_right hsup 1).trans (by omega)

/-- Size bound for `alternationToFormula`: `size + 1 ≤ 2 ^ (ns.sum + ns.length) * (S + 1)`. -/
theorem size_alternationToFormula_le {M : ℕ} :
    ∀ (qFlag : Bool) (ns : List ℕ) (F : List Bool → Formula Unbounded.signature M) (S : ℕ),
      (∀ w, (F w).size ≤ S) →
      (alternationToFormula qFlag ns F).size + 1 ≤ 2 ^ (ns.sum + ns.length) * (S + 1) := by
  intro qFlag ns
  induction ns generalizing qFlag with
  | nil =>
    intro F S hS
    cases qFlag <;> simpa [alternationToFormula] using Nat.add_le_add_right (hS []) 1
  | cons m ms ih =>
    intro F S hS
    set X := 2 ^ (ms.sum + ms.length) * (S + 1)
    have hX : 1 ≤ X := Nat.mul_pos (Nat.pow_pos (by norm_num)) (by omega)
    have hpowm : 1 ≤ 2 ^ m := Nat.pow_pos (by norm_num)
    have hmul : 2 ^ m * (X - 1) + 2 ^ m = 2 ^ m * X := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hX]
    have hexp : 2 ^ (m + ms.sum + (ms.length + 1)) * (S + 1) = 2 * (2 ^ m * X) := by
      dsimp only [X]
      have : m + ms.sum + (ms.length + 1) = 1 + m + (ms.sum + ms.length) := by omega
      rw [this, pow_add, pow_add, pow_one, mul_assoc, mul_assoc]
    have h2X : 2 ^ m * (X - 1) + 2 ≤ 2 * (2 ^ m * X) := by
      have : 1 ≤ 2 ^ m * X := Nat.mul_pos hpowm hX
      omega
    cases qFlag
    · simp only [alternationToFormula, Formula.size_gate, List.sum_cons, List.length_cons]
      have hsum : ∑ idx : Fin (2 ^ m),
          (alternationToFormula true ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size ≤ 2 ^ m * (X - 1) := by
        calc ∑ idx : Fin (2 ^ m),
              (alternationToFormula true ms fun v ↦
                F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size
            ≤ ∑ _idx : Fin (2 ^ m), (X - 1) := by
              refine Finset.sum_le_sum fun idx _ ↦ ?_
              have h1 := ih true
                (fun v ↦ F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)) S (fun v ↦ hS _)
              omega
          _ = 2 ^ m * (X - 1) := by simp
      rw [hexp]
      exact (Nat.add_le_add_right hsum 2).trans h2X
    · simp only [alternationToFormula, Formula.size_gate, List.sum_cons, List.length_cons]
      have hsum : ∑ idx : Fin (2 ^ m),
          (alternationToFormula false ms fun v ↦
            F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size ≤ 2 ^ m * (X - 1) := by
        calc ∑ idx : Fin (2 ^ m),
              (alternationToFormula false ms fun v ↦
                F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)).size
            ≤ ∑ _idx : Fin (2 ^ m), (X - 1) := by
              refine Finset.sum_le_sum fun idx _ ↦ ?_
              have h1 := ih false
                (fun v ↦ F (List.ofFn ((bitStringEquivFin m).symm idx) ++ v)) S (fun v ↦ hS _)
              omega
          _ = 2 ^ m * (X - 1) := by simp
      rw [hexp]
      exact (Nat.add_le_add_right hsum 2).trans h2X

/-- **Furst–Saxe–Sipser translation**: any `Alternation qFlag ns` over deterministic oracle programs
making at most `q` queries each (with fixed background oracle `S` outside length `n + 1`) is
computed by an unbounded fan-in Boolean circuit on `2 ^ (n + 1)` inputs of depth `≤ ns.length + 3`
and size `≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2)`. -/
theorem alternation_oracle_to_circuit (S : Set (List Bool)) (n : ℕ)
    (qFlag : Bool) (ns : List ℕ) (prog : List Bool → WordQueryComp Unit Bool) (q : ℕ)
    (hqueries : ∀ w (x : BitString (n + 1) → Bool),
      w.length = ns.sum →
      (OracleComp.queriesWith (languageOracle (patchOracle S n x)) (prog w)).length ≤ q) :
    ∃ (C : Circuit Unbounded.signature (2 ^ (n + 1)) 1) (f : BooleanFunction (2 ^ (n + 1))),
      C.Computes Unbounded.interpretation (single f) ∧
      C.depth ≤ ns.length + 3 ∧
      C.size ≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2) ∧
      ∀ x : BitString (n + 1) → Bool,
        f (x ∘ (bitStringEquivFin (n + 1)).symm) = true ↔
          Alternation qFlag ns fun w ↦
            OracleComp.interpret (m := Id)
              (languageOracle (patchOracle S n x)) (prog w) = true := by
  let F : List Bool → Formula Unbounded.signature (2 ^ (n + 1)) :=
    fun w ↦ decisionTreeToFormula (wordQueryCompToTree S n q (prog w))
  let Φ : Formula Unbounded.signature (2 ^ (n + 1)) := alternationToFormula qFlag ns F
  refine ⟨Φ.toCircuit, fun y ↦ Φ.eval Unbounded.interpretation y,
    Formula.Computes.toCircuit (fun _ ↦ rfl), ?_, ?_, fun x ↦ ?_⟩
  · exact (Formula.depth_toCircuit_le Φ).trans
      (depth_alternationToFormula_le qFlag ns F 3 fun w ↦ depth_decisionTreeToFormula_le _)
  · rw [Formula.size_toCircuit]
    have hFsize : ∀ w, (F w).size ≤ 2 ^ q * (q + 1) + 1 := fun w ↦ by
      have h1 := size_decisionTreeToFormula_le (wordQueryCompToTree S n q (prog w))
      have hd := depth_wordQueryCompToTree_le S n q (prog w)
      have hpow : 2 ^ (wordQueryCompToTree S n q (prog w)).depth ≤ 2 ^ q :=
        Nat.pow_le_pow_right (by norm_num) hd
      calc (F w).size ≤ 2 ^ (wordQueryCompToTree S n q (prog w)).depth *
            ((wordQueryCompToTree S n q (prog w)).depth + 1) + 1 := h1
        _ ≤ 2 ^ q * (q + 1) + 1 := by
            have := Nat.mul_le_mul hpow (Nat.add_le_add_right hd 1)
            omega
    have hΦ := size_alternationToFormula_le qFlag ns F (2 ^ q * (q + 1) + 1) hFsize
    have hgoal : Φ.size + 1 ≤ 2 ^ (ns.sum + ns.length) * (2 ^ q * (q + 1) + 2) := hΦ
    omega
  · rw [eval_alternationToFormula]
    have hlen_alt : ∀ (qF : Bool) (ms : List ℕ) (P Q : List Bool → Prop),
        (∀ w, w.length = ms.sum → (P w ↔ Q w)) →
        (Alternation qF ms P ↔ Alternation qF ms Q) := by
      intro qF ms
      induction ms generalizing qF with
      | nil =>
        intro P Q hPQ
        cases qF <;> exact hPQ [] rfl
      | cons m ms ih =>
        intro P Q hPQ
        cases qF
        · simp only [alternation_false_cons]
          refine forall_congr' fun w ↦ imp_congr_right fun hw ↦ ih true _ _ fun v hv ↦ ?_
          exact hPQ (w ++ v) (by simp [hw, hv])
        · simp only [alternation_true_cons]
          refine exists_congr fun w ↦ and_congr_right fun hw ↦ ih false _ _ fun v hv ↦ ?_
          exact hPQ (w ++ v) (by simp [hw, hv])
    refine hlen_alt qFlag ns _ _ fun w hw ↦ ?_
    simp only [F, eval_decisionTreeToFormula]
    rw [eval_wordQueryCompToTree S n q (prog w) x (hqueries w x hw)]

end CslibFrontier.Complexity.PH
