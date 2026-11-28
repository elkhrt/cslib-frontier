/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Logics.Propositional.CNF.Vars
import Mathlib.Data.List.Count
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# NP-Completeness of `2P1N-3SAT`

This module formalizes the `2P1N-3SAT` satisfiability problem: the restriction of `3SAT` to
nonempty CNF formulas in which every clause contains between `1` and `3` literals on distinct
variables and every occurring variable appears **exactly two times as a positive literal** and
**exactly one time as a negative literal**.

We prove `NPComplete encCNF TwoPosOneNegThreeSAT` directly from `ThreeSAT_npHard`:

1. Handle invalid-width, empty-clause, and empty-formula inputs directly via fixed satisfiable
   and unsatisfiable `2P1N-3SAT` witnesses.
2. Duplicate clauses (`φ ++ φ`) so every occurring variable appears at least twice, then apply
   occurrence splitting (`toThreeSATThree`) so every copy occurs exactly three times across three
   distinct clauses (once in a duplicated source clause, once positively and once negatively in an
   implication cycle of length `≥ 2`).
3. Flip the polarity of every variable having two negative occurrences, obtaining exactly two
   positive and one negative occurrences while preserving satisfiability and distinct clause
   variables.

We also provide `padTwoPosOneNeg`, a polynomial-time variable-disjoint padding transformation
that enforces any fixed lower bound `2 * K` on the number of distinct variables while preserving
both the `2P1N-3SAT` syntax and satisfiability.

## Main definitions

* `Cslib.Complexity.IsTwoPosOneNeg`: syntactic predicate for `2P1N-3SAT` formulas.
* `Cslib.Complexity.TwoPosOneNegThreeSAT`: decision language of satisfiable `2P1N-3SAT` formulas.
* `Cslib.Complexity.toTwoPosOneNegThreeSAT`: total polynomial-time reduction from `ThreeSAT`.
* `Cslib.Complexity.padTwoPosOneNeg`: polynomial-time variable-disjoint padding preserving
  `IsTwoPosOneNeg` and satisfiability.

## Main results

* `Cslib.Complexity.TwoPosOneNegThreeSAT_mem_NP`: `TwoPosOneNegThreeSAT ∈ NP encCNF`.
* `Cslib.Complexity.isTwoPosOneNeg_toTwoPosOneNegThreeSAT`: syntactic preservation on all inputs.
* `Cslib.Complexity.mem_TwoPosOneNegThreeSAT_toTwoPosOneNegThreeSAT_iff`: exact correctness of the
  reduction.
* `Cslib.Complexity.polyTimeReducible_ThreeSAT_TwoPosOneNegThreeSAT`,
  `Cslib.Complexity.TwoPosOneNegThreeSAT_npHard`,
  `Cslib.Complexity.TwoPosOneNegThreeSAT_npComplete`: `2P1N-3SAT` is `NP`-complete.
* `Cslib.Complexity.isTwoPosOneNeg_padTwoPosOneNeg`,
  `Cslib.Complexity.satisfiable_padTwoPosOneNeg_iff`,
  `Cslib.Complexity.two_mul_le_card_vars_padTwoPosOneNeg`: padding invariants.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Syntactic `2P1N-3SAT` condition: nonempty formula, every clause has `1 ≤ length ≤ 3` and
distinct variables, and every occurring variable appears twice positively and once negatively. -/
structure IsTwoPosOneNeg (φ : CNF ℕ) : Prop where
  /-- Formula has at least one clause. -/
  nonempty : φ ≠ []
  /-- Every clause has between `1` and `3` literals. -/
  clause_width : ∀ c ∈ φ, 1 ≤ c.length ∧ c.length ≤ 3
  /-- Every clause mentions distinct variables. -/
  clause_nodup : ∀ c ∈ φ, (c.map Prod.fst).Nodup
  /-- Every variable occurring in `φ` has `2` positive and `1` negative occurrences. -/
  var_balanced : ∀ v ∈ φ.vars,
    φ.flatten.count (v, true) = 2 ∧ φ.flatten.count (v, false) = 1

/-- The `2P1N-3SAT` language: satisfiable `2P1N-3SAT` CNF formulas over `ℕ`. -/
def TwoPosOneNegThreeSAT : Set (CNF ℕ) :=
  {φ | IsTwoPosOneNeg φ ∧ φ.Satisfiable}

/-- Membership characterization of `TwoPosOneNegThreeSAT`. -/
theorem mem_TwoPosOneNegThreeSAT_iff {φ : CNF ℕ} :
    φ ∈ TwoPosOneNegThreeSAT ↔ IsTwoPosOneNeg φ ∧ φ.Satisfiable := by
  rfl

/-- Minimal `2`-variable, `3`-clause satisfiable `2P1N-3SAT` witness:
`(x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ x₁)`. -/
def satWitness2P1N : CNF ℕ :=
  [[(0, true), (1, true)], [(0, true), (1, false)], [(0, false), (1, true)]]

/-- Minimal `4`-variable, `8`-clause unsatisfiable `2P1N-3SAT` witness:
`(x₀) ∧ (x₁) ∧ (x₂) ∧ (x₃) ∧ (¬x₀ ∨ ¬x₁) ∧ (x₁ ∨ x₂) ∧ (¬x₂ ∨ ¬x₃) ∧ (x₃ ∨ x₀)`. -/
def unsatWitness2P1N : CNF ℕ :=
  [[(0, true)], [(1, true)], [(2, true)], [(3, true)],
   [(0, false), (1, false)], [(1, true), (2, true)],
   [(2, false), (3, false)], [(3, true), (0, true)]]

/-- `satWitness2P1N` satisfies `IsTwoPosOneNeg`. -/
theorem isTwoPosOneNeg_satWitness2P1N : IsTwoPosOneNeg satWitness2P1N := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro v hv
  fin_cases hv <;> decide

/-- `satWitness2P1N` is satisfiable (by the all-true assignment). -/
theorem satisfiable_satWitness2P1N : satWitness2P1N.Satisfiable :=
  ⟨fun _ => true, rfl⟩

/-- `unsatWitness2P1N` satisfies `IsTwoPosOneNeg`. -/
theorem isTwoPosOneNeg_unsatWitness2P1N : IsTwoPosOneNeg unsatWitness2P1N := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro v hv
  fin_cases hv <;> decide

/-- `unsatWitness2P1N` is unsatisfiable. -/
theorem not_satisfiable_unsatWitness2P1N : ¬unsatWitness2P1N.Satisfiable := by
  rintro ⟨σ, hσ⟩
  simp only [unsatWitness2P1N, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk, Bool.or_false, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hσ
  obtain ⟨h0, h1, -, -, h4, -⟩ := hσ
  simp [h0, h1] at h4

/-- Flip the polarity of every variable `u` that has `2` negative occurrences in `ψ`. -/
def flipNegMajority (ψ : CNF ℕ) : CNF ℕ :=
  ψ.map fun c => c.map fun l =>
    (l.1, if decide ((ψ.flatten.filter fun x => decide (x = (l.1, false))).length = 2)
      then !l.2 else l.2)

/-- Per-clause executable test for `1 ≤ c.length ≤ 3` and `(c.map Prod.fst).Nodup`. -/
def twoPosOneNegClauseCheck (c : Clause ℕ) : Bool :=
  (decide (1 ≤ c.length) && decide (c.length ≤ 3)) &&
    c.zipIdx.all fun e => decide ((c.map Prod.fst).idxOf e.1.1 = e.2)

/-- Executable syntax test for `IsTwoPosOneNeg`. -/
def twoPosOneNegCheck (φ : CNF ℕ) : Bool :=
  !φ.isEmpty &&
    φ.all twoPosOneNegClauseCheck &&
    φ.vars.all fun v =>
      decide ((φ.flatten.filter fun x => decide (x = (v, true))).length = 2) &&
        decide ((φ.flatten.filter fun x => decide (x = (v, false))).length = 1)

private lemma filter_eq_length_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    (l.filter fun x => decide (x = a)).length = l.count a := by
  rw [← List.countP_eq_length_filter, List.count_eq_countP]
  refine List.countP_congr fun x _ => ?_
  simp [beq_iff_eq]

private lemma twoPosOneNegClauseCheck_iff (c : Clause ℕ) :
    twoPosOneNegClauseCheck c = true ↔ (1 ≤ c.length ∧ c.length ≤ 3) ∧ (c.map Prod.fst).Nodup := by
  have hnodup_clause :
      (∀ e ∈ c.zipIdx, (c.map Prod.fst).idxOf e.1.1 = e.2) ↔ (c.map Prod.fst).Nodup := by
    constructor
    · intro h
      rw [List.nodup_iff_injective_get]
      rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [List.length_map] at hi hj
      simp only [List.get_eq_getElem, List.getElem_map] at hij
      have hi' : (c.map Prod.fst).idxOf c[i].1 = i :=
        h (c[i], i) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩))
      have hj' : (c.map Prod.fst).idxOf c[j].1 = j :=
        h (c[j], j) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hj, rfl⟩))
      rw [hij] at hi'
      exact Fin.ext (hi'.symm.trans hj')
    · intro hnd e he
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
      have hget : (c.map Prod.fst)[e.2]'(by simpa using hlt) = e.1.1 := by simp [← heq]
      rw [← hget, hnd.idxOf_getElem]
  simp only [twoPosOneNegClauseCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    hnodup_clause]

/-- `twoPosOneNegCheck φ = true` iff `IsTwoPosOneNeg φ`. -/
theorem twoPosOneNegCheck_eq_true_iff (φ : CNF ℕ) :
    twoPosOneNegCheck φ = true ↔ IsTwoPosOneNeg φ := by
  simp only [twoPosOneNegCheck, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, twoPosOneNegClauseCheck_iff, decide_eq_true_eq, filter_eq_length_eq_count]
  exact ⟨fun ⟨⟨hne, hw⟩, hb⟩ => ⟨hne, fun c hc => (hw c hc).1, fun c hc => (hw c hc).2, hb⟩,
    fun ⟨hne, hw, hnd, hb⟩ => ⟨⟨hne, fun c hc => ⟨hw c hc, hnd c hc⟩⟩, hb⟩⟩

/-- `twoPosOneNegCheck` runs in polynomial time under `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_twoPosOneNegCheck :
    ComputableInPolyTime twoPosOneNegCheck encCNF encBool := by
  unfold twoPosOneNegCheck twoPosOneNegClauseCheck CNF.vars
  fun_prop [encCNF]

/-- Verifier for `TwoPosOneNegThreeSAT`. -/
def twoPosOneNegVerifier (x : CNF ℕ × List Bool) : Bool :=
  twoPosOneNegCheck x.1 && SAT.verifier x

/-- `twoPosOneNegVerifier` is a polynomial-length verifier for `TwoPosOneNegThreeSAT`. -/
theorem isVerifier_twoPosOneNeg :
    IsVerifier encCNF Polynomial.X twoPosOneNegVerifier TwoPosOneNegThreeSAT := by
  have heq : TwoPosOneNegThreeSAT = {φ | twoPosOneNegCheck φ = true ∧ φ ∈ SAT} := by
    ext φ
    simp only [TwoPosOneNegThreeSAT, Set.mem_ofPred_eq, twoPosOneNegCheck_eq_true_iff, mem_SAT]
  rw [heq]
  exact SAT.isVerifier.guard

/-- `TwoPosOneNegThreeSAT` belongs to `NP`. -/
theorem TwoPosOneNegThreeSAT_mem_NP : TwoPosOneNegThreeSAT ∈ NP encCNF := by
  refine ⟨Polynomial.X, twoPosOneNegVerifier, ?_, isVerifier_twoPosOneNeg⟩
  unfold twoPosOneNegVerifier
  fun_prop

/-! ### Reduction from `ThreeSAT` to `TwoPosOneNegThreeSAT` -/

/-- Total reduction from `CNF ℕ` (`ThreeSAT`) to `TwoPosOneNegThreeSAT`:
handles invalid-width, empty-clause, and empty-formula inputs directly via fixed `2P1N-3SAT`
witnesses, and otherwise duplicates clauses, splits occurrences via `toThreeSATThree`, and flips
negative-majority variables. -/
def toTwoPosOneNegThreeSAT (φ : CNF ℕ) : CNF ℕ :=
  if !(φ.all fun c => decide (c.length ≤ 3)) || (φ.any fun c => c.isEmpty) then
    unsatWitness2P1N
  else if φ.isEmpty then
    satWitness2P1N
  else
    flipNegMajority (toThreeSATThree (φ ++ φ))

/-- `flipNegMajority` runs in polynomial time on `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_flipNegMajority :
    ComputableInPolyTime flipNegMajority encCNF encCNF := by
  unfold flipNegMajority
  fun_prop [encCNF]

/-- `toTwoPosOneNegThreeSAT` runs in polynomial time on `encCNF`. -/
@[fun_prop]
theorem computableInPolyTime_toTwoPosOneNegThreeSAT :
    ComputableInPolyTime toTwoPosOneNegThreeSAT encCNF encCNF := by
  unfold toTwoPosOneNegThreeSAT
  fun_prop [encCNF]

private lemma count_vars_eq_pos_add_neg {V : Type*} [DecidableEq V] (χ : CNF V) (v : V) :
    χ.vars.count v = χ.flatten.count (v, true) + χ.flatten.count (v, false) := by
  unfold CNF.vars
  induction χ.flatten with
  | nil => simp
  | cons l ls ih =>
    rcases l with ⟨u, b⟩
    cases b <;> simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, Prod.mk.injEq,
      reduceCtorEq, and_false, and_true, ↓reduceIte] <;>
    split_ifs <;> omega

private lemma implicationPath_nodup_vars {V : Type*} (first : V) :
    ∀ (cur : V) (rest : List V), (cur :: rest).Nodup → first ∉ cur :: rest →
      ∀ c ∈ CNF.implicationPath first cur rest, (c.map Prod.fst).Nodup
  | cur, [], _, hfirst, c, hc => by
    simp only [CNF.implicationPath, List.mem_singleton] at hc
    subst hc
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
    intro heq
    exact hfirst (by simp [heq])
  | cur, nxt :: rest, hnd, hfirst, c, hc => by
    simp only [CNF.implicationPath, List.mem_cons] at hc
    rw [List.nodup_cons] at hnd
    rcases hc with rfl | hc
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
      intro heq
      exact hnd.1 (by simp [heq])
    · exact implicationPath_nodup_vars first nxt rest hnd.2
        (fun hm => hfirst (List.mem_cons_of_mem _ hm)) c hc

private lemma implicationCycle_nodup_vars {V : Type*} {vs : List V}
    (hnd : vs.Nodup) (hlen : 2 ≤ vs.length) :
    ∀ c ∈ CNF.implicationCycle vs, (c.map Prod.fst).Nodup := by
  match vs, hlen with
  | a :: b :: rest, _ =>
    intro c hc
    simp only [CNF.implicationCycle, CNF.implicationPath, List.mem_cons] at hc
    rw [List.nodup_cons] at hnd
    rcases hc with rfl | hc
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, and_true]
      intro heq
      exact hnd.1 (by simp [heq])
    · exact implicationPath_nodup_vars a b rest hnd.2 hnd.1 c hc

private lemma implicationCycle_count_neg {V : Type*} [DecidableEq V] (vs : List V) (x : V) :
    (CNF.implicationCycle vs).flatten.count (x, false) = vs.count x := by
  have hp (first cur : V) (rest : List V) :
      (CNF.implicationPath first cur rest).flatten.count (x, false) = (cur :: rest).count x := by
    induction rest generalizing cur with
    | nil =>
      simp [CNF.implicationPath, List.count_cons, beq_iff_eq]
    | cons nxt rest ih =>
      simp only [CNF.implicationPath, List.flatten_cons, List.cons_append, List.nil_append,
        List.count_cons, ih nxt, beq_iff_eq, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
        ↓reduceIte]
      omega
  cases vs with
  | nil => simp [CNF.implicationCycle]
  | cons first rest => exact hp first first rest

private lemma implicationCycle_count_pos {V : Type*} [DecidableEq V] (vs : List V) (x : V) :
    (CNF.implicationCycle vs).flatten.count (x, true) = vs.count x := by
  have hp (first cur : V) (rest : List V) :
      (CNF.implicationPath first cur rest).flatten.count (x, true) =
        (rest ++ [first]).count x := by
    induction rest generalizing cur with
    | nil =>
      simp [CNF.implicationPath, List.count_cons, beq_iff_eq]
    | cons nxt rest ih =>
      simp only [CNF.implicationPath, List.flatten_cons, List.cons_append, List.nil_append,
        List.count_cons, ih nxt, beq_iff_eq, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
        ↓reduceIte]
      omega
  cases vs with
  | nil => simp [CNF.implicationCycle]
  | cons first rest =>
    rw [CNF.implicationCycle, hp]
    exact (List.perm_append_singleton first rest).count_eq x

private lemma flatten_relabel {V W : Type*} (f : V → W) (χ : CNF V) :
    (χ.relabel f).flatten = χ.flatten.map (Prod.map f id) := by
  induction χ with
  | nil => rfl
  | cons c cs ih =>
    simp only [CNF.relabel, Clause.relabel, List.map_cons, List.flatten_cons, List.map_append]
    exact congrArg (c.map (Prod.map f id) ++ ·) ih

private lemma count_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).count (f x) = l.count x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, hf.eq_iff]

private lemma count_map_lit_inj {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} (hf : Function.Injective f) (l : List (Literal V)) (x : V) (b : Bool) :
    (l.map (Prod.map f id)).count (f x, b) = l.count (x, b) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    rcases y with ⟨v, b'⟩
    simp only [List.map_cons, Prod.map_apply, id_eq, List.count_cons, ih, beq_iff_eq,
      Prod.mk.injEq, hf.eq_iff]

private lemma nodup_zipIdx_snd {α : Type*} (l : List α) :
    (l.zipIdx.map Prod.snd).Nodup := by
  rw [List.nodup_iff_injective_get]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [List.length_map, List.length_zipIdx] at hi hj
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx, zero_add] at hij
  exact Fin.ext hij

private def mapLiterals (f : Literal ℕ → Literal ℕ) (χ : CNF ℕ) : CNF ℕ :=
  χ.map (List.map f)

private lemma flatten_mapLiterals (f : Literal ℕ → Literal ℕ) (χ : CNF ℕ) :
    (mapLiterals f χ).flatten = χ.flatten.map f := by
  induction χ with
  | nil => rfl
  | cons c cs ih =>
    simp only [mapLiterals, List.map_cons, List.flatten_cons, List.map_append]
    exact congrArg (c.map f ++ ·) ih

private lemma vars_mapLiterals_fst {f : Literal ℕ → Literal ℕ}
    (hf : ∀ l, (f l).1 = l.1) (χ : CNF ℕ) :
    (mapLiterals f χ).vars = χ.vars := by
  unfold CNF.vars
  rw [flatten_mapLiterals, List.map_map]
  exact List.map_congr_left fun l _ => hf l

private lemma flipClause_eval (flip : ℕ → Bool) (τ : ℕ → Bool) (c : Clause ℕ) :
    Clause.eval τ (c.map fun l : Literal ℕ => (l.1, if flip l.1 then !l.2 else l.2)) =
      c.eval (fun u => if flip u then !τ u else τ u) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨u, b⟩
    change Clause.eval τ ((u, if flip u then !b else b) ::
      ls.map fun l : Literal ℕ => (l.1, if flip l.1 then !l.2 else l.2)) = _
    rw [Clause.eval_cons, Clause.eval_cons, ih, Literal.eval_mk, Literal.eval_mk]
    cases flip u <;> cases b <;> cases τ u <;> simp

private lemma flipNegMajority_satisfiable_iff (ψ : CNF ℕ) :
    (flipNegMajority ψ).Satisfiable ↔ ψ.Satisfiable := by
  let flip : ℕ → Bool := fun u =>
    decide ((ψ.flatten.filter fun x => decide (x = (u, false))).length = 2)
  have heval (τ : ℕ → Bool) :
      (flipNegMajority ψ).eval τ = ψ.eval (fun u => if flip u then !τ u else τ u) := by
    unfold flipNegMajority
    rw [Bool.eq_iff_iff, CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
    refine forall₂_congr fun c _ => ?_
    rw [flipClause_eval flip τ c]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨fun u => if flip u then !τ u else τ u, by rwa [← heval]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun u => if flip u then !σ u else σ u, ?_⟩
    rw [heval]
    have hinv : (fun u => if flip u then !(if flip u then !σ u else σ u) else
        if flip u then !σ u else σ u) = σ := by
      ext u
      cases flip u <;> simp
    rwa [hinv]

private lemma count_map_flipFn (flipFn : ℕ → Bool) (l : List (Literal ℕ)) (u : ℕ) (target : Bool) :
    (l.map fun x : Literal ℕ => (x.1, if flipFn x.1 then !x.2 else x.2)).count (u, target) =
      if flipFn u then l.count (u, !target) else l.count (u, target) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨v, b⟩
    simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, Prod.mk.injEq]
    by_cases hvu : v = u
    · subst hvu
      cases flipFn v <;> cases b <;> cases target <;> simp
    · simp [hvu]

private lemma flipNegMajority_flatten_count (ψ : CNF ℕ) (u : ℕ) :
    let flip := decide ((ψ.flatten.filter fun x => decide (x = (u, false))).length = 2)
    (flipNegMajority ψ).flatten.count (u, true) =
      (if flip then ψ.flatten.count (u, false) else ψ.flatten.count (u, true)) ∧
    (flipNegMajority ψ).flatten.count (u, false) =
      (if flip then ψ.flatten.count (u, true) else ψ.flatten.count (u, false)) := by
  let flipFn : ℕ → Bool := fun v =>
    decide ((ψ.flatten.filter fun x => decide (x = (v, false))).length = 2)
  have heq : flipNegMajority ψ =
      mapLiterals (fun l : Literal ℕ => (l.1, if flipFn l.1 then !l.2 else l.2)) ψ := rfl
  rw [heq, flatten_mapLiterals]
  exact ⟨count_map_flipFn flipFn ψ.flatten u true, count_map_flipFn flipFn ψ.flatten u false⟩

/-- `toTwoPosOneNegThreeSAT φ` always satisfies the syntactic `2P1N-3SAT` invariant
`IsTwoPosOneNeg`, for every input formula `φ : CNF ℕ`. -/
theorem isTwoPosOneNeg_toTwoPosOneNegThreeSAT (φ : CNF ℕ) :
    IsTwoPosOneNeg (toTwoPosOneNegThreeSAT φ) := by
  unfold toTwoPosOneNegThreeSAT
  split_ifs with hbad hemp
  · exact isTwoPosOneNeg_unsatWitness2P1N
  · exact isTwoPosOneNeg_satWitness2P1N
  · simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.isEmpty_iff, not_or, Bool.not_eq_false] at hbad
    obtain ⟨hw, hne_clause⟩ := hbad
    have hφ_ne : φ ≠ [] := by simpa only [List.isEmpty_iff] using hemp
    let φ₂ := φ ++ φ
    have hφ₂_w : ∀ c ∈ φ₂, c.length ≤ 3 := fun c hc => by
      rcases List.mem_append.mp hc with hc | hc <;> exact hw c hc
    have hφ₂_pos : ∀ c ∈ φ₂, 1 ≤ c.length := fun c hc => by
      have hne : c ≠ [] := by
        rcases List.mem_append.mp hc with hc | hc <;> exact fun hnil => hne_clause ⟨c, hc, hnil⟩
      exact List.length_pos_iff.mpr hne
    have hts : toThreeSATThree φ₂ =
        φ₂.toThreeOccurrence.relabel ThreeSATThree.numberCopy := by
      unfold toThreeSATThree
      rw [ite_eq_left]
      simpa only [List.all_eq_true, decide_eq_true_eq] using hφ₂_w
    let ψ := toThreeSATThree φ₂
    have hψ_eq : ψ = φ₂.toThreeOccurrence.relabel ThreeSATThree.numberCopy := hts
    have hψ_ne : flipNegMajority ψ ≠ [] := by
      unfold flipNegMajority
      rw [ne_eq, List.map_eq_nil_iff, hψ_eq, CNF.relabel, List.map_eq_nil_iff,
        CNF.toThreeOccurrence, List.append_eq_nil_iff]
      rintro ⟨hocc, -⟩
      simp only [CNF.occurrenceClauses, List.map_eq_nil_iff, List.zipIdx_eq_nil_iff,
        List.append_eq_nil_iff, φ₂] at hocc
      exact hφ_ne hocc.1
    have hψ_width : ∀ c ∈ flipNegMajority ψ, 1 ≤ c.length ∧ c.length ≤ 3 := by
      intro c hc
      unfold flipNegMajority at hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      rw [List.length_map]
      rw [hψ_eq] at hc'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
      rw [Clause.length_relabel]
      refine ⟨?_, CNF.width_toThreeOccurrence (by decide : 2 ≤ 3) hφ₂_w d hd⟩
      rcases List.mem_append.mp hd with hd_occ | hd_cyc
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd_occ
        simp only [List.length_map, List.length_zipIdx]
        exact hφ₂_pos e.1 (List.fst_mem_of_mem_zipIdx he)
      · obtain ⟨v, -, hcyc⟩ := List.mem_flatMap.mp hd_cyc
        rw [CNF.length_of_mem_implicationCycle _ hcyc]
        omega
    have hψ_nodup : ∀ c ∈ flipNegMajority ψ, (c.map Prod.fst).Nodup := by
      intro c hc
      unfold flipNegMajority at hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      have hmap_eq : (List.map (fun l : Literal ℕ =>
          (l.1, if decide ((ψ.flatten.filter fun x => decide (x = (l.1, false))).length = 2)
            then !l.2 else l.2)) c').map Prod.fst = c'.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [hmap_eq]
      rw [hψ_eq] at hc'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc'
      have hrel_map : (d.relabel ThreeSATThree.numberCopy).map Prod.fst =
          (d.map Prod.fst).map ThreeSATThree.numberCopy := by
        simp [Clause.relabel, List.map_map, Function.comp_def]
      rw [hrel_map, List.nodup_map_iff ThreeSATThree.numberCopy_injective]
      rcases List.mem_append.mp hd with hd_occ | hd_cyc
      · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd_occ
        apply List.Nodup.of_map (f := fun x : ℕ × ℕ × ℕ => x.2.2)
        simpa only [List.map_map, Function.comp_def] using nodup_zipIdx_snd e.1
      · obtain ⟨v, hv_dist, hcyc⟩ := List.mem_flatMap.mp hd_cyc
        have hv_mem : v ∈ φ₂.vars := (CNF.mem_distinctVars).mp hv_dist
        have hv_cnt : 2 ≤ φ₂.vars.count v := by
          have hv_app : φ₂.vars = φ.vars ++ φ.vars := CNF.vars_append φ φ
          rw [hv_app, List.mem_append, or_self] at hv_mem
          have hpos : 1 ≤ φ.vars.count v := List.count_pos_iff.mpr hv_mem
          rw [hv_app, List.count_append]
          omega
        have hnd_copies : (φ₂.occurrenceCopies v).Nodup :=
          (CNF.nodup_vars_occurrenceClauses φ₂).filter _
        have hlen_copies : 2 ≤ (φ₂.occurrenceCopies v).length := by
          rw [CNF.length_occurrenceCopies]
          exact hv_cnt
        exact implicationCycle_nodup_vars hnd_copies hlen_copies d hcyc
    refine ⟨hψ_ne, hψ_width, hψ_nodup, ?_⟩
    intro u hu
    have hu_ψ : u ∈ ψ.vars := by
      have hvars_eq : (flipNegMajority ψ).vars = ψ.vars :=
        vars_mapLiterals_fst
          (f := fun l : Literal ℕ =>
            (l.1, if decide ((ψ.flatten.filter fun x => decide (x = (l.1, false))).length = 2)
              then !l.2 else l.2))
          (fun _ => rfl) ψ
      rwa [← hvars_eq]
    rw [hψ_eq, CNF.vars_relabel] at hu_ψ
    obtain ⟨x, hx_to3, rfl⟩ := List.mem_map.mp hu_ψ
    have hx_cnt3 : φ₂.toThreeOccurrence.vars.count x = 3 := by
      have h3 := CNF.count_vars_toThreeOccurrence φ₂ x
      have hpos := List.count_pos_iff.mpr hx_to3
      have hle1 := (List.nodup_iff_count_le_one.mp (CNF.nodup_vars_occurrenceClauses φ₂)) x
      omega
    have hx_occ : φ₂.occurrenceClauses.vars.count x = 1 := by
      have h3 := CNF.count_vars_toThreeOccurrence φ₂ x
      omega
    have hcyc_counts :
        let cyc := φ₂.distinctVars.flatMap (fun v => CNF.implicationCycle (φ₂.occurrenceCopies v))
        cyc.flatten.count (x, false) = 1 ∧ cyc.flatten.count (x, true) = 1 := by
      have hflat_cyc (l : List ℕ) :
          (l.flatMap fun v => CNF.implicationCycle (φ₂.occurrenceCopies v)).flatten =
            l.flatMap (fun v => (CNF.implicationCycle (φ₂.occurrenceCopies v)).flatten) := by
        induction l with
        | nil => rfl
        | cons v vs ih => simp [List.flatten_append, ih]
      have hf (v : ℕ) : (φ₂.occurrenceCopies v).count x = if v = x.1 then 1 else 0 := by
        split_ifs with h
        · subst v
          simp only [CNF.occurrenceCopies, List.count_filter, beq_self_eq_true, hx_occ]
        · refine List.count_eq_zero.mpr fun hx_in => h ?_
          simp only [CNF.occurrenceCopies, List.mem_filter, beq_iff_eq] at hx_in
          exact hx_in.2.symm
      have hx1_mem : x.1 ∈ φ₂.distinctVars := by
        rw [CNF.mem_distinctVars, ← CNF.map_fst_vars_occurrenceClauses]
        exact List.mem_map.mpr ⟨x, List.count_pos_iff.mp (by omega), rfl⟩
      have hsum_one : (φ₂.distinctVars.map fun v => (φ₂.occurrenceCopies v).count x).sum = 1 := by
        simp_rw [hf]
        rw [List.sum_map_eq_nsmul_single x.1 _ (fun _ h _ => by simp [h])]
        simp [CNF.nodup_distinctVars, hx1_mem]
      dsimp only
      rw [hflat_cyc, List.count_flatMap, List.count_flatMap]
      simp_rw [Function.comp_def, implicationCycle_count_neg, implicationCycle_count_pos]
      exact ⟨hsum_one, hsum_one⟩
    have hpos_ge1 : 1 ≤ ψ.flatten.count (ThreeSATThree.numberCopy x, true) := by
      rw [hψ_eq, flatten_relabel,
        count_map_lit_inj ThreeSATThree.numberCopy_injective _ x true,
        CNF.toThreeOccurrence, List.flatten_append, List.count_append, hcyc_counts.2]
      omega
    have hneg_ge1 : 1 ≤ ψ.flatten.count (ThreeSATThree.numberCopy x, false) := by
      rw [hψ_eq, flatten_relabel,
        count_map_lit_inj ThreeSATThree.numberCopy_injective _ x false,
        CNF.toThreeOccurrence, List.flatten_append, List.count_append, hcyc_counts.1]
      omega
    have hsum3 : ψ.flatten.count (ThreeSATThree.numberCopy x, true) +
        ψ.flatten.count (ThreeSATThree.numberCopy x, false) = 3 := by
      rw [← count_vars_eq_pos_add_neg, hψ_eq, CNF.vars_relabel,
        count_map_inj ThreeSATThree.numberCopy_injective _ x]
      exact hx_cnt3
    let x' := ThreeSATThree.numberCopy x
    have hc_pos : (flipNegMajority ψ).flatten.count (x', true) =
        if decide (ψ.flatten.count (x', false) = 2) then ψ.flatten.count (x', false)
        else ψ.flatten.count (x', true) := by
      simpa only [filter_eq_length_eq_count] using (flipNegMajority_flatten_count ψ x').1
    have hc_neg : (flipNegMajority ψ).flatten.count (x', false) =
        if decide (ψ.flatten.count (x', false) = 2) then ψ.flatten.count (x', true)
        else ψ.flatten.count (x', false) := by
      simpa only [filter_eq_length_eq_count] using (flipNegMajority_flatten_count ψ x').2
    rw [hc_pos, hc_neg]
    by_cases hneg2 : ψ.flatten.count (x', false) = 2
    · rw [ite_eq_left (decide_eq_true hneg2), ite_eq_left (decide_eq_true hneg2)]
      dsimp only [x'] at hneg2 ⊢
      omega
    · rw [ite_eq_right (by simpa using hneg2), ite_eq_right (by simpa using hneg2)]
      dsimp only [x'] at hneg2 ⊢
      omega

/-- Exact correctness of `toTwoPosOneNegThreeSAT`:
`toTwoPosOneNegThreeSAT φ ∈ TwoPosOneNegThreeSAT ↔ φ ∈ ThreeSAT`. -/
theorem mem_TwoPosOneNegThreeSAT_toTwoPosOneNegThreeSAT_iff (φ : CNF ℕ) :
    toTwoPosOneNegThreeSAT φ ∈ TwoPosOneNegThreeSAT ↔ φ ∈ ThreeSAT := by
  have h2p1n := isTwoPosOneNeg_toTwoPosOneNegThreeSAT φ
  simp only [TwoPosOneNegThreeSAT, Set.mem_ofPred_eq, h2p1n, true_and]
  unfold toTwoPosOneNegThreeSAT
  split_ifs with hbad hemp
  · simp only [not_satisfiable_unsatWitness2P1N, false_iff]
    rintro ⟨hw_in, ⟨σ, hσ⟩⟩
    rw [Bool.or_eq_true, Bool.not_eq_true'] at hbad
    rcases hbad with hnw | hemp_c
    · have hall : (φ.all fun c => decide (c.length ≤ 3)) = true :=
        List.all_eq_true.mpr fun c hc => decide_eq_true (hw_in c hc)
      rw [hall] at hnw
      cases hnw
    · rw [List.any_eq_true] at hemp_c
      obtain ⟨c, hc, hc_emp⟩ := hemp_c
      rw [List.isEmpty_iff] at hc_emp
      subst hc_emp
      have hc_eval := (CNF.eval_eq_true_iff σ φ).mp hσ [] hc
      simp at hc_eval
  · simp only [satisfiable_satWitness2P1N, true_iff]
    have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    exact ⟨by simp, ⟨fun _ => false, rfl⟩⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq,
      List.any_eq_true, List.isEmpty_iff, not_or, Bool.not_eq_false] at hbad
    have hw : ∀ c ∈ φ, c.length ≤ 3 := hbad.1
    have hsat_dup : (φ ++ φ).Satisfiable ↔ φ.Satisfiable := by
      constructor
      · rintro ⟨σ, hσ⟩
        rw [CNF.eval_append, Bool.and_eq_true] at hσ
        exact ⟨σ, hσ.1⟩
      · rintro ⟨σ, hσ⟩
        exact ⟨σ, by simp [hσ]⟩
    have hmem_dup : (φ ++ φ) ∈ ThreeSAT ↔ φ.Satisfiable := by
      simp only [ThreeSAT, Set.mem_ofPred_eq, hsat_dup]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      intro c hc
      rcases List.mem_append.mp hc with hc | hc <;> exact hw c hc
    rw [flipNegMajority_satisfiable_iff]
    have hts := mem_ThreeSATThree_toThreeSATThree_iff (φ ++ φ)
    have hts_sat : (toThreeSATThree (φ ++ φ)).Satisfiable ↔ (φ ++ φ) ∈ ThreeSAT := by
      constructor
      · intro hs
        have hwidth_dup : ∀ c ∈ φ ++ φ, c.length ≤ 3 := fun c hc => by
          rcases List.mem_append.mp hc with hc | hc <;> exact hw c hc
        have heq_ts : toThreeSATThree (φ ++ φ) =
            (φ ++ φ).toThreeOccurrence.relabel ThreeSATThree.numberCopy := by
          unfold toThreeSATThree
          rw [ite_eq_left]
          simpa only [List.all_eq_true, decide_eq_true_eq] using hwidth_dup
        rw [heq_ts, CNF.satisfiable_relabel ThreeSATThree.numberCopy_injective,
          CNF.satisfiable_toThreeOccurrence] at hs
        exact ⟨hwidth_dup, hs⟩
      · intro hm
        exact (hts.mpr hm).2.2
    rw [hts_sat, hmem_dup]
    exact ⟨fun hsat => ⟨hw, hsat⟩, fun h3 => h3.2⟩

/-- `ThreeSAT` reduces to `TwoPosOneNegThreeSAT` in polynomial time. -/
theorem polyTimeReducible_ThreeSAT_TwoPosOneNegThreeSAT :
    PolyTimeReducible encCNF encCNF ThreeSAT TwoPosOneNegThreeSAT :=
  ⟨toTwoPosOneNegThreeSAT, computableInPolyTime_toTwoPosOneNegThreeSAT,
    fun φ => (mem_TwoPosOneNegThreeSAT_toTwoPosOneNegThreeSAT_iff φ).symm⟩

/-- `TwoPosOneNegThreeSAT` is `NP`-hard. -/
theorem TwoPosOneNegThreeSAT_npHard : NPHard encCNF TwoPosOneNegThreeSAT :=
  ThreeSAT_npHard.trans polyTimeReducible_ThreeSAT_TwoPosOneNegThreeSAT

/-- **`2P1N-3SAT` is `NP`-complete**. -/
theorem TwoPosOneNegThreeSAT_npComplete : NPComplete encCNF TwoPosOneNegThreeSAT :=
  ⟨TwoPosOneNegThreeSAT_mem_NP, TwoPosOneNegThreeSAT_npHard⟩

/-! ### Variable-disjoint padding to arbitrarily large minimum variable counts -/

/-- Shifted copy of `satWitness2P1N` on fresh variables `base` and `base + 1`. -/
def shiftedSatPair (base : ℕ) : CNF ℕ :=
  [[(base, true), (base + 1, true)],
   [(base, true), (base + 1, false)],
   [(base, false), (base + 1, true)]]

/-- Sum of `1` plus all variable numbers occurring in `φ` (strictly greater than every variable in
`φ`). -/
def freshVarBase (φ : CNF ℕ) : ℕ :=
  (φ.flatten.map Prod.fst).sum + 1

/-- Pad `φ` with `K` variable-disjoint copies of `shiftedSatPair` so that at least `2 * K`
distinct variables occur while preserving `IsTwoPosOneNeg` and `Satisfiable`. -/
def padTwoPosOneNeg (K : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  φ ++ ((List.range K).map fun r => shiftedSatPair (freshVarBase φ + 2 * r)).flatten

/-- For any fixed constant `K : ℕ`, `padTwoPosOneNeg K` runs in polynomial time on `encCNF`. -/
theorem computableInPolyTime_padTwoPosOneNeg (K : ℕ) :
    ComputableInPolyTime (padTwoPosOneNeg K) encCNF encCNF := by
  have hbase : ComputableInPolyTime freshVarBase encCNF encNat := by
    unfold freshVarBase
    fun_prop [encCNF]
  have hblocks : ComputableInPolyTime
      (fun φ : CNF ℕ => (List.range K).map fun r => shiftedSatPair (freshVarBase φ + 2 * r))
      encCNF (encList encCNF) := by
    apply ComputableInPolyTime.mapConst (List.range K)
    intro r _
    unfold shiftedSatPair
    have hc : ComputableInPolyTime (fun _ : CNF ℕ => 2 * r) encCNF encNat :=
      ComputableInPolyTime.const (2 * r)
    fun_prop [encCNF]
  unfold padTwoPosOneNeg
  fun_prop [encCNF]

private lemma lt_freshVarBase {φ : CNF ℕ} {v : ℕ} (hv : v ∈ φ.vars) : v < freshVarBase φ := by
  unfold freshVarBase
  have hle : v ≤ (φ.flatten.map Prod.fst).sum := List.le_sum_of_mem hv
  omega

private lemma shiftedSatPair_flatten_count (base v : ℕ) (b : Bool) :
    (shiftedSatPair base).flatten.count (v, b) =
      if v = base then (if b then 2 else 1)
      else if v = base + 1 then (if b then 2 else 1)
      else 0 := by
  simp only [shiftedSatPair, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.cons_append, List.nil_append, List.count_cons, List.count_nil, beq_iff_eq,
    Prod.mk.injEq]
  by_cases h1 : v = base
  · subst h1
    cases b <;> simp
  · by_cases h2 : v = base + 1
    · subst h2
      cases b <;> simp
    · have hb1 : base = v ↔ False := ⟨fun h => h1 h.symm, False.elim⟩
      have hb2 : base + 1 = v ↔ False := ⟨fun h => h2 h.symm, False.elim⟩
      cases b <;> simp [h1, h2, hb1, hb2]

/-- `padTwoPosOneNeg K` preserves `IsTwoPosOneNeg`. -/
theorem isTwoPosOneNeg_padTwoPosOneNeg (K : ℕ) {φ : CNF ℕ} (hφ : IsTwoPosOneNeg φ) :
    IsTwoPosOneNeg (padTwoPosOneNeg K φ) := by
  let B := freshVarBase φ
  let blocks : CNF ℕ := ((List.range K).map fun r => shiftedSatPair (B + 2 * r)).flatten
  have hflat_blocks : blocks.flatten =
      (List.range K).flatMap fun r => (shiftedSatPair (B + 2 * r)).flatten := by
    dsimp only [blocks]
    clear *-
    induction List.range K with
    | nil => rfl
    | cons r rs ih => simp [List.flatten_append, ih]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [padTwoPosOneNeg, hφ.nonempty]
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hφ.clause_width c hc
    · simp only [List.mem_flatten, List.mem_map, List.mem_range] at hc
      obtain ⟨_, ⟨r, _, rfl⟩, hc_pair⟩ := hc
      simp only [shiftedSatPair, List.mem_cons, List.not_mem_nil, or_false] at hc_pair
      rcases hc_pair with rfl | rfl | rfl <;> simp
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hφ.clause_nodup c hc
    · simp only [List.mem_flatten, List.mem_map, List.mem_range] at hc
      obtain ⟨_, ⟨r, _, rfl⟩, hc_pair⟩ := hc
      simp only [shiftedSatPair, List.mem_cons, List.not_mem_nil, or_false] at hc_pair
      rcases hc_pair with rfl | rfl | rfl <;> simp
  · intro v hv
    change (φ ++ blocks).flatten.count (v, true) = 2 ∧
      (φ ++ blocks).flatten.count (v, false) = 1
    rw [List.flatten_append, List.count_append, List.count_append, hflat_blocks,
      List.count_flatMap, List.count_flatMap]
    change v ∈ (φ ++ blocks).vars at hv
    rw [CNF.vars_append, List.mem_append] at hv
    by_cases hvφ : v ∈ φ.vars
    · have hv_lt : v < B := lt_freshVarBase hvφ
      have hzero (b : Bool) :
          ((List.range K).map fun r =>
            (shiftedSatPair (B + 2 * r)).flatten.count (v, b)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
        rw [shiftedSatPair_flatten_count]
        have hne1 : v ≠ B + 2 * r := by omega
        have hne2 : v ≠ B + 2 * r + 1 := by omega
        simp [hne1, hne2]
      rw [Function.comp_def, Function.comp_def, hzero true, hzero false, add_zero, add_zero]
      exact hφ.var_balanced v hvφ
    · have hv_blk : v ∈ blocks.vars := hv.resolve_left hvφ
      have hv_in_flat : ∃ b, (v, b) ∈ blocks.flatten := by
        obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.mp hv_blk
        exact ⟨b, List.mem_flatten.mpr ⟨c, hc, hb⟩⟩
      rw [hflat_blocks] at hv_in_flat
      obtain ⟨_, hmem_fm⟩ := hv_in_flat
      obtain ⟨r₀, hr₀_mem, hr₀_lit⟩ := List.mem_flatMap.mp hmem_fm
      have hr₀ : r₀ < K := List.mem_range.mp hr₀_mem
      have hv_eq : v = B + 2 * r₀ ∨ v = B + 2 * r₀ + 1 := by
        simp only [shiftedSatPair, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hr₀_lit
        rcases hr₀_lit with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
          omega
      have hzero_φ (b : Bool) : φ.flatten.count (v, b) = 0 := by
        refine List.count_eq_zero.mpr fun hmem => hvφ ?_
        exact List.mem_map.mpr ⟨(v, b), hmem, rfl⟩
      have hsum_blk (b : Bool) :
          ((List.range K).map fun r =>
            (shiftedSatPair (B + 2 * r)).flatten.count (v, b)).sum = if b then 2 else 1 := by
        rw [List.sum_map_eq_nsmul_single r₀ _]
        · have hcnt1 : (List.range K).count r₀ = 1 :=
            List.count_eq_one_of_mem List.nodup_range hr₀_mem
          rw [hcnt1, one_smul, shiftedSatPair_flatten_count]
          rcases hv_eq with rfl | rfl
          · rw [ite_eq_left rfl]
          · rw [ite_eq_right (by omega), ite_eq_left rfl]
        · intro r hr_ne _
          rw [shiftedSatPair_flatten_count]
          rcases hv_eq with rfl | rfl
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hzero_φ true, hzero_φ false, zero_add, zero_add,
        Function.comp_def, Function.comp_def, hsum_blk true, hsum_blk false]
      simp

/-- `padTwoPosOneNeg K` preserves satisfiability. -/
theorem satisfiable_padTwoPosOneNeg_iff (K : ℕ) (φ : CNF ℕ) :
    (padTwoPosOneNeg K φ).Satisfiable ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    unfold padTwoPosOneNeg at hσ
    rw [CNF.eval_append, Bool.and_eq_true] at hσ
    exact ⟨σ, hσ.1⟩
  · rintro ⟨σ, hσ⟩
    let B := freshVarBase φ
    let τ : ℕ → Bool := fun v => if v < B then σ v else true
    refine ⟨τ, ?_⟩
    unfold padTwoPosOneNeg
    rw [CNF.eval_append, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [CNF.eval_congr (τ := σ)]
      · exact hσ
      · intro v hv
        have hlt : v < B := lt_freshVarBase hv
        simp only [τ, hlt, ↓reduceIte]
    · rw [CNF.eval_eq_true_iff]
      intro c hc
      simp only [List.mem_flatten, List.mem_map, List.mem_range] at hc
      obtain ⟨_, ⟨r, -, rfl⟩, hc_pair⟩ := hc
      have h1 : ¬(freshVarBase φ + 2 * r < B) := by dsimp [B]; omega
      have h2 : ¬(freshVarBase φ + 2 * r + 1 < B) := by dsimp [B]; omega
      simp only [shiftedSatPair, List.mem_cons, List.not_mem_nil, or_false] at hc_pair
      rcases hc_pair with rfl | rfl | rfl <;>
        simp [Clause.eval_cons, Literal.eval_mk, τ, h1, h2]

/-- `padTwoPosOneNeg K φ` has at least `2 * K` distinct variables. -/
theorem two_mul_le_card_vars_padTwoPosOneNeg (K : ℕ) (φ : CNF ℕ) :
    2 * K ≤ (padTwoPosOneNeg K φ).vars.toFinset.card := by
  let B := freshVarBase φ
  let S : Finset ℕ := (Finset.range (2 * K)).map
    ⟨fun t => B + t, fun a b h => by dsimp at h; omega⟩
  have hcard : S.card = 2 * K := by simp [S]
  rw [← hcard]
  refine Finset.card_le_card fun v hv => ?_
  simp only [S, Finset.mem_map, Finset.mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  change B + t ∈ (padTwoPosOneNeg K φ).vars.toFinset
  rw [List.mem_toFinset]
  unfold padTwoPosOneNeg
  rw [CNF.vars_append, List.mem_append]
  right
  let r := t / 2
  have hr : r < K := by omega
  have ht_eq : B + t = B + 2 * r ∨ B + t = B + 2 * r + 1 := by omega
  rw [CNF.mem_vars]
  refine ⟨[(B + 2 * r, true), (B + 2 * r + 1, true)], ?_, true, ?_⟩
  · simp only [List.mem_flatten, List.mem_map, List.mem_range]
    exact ⟨shiftedSatPair (B + 2 * r), ⟨r, hr, rfl⟩, by simp [shiftedSatPair]⟩
  · rcases ht_eq with h | h <;> rw [h] <;> simp

end Cslib.Complexity
