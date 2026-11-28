module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.Coding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import CslibFrontier.Logics.Propositional.CNF.Parity
import CslibFrontier.Logics.Propositional.Parity
import CslibFrontier.Logics.Propositional.Parity.DepthThree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Deterministic CNF Encodings of Boolean Functions and Parity

A conjunctive normal form formula `φ` over `n` input variables and `s` existential (auxiliary)
variables *encodes* a Boolean function `f : BitString n → Bool` if `f x = true` holds precisely
when there exists an auxiliary assignment `y : BitString s` satisfying `φ` on `(x, y)`.

This module develops the theory of non-deterministic CNF encodings and their tight equivalence
with depth-three alternating Boolean formulas and circuits (`Σ₃`, i.e., `OR ∘ AND ∘ OR`):

* **Definitions and expansion:** `Encodes`, auxiliary restriction `restrictAux`, `2 ^ s`-way
  expansion `expandAux`, `Sigma3Formula` (aligned with `Cslib.Circuits.Boolean.AltFormula`), and
  `Sigma3Circuit` (allowing shared bottom-layer clauses).
* **Bidirectional depth-3 conversions:** expanding a size-`m`, `s`-auxiliary CNF encoding yields a
  `Σ₃(2 ^ s, m · 2 ^ s)`-formula and a `Σ₃(2 ^ s, m)`-circuit; conversely, prefix-free binary
  subcube partitions convert any `Σ₃(t, r)`-formula (resp. circuit) with `1 ≤ t` into a CNF
  encoding with `⌈log₂ t⌉` auxiliary variables and at most `r` (resp. `r · t`) clauses.
* **Block-partition upper bounds for parity:** splitting `n` variables into `s + 1` blocks chained
  by `s` auxiliary variables gives a CNF encoding of parity with at most
  `4 (s + 1) 2 ^ (n / (s + 1))`
  clauses and clause width at most `3 + n / (s + 1)` (in particular, `≤ 4 n` clauses of width `≤ 3`
  with `n - 1` auxiliary variables).
* **Width and size-versus-auxiliary-variables lower bounds for parity:** applying the
  satisfiability coding lemma and critical-width double counting to the `2 ^ s`-way expansion of a
  CNF encoding of parity establishes the width lower bound `n ≤ k (s + 1)`, the trade-off
  `m ≥ (1 / 8) ((s + 1) / n) 2 ^ (n / (s + 1))` for `s ≤ n` (and for `s + 1 + 1 / n ≤ n log 2`),
  the unconditional trade-off `m ≥ (1 / (8 n)) 2 ^ (n / (s + 1))` for all `s`, and derived
  exponential depth-three lower bounds for parity.

## Main definitions

* `CslibFrontier.Logics.Propositional.Parity.Encodes`: non-deterministic CNF encoding relation.
* `CslibFrontier.Logics.Propositional.Parity.restrictAux`,
  `CslibFrontier.Logics.Propositional.Parity.expandAux`: restriction and expansion over auxiliary
  variables.
* `CslibFrontier.Logics.Propositional.Parity.Sigma3Formula`,
  `CslibFrontier.Logics.Propositional.Parity.Sigma3Circuit`: depth-3 formulas and circuits.

## Main results

* `CslibFrontier.Logics.Propositional.Parity.encoding_to_sigma3_formula`,
  `CslibFrontier.Logics.Propositional.Parity.encoding_to_sigma3_circuit`: expansion of CNF
  encodings into depth-3 formulas and circuits.
* `CslibFrontier.Logics.Propositional.Parity.sigma3_formula_to_encoding`,
  `CslibFrontier.Logics.Propositional.Parity.sigma3_circuit_to_encoding`: conversion of depth-3
  formulas and circuits into CNF encodings via prefix-free subcube partitions.
* `CslibFrontier.Logics.Propositional.Parity.exists_parity_cnf_encoding_blocks`,
  `CslibFrontier.Logics.Propositional.Parity.exists_parity_cnf_encoding_linear`: block-partition
  upper bounds for CNF encodings of parity.
* `CslibFrontier.Logics.Propositional.Parity.parity_encoding_width_mul_le`,
  `CslibFrontier.Logics.Propositional.Parity.parity_encoding_width_ge`: clause-width lower bound
  `k ≥ n / (s + 1)`.
* `CslibFrontier.Logics.Propositional.Parity.parity_encoding_size_param_lower`,
  `CslibFrontier.Logics.Propositional.Parity.parity_encoding_size_lower_of_le_log`,
  `CslibFrontier.Logics.Propositional.Parity.parity_encoding_size_lower_of_le`,
  `CslibFrontier.Logics.Propositional.Parity.parity_encoding_size_lower_unconditional`:
  size-versus-auxiliary-variables trade-off lower bounds for parity.
* `CslibFrontier.Logics.Propositional.Parity.sigma3_formula_parity_lower`,
  `CslibFrontier.Logics.Propositional.Parity.sigma3_circuit_parity_lower`: derived depth-3 parity
  lower bounds.
-/

public section

namespace CslibFrontier.Logics.Propositional.Parity

open Finset Cslib Cslib.Logic.PL

/-! ### Non-deterministic CNF encodings -/

/-- A CNF formula `φ` over `n` input variables `Fin n` and `s` auxiliary variables `Fin s` encodes
a Boolean function `f : BooleanFunction n` if for every `x : BitString n`, `f x = true` iff there
exists `y : BitString s` satisfying `φ` at `Sum.elim x y`. -/
def Encodes {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, φ.eval (Sum.elim x y) = true

/-- Semantic characterization of `Encodes`. -/
theorem encodes_iff {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n} :
    Encodes φ f ↔
      ∀ x : BitString n, f x = true ↔ ∃ y : BitString s, φ.eval (Sum.elim x y) = true :=
  Iff.rfl

/-- If `φ` encodes `f` and `f x = true`, there exists an auxiliary assignment satisfying `φ`. -/
theorem Encodes.exists_aux {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) {x : BitString n} (hx : f x = true) :
    ∃ y : BitString s, φ.eval (Sum.elim x y) = true :=
  (h x).1 hx

/-- If `φ` encodes `f` and `φ.eval (Sum.elim x y) = true`, then `f x = true`. -/
theorem Encodes.eval_true {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) {x : BitString n} {y : BitString s}
    (hφ : φ.eval (Sum.elim x y) = true) : f x = true :=
  (h x).2 ⟨y, hφ⟩

/-- If `φ` encodes `f` and `f x = false`, then every auxiliary assignment falsifies `φ`. -/
theorem Encodes.eval_false {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) {x : BitString n} (hx : f x = false) (y : BitString s) :
    φ.eval (Sum.elim x y) = false := by
  by_contra hne
  have ht : φ.eval (Sum.elim x y) = true := Bool.eq_true_of_not_eq_false hne
  exact Bool.false_ne_true (hx.symm.trans (h.eval_true ht))

/-- If `f` takes the value `false` on some input, any CNF encoding `f` has at least one clause. -/
theorem Encodes.one_le_length_of_exists_false {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    {f : BooleanFunction n} (h : Encodes φ f) (hfalse : ∃ x, f x = false) :
    1 ≤ φ.length := by
  obtain ⟨x, hx⟩ := hfalse
  by_contra hlt
  have hnil : φ = [] := List.eq_nil_of_length_eq_zero (by omega)
  have ht : φ.eval (Sum.elim x (fun _ => false)) = true := by rw [hnil, CNF.eval_nil]
  exact Bool.false_ne_true (hx.symm.trans (h.eval_true ht))

/-- If `f` is non-constant, any `k`-CNF encoding `f` must have `1 ≤ k`. -/
theorem Encodes.one_le_width_of_nonconst {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    {f : BooleanFunction n} (h : Encodes φ f) (hk : ∀ c ∈ φ, c.length ≤ k)
    (htrue : ∃ x, f x = true) (hfalse : ∃ x, f x = false) : 1 ≤ k := by
  by_contra hk0
  have hk_eq : k = 0 := by omega
  subst hk_eq
  obtain ⟨x₁, hx₁⟩ := htrue
  obtain ⟨y₁, hy₁⟩ := h.exists_aux hx₁
  have hlen : 1 ≤ φ.length := h.one_le_length_of_exists_false hfalse
  obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos (by omega : 0 < φ.length)
  have hcnil : c = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (hk c hc))
  have hct : c.eval (Sum.elim x₁ y₁) = true := (CNF.eval_eq_true_iff _ φ).1 hy₁ c hc
  rw [hcnil, Clause.eval_nil] at hct
  exact Bool.false_ne_true hct

/-! ### Restricting and expanding auxiliary variables -/

/-- Check whether a clause `c` over `Fin n ⊕ Fin s` is already satisfied by an auxiliary
assignment `y : BitString s`. -/
def clauseSatByAux {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) (y : BitString s) : Bool :=
  c.any fun l =>
    match l.1 with
    | Sum.inl _ => false
    | Sum.inr j => y j == l.2

/-- Remove all auxiliary-variable literals from a clause `c` over `Fin n ⊕ Fin s`. -/
def clauseStripAux {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) : Clause (Fin n) :=
  c.filterMap fun l =>
    match l.1 with
    | Sum.inl i => some (i, l.2)
    | Sum.inr _ => none

/-- `clauseSatByAux c y = true` iff some auxiliary literal of `c` holds under `y`. -/
theorem clauseSatByAux_eq_true_iff {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) (y : BitString s) :
    clauseSatByAux c y = true ↔ ∃ j b, (Sum.inr j, b) ∈ c ∧ y j = b := by
  simp only [clauseSatByAux, List.any_eq_true]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hsat⟩
    cases v with
    | inl i => simp at hsat
    | inr j => exact ⟨j, b, hmem, beq_iff_eq.1 hsat⟩
  · rintro ⟨j, b, hmem, hy⟩
    exact ⟨(Sum.inr j, b), hmem, beq_iff_eq.2 hy⟩

/-- Membership in `clauseStripAux c`. -/
theorem mem_clauseStripAux {n s : ℕ} {c : Clause (Fin n ⊕ Fin s)} {l : Literal (Fin n)} :
    l ∈ clauseStripAux c ↔ (Sum.inl l.1, l.2) ∈ c := by
  obtain ⟨i, b⟩ := l
  simp only [clauseStripAux, List.mem_filterMap]
  constructor
  · rintro ⟨⟨v, b'⟩, hmem, hsome⟩
    cases v with
    | inl i' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      exact hmem
    | inr j => simp at hsome
  · intro hmem
    exact ⟨(Sum.inl i, b), hmem, rfl⟩

/-- Stripping auxiliary literals does not increase clause length. -/
theorem length_clauseStripAux_le {n s : ℕ} (c : Clause (Fin n ⊕ Fin s)) :
    (clauseStripAux c).length ≤ c.length :=
  List.length_filterMap_le _ _

/-- Evaluation of a clause over `Fin n ⊕ Fin s` decomposes into auxiliary satisfaction and the
stripped deterministic clause. -/
theorem clause_eval_sum_elim_iff {n s : ℕ} (c : Clause (Fin n ⊕ Fin s))
    (x : BitString n) (y : BitString s) :
    c.eval (Sum.elim x y) = true ↔
      clauseSatByAux c y = true ∨ (clauseStripAux c).eval x = true := by
  rw [Clause.eval_eq_true_iff, clauseSatByAux_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨⟨v, b⟩, hmem, hev⟩
    cases v with
    | inl i => exact Or.inr ⟨(i, b), mem_clauseStripAux.2 hmem, hev⟩
    | inr j => exact Or.inl ⟨j, b, hmem, hev⟩
  · rintro (⟨j, b, hmem, hy⟩ | ⟨⟨i, b⟩, hmem, hx⟩)
    · exact ⟨(Sum.inr j, b), hmem, hy⟩
    · exact ⟨(Sum.inl i, b), mem_clauseStripAux.1 hmem, hx⟩

/-- Restrict a CNF `φ` over `Fin n ⊕ Fin s` by fixing auxiliary variables to `y : BitString s`:
drop clauses already satisfied by `y`, and strip auxiliary literals from the remaining clauses. -/
def restrictAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (y : BitString s) : CNF (Fin n) :=
  (φ.filter fun c => !clauseSatByAux c y).map clauseStripAux

/-- Evaluating `restrictAux φ y` at `x` agrees with evaluating `φ` at `Sum.elim x y`. -/
theorem eval_restrictAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s))
    (x : BitString n) (y : BitString s) :
    (restrictAux φ y).eval x = φ.eval (Sum.elim x y) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [restrictAux, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · intro h c hc
    rw [clause_eval_sum_elim_iff]
    by_cases hsat : clauseSatByAux c y = true
    · exact Or.inl hsat
    · exact Or.inr (h (clauseStripAux c) ⟨c, ⟨hc, Bool.eq_false_iff.2 hsat⟩, rfl⟩)
  · rintro h c' ⟨c, ⟨hc, hunsat⟩, rfl⟩
    rcases (clause_eval_sum_elim_iff c x y).1 (h c hc) with hsat | hstrip
    · exact absurd (hunsat.symm.trans hsat) Bool.false_ne_true
    · exact hstrip

/-- Restricting auxiliary variables does not increase the number of clauses. -/
theorem length_restrictAux_le {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (y : BitString s) :
    (restrictAux φ y).length ≤ φ.length := by
  rw [restrictAux, List.length_map]
  exact List.length_filter_le _ _

/-- Every clause of `restrictAux φ y` has the form `clauseStripAux c` for some `c ∈ φ`. -/
theorem exists_stripAux_of_mem_restrictAux {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {y : BitString s}
    {c' : Clause (Fin n)} (hc' : c' ∈ restrictAux φ y) :
    ∃ c ∈ φ, c' = clauseStripAux c := by
  simp only [restrictAux, List.mem_map, List.mem_filter] at hc'
  obtain ⟨c, ⟨hc, -⟩, rfl⟩ := hc'
  exact ⟨c, hc, rfl⟩

/-- Restricting auxiliary variables preserves clause width bounds. -/
theorem width_restrictAux_le {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hk : ∀ c ∈ φ, c.length ≤ k) (y : BitString s) :
    ∀ c ∈ restrictAux φ y, c.length ≤ k := by
  intro c' hc'
  obtain ⟨c, hc, rfl⟩ := exists_stripAux_of_mem_restrictAux hc'
  exact (length_clauseStripAux_le c).trans (hk c hc)

/-! ### Depth-3 formulas and circuits (`Σ₃`) -/

/-- A `Σ₃`-formula (`OR ∘ AND ∘ OR`, without gate sharing) over `n` variables, definitionally
matching `Cslib.Circuits.Boolean.AltFormula n 3`. -/
abbrev Sigma3Formula (n : ℕ) : Type := List (CNF (Fin n))

namespace Sigma3Formula

/-- Evaluate a `Σ₃`-formula as the disjunction of its CNFs. -/
def eval {n : ℕ} (F : Sigma3Formula n) (x : BitString n) : Bool :=
  F.any fun φ => φ.eval x

/-- Number of AND gates on the second layer of a `Σ₃`-formula. -/
def andCount {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  F.length

/-- Number of OR gates on the third layer of a `Σ₃`-formula (without sharing). -/
def orCount {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  (F.map List.length).sum

/-- Size of a `Σ₃`-formula: total number of middle AND and bottom OR gates. -/
def size {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  F.andCount + F.orCount

/-- `andCount` equals the number of CNFs in the formula. -/
theorem andCount_eq_length {n : ℕ} (F : Sigma3Formula n) : F.andCount = F.length := by rfl

/-- `orCount` equals the sum of clause counts across the CNFs in the formula. -/
theorem orCount_eq_sum {n : ℕ} (F : Sigma3Formula n) : F.orCount = (F.map List.length).sum := by rfl

/-- `size` equals `andCount + orCount`. -/
theorem size_eq_add {n : ℕ} (F : Sigma3Formula n) : F.size = F.andCount + F.orCount := by rfl

/-- Semantic characterization of `Sigma3Formula.eval`. -/
theorem eval_eq_true_iff {n : ℕ} (F : Sigma3Formula n) (x : BitString n) :
    F.eval x = true ↔ ∃ φ ∈ F, φ.eval x = true :=
  List.any_eq_true

/-- Agreement with `Cslib.Circuits.Boolean.AltFormula.eval .or`. -/
theorem eval_eq_altFormula_eval {n : ℕ} (F : Sigma3Formula n) (x : BitString n) :
    F.eval x = Cslib.Circuits.Boolean.AltFormula.eval (d := 3) .or F x := by
  rfl

/-- Agreement with `Cslib.Circuits.Boolean.AltFormula.size` (which also counts the output gate). -/
theorem size_add_one_eq_altFormula_size {n : ℕ} (F : Sigma3Formula n) :
    F.size + 1 = Cslib.Circuits.Boolean.AltFormula.size (d := 3) F := by
  have hcl (c : Clause (Fin n)) :
      Cslib.Circuits.Boolean.AltFormula.size (d := 1) c = 1 := by
    have h0 : (c.map (Cslib.Circuits.Boolean.AltFormula.size (d := 0))).sum = 0 :=
      List.sum_eq_zero fun k hk => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 hk
        rfl
    change 1 + (c.map (Cslib.Circuits.Boolean.AltFormula.size (d := 0))).sum = 1
    rw [h0]
  have hcnf (φ : CNF (Fin n)) :
      Cslib.Circuits.Boolean.AltFormula.size (d := 2) φ = 1 + φ.length := by
    change 1 + (φ.map (Cslib.Circuits.Boolean.AltFormula.size (d := 1))).sum = 1 + φ.length
    have h1 : φ.map (Cslib.Circuits.Boolean.AltFormula.size (d := 1)) =
        List.replicate φ.length 1 := by
      induction φ with
      | nil => rfl
      | cons c φ ih => simp [hcl c, ih, List.replicate_succ]
    rw [h1, List.sum_replicate, smul_eq_mul, mul_one]
  have hsum : (F.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum =
      F.length + (F.map List.length).sum := by
    induction F with
    | nil => rfl
    | cons φ F ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hcnf φ, ih]
      omega
  change F.andCount + F.orCount + 1 =
    1 + (F.map (Cslib.Circuits.Boolean.AltFormula.size (d := 2))).sum
  rw [hsum, andCount, orCount]
  omega

/-- Number of distinct bottom-layer clauses (as sets of literals) across a `Σ₃`-formula. -/
def distinctClauseCount {n : ℕ} (F : Sigma3Formula n) : ℕ :=
  #(F.flatten.map List.toFinset).toFinset

/-- `distinctClauseCount` equals the cardinality of the deduplicated clause set. -/
theorem distinctClauseCount_eq_card {n : ℕ} (F : Sigma3Formula n) :
    F.distinctClauseCount = #(F.flatten.map List.toFinset).toFinset := by rfl

/-- The number of distinct bottom clauses is at most `orCount`. -/
theorem distinctClauseCount_le_orCount {n : ℕ} (F : Sigma3Formula n) :
    F.distinctClauseCount ≤ F.orCount := by
  calc F.distinctClauseCount
      ≤ (F.flatten.map List.toFinset).length := List.toFinset_card_le _
    _ = F.flatten.length := List.length_map _
    _ = F.orCount := List.length_flatten

end Sigma3Formula

/-- A `Σ₃`-circuit (`OR ∘ AND ∘ OR` allowing shared bottom-layer clauses) over `n` variables:
`numClauses` bottom-layer OR gates of literals, `numAnds` middle-layer AND gates each selecting a
subset of bottom OR gates, and one implicit top output OR gate. -/
structure Sigma3Circuit (n : ℕ) where
  /-- Number of bottom-layer OR gates (clauses). -/
  numClauses : ℕ
  /-- The bottom-layer OR gates (clauses). -/
  clauses : Fin numClauses → Clause (Fin n)
  /-- Number of middle-layer AND gates. -/
  numAnds : ℕ
  /-- For each middle-layer AND gate, the set of bottom clauses feeding into it. -/
  andGates : Fin numAnds → Finset (Fin numClauses)

namespace Sigma3Circuit

/-- Evaluate a `Σ₃`-circuit on `x : BitString n`. -/
def eval {n : ℕ} (C : Sigma3Circuit n) (x : BitString n) : Bool :=
  decide (∃ j : Fin C.numAnds, ∀ i ∈ C.andGates j, (C.clauses i).eval x = true)

/-- Size of a `Σ₃`-circuit: total number of middle AND and bottom OR gates. -/
def size {n : ℕ} (C : Sigma3Circuit n) : ℕ :=
  C.numAnds + C.numClauses

/-- `Sigma3Circuit.size` equals `numAnds + numClauses`. -/
theorem size_eq_add {n : ℕ} (C : Sigma3Circuit n) : C.size = C.numAnds + C.numClauses := by rfl

/-- Semantic characterization of `Sigma3Circuit.eval`. -/
theorem eval_eq_true_iff {n : ℕ} (C : Sigma3Circuit n) (x : BitString n) :
    C.eval x = true ↔ ∃ j : Fin C.numAnds, ∀ i ∈ C.andGates j, (C.clauses i).eval x = true := by
  simp [eval]

/-- Expand a `Σ₃`-circuit into a `Σ₃`-formula by duplicating shared clauses across AND gates. -/
noncomputable def toFormula {n : ℕ} (C : Sigma3Circuit n) : Sigma3Formula n :=
  (List.finRange C.numAnds).map fun j => (C.andGates j).toList.map C.clauses

/-- `toFormula` computes the same Boolean function as `C`. -/
theorem eval_toFormula {n : ℕ} (C : Sigma3Circuit n) (x : BitString n) :
    C.toFormula.eval x = C.eval x := by
  rw [Bool.eq_iff_iff, Sigma3Formula.eval_eq_true_iff, eval_eq_true_iff]
  simp only [toFormula, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨φ, ⟨j, rfl⟩, hφ⟩
    refine ⟨j, fun i hi => ?_⟩
    exact (CNF.eval_eq_true_iff x _).1 hφ (C.clauses i) (List.mem_map.2 ⟨i, mem_toList.2 hi, rfl⟩)
  · rintro ⟨j, hj⟩
    refine ⟨(C.andGates j).toList.map C.clauses, ⟨j, rfl⟩, ?_⟩
    rw [CNF.eval_map_eq_true_iff]
    intro i hi
    exact hj i (mem_toList.1 hi)

/-- `toFormula` preserves the number of middle-layer AND gates. -/
theorem andCount_toFormula {n : ℕ} (C : Sigma3Circuit n) :
    C.toFormula.andCount = C.numAnds := by
  simp [Sigma3Formula.andCount, toFormula]

/-- Helper: if every element of `l` maps to at most `B`, then `(l.map f).sum ≤ l.length * B`. -/
private theorem list_sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [Nat.succ_mul]
    omega

/-- `toFormula` has at most `C.numAnds * C.numClauses` bottom OR gates. -/
theorem orCount_toFormula_le {n : ℕ} (C : Sigma3Circuit n) :
    C.toFormula.orCount ≤ C.numAnds * C.numClauses := by
  have hle : ∀ j : Fin C.numAnds, ((C.andGates j).toList.map C.clauses).length ≤ C.numClauses := by
    intro j
    rw [List.length_map, length_toList]
    exact (card_le_univ _).trans_eq (Fintype.card_fin C.numClauses)
  rw [Sigma3Formula.orCount, toFormula, List.map_map]
  have hbound := list_sum_map_le_mul (List.finRange C.numAnds)
    (List.length ∘ fun j => (C.andGates j).toList.map C.clauses) C.numClauses (fun j _ => hle j)
  simpa only [List.length_finRange] using hbound

/-- Every distinct clause in `C.toFormula` comes from one of `C.clauses`. -/
theorem distinctClauseCount_toFormula_le {n : ℕ} (C : Sigma3Circuit n) :
    C.toFormula.distinctClauseCount ≤ C.numClauses := by
  have hsub : (C.toFormula.flatten.map List.toFinset).toFinset ⊆
      (univ : Finset (Fin C.numClauses)).image fun i => (C.clauses i).toFinset := by
    intro S hS
    simp only [List.mem_toFinset, List.mem_map, List.mem_flatten, toFormula] at hS
    obtain ⟨c, ⟨φ, ⟨j, -, rfl⟩, hc⟩, rfl⟩ := hS
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact mem_image.2 ⟨i, mem_univ i, rfl⟩
  exact (card_le_card hsub).trans ((card_image_le).trans_eq (Fintype.card_fin C.numClauses))

end Sigma3Circuit

/-! ### Expansion of a CNF encoding -/

/-- Expand a CNF encoding `φ` over `Fin n ⊕ Fin s` into a `Σ₃`-formula with `2 ^ s` CNFs by
enumerating all assignments to the `s` auxiliary variables. -/
noncomputable def expandAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) : Sigma3Formula n :=
  (univ : Finset (BitString s)).toList.map (restrictAux φ)

/-- `expandAux φ` has exactly `2 ^ s` middle-layer AND gates. -/
theorem andCount_expandAux {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) :
    (expandAux φ).andCount = 2 ^ s := by
  rw [Sigma3Formula.andCount, expandAux, List.length_map, length_toList, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Every CNF in `expandAux φ` equals `restrictAux φ y` for some auxiliary assignment `y`. -/
theorem exists_restrictAux_of_mem_expandAux {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    {ψ : CNF (Fin n)} (hψ : ψ ∈ expandAux φ) :
    ∃ y : BitString s, ψ = restrictAux φ y := by
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hψ
  exact ⟨y, rfl⟩

/-- `expandAux φ` has at most `φ.length * 2 ^ s` bottom-layer OR gates. -/
theorem orCount_expandAux_le {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) :
    (expandAux φ).orCount ≤ φ.length * 2 ^ s := by
  rw [Sigma3Formula.orCount, expandAux, List.map_map]
  have hbound := Sigma3Circuit.list_sum_map_le_mul (univ : Finset (BitString s)).toList
    (List.length ∘ restrictAux φ) φ.length (fun y _ => length_restrictAux_le φ y)
  have hlen : (univ : Finset (BitString s)).toList.length = 2 ^ s := by
    rw [length_toList, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hlen, Nat.mul_comm] at hbound
  exact hbound

/-- `expandAux φ` evaluates to `true` at `x` iff `φ` is satisfied for some auxiliary assignment. -/
theorem eval_expandAux_eq_true_iff {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) (x : BitString n) :
    (expandAux φ).eval x = true ↔ ∃ y : BitString s, φ.eval (Sum.elim x y) = true := by
  simp [expandAux, Sigma3Formula.eval_eq_true_iff, eval_restrictAux]

/-- If `φ` encodes `f`, then `expandAux φ` computes `f`. -/
theorem eval_expandAux_of_encodes {n s : ℕ} {φ : CNF (Fin n ⊕ Fin s)} {f : BooleanFunction n}
    (h : Encodes φ f) (x : BitString n) : (expandAux φ).eval x = f x := by
  rw [Bool.eq_iff_iff, eval_expandAux_eq_true_iff, ← h x]

/-- The number of distinct clauses across `expandAux φ` is at most `φ.length`. -/
theorem distinctClauseCount_expandAux_le {n s : ℕ} (φ : CNF (Fin n ⊕ Fin s)) :
    (expandAux φ).distinctClauseCount ≤ φ.length := by
  have hsub : ((expandAux φ).flatten.map List.toFinset).toFinset ⊆
      (φ.map fun c => (clauseStripAux c).toFinset).toFinset := by
    intro S hS
    simp only [List.mem_toFinset, List.mem_map, List.mem_flatten, expandAux] at hS ⊢
    obtain ⟨c', ⟨ψ, ⟨y, -, rfl⟩, hc'⟩, rfl⟩ := hS
    obtain ⟨c, hc, rfl⟩ := exists_stripAux_of_mem_restrictAux hc'
    exact ⟨c, hc, rfl⟩
  calc (expandAux φ).distinctClauseCount
      ≤ #(φ.map fun c => (clauseStripAux c).toFinset).toFinset := card_le_card hsub
    _ ≤ (φ.map fun c => (clauseStripAux c).toFinset).length := List.toFinset_card_le _
    _ = φ.length := List.length_map _

/-! ### Bidirectional conversions between CNF encodings and depth-3 formulas/circuits -/

/-- A CNF encoding of size `m` with `s` auxiliary variables yields a `Σ₃`-formula with at most
`2 ^ s` AND gates and at most `m * 2 ^ s` bottom OR gates computing the same function. -/
theorem encoding_to_sigma3_formula {n s m : ℕ} {f : BooleanFunction n}
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ f) (hm : φ.length ≤ m) :
    ∃ F : Sigma3Formula n,
      (∀ x, F.eval x = f x) ∧ F.andCount ≤ 2 ^ s ∧ F.orCount ≤ m * 2 ^ s := by
  refine ⟨expandAux φ, eval_expandAux_of_encodes hEnc, (andCount_expandAux φ).le, ?_⟩
  exact (orCount_expandAux_le φ).trans (Nat.mul_le_mul_right _ hm)

/-- A CNF encoding of size `m` with `s` auxiliary variables yields a `Σ₃`-circuit with at most
`2 ^ s` AND gates and at most `m` shared bottom OR gates computing the same function. -/
theorem encoding_to_sigma3_circuit {n s m : ℕ} {f : BooleanFunction n}
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ f) (hm : φ.length ≤ m) :
    ∃ C : Sigma3Circuit n,
      (∀ x, C.eval x = f x) ∧ C.numAnds ≤ 2 ^ s ∧ C.numClauses ≤ m := by
  let ys : List (BitString s) := (univ : Finset (BitString s)).toList
  have hys_len : ys.length = 2 ^ s := by
    dsimp only [ys]
    rw [length_toList, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let C : Sigma3Circuit n := {
    numClauses := φ.length
    clauses := fun k => clauseStripAux (φ.get k)
    numAnds := ys.length
    andGates := fun j => univ.filter fun k : Fin φ.length => !clauseSatByAux (φ.get k) (ys.get j)
  }
  refine ⟨C, fun x => ?_, by simp [C, hys_len], hm⟩
  rw [Bool.eq_iff_iff, Sigma3Circuit.eval_eq_true_iff, encodes_iff.1 hEnc x]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨ys.get j, (CNF.eval_eq_true_iff _ φ).2 fun c hc => ?_⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem hc
    rw [clause_eval_sum_elim_iff]
    by_cases hsat : clauseSatByAux (φ.get k) (ys.get j) = true
    · exact Or.inl hsat
    · refine Or.inr (hj k (mem_filter.2 ⟨mem_univ k, ?_⟩))
      simp only [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 hsat
  · rintro ⟨y, hy⟩
    have hy_mem : y ∈ ys := mem_toList.2 (mem_univ y)
    obtain ⟨j, hj_eq⟩ := List.get_of_mem hy_mem
    refine ⟨j, fun k hk => ?_⟩
    have hunsat : clauseSatByAux (φ.get k) (ys.get j) = false := by
      have := (mem_filter.1 hk).2
      simpa using this
    have hsat := (CNF.eval_eq_true_iff _ φ).1 hy (φ.get k) (List.get_mem φ k)
    rw [← hj_eq, clause_eval_sum_elim_iff] at hsat
    rcases hsat with hs | hstrip
    · exact absurd (hunsat.symm.trans hs) Bool.false_ne_true
    · exact hstrip

/-- Prefix-free subcube partition of `{0, 1} ^ s` into `t` subcubes (`1 ≤ t ≤ 2 ^ s`): each
`i : Fin t` receives a clause `subcubeLits s t ht hts i : Clause (Fin s)` falsified by a unique
index `i` for every `y : BitString s`. -/
private def subcubeLits :
    (s t : ℕ) → (1 ≤ t) → (t ≤ 2 ^ s) → Fin t → Clause (Fin s)
  | 0, _, _, _, _ => []
  | s + 1, t, ht, hts, i =>
    if h1 : t = 1 then
      []
    else
      let t₀ := t / 2
      let t₁ := t - t / 2
      have ht₀_ge : 1 ≤ t₀ := by omega
      have ht₁_ge : 1 ≤ t₁ := by omega
      have ht₀_le : t₀ ≤ 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      have ht₁_le : t₁ ≤ 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      if hi : i.val < t₀ then
        (Fin.last s, true) ::
          (subcubeLits s t₀ ht₀_ge ht₀_le ⟨i.val, hi⟩).relabel Fin.castSucc
      else
        (Fin.last s, false) ::
          (subcubeLits s t₁ ht₁_ge ht₁_le ⟨i.val - t₀, by omega⟩).relabel Fin.castSucc

/-- Every assignment `y : BitString s` falsifies `subcubeLits s t ht hts i` for a unique `i`. -/
private theorem existsUnique_subcubeLits_eval_false :
    ∀ (s t : ℕ) (ht : 1 ≤ t) (hts : t ≤ 2 ^ s) (y : BitString s),
      ∃! i : Fin t, (subcubeLits s t ht hts i).eval y = false
  | 0, t, ht, hts, y => by
    have ht1 : t = 1 := by simp at hts; omega
    subst ht1
    refine ⟨0, rfl, fun i _ => Fin.eq_zero i⟩
  | s + 1, t, ht, hts, y => by
    by_cases h1 : t = 1
    · subst h1
      refine ⟨0, by simp [subcubeLits, Clause.eval_nil], fun i _ => Fin.eq_zero i⟩
    · have ht₀_ge : 1 ≤ t / 2 := by omega
      have ht₁_ge : 1 ≤ t - t / 2 := by omega
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      have ht₀_le : t / 2 ≤ 2 ^ s := by omega
      have ht₁_le : t - t / 2 ≤ 2 ^ s := by omega
      cases hlast : y (Fin.last s) with
      | false =>
        obtain ⟨i₀, hi₀, huniq⟩ :=
          existsUnique_subcubeLits_eval_false s (t / 2) ht₀_ge ht₀_le (y ∘ Fin.castSucc)
        refine ⟨⟨i₀.val, by omega⟩, ?_, ?_⟩
        · have hi₀lt : i₀.val < t / 2 := i₀.isLt
          have hfin : (⟨i₀.val, hi₀lt⟩ : Fin (t / 2)) = i₀ := Fin.eta i₀ hi₀lt
          unfold subcubeLits
          simp only [h1, ↓reduceDIte, hi₀lt, hfin, Clause.eval_cons, Literal.eval_mk,
            hlast, Clause.eval_relabel, hi₀]
          rfl
        · intro j hj
          by_cases hjlt : j.val < t / 2
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk,
              hlast, Clause.eval_relabel] at hj
            have hsub : (subcubeLits s (t / 2) ht₀_ge ht₀_le ⟨j.val, hjlt⟩).eval
                (y ∘ Fin.castSucc) = false := by
              simpa using hj
            have heq : (⟨j.val, hjlt⟩ : Fin (t / 2)) = i₀ := huniq ⟨j.val, hjlt⟩ hsub
            exact Fin.ext (show j.val = i₀.val from congrArg Fin.val heq)
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk, hlast] at hj
            simp at hj
      | true =>
        obtain ⟨i₁, hi₁, huniq⟩ :=
          existsUnique_subcubeLits_eval_false s (t - t / 2) ht₁_ge ht₁_le (y ∘ Fin.castSucc)
        refine ⟨⟨t / 2 + i₁.val, by omega⟩, ?_, ?_⟩
        · have hnotlt : ¬ (t / 2 + i₁.val < t / 2) := by omega
          have hsub_eq : (⟨t / 2 + i₁.val - t / 2, by omega⟩ : Fin (t - t / 2)) = i₁ :=
            Fin.ext (by dsimp; omega)
          unfold subcubeLits
          simp only [h1, ↓reduceDIte, hnotlt, hsub_eq, Clause.eval_cons, Literal.eval_mk,
            hlast, Clause.eval_relabel, hi₁]
          rfl
        · intro j hj
          by_cases hjlt : j.val < t / 2
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk, hlast] at hj
            simp at hj
          · unfold subcubeLits at hj
            simp only [h1, ↓reduceDIte, hjlt, Clause.eval_cons, Literal.eval_mk,
              hlast, Clause.eval_relabel] at hj
            have hsub : (subcubeLits s (t - t / 2) ht₁_ge ht₁_le ⟨j.val - t / 2, by omega⟩).eval
                (y ∘ Fin.castSucc) = false := by
              simpa using hj
            have heq := huniq ⟨j.val - t / 2, by omega⟩ hsub
            have hval : j.val - t / 2 = i₁.val := congrArg Fin.val heq
            exact Fin.ext (by dsimp; omega)

/-- Every index `i : Fin t` has an assignment `y : BitString s` falsifying `subcubeLits`. -/
private theorem exists_subcubeLits_eval_false :
    ∀ (s t : ℕ) (ht : 1 ≤ t) (hts : t ≤ 2 ^ s) (i : Fin t),
      ∃ y : BitString s, (subcubeLits s t ht hts i).eval y = false
  | 0, _, _, _, _ => ⟨fun k => k.elim0, rfl⟩
  | s + 1, t, ht, hts, i => by
    by_cases h1 : t = 1
    · subst h1
      exact ⟨fun _ => false, by simp [subcubeLits, Clause.eval_nil]⟩
    · have ht₀_ge : 1 ≤ t / 2 := by omega
      have ht₁_ge : 1 ≤ t - t / 2 := by omega
      have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      have ht₀_le : t / 2 ≤ 2 ^ s := by omega
      have ht₁_le : t - t / 2 ≤ 2 ^ s := by omega
      by_cases hi : i.val < t / 2
      · obtain ⟨y', hy'⟩ := exists_subcubeLits_eval_false s (t / 2) ht₀_ge ht₀_le ⟨i.val, hi⟩
        refine ⟨Fin.snoc y' false, ?_⟩
        have hcomp : Fin.snoc (α := fun _ => Bool) y' false ∘ Fin.castSucc = y' := by
          funext k; simp
        unfold subcubeLits
        simp only [h1, ↓reduceDIte, hi, Clause.eval_cons, Literal.eval_mk,
          Fin.snoc_last, Clause.eval_relabel, hcomp, hy']
        rfl
      · obtain ⟨y', hy'⟩ :=
          exists_subcubeLits_eval_false s (t - t / 2) ht₁_ge ht₁_le ⟨i.val - t / 2, by omega⟩
        refine ⟨Fin.snoc y' true, ?_⟩
        have hcomp : Fin.snoc (α := fun _ => Bool) y' true ∘ Fin.castSucc = y' := by
          funext k; simp
        unfold subcubeLits
        simp only [h1, ↓reduceDIte, hi, Clause.eval_cons, Literal.eval_mk,
          Fin.snoc_last, Clause.eval_relabel, hcomp, hy']
        rfl

/-- Converting a `Σ₃`-formula (with `1 ≤ F.andCount ≤ t` and `F.orCount ≤ r`) into a CNF encoding
with `Nat.clog 2 t` auxiliary variables and at most `r` clauses. -/
theorem sigma3_formula_to_encoding {n t r : ℕ} {f : BooleanFunction n}
    {F : Sigma3Formula n} (hF : ∀ x, F.eval x = f x)
    (hpos : 1 ≤ F.andCount) (ht : F.andCount ≤ t) (hr : F.orCount ≤ r) :
    ∃ φ : CNF (Fin n ⊕ Fin (Nat.clog 2 t)),
      Encodes φ f ∧ φ.length ≤ r := by
  set s := Nat.clog 2 t
  have hpos' : 1 ≤ F.length := by rwa [← F.andCount_eq_length]
  have hts : F.length ≤ 2 ^ s :=
    (F.andCount_eq_length.symm ▸ ht).trans (Nat.le_pow_clog (by omega : 1 < 2) t)
  let tag : Fin F.length → Clause (Fin s) := subcubeLits s F.length hpos' hts
  let φ : CNF (Fin n ⊕ Fin s) :=
    (List.finRange F.length).flatMap fun i =>
      (F.get i).map fun c => c.relabel Sum.inl ++ (tag i).relabel Sum.inr
  refine ⟨φ, ?_, ?_⟩
  · rw [encodes_iff]
    intro x
    rw [← hF x, Sigma3Formula.eval_eq_true_iff]
    constructor
    · rintro ⟨ψ, hψ, hψx⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem hψ
      obtain ⟨y, hy⟩ := exists_subcubeLits_eval_false s F.length hpos' hts i
      obtain ⟨i₀, hi₀, huniq⟩ := existsUnique_subcubeLits_eval_false s F.length hpos' hts y
      have hii₀ : i = i₀ := huniq i hy
      refine ⟨y, (CNF.eval_flatMap_eq_true_iff _ _ _).2 fun j _ => ?_⟩
      rw [CNF.eval_map_eq_true_iff]
      intro c hc
      rw [Clause.eval_eq_true_iff]
      by_cases hji : j = i
      · subst hji
        obtain ⟨l, hl, hlv⟩ :=
          (Clause.eval_eq_true_iff x c).1 ((CNF.eval_eq_true_iff x _).1 hψx c hc)
        exact ⟨(Sum.inl l.1, l.2), List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩), hlv⟩
      · have htrue : (tag j).eval y = true := by
          by_contra hne
          have hfj : (tag j).eval y = false := Bool.eq_false_iff.2 hne
          exact hji ((huniq j hfj).trans hii₀.symm)
        obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff y (tag j)).1 htrue
        exact ⟨(Sum.inr l.1, l.2), List.mem_append_right _ (List.mem_map.2 ⟨l, hl, rfl⟩), hlv⟩
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi, -⟩ := existsUnique_subcubeLits_eval_false s F.length hpos' hts y
      refine ⟨F.get i, List.get_mem F i, (CNF.eval_eq_true_iff x _).2 fun c hc => ?_⟩
      have hci := (CNF.eval_map_eq_true_iff _ _ _).1
        ((CNF.eval_flatMap_eq_true_iff _ _ _).1 hy i (List.mem_finRange i)) c hc
      obtain ⟨l, hl, hlv⟩ := (Clause.eval_eq_true_iff _ _).1 hci
      rcases List.mem_append.1 hl with hL | hR
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hL
        exact (Clause.eval_eq_true_iff x c).2 ⟨l', hl', hlv⟩
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hR
        have htrue : (tag i).eval y = true := (Clause.eval_eq_true_iff y (tag i)).2 ⟨l', hl', hlv⟩
        exact absurd (hi.symm.trans htrue) Bool.false_ne_true
  · have hlen : φ.length = F.orCount := by
      rw [F.orCount_eq_sum]
      simp only [φ, List.length_flatMap, List.length_map]
      have hmap : (List.finRange F.length).map (fun i => (F.get i).length) = F.map List.length := by
        rw [← List.ofFn_eq_map]
        change List.ofFn (List.length ∘ F.get) = F.map List.length
        rw [← List.map_ofFn, List.ofFn_get]
      rw [hmap]
    exact hlen.le.trans hr

/-- Converting a `Σ₃`-circuit (with `1 ≤ C.numAnds ≤ t` and `C.numClauses ≤ r`) into a CNF encoding
with `Nat.clog 2 t` auxiliary variables and at most `r * t` clauses. -/
theorem sigma3_circuit_to_encoding {n t r : ℕ} {f : BooleanFunction n}
    {C : Sigma3Circuit n} (hC : ∀ x, C.eval x = f x)
    (hpos : 1 ≤ C.numAnds) (ht : C.numAnds ≤ t) (hr : C.numClauses ≤ r) :
    ∃ φ : CNF (Fin n ⊕ Fin (Nat.clog 2 t)),
      Encodes φ f ∧ φ.length ≤ r * t := by
  have hF : ∀ x, C.toFormula.eval x = f x := fun x => (C.eval_toFormula x).trans (hC x)
  have hpos' : 1 ≤ C.toFormula.andCount := by rwa [C.andCount_toFormula]
  have ht' : C.toFormula.andCount ≤ t := by rwa [C.andCount_toFormula]
  have hr' : C.toFormula.orCount ≤ r * t := by
    calc C.toFormula.orCount ≤ C.numAnds * C.numClauses := C.orCount_toFormula_le
      _ ≤ t * r := Nat.mul_le_mul ht hr
      _ = r * t := Nat.mul_comm t r
  exact sigma3_formula_to_encoding hF hpos' ht' hr'

/-! ### Block-partition upper bounds for CNF encodings of parity -/

/-- Exact clause count of `CNF.parityOnEq B c` when `B` is nonempty: `2 ^ (#B - 1)`. -/
private theorem length_parityOnEq_eq {ι : Type*} [DecidableEq ι] {B : Finset ι}
    (hB : B.Nonempty) (c : Bool) : (CNF.parityOnEq B c).length = 2 ^ (#B - 1) := by
  rw [CNF.parityOnEq, List.length_map, length_toList]
  have heq : #{A ∈ B.powerset | parityOn B (fun i => decide (i ∈ A)) ≠ c} =
      #{x : {i // i ∈ B} → Bool | parityOn univ x = !c} := by
    refine Finset.card_bij (fun A _ => fun i : {i // i ∈ B} => decide (i.1 ∈ A))
      (fun A hA => ?_) (fun A₁ hA₁ A₂ hA₂ h => ?_) (fun x hx => ?_)
    · obtain ⟨hsub, hne⟩ := mem_filter.1 hA
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hpar : parityOn (univ : Finset {i // i ∈ B}) (fun i => decide (i.1 ∈ A)) =
          parityOn B (fun i => decide (i ∈ A)) := by
        rw [parityOn_eq_sum, parityOn_eq_sum]
        exact Finset.sum_coe_sort B (fun i => decide (i ∈ A))
      rw [hpar]
      cases hval : parityOn B (fun i => decide (i ∈ A)) <;> cases c <;> simp_all
    · ext i
      by_cases hi : i ∈ B
      · have h' := congrFun h ⟨i, hi⟩
        simpa using h'
      · have h1 : i ∉ A₁ := fun hmem => hi (mem_powerset.1 (mem_filter.1 hA₁).1 hmem)
        have h2 : i ∉ A₂ := fun hmem => hi (mem_powerset.1 (mem_filter.1 hA₂).1 hmem)
        simp [h1, h2]
    · refine ⟨B.filter (fun i => if hi : i ∈ B then x ⟨i, hi⟩ = true else false), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
        have hpar : parityOn B (fun i =>
            decide (i ∈ B.filter fun i => if hi : i ∈ B then x ⟨i, hi⟩ = true else false)) =
            parityOn (univ : Finset {i // i ∈ B}) x := by
          rw [parityOn_eq_sum, parityOn_eq_sum, ← Finset.sum_coe_sort B]
          refine sum_congr rfl fun i _ => ?_
          simp [i.2]
        rw [hpar, (mem_filter.1 hx).2]
        cases c <;> simp
      · funext ⟨i, hi⟩
        simp [hi]
  rw [heq]
  have huniv : (univ : Finset {i // i ∈ B}).Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨⟨b, hb⟩, mem_univ _⟩
  rw [card_filter_parityOn_eq huniv (!c), Fintype.card_coe]

/-- Block-partition CNF encoding of parity: for every `n ≥ 1` and `s : ℕ`, there exists a CNF
encoding of `parity n` with `s` auxiliary variables, at most
`(s + 1) * 2 ^ (⌈n / (s + 1)⌉ + 1) ≤ 4 (s + 1) 2 ^ (n / (s + 1))` clauses, and maximum clause width
at most `2 + ⌈n / (s + 1)⌉ ≤ 3 + n / (s + 1)`. -/
theorem exists_parity_cnf_encoding_blocks {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    ∃ φ : CNF (Fin n ⊕ Fin s),
      Encodes φ (parity n) ∧
      φ.length ≤ (s + 1) * 2 ^ ((n + s) / (s + 1) + 1) ∧
      (φ.length : ℝ) ≤ 4 * (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ∧
      (∀ c ∈ φ, c.length ≤ 2 + (n + s) / (s + 1)) ∧
      (∀ c ∈ φ, (c.length : ℝ) ≤ 3 + (n : ℝ) / (s + 1 : ℝ)) := by
  set q := (n + s) / (s + 1)
  have hs1 : 0 < s + 1 := Nat.succ_pos s
  let X : Fin (s + 1) → Finset (Fin n) := fun j => univ.filter fun i => i.val % (s + 1) = j.val
  have hXcard (j : Fin (s + 1)) : #(X j) ≤ q := by
    have hinj : Set.InjOn (fun i : Fin n => (⟨i.val / (s + 1), by
        have hlt : i.val < n := i.isLt
        have hsub : i.val ≤ n - 1 := by omega
        have hdiv : i.val / (s + 1) ≤ (n - 1) / (s + 1) := Nat.div_le_div_right hsub
        have hadd : (n - 1) + (s + 1) = n + s := by omega
        rw [show q = (n + s) / (s + 1) from rfl, ← hadd, Nat.add_div_right _ hs1]
        omega⟩ : Fin q)) (X j) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have hdiv : i₁.val / (s + 1) = i₂.val / (s + 1) := Fin.mk.inj heq
      have hmod₁ : i₁.val % (s + 1) = j.val := (mem_filter.1 hi₁).2
      have hmod₂ : i₂.val % (s + 1) = j.val := (mem_filter.1 hi₂).2
      exact Fin.ext (by
        rw [← Nat.div_add_mod i₁.val (s + 1), ← Nat.div_add_mod i₂.val (s + 1),
          hdiv, hmod₁, hmod₂])
    exact (card_le_card_of_injOn _ (fun _ _ => mem_univ _) hinj).trans_eq (Fintype.card_fin q)
  have hXdisj : ((univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint X := by
    intro j₁ _ j₂ _ hne
    refine disjoint_left.2 fun i hi₁ hi₂ => hne (Fin.ext ?_)
    exact (mem_filter.1 hi₁).2.symm.trans (mem_filter.1 hi₂).2
  have hXunion : (univ : Finset (Fin (s + 1))).biUnion X = univ := by
    refine eq_univ_of_forall fun i => mem_biUnion.2 ⟨⟨i.val % (s + 1), Nat.mod_lt _ hs1⟩,
      mem_univ _, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  let auxOf (j : Fin (s + 1)) : Finset (Fin s) :=
    (if h1 : j.val < s then {⟨j.val, h1⟩} else ∅) ∪
    (if h2 : 0 < j.val then {⟨j.val - 1, by omega⟩} else ∅)
  let B (j : Fin (s + 1)) : Finset (Fin n ⊕ Fin s) :=
    (X j).image Sum.inl ∪ (auxOf j).image Sum.inr
  let tgt (j : Fin (s + 1)) : Bool := decide (j.val = s)
  let φ : CNF (Fin n ⊕ Fin s) :=
    (List.finRange (s + 1)).flatMap fun j => CNF.parityOnEq (B j) (tgt j)
  have hBcard (j : Fin (s + 1)) : #(B j) ≤ q + 2 := by
    have haux : #(auxOf j) ≤ 2 := by
      dsimp only [auxOf]
      refine (card_union_le _ _).trans ?_
      have ha : #(if h1 : j.val < s then ({⟨j.val, h1⟩} : Finset (Fin s)) else ∅) ≤ 1 := by
        split_ifs <;> simp
      have hb : #(if h2 : 0 < j.val then
          ({⟨j.val - 1, by omega⟩} : Finset (Fin s)) else ∅) ≤ 1 := by
        split_ifs <;> simp
      omega
    calc #(B j) ≤ #((X j).image Sum.inl) + #((auxOf j).image Sum.inr) := card_union_le _ _
      _ ≤ #(X j) + #(auxOf j) := add_le_add card_image_le card_image_le
      _ ≤ q + 2 := add_le_add (hXcard j) haux
  have hBne (j : Fin (s + 1)) : (B j).Nonempty := by
    by_cases hs0 : s = 0
    · subst hs0
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      refine ⟨Sum.inl ⟨0, by omega⟩, mem_union_left _ (mem_image.2 ⟨⟨0, by omega⟩, ?_, rfl⟩)⟩
      simp [X]
    · by_cases hlt : j.val < s
      · exact ⟨Sum.inr ⟨j.val, hlt⟩, mem_union_right _ (mem_image.2 ⟨_,
          mem_union_left _ (by simp [hlt]), rfl⟩)⟩
      · have hpos : 0 < j.val := by omega
        exact ⟨Sum.inr ⟨j.val - 1, by omega⟩, mem_union_right _ (mem_image.2 ⟨_,
          mem_union_right _ (by simp [hpos]), rfl⟩)⟩
  have hparB (j : Fin (s + 1)) (x : BitString n) (y : BitString s) :
      parityOn (B j) (Sum.elim x y) =
        (parityOn (X j) x ^^
          (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) ^^
          (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) := by
    have hdisj : Disjoint ((X j).image Sum.inl) ((auxOf j).image Sum.inr) := by
      refine disjoint_left.2 fun v hv1 hv2 => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hv1
      obtain ⟨k, -, h⟩ := mem_image.1 hv2
      cases h
    rw [parityOn_union hdisj]
    have hL : parityOn ((X j).image Sum.inl) (Sum.elim x y) = parityOn (X j) x := by
      rw [parityOn_eq_sum, parityOn_eq_sum, sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
      rfl
    have hR : parityOn ((auxOf j).image Sum.inr) (Sum.elim x y) =
        ((if h1 : j.val < s then y ⟨j.val, h1⟩ else false) ^^
         (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) := by
      rw [parityOn_eq_sum, sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
      simp only [Sum.elim_inr]
      rw [← parityOn_eq_sum]
      dsimp only [auxOf]
      have hdisjA : Disjoint
          (if h1 : j.val < s then ({⟨j.val, h1⟩} : Finset (Fin s)) else ∅)
          (if h2 : 0 < j.val then ({⟨j.val - 1, by omega⟩} : Finset (Fin s)) else ∅) := by
        split_ifs with h1 h2
        · refine disjoint_singleton.2 ?_
          intro heq
          have := Fin.mk.inj heq
          omega
        · exact disjoint_empty_right _
        · exact disjoint_empty_left _
        · exact disjoint_empty_left _
      rw [parityOn_union hdisjA]
      split_ifs with h1 h2 <;> simp [parityOn_singleton, parityOn_empty]
    rw [hL, hR]
    cases parityOn (X j) x <;>
      cases (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) <;>
      cases (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false) <;> rfl
  have hEnc : Encodes φ (parity n) := by
    rw [encodes_iff]
    intro x
    have htotal : parity n x =
        parityOn (univ : Finset (Fin (s + 1))) (fun j => parityOn (X j) x) := by
      change parityOn univ x = _
      rw [← hXunion, parityOn_biUnion hXdisj]
    simp only [φ, CNF.eval_flatMap_eq_true_iff]
    constructor
    · intro hpar
      let y : BitString s := fun k =>
        parityOn (univ.filter fun j : Fin (s + 1) => j.val ≤ k.val) (fun j => parityOn (X j) x)
      refine ⟨y, fun j _ => ?_⟩
      rw [CNF.eval_parityOnEq_eq_true_iff, hparB]
      have hy_step (m : ℕ) (hm : m < s) :
          y ⟨m, hm⟩ = (parityOn (X ⟨m, by omega⟩) x ^^
            (if h2 : 0 < m then y ⟨m - 1, by omega⟩ else false)) := by
        dsimp only [y]
        by_cases h2 : 0 < m
        · have hun : (univ.filter fun r : Fin (s + 1) => r.val ≤ m) =
              insert ⟨m, by omega⟩ (univ.filter fun r : Fin (s + 1) => r.val ≤ m - 1) := by
            ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
          have hnot : (⟨m, by omega⟩ : Fin (s + 1)) ∉
              (univ.filter fun r : Fin (s + 1) => r.val ≤ m - 1) := by
            simp only [mem_filter, mem_univ, true_and]; omega
          rw [hun, parityOn_insert hnot, dite_eq_left h2]
        · have hm0 : m = 0 := by omega
          subst hm0
          have hsing : (univ.filter fun r : Fin (s + 1) => r.val ≤ 0) = {⟨0, by omega⟩} := by
            ext r; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
          rw [hsing, parityOn_singleton, dite_eq_right h2, Bool.xor_false]
      by_cases h1 : j.val < s
      · have hstep := hy_step j.val h1
        have hjmk : (⟨j.val, by omega⟩ : Fin (s + 1)) = j := Fin.ext rfl
        rw [hjmk] at hstep
        simp only [tgt, show j.val ≠ s by omega, decide_false, h1, ↓reduceDIte]
        rw [hstep]
        cases parityOn (X j) x <;>
          cases (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false) <;> rfl
      · have hjs : j.val = s := by omega
        have htgt_j : tgt j = true := by simp [tgt, hjs]
        rw [htgt_j, dite_eq_right h1, Bool.xor_false]
        by_cases h2 : 0 < j.val
        · rw [dite_eq_left h2]
          have hun : (univ : Finset (Fin (s + 1))) =
              insert j (univ.filter fun r : Fin (s + 1) => r.val ≤ j.val - 1) := by
            ext r; simp only [mem_univ, mem_insert, mem_filter, true_and, Fin.ext_iff, true_iff]
            omega
          have hnot : j ∉ (univ.filter fun r : Fin (s + 1) => r.val ≤ j.val - 1) := by
            simp only [mem_filter, mem_univ, true_and]; omega
          rw [htotal, hun, parityOn_insert hnot] at hpar
          exact hpar
        · have hs0 : s = 0 := by omega
          rw [dite_eq_right h2, Bool.xor_false]
          have hun : (univ : Finset (Fin (s + 1))) = {j} := by
            ext r; simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff]; omega
          rw [htotal, hun, parityOn_singleton] at hpar
          exact hpar
    · rintro ⟨y, hy⟩
      have heq (j : Fin (s + 1)) :
          (parityOn (X j) x ^^
            (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) ^^
            (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) = tgt j := by
        have h := hy j (List.mem_finRange j)
        rw [CNF.eval_parityOnEq_eq_true_iff, hparB] at h
        exact h
      have hsum : ∑ j : Fin (s + 1), parityOn (X j) x =
          ∑ j : Fin (s + 1), tgt j := by
        have h1 : (∑ j : Fin (s + 1), (if h1 : j.val < s then y ⟨j.val, h1⟩ else false)) =
            ∑ j : Fin (s + 1), (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
          simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false,
            Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos]
          exact add_comm _ _
        have h2 : ∑ j : Fin (s + 1), (parityOn (X j) x +
            (if h1 : j.val < s then y ⟨j.val, h1⟩ else false) +
            (if h2 : 0 < j.val then y ⟨j.val - 1, by omega⟩ else false)) =
            ∑ j : Fin (s + 1), tgt j :=
          sum_congr rfl fun j _ => heq j
        simp only [sum_add_distrib, h1, add_assoc] at h2
        have hcancel : ∀ a b : Bool, a + (b + b) = a := by decide
        simpa [hcancel] using h2
      have htgt : (∑ j : Fin (s + 1), tgt j) = true := by
        rw [Fin.sum_univ_castSucc]
        have h0 : ∑ j : Fin s, tgt j.castSucc = 0 := by
          refine sum_eq_zero fun j _ => ?_
          simp only [tgt, Fin.val_castSucc, show j.val ≠ s by omega, decide_false]; rfl
        rw [h0, zero_add]
        simp [tgt]
      rw [htotal, parityOn_eq_sum, hsum, htgt]
  have hlen_nat : φ.length ≤ (s + 1) * 2 ^ (q + 1) := by
    have hclause (j : Fin (s + 1)) : (CNF.parityOnEq (B j) (tgt j)).length ≤ 2 ^ (q + 1) := by
      rw [length_parityOnEq_eq (hBne j)]
      exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_of_le_add (hBcard j))
    have hsum_le : ∀ l : List (Fin (s + 1)),
        (l.map fun j => (CNF.parityOnEq (B j) (tgt j)).length).sum ≤ l.length * 2 ^ (q + 1) := by
      intro l
      induction l with
      | nil => simp
      | cons j l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hj := hclause j
        have : (l.length + 1) * 2 ^ (q + 1) = 2 ^ (q + 1) + l.length * 2 ^ (q + 1) := by ring
        omega
    rw [show φ.length = ((List.finRange (s + 1)).map
        fun j => (CNF.parityOnEq (B j) (tgt j)).length).sum by simp [φ, List.length_flatMap]]
    simpa only [List.length_finRange] using hsum_le (List.finRange (s + 1))
  have hq_real : (q : ℝ) ≤ (n : ℝ) / (s + 1 : ℝ) + 1 := by
    have hmul : q * (s + 1) ≤ n + s := Nat.div_mul_le_self (n + s) (s + 1)
    have hmul' : (q : ℝ) * (s + 1 : ℝ) ≤ (n : ℝ) + (s : ℝ) := by exact_mod_cast hmul
    have hpos : (0 : ℝ) < s + 1 := by positivity
    rw [← mul_le_mul_iff_left₀ hpos]
    have hdiv : ((n : ℝ) / (s + 1 : ℝ) + 1) * (s + 1 : ℝ) = (n : ℝ) + (s + 1 : ℝ) := by
      field_simp
    linarith
  have hlen_real : (φ.length : ℝ) ≤ 4 * (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
    have h1 : (φ.length : ℝ) ≤ (s + 1 : ℝ) * (2 : ℝ) ^ (q + 1) := by exact_mod_cast hlen_nat
    have h2 : (2 : ℝ) ^ (q + 1) = (2 : ℝ) ^ ((q : ℝ) + 1) := by
      rw [← Real.rpow_natCast]; push_cast; rfl
    have h3 : (2 : ℝ) ^ ((q : ℝ) + 1) ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ) + 2) := by
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ) + 2) = 4 * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
      rw [Real.rpow_add two_pos]; norm_num; ring
    calc (φ.length : ℝ) ≤ (s + 1 : ℝ) * (2 : ℝ) ^ (q + 1) := h1
      _ = (s + 1 : ℝ) * (2 : ℝ) ^ ((q : ℝ) + 1) := by rw [h2]
      _ ≤ (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ) + 2) := by gcongr
      _ = 4 * (s + 1 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by rw [h4]; ring
  have hwidth_nat : ∀ c ∈ φ, c.length ≤ 2 + q := by
    intro c hc
    obtain ⟨j, -, hc'⟩ := List.mem_flatMap.1 hc
    rw [CNF.length_of_mem_parityOnEq hc']
    have := hBcard j; omega
  have hwidth_real : ∀ c ∈ φ, (c.length : ℝ) ≤ 3 + (n : ℝ) / (s + 1 : ℝ) := by
    intro c hc
    have h1 : (c.length : ℝ) ≤ 2 + (q : ℝ) := by exact_mod_cast hwidth_nat c hc
    linarith
  exact ⟨φ, hEnc, hlen_nat, hlen_real, hwidth_nat, hwidth_real⟩

/-- Linear-size 3-CNF encoding of parity: for every `n ≥ 1`, `parity n` admits a CNF encoding with
`n - 1` auxiliary variables, at most `4 * n` clauses, and clause width at most `3`. -/
theorem exists_parity_cnf_encoding_linear {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : CNF (Fin n ⊕ Fin (n - 1)),
      Encodes φ (parity n) ∧ φ.length ≤ 4 * n ∧ ∀ c ∈ φ, c.length ≤ 3 := by
  obtain ⟨φ, hEnc, hlen, -, hwidth, -⟩ := exists_parity_cnf_encoding_blocks hn (n - 1)
  have hsn : n - 1 + 1 = n := by omega
  have hq : (n + (n - 1)) / (n - 1 + 1) = 1 := by
    rw [hsn]
    have : n + (n - 1) = n * 1 + (n - 1) := by omega
    rw [this, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt (by omega : n - 1 < n)]
  rw [hq] at hlen hwidth
  rw [hsn] at hlen
  refine ⟨φ, hEnc, ?_, fun c hc => ?_⟩
  · simpa [Nat.mul_comm] using hlen
  · exact (hwidth c hc).trans (by omega)

/-! ### Width lower bound for CNF encodings of parity -/

/-- Natural-number width lower bound: if a `k`-CNF with `s` auxiliary variables encodes `parity n`,
then `n ≤ k * (s + 1)`. -/
theorem parity_encoding_width_mul_le {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hEnc : Encodes φ (parity n)) (hk : ∀ c ∈ φ, c.length ≤ k) :
    n ≤ k * (s + 1) := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  have hn : 1 ≤ n := by omega
  have htrue : ∃ x : BitString n, parity n x = true := by
    have hpos : 0 < #{x : BitString n | parity n x = true} := by
      rw [card_filter_parity_eq_true hn]; positivity
    obtain ⟨x, hx⟩ := card_pos.1 hpos
    exact ⟨x, (mem_filter.1 hx).2⟩
  have hfalse : ∃ x : BitString n, parity n x = false := by
    have hpos : 0 < #{x : BitString n | parity n x = false} := by
      rw [card_filter_parity_eq_false hn]; positivity
    obtain ⟨x, hx⟩ := card_pos.1 hpos
    exact ⟨x, (mem_filter.1 hx).2⟩
  have hk1 : 1 ≤ k := hEnc.one_le_width_of_nonconst hk htrue hfalse
  have hFs_w : ∀ ψ ∈ expandAux φ, ∀ c ∈ ψ, c.length ≤ k := by
    intro ψ hψ
    obtain ⟨y, rfl⟩ := exists_restrictAux_of_mem_expandAux hψ
    exact width_restrictAux_le hk y
  have hFs_eval : ∀ x, ((expandAux φ).any fun ψ => ψ.eval x) = parity n x := fun x => by
    rw [Bool.eq_iff_iff, List.any_eq_true, ← Sigma3Formula.eval_eq_true_iff,
      eval_expandAux_of_encodes hEnc x]
  have hbound := CNF.two_rpow_le_length_of_any_eval_eq_parity hn hk1 hFs_w hFs_eval
  have hlen : ((expandAux φ).length : ℝ) = (2 : ℝ) ^ (s : ℝ) := by
    have hnat : (expandAux φ).length = 2 ^ s :=
      (Sigma3Formula.andCount_eq_length (expandAux φ)).symm.trans (andCount_expandAux φ)
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hlen, Real.rpow_le_rpow_left_iff one_lt_two] at hbound
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hreal : (n : ℝ) ≤ (k : ℝ) * ((s : ℝ) + 1) := by
    have h1 : (n : ℝ) / (k : ℝ) ≤ (s : ℝ) + 1 := by linarith
    have h2 := (div_le_iff₀ hkpos).1 h1
    linarith
  exact_mod_cast hreal

/-- Real-valued width lower bound: any `k`-CNF encoding of `parity n` with `s` auxiliary variables
satisfies `n / (s + 1) ≤ k`. -/
theorem parity_encoding_width_ge {n s k : ℕ} {φ : CNF (Fin n ⊕ Fin s)}
    (hEnc : Encodes φ (parity n)) (hk : ∀ c ∈ φ, c.length ≤ k) :
    (n : ℝ) / (s + 1 : ℝ) ≤ k := by
  have hpos : (0 : ℝ) < (s + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  exact_mod_cast parity_encoding_width_mul_le hEnc hk

/-! ### Size versus auxiliary-variables trade-off lower bounds for parity -/

/-- Fiberwise double-counting of shortest critical clauses across input--direction pairs. -/
private theorem sum_inv_critWidth_mul_two_pow_le_distinct {n : ℕ}
    {Fs : List (CNF (Fin n))} {P : Finset (BitString n × Fin n)}
    {F : BitString n → CNF (Fin n)} (hF : ∀ p ∈ P, F p.1 ∈ Fs)
    (hcrit : ∀ p ∈ P, ∃ c ∈ F p.1, CNF.Critical p.1 c p.2) :
    (∑ p ∈ P,
      1 / (((F p.1).critWidth p.1 p.2 : ℝ) * 2 ^ (n - (F p.1).critWidth p.1 p.2))) ≤
      #(Fs.flatten.map List.toFinset).toFinset := by
  have hcl : ∀ p ∈ P, ∃ c ∈ F p.1, CNF.Critical p.1 c p.2 ∧
      (c.map Prod.fst).toFinset.card = (F p.1).critWidth p.1 p.2 := fun p hp =>
    CNF.exists_critical_card_eq_critWidth (hcrit p hp)
  choose! cl hclF hclc hclw using hcl
  have hvars (c : Clause (Fin n)) : (c.map Prod.fst).toFinset = c.toFinset.image Prod.fst := by
    ext; simp
  have hmaps : ∀ p ∈ P, (cl p).toFinset ∈ (Fs.flatten.map List.toFinset).toFinset := fun p hp =>
    List.mem_toFinset.2
      (List.mem_map.2 ⟨cl p, List.mem_flatten.2 ⟨F p.1, hF p hp, hclF p hp⟩, rfl⟩)
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine (sum_le_sum fun C _ => ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_one])
  rcases ({p ∈ P | (cl p).toFinset = C} : Finset _).eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · rw [he, sum_empty]; exact zero_le_one
  obtain ⟨hp₀P, hp₀C⟩ := mem_filter.1 hp₀
  set v := ((cl p₀).map Prod.fst).toFinset.card
  have hℓ : ∀ p ∈ ({p ∈ P | (cl p).toFinset = C} : Finset _),
      (F p.1).critWidth p.1 p.2 = v := fun p hp => by
    obtain ⟨hpP, hpC⟩ := mem_filter.1 hp
    rw [← hclw p hpP, hvars, hpC, ← hp₀C, ← hvars]
  have hv : 0 < v := hℓ p₀ hp₀ ▸ CNF.critWidth_pos (hcrit p₀ hp₀P)
  have hfib : #{p ∈ P | (cl p).toFinset = C} ≤ v * 2 ^ (n - v) := by
    refine (card_le_card fun p hp => ?_).trans (CNF.card_filter_critical_prod_le (cl p₀))
    obtain ⟨hpP, hpC⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨mem_univ _, (CNF.critical_congr fun l => ?_).1 (hclc p hpP)⟩
    rw [← List.mem_toFinset, ← List.mem_toFinset (l := cl p₀), hpC, hp₀C]
  rw [sum_congr rfl fun p hp => show
      1 / (((F p.1).critWidth p.1 p.2 : ℝ) * 2 ^ (n - (F p.1).critWidth p.1 p.2)) =
        1 / ((v : ℝ) * 2 ^ (n - v)) by rw [hℓ p hp],
    sum_const, nsmul_eq_mul, mul_one_div,
    div_le_one (mul_pos (Nat.cast_pos.2 hv) (by positivity))]
  exact_mod_cast hfib

/-- Parameterized heavy/light trade-off inequality for CNF encodings of parity: for any `n ≥ 1`,
`s : ℕ`, CNF encoding `φ` of `parity n`, and `ε > 0` with `s + 1 + ε ≤ n * log 2`,
`(1 / 2 - 2 ^ (-(ε + 1))) * (s + 1 + ε) * 2 ^ (n / (s + 1 + ε)) ≤ φ.length`. -/
theorem parity_encoding_size_param_lower {n s : ℕ} (hn : 1 ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n))
    {ε : ℝ} (hε0 : 0 < ε) (hμn : (s + 1 : ℝ) + ε ≤ n * Real.log 2) :
    ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * ((s + 1 : ℝ) + ε) *
        (2 : ℝ) ^ ((n : ℝ) / ((s + 1 : ℝ) + ε)) ≤ (φ.length : ℝ) := by
  set μ : ℝ := (s + 1 : ℝ) + ε
  have hμ : 0 < μ := by positivity
  set Fs : List (CNF (Fin n)) := expandAux φ
  have hFs : ∀ x, (Fs.any fun ψ => ψ.eval x) = parity n x := fun x => by
    rw [Bool.eq_iff_iff, List.any_eq_true, ← Sigma3Formula.eval_eq_true_iff,
      eval_expandAux_of_encodes hEnc x]
  set S : Finset (BitString n) := BitString.isolatedInputs (parity n) true
  have hScard : (#S : ℝ) = (2 : ℝ) ^ (n - 1) := by
    rw [BitString.card_isolatedInputs_parity hn true, Nat.cast_pow, Nat.cast_ofNat]
  have hchoose : ∀ x ∈ S, ∃ ψ ∈ Fs, ψ.eval x = true := fun x hx =>
    List.any_eq_true.1 ((hFs x).trans (BitString.mem_isolatedInputs.1 hx).1)
  choose! F hF hFx using hchoose
  have hcrit : ∀ x ∈ S, ∀ i : Fin n, ∃ c ∈ F x, CNF.Critical x c i := fun x hx i =>
    CNF.exists_critical (hFx x hx) <| Bool.eq_false_iff.2 <| List.any_eq_false.1
      ((hFs _).trans ((BitString.mem_isolatedInputs.1 hx).2 i)) _ (hF x hx)
  set w : BitString n → ℝ := fun x => ∑ i : Fin n, 1 / ((F x).critWidth x i : ℝ)
  set H : Finset (BitString n) := S.filter fun x => μ ≤ w x
  set L : Finset (BitString n) := S.filter fun x => ¬ μ ≤ w x
  have hH_mul : (#H : ℝ) * (2 : ℝ) ^ μ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ n := by
    have hH_sub : H ⊆ Fs.toFinset.biUnion fun ψ =>
        univ.filter fun x : BitString n =>
          ψ.eval x = true ∧ μ ≤ ∑ i : Fin n, 1 / (ψ.critWidth x i : ℝ) := by
      intro x hx
      obtain ⟨hxS, hwx⟩ := mem_filter.1 hx
      exact mem_biUnion.2 ⟨F x, List.mem_toFinset.2 (hF x hxS),
        mem_filter.2 ⟨mem_univ x, hFx x hxS, hwx⟩⟩
    have hsum := sum_le_card_nsmul Fs.toFinset
      (fun ψ => (#(univ.filter fun x : BitString n =>
        ψ.eval x = true ∧ μ ≤ ∑ i : Fin n, 1 / (ψ.critWidth x i : ℝ)) : ℝ) * (2 : ℝ) ^ μ)
      ((2 : ℝ) ^ n) (fun ψ _ => CNF.card_filter_le_sum_inv_critWidth_mul_two_rpow_le ψ μ)
    rw [← sum_mul, nsmul_eq_mul] at hsum
    have hFslen : (#Fs.toFinset : ℝ) ≤ (2 : ℝ) ^ s := by
      have h1 : #Fs.toFinset ≤ Fs.length := List.toFinset_card_le Fs
      have h2 : Fs.length = 2 ^ s :=
        (Sigma3Formula.andCount_eq_length Fs).symm.trans (andCount_expandAux φ)
      exact_mod_cast h1.trans_eq h2
    calc (#H : ℝ) * (2 : ℝ) ^ μ
        ≤ (∑ ψ ∈ Fs.toFinset, (#(univ.filter fun x : BitString n =>
            ψ.eval x = true ∧
              μ ≤ ∑ i : Fin n, 1 / (ψ.critWidth x i : ℝ)) : ℝ)) * (2 : ℝ) ^ μ := by
          gcongr
          exact_mod_cast (card_le_card hH_sub).trans card_biUnion_le
      _ ≤ (#Fs.toFinset : ℝ) * (2 : ℝ) ^ n := hsum
      _ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ n := by gcongr
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hH_le : (#H : ℝ) ≤ (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε) := by
    have h2μ : (2 : ℝ) ^ μ = (2 : ℝ) ^ s * 2 * (2 : ℝ) ^ ε := by
      rw [show μ = ((s : ℝ) + 1) + ε by rfl, Real.rpow_add two_pos, Real.rpow_add two_pos,
        Real.rpow_natCast, Real.rpow_one]
    have hmul : (#H : ℝ) * (2 : ℝ) ^ μ ≤ ((2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε)) * (2 : ℝ) ^ μ := by
      refine hH_mul.trans_eq ?_
      rw [h2μ, h2n]
      have hinv : (2 : ℝ) ^ (-ε) * (2 : ℝ) ^ ε = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      calc (2 : ℝ) ^ s * ((2 : ℝ) ^ (n - 1) * 2)
          = (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (-ε) * (2 : ℝ) ^ ε) * ((2 : ℝ) ^ s * 2) := by
            rw [hinv]; ring
        _ = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε) * ((2 : ℝ) ^ s * 2 * (2 : ℝ) ^ ε) := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hHL : (#H : ℝ) + (#L : ℝ) = (2 : ℝ) ^ (n - 1) := by
    rw [← hScard]
    exact_mod_cast card_filter_add_card_filter_not (s := S) (fun x => μ ≤ w x)
  have hL_ge : ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (2 : ℝ) ^ n ≤ (#L : ℝ) := by
    have hneg : (2 : ℝ) ^ (-(ε + 1)) * 2 = (2 : ℝ) ^ (-ε) := by
      have : (2 : ℝ) ^ (-(ε + 1)) * (2 : ℝ) ^ (1 : ℝ) = (2 : ℝ) ^ (-ε) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      simpa using this
    rw [h2n]
    calc ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * ((2 : ℝ) ^ (n - 1) * 2)
        = (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (-(ε + 1)) * 2) := by ring
      _ = (2 : ℝ) ^ (n - 1) - (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (-ε) := by rw [hneg]
      _ ≤ (#L : ℝ) := by linarith
  have ha := sum_inv_critWidth_mul_two_pow_le_distinct (Fs := Fs) (P := L ×ˢ univ) (F := F)
    (fun p hp => hF p.1 (mem_filter.1 (mem_product.1 hp).1).1)
    (fun p hp => hcrit p.1 (mem_filter.1 (mem_product.1 hp).1).1 p.2)
  have hb := card_nsmul_le_sum L _ _ fun x hx =>
    CNF.mul_two_rpow_div_le_two_pow_mul_sum_critWidth hμ hμn (hcrit x (mem_filter.1 hx).1)
      (not_le.1 (mem_filter.1 hx).2).le
  rw [sum_product] at ha
  rw [nsmul_eq_mul, ← mul_sum] at hb
  have hcl_le : (#(Fs.flatten.map List.toFinset).toFinset : ℝ) ≤ (φ.length : ℝ) := by
    rw [← Sigma3Formula.distinctClauseCount_eq_card]
    exact_mod_cast distinctClauseCount_expandAux_le φ
  have hfinal :
      ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) * (2 : ℝ) ^ n ≤
        (2 : ℝ) ^ n * (φ.length : ℝ) := by
    calc ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) * (2 : ℝ) ^ n
        = ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(ε + 1))) * (2 : ℝ) ^ n * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) := by
          ring
      _ ≤ (#L : ℝ) * (μ * (2 : ℝ) ^ ((n : ℝ) / μ)) := by gcongr
      _ ≤ (2 : ℝ) ^ n * ∑ x ∈ L, ∑ i : Fin n,
            1 / (((F x).critWidth x i : ℝ) * 2 ^ (n - (F x).critWidth x i)) := hb
      _ ≤ (2 : ℝ) ^ n * (#(Fs.flatten.map List.toFinset).toFinset : ℝ) := by gcongr
      _ ≤ (2 : ℝ) ^ n * (φ.length : ℝ) := by gcongr
  rw [mul_comm ((2 : ℝ) ^ n) (φ.length : ℝ)] at hfinal
  have hres := le_of_mul_le_mul_right hfinal (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
  simpa only [mul_assoc] using hres

/-- Elementary convexity bound: for `0 ≤ t ≤ 1`, `t / 2 ≤ 1 - 2 ^ (-t)`. -/
private theorem half_le_one_sub_two_rpow_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ 1 - (2 : ℝ) ^ (-t) := by
  have h := Real.geom_mean_le_arith_mean2_weighted ht0 (sub_nonneg.2 ht1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_le_one (by ring)
  have hpow : (1 / 2 : ℝ) ^ t = (2 : ℝ) ^ (-t) := by
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
  rw [hpow, Real.one_rpow, mul_one] at h
  linarith

/-- Size-versus-auxiliary-variables lower bound for parity in the regime
`s + 1 + 1 / n ≤ n * log 2`, with explicit constant `1 / 8`. -/
theorem parity_encoding_size_lower_of_le_log {n s : ℕ} (hn : 1 ≤ n)
    (hs : (s + 1 : ℝ) + 1 / (n : ℝ) ≤ n * Real.log 2)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) :
    (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤
      (φ.length : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε0 : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.2 hn_pos
  have hε1 : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hn
  have hparam := parity_encoding_size_param_lower hn hEnc hε0 hs
  have hfactor : (1 : ℝ) / (4 * (n : ℝ)) ≤ (1 / 2 : ℝ) - (2 : ℝ) ^ (-(1 / (n : ℝ) + 1)) := by
    have hsplit : (2 : ℝ) ^ (-(1 / (n : ℝ) + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / (n : ℝ))) := by
      rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring
    have hconv := half_le_one_sub_two_rpow_neg hε0.le hε1
    have hq : (1 : ℝ) / (4 * (n : ℝ)) = (1 / 2 : ℝ) * (1 / (n : ℝ) / 2) := by ring
    rw [hsplit, hq]
    linarith
  set A : ℝ := (s + 1 : ℝ)
  set B : ℝ := A + 1 / (n : ℝ)
  have hA1 : 1 ≤ A := by simp only [A]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hB1 : 1 < B := by simp only [B]; linarith
  have hexp : (n : ℝ) / B = (n : ℝ) / A - 1 / (A * B) := by
    have hA0 : A ≠ 0 := by linarith
    have hB0 : B ≠ 0 := by linarith
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    dsimp only [B]
    field_simp
    ring
  have htail : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / (A * B))) := by
    have hAB : 1 ≤ A * B := by nlinarith
    have hle : (-1 : ℝ) ≤ -(1 / (A * B)) := by
      have : 1 / (A * B) ≤ 1 := (div_le_one (by positivity)).2 hAB
      linarith
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
      _ ≤ (2 : ℝ) ^ (-(1 / (A * B))) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have h2split :
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / A) ≤ (2 : ℝ) ^ ((n : ℝ) / B) := by
    rw [hexp, Real.rpow_sub two_pos]
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / A)
        ≤ (2 : ℝ) ^ (-(1 / (A * B))) * (2 : ℝ) ^ ((n : ℝ) / A) := by gcongr
      _ = (2 : ℝ) ^ ((n : ℝ) / A) / (2 : ℝ) ^ (1 / (A * B)) := by
          rw [Real.rpow_neg two_pos.le, mul_comm, ← div_eq_mul_inv]
  calc (1 / 8 : ℝ) * ((A / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / A))
      = ((1 : ℝ) / (4 * (n : ℝ))) * A * ((1 / 2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / A)) := by ring
    _ ≤ ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(1 / (n : ℝ) + 1))) * B * (2 : ℝ) ^ ((n : ℝ) / B) := by
        have hAB_le : A ≤ B := by simp only [B]; linarith
        have hf_pos : (0 : ℝ) < (1 : ℝ) / (4 * (n : ℝ)) := by positivity
        have h1 : ((1 : ℝ) / (4 * (n : ℝ))) * A ≤
            ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(1 / (n : ℝ) + 1))) * B :=
          mul_le_mul hfactor hAB_le (by positivity) (by linarith)
        have hfA_pos : (0 : ℝ) < ((1 : ℝ) / (4 * (n : ℝ))) * A := by positivity
        exact mul_le_mul h1 h2split (by positivity) (by linarith)
    _ ≤ (φ.length : ℝ) := hparam

/-- Helper: when `n ≥ 1` and `s + 1 + 1 / n > n * log 2`, we have `2 ^ (n / (s + 1)) ≤ 4`. -/
private theorem two_rpow_div_le_of_gt_log {n s : ℕ} (hn : 1 ≤ n)
    (hgt : n * Real.log 2 < (s + 1 : ℝ) + 1 / (n : ℝ)) :
    (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ 4 := by
  have hs_pos : (0 : ℝ) < (s + 1 : ℝ) := by positivity
  by_cases hn3 : 3 ≤ n
  · have hL := Real.log_two_gt_d9
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hinv : 1 / (n : ℝ) ≤ (1 / 3 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hs_ge : (n : ℝ) / 2 ≤ (s + 1 : ℝ) := by nlinarith
    have hexp : (n : ℝ) / (s + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hs_pos]; linarith
    calc (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 4 := by norm_num
  · have hn_le : (n : ℝ) ≤ 2 := by exact_mod_cast (show n ≤ 2 by omega)
    have hs1 : (1 : ℝ) ≤ (s + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have hexp : (n : ℝ) / (s + 1 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hs_pos]; linarith
    calc (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 4 := by norm_num

/-- Any CNF encoding of `parity n` (`n ≥ 1`) has at least `1` clause. -/
private theorem one_le_length_of_encodes_parity {n s : ℕ} (hn : 1 ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) : 1 ≤ φ.length := by
  have hpos : 0 < #{x : BitString n | parity n x = false} := by
    rw [card_filter_parity_eq_false hn]; positivity
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  exact hEnc.one_le_length_of_exists_false ⟨x, (mem_filter.1 hx).2⟩

/-- Size-versus-auxiliary-variables lower bound for parity under `s ≤ n`:
`(1 / 8) * ((s + 1) / n) * 2 ^ (n / (s + 1)) ≤ φ.length`. -/
theorem parity_encoding_size_lower_of_le {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) :
    (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤
      (φ.length : ℝ) := by
  by_cases hlog : (s + 1 : ℝ) + 1 / (n : ℝ) ≤ n * Real.log 2
  · exact parity_encoding_size_lower_of_le_log hn hlog hEnc
  · push Not at hlog
    have h2 : (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ 4 := two_rpow_div_le_of_gt_log hn hlog
    have hfrac : (s + 1 : ℝ) / (n : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n)]
      have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h1 : (1 : ℝ) ≤ φ.length := by
      exact_mod_cast one_le_length_of_encodes_parity hn hEnc
    calc (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)))
        ≤ (1 / 8 : ℝ) * (2 * 4) := by gcongr
      _ = 1 := by norm_num
      _ ≤ (φ.length : ℝ) := h1

/-- Unconditional size-versus-auxiliary-variables lower bound for parity valid for arbitrary
`s : ℕ`:
`(1 / 8) * (1 / n) * 2 ^ (n / (s + 1)) ≤ φ.length`. -/
theorem parity_encoding_size_lower_unconditional {n s : ℕ} (hn : 1 ≤ n)
    {φ : CNF (Fin n ⊕ Fin s)} (hEnc : Encodes φ (parity n)) :
    (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) ≤
      (φ.length : ℝ) := by
  by_cases hlog : (s + 1 : ℝ) + 1 / (n : ℝ) ≤ n * Real.log 2
  · have h := parity_encoding_size_lower_of_le_log hn hlog hEnc
    have hs1 : (1 : ℝ) ≤ (s + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    calc (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)))
        ≤ (1 / 8 : ℝ) * (((s + 1 : ℝ) / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by
          gcongr
      _ ≤ (φ.length : ℝ) := h
  · push Not at hlog
    have h2 : (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) ≤ 4 := two_rpow_div_le_of_gt_log hn hlog
    have hinv : (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < n)]; exact_mod_cast hn
    have h1 : (1 : ℝ) ≤ φ.length := by
      exact_mod_cast one_le_length_of_encodes_parity hn hEnc
    calc (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)))
        ≤ (1 / 8 : ℝ) * (1 * 4) := by gcongr
      _ ≤ 1 := by norm_num
      _ ≤ (φ.length : ℝ) := h1

/-! ### Derived depth-3 parity lower bounds -/

/-- Every `Σ₃`-formula computing `parity n` (`n ≥ 1`) has size at least
`(1 / 32) * (2 ^ √n / n)`. -/
theorem sigma3_formula_parity_lower {n : ℕ} (hn : 1 ≤ n)
    {F : Sigma3Formula n} (hF : ∀ x, F.eval x = parity n x) :
    (1 / 32 : ℝ) * ((2 : ℝ) ^ √(n : ℝ) / (n : ℝ)) ≤ (F.size : ℝ) := by
  have hpos_true : 0 < #{x : BitString n | parity n x = true} := by
    rw [card_filter_parity_eq_true hn]; positivity
  obtain ⟨x₀, hx₀⟩ := card_pos.1 hpos_true
  have hFne : 1 ≤ F.andCount := by
    obtain ⟨ψ, hψ, -⟩ := (Sigma3Formula.eval_eq_true_iff F x₀).1
      ((hF x₀).trans (mem_filter.1 hx₀).2)
    rw [Sigma3Formula.andCount_eq_length]
    exact List.length_pos_of_mem hψ
  by_cases ht : (2 : ℝ) ^ √(n : ℝ) ≤ (F.andCount : ℝ)
  · have h1 : (1 / 32 : ℝ) * ((2 : ℝ) ^ √(n : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ √(n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiv : (2 : ℝ) ^ √(n : ℝ) / (n : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) :=
        div_le_self (by positivity) hn1
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) by positivity]
    have hle : (F.andCount : ℝ) ≤ (F.size : ℝ) := by
      rw [Sigma3Formula.size_eq_add]
      exact_mod_cast Nat.le_add_right F.andCount F.orCount
    exact h1.trans (ht.trans hle)
  · push Not at ht
    set s := Nat.clog 2 F.andCount
    obtain ⟨φ, hEnc, hlen⟩ := sigma3_formula_to_encoding hF hFne le_rfl le_rfl
    have hlb := parity_encoding_size_lower_unconditional hn hEnc
    have hs_le : s ≤ Nat.ceil √(n : ℝ) := by
      refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 ?_
      have hlt : (F.andCount : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil √(n : ℝ)) := by
        calc (F.andCount : ℝ) ≤ (2 : ℝ) ^ √(n : ℝ) := ht.le
          _ ≤ (2 : ℝ) ^ ((Nat.ceil √(n : ℝ) : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          _ = (2 : ℝ) ^ (Nat.ceil √(n : ℝ)) := Real.rpow_natCast _ _
      exact_mod_cast hlt
    have hs_real : (s + 1 : ℝ) ≤ √(n : ℝ) + 2 := by
      have h1 : (s : ℝ) ≤ (Nat.ceil √(n : ℝ) : ℝ) := by exact_mod_cast hs_le
      have h2 : (Nat.ceil √(n : ℝ) : ℝ) < √(n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    have hexp : √(n : ℝ) - 2 ≤ (n : ℝ) / (s + 1 : ℝ) := by
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < s + 1)]
      have h0 : (√(n : ℝ) - 2) * (s + 1 : ℝ) ≤ (√(n : ℝ) - 2) * (√(n : ℝ) + 2) ∨
          √(n : ℝ) - 2 ≤ 0 := by
        by_cases hsign : 0 ≤ √(n : ℝ) - 2
        · exact Or.inl (mul_le_mul_of_nonneg_left hs_real hsign)
        · exact Or.inr (le_of_not_ge hsign)
      rcases h0 with hpos_mul | hneg_mul
      · nlinarith
      · have : (√(n : ℝ) - 2) * (s + 1 : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg_mul (by positivity)
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hpow : (1 / 4 : ℝ) * (2 : ℝ) ^ √(n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
      calc (1 / 4 : ℝ) * (2 : ℝ) ^ √(n : ℝ)
          = (2 : ℝ) ^ (√(n : ℝ) - 2) := by
            rw [Real.rpow_sub two_pos]; norm_num; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hor_le : (φ.length : ℝ) ≤ (F.size : ℝ) := by
      have h1 : φ.length ≤ F.size := by
        rw [Sigma3Formula.size_eq_add]
        exact hlen.trans (Nat.le_add_left F.orCount F.andCount)
      exact_mod_cast h1
    calc (1 / 32 : ℝ) * ((2 : ℝ) ^ √(n : ℝ) / (n : ℝ))
        = (1 / 8 : ℝ) * ((1 / (n : ℝ)) * ((1 / 4 : ℝ) * (2 : ℝ) ^ √(n : ℝ))) := by ring
      _ ≤ (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by gcongr
      _ ≤ (φ.length : ℝ) := hlb
      _ ≤ (F.size : ℝ) := hor_le

/-- Every `Σ₃`-circuit computing `parity n` (`n ≥ 1`) has size at least
`(1 / 128) * (2 ^ √(n / 2) / n)`. -/
theorem sigma3_circuit_parity_lower {n : ℕ} (hn : 1 ≤ n)
    {C : Sigma3Circuit n} (hC : ∀ x, C.eval x = parity n x) :
    (1 / 128 : ℝ) * ((2 : ℝ) ^ √((n : ℝ) / 2) / (n : ℝ)) ≤ (C.size : ℝ) := by
  have hpos_true : 0 < #{x : BitString n | parity n x = true} := by
    rw [card_filter_parity_eq_true hn]; positivity
  obtain ⟨x₀, hx₀⟩ := card_pos.1 hpos_true
  have hCne : 1 ≤ C.numAnds := by
    obtain ⟨j, -⟩ := (Sigma3Circuit.eval_eq_true_iff C x₀).1 ((hC x₀).trans (mem_filter.1 hx₀).2)
    exact Nat.pos_of_ne_zero (fun h0 => by rw [h0] at j; exact j.elim0)
  set u : ℝ := √((n : ℝ) / 2)
  by_cases ht : (2 : ℝ) ^ u ≤ (C.numAnds : ℝ)
  · have h1 : (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) ≤ (2 : ℝ) ^ u := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiv : (2 : ℝ) ^ u / (n : ℝ) ≤ (2 : ℝ) ^ u := div_le_self (by positivity) hn1
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ u by positivity]
    have hle : (C.numAnds : ℝ) ≤ (C.size : ℝ) := by
      rw [Sigma3Circuit.size_eq_add]
      exact_mod_cast Nat.le_add_right C.numAnds C.numClauses
    exact h1.trans (ht.trans hle)
  · push Not at ht
    set s := Nat.clog 2 C.numAnds
    obtain ⟨φ, hEnc, hlen⟩ := sigma3_circuit_to_encoding hC hCne le_rfl le_rfl
    have hlb := parity_encoding_size_lower_unconditional hn hEnc
    have hs_le : s ≤ Nat.ceil u := by
      refine (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).2 ?_
      have hlt : (C.numAnds : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil u) := by
        calc (C.numAnds : ℝ) ≤ (2 : ℝ) ^ u := ht.le
          _ ≤ (2 : ℝ) ^ ((Nat.ceil u : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
          _ = (2 : ℝ) ^ (Nat.ceil u) := Real.rpow_natCast _ _
      exact_mod_cast hlt
    have hs_real : (s + 1 : ℝ) ≤ u + 2 := by
      have h1 : (s : ℝ) ≤ (Nat.ceil u : ℝ) := by exact_mod_cast hs_le
      have h2 : (Nat.ceil u : ℝ) < u + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    have hexp : 2 * u - 4 ≤ (n : ℝ) / (s + 1 : ℝ) := by
      have hsq : u * u = (n : ℝ) / 2 := Real.mul_self_sqrt (by positivity)
      have hn_eq : (n : ℝ) = 2 * (u * u) := by linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < s + 1)]
      by_cases hsign : 0 ≤ 2 * u - 4
      · have hmul : (2 * u - 4) * (s + 1 : ℝ) ≤ (2 * u - 4) * (u + 2) :=
          mul_le_mul_of_nonneg_left hs_real hsign
        nlinarith
      · have hneg : (2 * u - 4) * (s + 1 : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsign) (by positivity)
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hpow : (1 / 16 : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ) ^ u) ≤
        (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) := by
      calc (1 / 16 : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ) ^ u)
          = (2 : ℝ) ^ (2 * u - 4) := by
            rw [Real.rpow_sub two_pos, ← Real.rpow_add two_pos, show u + u = 2 * u by ring]
            norm_num; ring
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hrt : (φ.length : ℝ) ≤ (C.numClauses : ℝ) * (C.numAnds : ℝ) := by exact_mod_cast hlen
    have hAndPos : (0 : ℝ) < (C.numAnds : ℝ) := by exact_mod_cast hCne
    have hr_ge : (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) ≤ (C.numClauses : ℝ) := by
      have hmul : (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) * (C.numAnds : ℝ) ≤
          (C.numClauses : ℝ) * (C.numAnds : ℝ) := by
        calc (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) * (C.numAnds : ℝ)
            ≤ (1 / 128 : ℝ) * ((2 : ℝ) ^ u / (n : ℝ)) * (2 : ℝ) ^ u := by gcongr
          _ = (1 / 8 : ℝ) * ((1 / (n : ℝ)) * ((1 / 16 : ℝ) * ((2 : ℝ) ^ u * (2 : ℝ) ^ u))) := by
              ring
          _ ≤ (1 / 8 : ℝ) * ((1 / (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / (s + 1 : ℝ))) := by gcongr
          _ ≤ (φ.length : ℝ) := hlb
          _ ≤ (C.numClauses : ℝ) * (C.numAnds : ℝ) := hrt
      exact le_of_mul_le_mul_right hmul hAndPos
    have hle : (C.numClauses : ℝ) ≤ (C.size : ℝ) := by
      rw [Sigma3Circuit.size_eq_add]
      exact_mod_cast Nat.le_add_left C.numClauses C.numAnds
    exact hr_ge.trans hle

end CslibFrontier.Logics.Propositional.Parity
