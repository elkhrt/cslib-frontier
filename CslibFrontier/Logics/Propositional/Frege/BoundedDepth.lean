module

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Propositional Frege Proof Systems over `{¬, ∨, 0, 1}`, Linear Simulation, and Shoenfield
Completeness

Defines binary propositional formulas over `{¬, ∨, 0, 1}` (`BFormula`), alternation depth
(`altDepth`), merged disjunction-layer depth (`orDepth`), general finite sound and implicationally
complete Frege proof systems (`FregeSystem`), linear-step constant-depth-overhead simulation between
any two Frege systems (`frege_linear_simulation`), and Shoenfield's 7-rule propositional Frege
system (`shoenfieldSystem`), proved sound and implicationally complete.
-/

public section

namespace CslibFrontier.Logics.Propositional.Frege

open Cslib.Logic.PL Finset

section Formulas

/-- Propositional formulas in the binary language `{¬, ∨, 0, 1}`. -/
inductive BFormula (V : Type*) : Type _ where
  /-- Boolean constant `0` (`false`) or `1` (`true`). -/
  | const (b : Bool)
  /-- Propositional variable. -/
  | var (v : V)
  /-- Negation `¬A`. -/
  | neg (a : BFormula V)
  /-- Binary disjunction `A ∨ B`. -/
  | or (a b : BFormula V)
  deriving DecidableEq

namespace BFormula

variable {V W U : Type*}

/-- Boolean evaluation of a binary formula under a total assignment `α`. -/
@[expose] def eval (α : V → Bool) : BFormula V → Bool
  | const b => b
  | var v => α v
  | neg a => !(a.eval α)
  | or a b => a.eval α || b.eval α

/-- Simultaneous formula substitution `subst σ A`. -/
@[expose] def subst (σ : V → BFormula W) : BFormula V → BFormula W
  | const b => const b
  | var v => σ v
  | neg a => neg (a.subst σ)
  | or a b => or (a.subst σ) (b.subst σ)

/-- Evaluation of a substituted formula equals evaluation under the composed assignment. -/
theorem eval_subst (α : W → Bool) (σ : V → BFormula W) (f : BFormula V) :
    (f.subst σ).eval α = f.eval (fun v => (σ v).eval α) := by
  induction f with
  | const b => rfl
  | var v => rfl
  | neg a ih => simp [subst, eval, ih]
  | or a b iha ihb => simp [subst, eval, iha, ihb]

/-- Composition of substitutions. -/
theorem subst_subst (σ : V → BFormula W) (τ : W → BFormula U) (f : BFormula V) :
    (f.subst σ).subst τ = f.subst (fun v => (σ v).subst τ) := by
  induction f with
  | const _ => rfl
  | var _ => rfl
  | neg a ih => simp [subst, ih]
  | or a b iha ihb => simp [subst, iha, ihb]

/-- Identity substitution is a no-op. -/
@[simp] theorem subst_var (f : BFormula V) : f.subst var = f := by
  induction f with
  | const _ => rfl
  | var _ => rfl
  | neg a ih => simp [subst, ih]
  | or a b iha ihb => simp [subst, iha, ihb]

/-- Structural size (number of AST nodes, always `≥ 1`). -/
@[expose] def size : BFormula V → ℕ
  | const _ => 1
  | var _ => 1
  | neg a => 1 + a.size
  | or a b => 1 + a.size + b.size

theorem size_pos (f : BFormula V) : 0 < f.size := by
  cases f <;> simp [size]

/-- Variables occurring syntactically in a formula. -/
@[expose] def vars [DecidableEq V] : BFormula V → Finset V
  | const _ => ∅
  | var v => {v}
  | neg a => a.vars
  | or a b => a.vars ∪ b.vars

/-- `subst` agrees if substitutions agree on `f.vars`. -/
theorem subst_congr [DecidableEq V] {σ τ : V → BFormula W} {f : BFormula V}
    (h : ∀ v ∈ f.vars, σ v = τ v) : f.subst σ = f.subst τ := by
  induction f with
  | const _ => rfl
  | var v => exact h v (by simp [vars])
  | neg a ih => exact congrArg neg (ih h)
  | or a b iha ihb =>
    exact congrArg₂ or (iha fun v hv => h v (Finset.mem_union_left _ hv))
      (ihb fun v hv => h v (Finset.mem_union_right _ hv))

/-- `eval` agrees if assignments agree on `f.vars`. -/
theorem eval_congr [DecidableEq V] {α β : V → Bool} {f : BFormula V}
    (h : ∀ v ∈ f.vars, α v = β v) : f.eval α = f.eval β := by
  induction f with
  | const _ => rfl
  | var v => exact h v (by simp [vars])
  | neg a ih => simp [eval, ih h]
  | or a b iha ihb =>
    simp [eval, iha fun v hv => h v (Finset.mem_union_left _ hv),
      ihb fun v hv => h v (Finset.mem_union_right _ hv)]

/-- Variables of a substituted formula are the union of variables of images. -/
theorem vars_subst [DecidableEq V] [DecidableEq W] (σ : V → BFormula W) (f : BFormula V) :
    (f.subst σ).vars = f.vars.biUnion (fun v => (σ v).vars) := by
  induction f with
  | const _ => simp [subst, vars]
  | var v => simp [subst, vars]
  | neg a ih => simpa [subst, vars] using ih
  | or a b iha ihb => rw [subst, vars, vars, Finset.union_biUnion, iha, ihb]

/-- All subformulas of a binary formula `f`. -/
@[expose] def subformulas [DecidableEq V] : BFormula V → Finset (BFormula V)
  | const b => {const b}
  | var v => {var v}
  | neg a => insert (neg a) a.subformulas
  | or a b => insert (or a b) (a.subformulas ∪ b.subformulas)

theorem self_mem_subformulas [DecidableEq V] (f : BFormula V) : f ∈ f.subformulas := by
  cases f <;> simp [subformulas]

theorem subformulas_trans [DecidableEq V] {f g h : BFormula V}
    (hfg : f ∈ g.subformulas) (hgh : g ∈ h.subformulas) : f ∈ h.subformulas := by
  induction h with
  | const b =>
    simp only [subformulas, Finset.mem_singleton] at hgh
    exact hgh ▸ hfg
  | var v =>
    simp only [subformulas, Finset.mem_singleton] at hgh
    exact hgh ▸ hfg
  | neg a ih =>
    simp only [subformulas, Finset.mem_insert] at hgh ⊢
    rcases hgh with rfl | hgh
    · exact Finset.mem_insert.1 hfg
    · exact Or.inr (ih hgh)
  | or a b iha ihb =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hgh ⊢
    rcases hgh with rfl | hga | hgb
    · rcases Finset.mem_insert.1 hfg with rfl | hfg'
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_union.1 hfg')
    · exact Or.inr (Or.inl (iha hga))
    · exact Or.inr (Or.inr (ihb hgb))

theorem card_subformulas_le_size [DecidableEq V] (f : BFormula V) :
    #f.subformulas ≤ f.size := by
  induction f with
  | const _ => simp [subformulas, size]
  | var _ => simp [subformulas, size]
  | neg a ih =>
    calc #(insert (neg a) a.subformulas) ≤ #a.subformulas + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + a.size := by omega
  | or a b iha ihb =>
    calc #(insert (or a b) (a.subformulas ∪ b.subformulas))
        ≤ #(a.subformulas ∪ b.subformulas) + 1 := Finset.card_insert_le _ _
      _ ≤ #a.subformulas + #b.subformulas + 1 := by
          have := Finset.card_union_le a.subformulas b.subformulas; omega
      _ ≤ 1 + a.size + b.size := by omega

/-- Top-level connective context for counting alternations between `¬` and `∨`. -/
inductive TopOp where
  /-- No enclosing connective. -/
  | none
  /-- Enclosing negation. -/
  | neg
  /-- Enclosing disjunction. -/
  | or
  deriving DecidableEq

/-- Auxiliary alternation-depth counter given the enclosing connective. -/
@[expose] def altDepthAux : TopOp → BFormula V → ℕ
  | _, const _ => 0
  | _, var _ => 0
  | .neg, neg a => altDepthAux .neg a
  | _, neg a => 1 + altDepthAux .neg a
  | .or, or a b => max (altDepthAux .or a) (altDepthAux .or b)
  | _, or a b => 1 + max (altDepthAux .or a) (altDepthAux .or b)

/-- **Alternation depth** of a binary formula `f`: the maximum number of
alternations between `∨` and `¬` along any root-to-leaf path (constants and variables have depth
`0`). -/
@[expose] def altDepth (f : BFormula V) : ℕ :=
  altDepthAux .none f

private theorem altDepthAux_le_altDepth (op : TopOp) (f : BFormula V) :
    altDepthAux op f ≤ f.altDepth := by
  cases op <;> cases f <;> simp [altDepth, altDepthAux]

/-- Substitution never decreases alternation depth. -/
theorem altDepthAux_le_subst (op : TopOp) (σ : V → BFormula W) (f : BFormula V) :
    altDepthAux op f ≤ altDepthAux op (f.subst σ) := by
  induction f generalizing op with
  | const _ => simp [subst, altDepthAux]
  | var _ => simp [subst, altDepthAux]
  | neg a ih =>
    cases op <;> simp only [subst, altDepthAux]
    · exact Nat.add_le_add_left (ih .neg) 1
    · exact ih .neg
    · exact Nat.add_le_add_left (ih .neg) 1
  | or a b iha ihb =>
    cases op <;> simp only [subst, altDepthAux]
    · exact Nat.add_le_add_left (max_le_max (iha .or) (ihb .or)) 1
    · exact Nat.add_le_add_left (max_le_max (iha .or) (ihb .or)) 1
    · exact max_le_max (iha .or) (ihb .or)

/-- Substitution never decreases `altDepth`. -/
theorem altDepth_le_subst (σ : V → BFormula W) (f : BFormula V) :
    f.altDepth ≤ (f.subst σ).altDepth :=
  altDepthAux_le_subst .none σ f

/-- Substitution adds at most the maximum depth of substituted formulas. -/
theorem altDepthAux_subst_le [DecidableEq V] (op : TopOp) (σ : V → BFormula W)
    (f : BFormula V) (k : ℕ) (hσ : ∀ v ∈ f.vars, (σ v).altDepth ≤ k) :
    altDepthAux op (f.subst σ) ≤ altDepthAux op f + k := by
  induction f generalizing op with
  | const _ => simp [subst, altDepthAux]
  | var v =>
    simp only [subst, altDepthAux, zero_add]
    exact (altDepthAux_le_altDepth op (σ v)).trans (hσ v (by simp [vars]))
  | neg a ih =>
    have h := ih .neg hσ
    cases op <;> simp only [subst, altDepthAux] <;> omega
  | or a b iha ihb =>
    have ha := iha .or fun v hv => hσ v (Finset.mem_union_left _ hv)
    have hb := ihb .or fun v hv => hσ v (Finset.mem_union_right _ hv)
    cases op <;> simp only [subst, altDepthAux] <;> omega

/-- Substitution increases `altDepth` by at most `k` when every substituted formula has depth
`≤ k`. -/
theorem altDepth_subst_le [DecidableEq V] (σ : V → BFormula W) (f : BFormula V) (k : ℕ)
    (hσ : ∀ v ∈ f.vars, (σ v).altDepth ≤ k) :
    (f.subst σ).altDepth ≤ f.altDepth + k :=
  altDepthAux_subst_le .none σ f k hσ

/-- Auxiliary `∨`-layer depth: when `inOr = true`, adjacent `∨` nodes are merged into the same
layer. -/
@[expose] def orDepthAux : Bool → BFormula V → ℕ
  | _, const _ => 0
  | _, var _ => 0
  | _, neg a => orDepthAux false a
  | true, or a b => max (orDepthAux true a) (orDepthAux true b)
  | false, or a b => 1 + max (orDepthAux true a) (orDepthAux true b)

/-- Number of merged `∨`-layers of a binary formula (negations do not add a layer). -/
@[expose] def orDepth (f : BFormula V) : ℕ :=
  orDepthAux false f

/-- `orDepth` is bounded above by `altDepth`. -/
theorem orDepth_le_altDepth (f : BFormula V) : f.orDepth ≤ f.altDepth := by
  suffices h : orDepthAux false f ≤ altDepthAux .neg f ∧ orDepthAux true f ≤ altDepthAux .or f from
    h.1.trans (altDepthAux_le_altDepth .neg f)
  induction f with
  | const _ => simp [orDepthAux, altDepthAux]
  | var _ => simp [orDepthAux, altDepthAux]
  | neg a ih =>
    refine ⟨?_, ?_⟩
    · simpa [orDepthAux, altDepthAux] using ih.1
    · simp only [orDepthAux, altDepthAux]
      have := ih.1; omega
  | or a b iha ihb =>
    refine ⟨?_, ?_⟩
    · simp only [orDepthAux, altDepthAux]
      have := iha.2; have := ihb.2; omega
    · simp only [orDepthAux, altDepthAux]
      exact max_le_max iha.2 ihb.2

/-- Encode a literal as a binary formula: `(v, true) ↦ var v`, `(v, false) ↦ neg (var v)`. -/
def literalToBFormula (l : Literal V) : BFormula V :=
  if l.2 then var l.1 else neg (var l.1)

/-- Encode a clause as a right-nested disjunction of its literals (`[] ↦ const false`). -/
def clauseToBFormula : Clause V → BFormula V
  | [] => const false
  | [l] => literalToBFormula l
  | l :: l' :: rest => or (literalToBFormula l) (clauseToBFormula (l' :: rest))

/-- `clauseToBFormula c` evaluates identically to `c`. -/
theorem eval_clauseToBFormula (α : V → Bool) (c : Clause V) :
    (clauseToBFormula c).eval α = c.eval α := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    cases rest with
    | nil =>
      rcases l with ⟨v, b⟩
      cases b <;> cases h : α v <;> simp [clauseToBFormula, literalToBFormula, eval, h]
    | cons l' rest' =>
      have hl : (literalToBFormula l).eval α = Literal.eval α l := by
        rcases l with ⟨v, b⟩
        cases b <;> cases h : α v <;> simp [literalToBFormula, eval, h]
      simp [clauseToBFormula, eval, hl, ih]

/-- The variables of `clauseToBFormula c` are precisely the variables occurring in `c`. -/
theorem vars_clauseToBFormula [DecidableEq V] (c : Clause V) :
    (clauseToBFormula c).vars = c.toFinset.image Prod.fst := by
  induction c with
  | nil => simp [clauseToBFormula, vars]
  | cons l rest ih =>
    have hl : (literalToBFormula l).vars = {l.1} := by
      rcases l with ⟨v, b⟩; cases b <;> simp [literalToBFormula, vars]
    cases rest with
    | nil => simp [clauseToBFormula, hl]
    | cons l' rest' =>
      simp only [clauseToBFormula, vars, hl, ih, List.toFinset_cons, Finset.image_insert,
        Finset.singleton_union]

/-- Every clause encoding has size at most `3 * c.length + 1`. -/
theorem size_clauseToBFormula_le (c : Clause V) :
    (clauseToBFormula c).size ≤ 3 * c.length + 1 := by
  induction c with
  | nil => simp [clauseToBFormula, size]
  | cons l rest ih =>
    have hl : (literalToBFormula l).size ≤ 2 := by
      rcases l with ⟨v, b⟩
      cases b <;> simp [literalToBFormula, size]
    cases rest with
    | nil => simp only [clauseToBFormula, List.length_singleton]; omega
    | cons l' rest' =>
      simp only [clauseToBFormula, size, List.length_cons] at ih ⊢
      omega

/-- Every clause encoding has `altDepth ≤ 2`. -/
theorem altDepth_clauseToBFormula_le (c : Clause V) : (clauseToBFormula c).altDepth ≤ 2 := by
  have haux : ∀ c : Clause V, altDepthAux .or (clauseToBFormula c) ≤ 1 := by
    intro c
    induction c with
    | nil => simp [clauseToBFormula, altDepthAux]
    | cons l rest ih =>
      have hl : altDepthAux .or (literalToBFormula l) ≤ 1 := by
        rcases l with ⟨v, b⟩
        cases b <;> simp [literalToBFormula, altDepthAux]
      cases rest with
      | nil => exact hl
      | cons l' rest' =>
        simp only [clauseToBFormula, altDepthAux]
        exact max_le hl ih
  cases c with
  | nil => simp [clauseToBFormula, altDepth, altDepthAux]
  | cons l rest =>
    cases rest with
    | nil =>
      rcases l with ⟨v, b⟩
      cases b <;> simp [clauseToBFormula, literalToBFormula, altDepth, altDepthAux]
    | cons l' rest' =>
      have h1 := haux (l :: l' :: rest')
      simp only [clauseToBFormula, altDepth, altDepthAux] at h1 ⊢
      omega

/-- The set of binary formulas encoding all clauses of a CNF `F`. -/
@[expose] def cnfToBFormulaSet (F : CNF V) : Set (BFormula V) :=
  {A | ∃ c ∈ F, A = clauseToBFormula c}

end BFormula

end Formulas

/-! ### Frege rules, Frege systems, and derivations -/

section FregeSystems

open BFormula

/-- A **Frege rule**: a finite list of premise schemas and a conclusion
schema over schematic variables `ℕ`. -/
@[ext]
structure FregeRule where
  /-- Schematic premises `A₁, ..., A_b`. -/
  premises : List (BFormula ℕ)
  /-- Schematic conclusion `A₀`. -/
  concl : BFormula ℕ

/-- A Frege rule is **sound** if `A₁, ..., A_b ⊨ A₀`. -/
def FregeRule.IsSound (r : FregeRule) : Prop :=
  ∀ α : ℕ → Bool, (∀ p ∈ r.premises, p.eval α = true) → r.concl.eval α = true

/-- A **`P`-Frege proof** from axiom set `ℱ` is a sequence `π` where each
line `π[i]` either belongs to `ℱ` or follows from earlier lines `π[j]` (`j < i`) by substituting
into a rule of `P`. -/
@[expose] def IsFregeProof {V : Type*} (P : List FregeRule) (ℱ : Set (BFormula V))
    (π : List (BFormula V)) : Prop :=
  ∀ i : Fin π.length,
    π[i.1] ∈ ℱ ∨
      ∃ r ∈ P, ∃ α : ℕ → BFormula V,
        π[i.1] = r.concl.subst α ∧
        ∀ p ∈ r.premises, ∃ j : Fin π.length, j < i ∧ π[j.1] = p.subst α

/-- A **`P`-Frege proof of `A` from `ℱ`**: `IsFregeProof P ℱ π` with `A ∈ π`. -/
@[expose] def IsFregeProofOf {V : Type*} (P : List FregeRule) (ℱ : Set (BFormula V))
    (A : BFormula V) (π : List (BFormula V)) : Prop :=
  IsFregeProof P ℱ π ∧ A ∈ π

/-- A **`P`-Frege refutation of `ℱ`**: a proof of `⊥` (`const false`). -/
@[expose] def IsFregeRefutation {V : Type*} (P : List FregeRule) (ℱ : Set (BFormula V))
    (π : List (BFormula V)) : Prop :=
  IsFregeProofOf P ℱ (BFormula.const false) π

/-- Soundness of `IsFregeProof` when all rules in `P` are sound. -/
theorem IsFregeProof.sound {V : Type*} {P : List FregeRule} {ℱ : Set (BFormula V)}
    {π : List (BFormula V)} (hsound : ∀ r ∈ P, r.IsSound) (hπ : IsFregeProof P ℱ π)
    {β : V → Bool} (hℱ : ∀ A ∈ ℱ, A.eval β = true) (i : Fin π.length) :
    π[i].eval β = true := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases hπ i with hmem | ⟨r, hrP, α, hconcl, hprem⟩
    · exact hℱ _ hmem
    · change (π[i.1]).eval β = true
      rw [hconcl, BFormula.eval_subst]
      apply hsound r hrP
      intro p hp
      obtain ⟨j, hj, hjEq⟩ := hprem p hp
      have := ih j hj
      change (π[j.1]).eval β = true at this
      rwa [hjEq, BFormula.eval_subst] at this

/-- Concatenating two `P`-Frege proofs yields a `P`-Frege proof. -/
theorem IsFregeProof.append {V : Type*} {P : List FregeRule} {ℱ : Set (BFormula V)}
    {π₁ π₂ : List (BFormula V)} (h₁ : IsFregeProof P ℱ π₁) (h₂ : IsFregeProof P ℱ π₂) :
    IsFregeProof P ℱ (π₁ ++ π₂) := by
  intro ⟨i, hi⟩
  by_cases hlt : i < π₁.length
  · rw [List.getElem_append_left hlt]
    rcases h₁ ⟨i, hlt⟩ with hm | ⟨r, hr, α, hc, hp⟩
    · exact Or.inl hm
    · refine Or.inr ⟨r, hr, α, hc, fun p hpm => ?_⟩
      obtain ⟨⟨j, hj⟩, hji, hjEq⟩ := hp p hpm
      refine ⟨⟨j, by simp; omega⟩, hji, ?_⟩
      rwa [List.getElem_append_left hj]
  · have hge : π₁.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - π₁.length < π₂.length := by simp at hi; omega
    rw [List.getElem_append_right hge]
    rcases h₂ ⟨i - π₁.length, hi₂⟩ with hm | ⟨r, hr, α, hc, hp⟩
    · exact Or.inl hm
    · refine Or.inr ⟨r, hr, α, hc, fun p hpm => ?_⟩
      obtain ⟨⟨j, hj⟩, hji, hjEq⟩ := hp p hpm
      refine ⟨⟨π₁.length + j, by simp; omega⟩, ?_, ?_⟩
      · exact Nat.add_lt_of_lt_sub' hji
      · rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hjEq

/-- Enlarging the axiom set preserves `IsFregeProof`. -/
theorem IsFregeProof.mono_hyp {V : Type*} {P : List FregeRule} {ℱ ℱ' : Set (BFormula V)}
    {π : List (BFormula V)} (hπ : IsFregeProof P ℱ π) (hsub : ℱ ⊆ ℱ') :
    IsFregeProof P ℱ' π := by
  intro i
  rcases hπ i with hm | hstep
  · exact Or.inl (hsub hm)
  · exact Or.inr hstep

/-- Substituting formulas into every line of a `P`-Frege proof gives a `P`-Frege proof from
the substituted axioms. -/
theorem IsFregeProof.subst {V W : Type*} {P : List FregeRule} {ℱ : Set (BFormula V)}
    {π : List (BFormula V)} (hπ : IsFregeProof P ℱ π) (σ : V → BFormula W) :
    IsFregeProof P ((fun A => A.subst σ) '' ℱ) (π.map (BFormula.subst σ)) := by
  intro ⟨i, hi⟩
  have hi' : i < π.length := by simpa using hi
  simp only [List.getElem_map]
  rcases hπ ⟨i, hi'⟩ with hm | ⟨r, hr, α, hc, hp⟩
  · exact Or.inl ⟨π[i], hm, rfl⟩
  · refine Or.inr ⟨r, hr, fun n => (α n).subst σ, ?_, fun p hpm => ?_⟩
    · rw [hc, BFormula.subst_subst]
    · obtain ⟨⟨j, hj⟩, hji, hjEq⟩ := hp p hpm
      refine ⟨⟨j, by simpa using hj⟩, hji, ?_⟩
      simp only [hjEq, BFormula.subst_subst]

/-- A **Frege proof system**: a finite set of sound and implicationally complete
Frege rules over `{¬, ∨, 0, 1}`. -/
structure FregeSystem where
  /-- Finite list of Frege inference rules and axiom schemas. -/
  rules : List FregeRule
  /-- Every rule is semantically sound. -/
  sound : ∀ r ∈ rules, r.IsSound
  /-- Implicational completeness over finite sets of formulas. -/
  complete : ∀ (Γ : Finset (BFormula ℕ)) (A : BFormula ℕ),
    (∀ α : ℕ → Bool, (∀ g ∈ Γ, g.eval α = true) → A.eval α = true) →
    ∃ π : List (BFormula ℕ), IsFregeProofOf rules (↑Γ) A π

/-- Number of steps `κ(π)` of a Frege proof. -/
@[expose] def proofSteps {V : Type*} (π : List (BFormula V)) : ℕ :=
  π.length

/-- Set of distinct subformulas appearing in a Frege proof `π`. -/
@[expose] def proofSubformulas {V : Type*} [DecidableEq V]
    (π : List (BFormula V)) : Finset (BFormula V) :=
  π.toFinset.biUnion BFormula.subformulas

/-- Number of distinct subformulas `ℓ(π)` of a Frege proof. -/
@[expose] def proofSubformulaCount {V : Type*} [DecidableEq V] (π : List (BFormula V)) : ℕ :=
  #(proofSubformulas π)

/-- Maximum alternation depth of lines in a Frege proof. -/
def proofAltDepth {V : Type*} (π : List (BFormula V)) : ℕ :=
  π.foldr (fun f acc => max f.altDepth acc) 0

/-- Maximum syntactic width (number of variables) of lines in a Frege proof. -/
def proofWidth {V : Type*} [DecidableEq V] (π : List (BFormula V)) : ℕ :=
  π.foldr (fun f acc => max #f.vars acc) 0

theorem altDepth_le_proofAltDepth {V : Type*} {π : List (BFormula V)} {f : BFormula V}
    (hf : f ∈ π) : f.altDepth ≤ proofAltDepth π := by
  induction π with
  | nil => simp at hf
  | cons a rest ih =>
    simp only [proofAltDepth, List.foldr_cons]
    rcases List.mem_cons.1 hf with rfl | hf
    · exact le_max_left _ _
    · exact (ih hf).trans (le_max_right _ _)

theorem proofAltDepth_le {V : Type*} {π : List (BFormula V)} {k : ℕ}
    (h : ∀ f ∈ π, f.altDepth ≤ k) : proofAltDepth π ≤ k := by
  induction π with
  | nil => simp [proofAltDepth]
  | cons a rest ih =>
    simp only [proofAltDepth, List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem card_vars_le_proofWidth {V : Type*} [DecidableEq V] {π : List (BFormula V)}
    {f : BFormula V} (hf : f ∈ π) : #f.vars ≤ proofWidth π := by
  induction π with
  | nil => simp at hf
  | cons a rest ih =>
    simp only [proofWidth, List.foldr_cons]
    rcases List.mem_cons.1 hf with rfl | hf
    · exact le_max_left _ _
    · exact (ih hf).trans (le_max_right _ _)

theorem proofWidth_le {V : Type*} [DecidableEq V] {π : List (BFormula V)} {w : ℕ}
    (h : ∀ f ∈ π, #f.vars ≤ w) : proofWidth π ≤ w := by
  induction π with
  | nil => simp [proofWidth]
  | cons a rest ih =>
    simp only [proofWidth, List.foldr_cons]
    exact max_le (h a List.mem_cons_self) (ih fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem proofSteps_le_subformulaCount {V : Type*} [DecidableEq V] {π : List (BFormula V)}
    (hnodup : π.Nodup) : proofSteps π ≤ proofSubformulaCount π := by
  rw [proofSteps, proofSubformulaCount, ← List.toFinset_card_of_nodup hnodup]
  exact Finset.card_le_card fun f hf =>
    Finset.mem_biUnion.2 ⟨f, hf, BFormula.self_mem_subformulas f⟩

/-! ### Linear simulation between Frege systems -/

/-- Replay a `P'`-proof `π_step` from axioms `Γ` on top of an existing `P'`-proof `acc` from `ℱ`,
when every `x ∈ Γ` already appears in `acc`. -/
private theorem fregeProof_replay {V : Type*} {P' : List FregeRule} {ℱ Γ : Set (BFormula V)}
    {acc π_step : List (BFormula V)} (hacc : IsFregeProof P' ℱ acc)
    (hstep : IsFregeProof P' Γ π_step) (hΓ : ∀ x ∈ Γ, x ∈ acc) :
    IsFregeProof P' ℱ (acc ++ π_step) := by
  intro ⟨i, hi⟩
  by_cases hlt : i < acc.length
  · rw [List.getElem_append_left hlt]
    rcases hacc ⟨i, hlt⟩ with hm | ⟨r, hr, α, hc, hp⟩
    · exact Or.inl hm
    · refine Or.inr ⟨r, hr, α, hc, fun p hpm => ?_⟩
      obtain ⟨⟨j, hj⟩, hji, hjEq⟩ := hp p hpm
      refine ⟨⟨j, by simp; omega⟩, hji, ?_⟩
      rwa [List.getElem_append_left hj]
  · have hge : acc.length ≤ i := Nat.le_of_not_lt hlt
    have hi₂ : i - acc.length < π_step.length := by simp at hi; omega
    rw [List.getElem_append_right hge]
    rcases hstep ⟨i - acc.length, hi₂⟩ with hm | ⟨r, hr, α, hc, hp⟩
    · have hmem : π_step[i - acc.length] ∈ acc := hΓ _ hm
      obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hmem
      rcases hacc ⟨j, hj⟩ with hmj | ⟨r, hr, α, hc, hp⟩
      · exact Or.inl (hjEq ▸ hmj)
      · refine Or.inr ⟨r, hr, α, hjEq ▸ hc, fun p hpm => ?_⟩
        obtain ⟨⟨j', hj'⟩, hj'j, hj'Eq⟩ := hp p hpm
        refine ⟨⟨j', by simp; omega⟩, ?_, ?_⟩
        · exact Fin.mk_lt_mk.2 (lt_of_lt_of_le (lt_trans hj'j hj) hge)
        · rwa [List.getElem_append_left hj']
    · refine Or.inr ⟨r, hr, α, hc, fun p hpm => ?_⟩
      obtain ⟨⟨j, hj⟩, hji, hjEq⟩ := hp p hpm
      refine ⟨⟨acc.length + j, by simp; omega⟩, ?_, ?_⟩
      · exact Nat.add_lt_of_lt_sub' hji
      · rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hjEq

/-- **Linear simulation between Frege systems**: For any two Frege systems `P` and `P'` in
`{¬, ∨, 0, 1}`, there exist
constants `c_d, c_κ, c_w` (depending only on `P` and `P'`) such that every `P`-proof `π` of
depth `k` from `ℱ` can be simulated by a `P'`-proof `π'` containing every line of `π`, with
depth `≤ k + c_d`, steps `≤ c_κ * κ(π)`, and width `≤ c_w * w(π)`. -/
theorem frege_linear_simulation (P P' : FregeSystem) :
    ∃ c_d c_κ c_w : ℕ, 1 ≤ c_κ ∧ 1 ≤ c_w ∧
      ∀ {V : Type*} [DecidableEq V] {ℱ : Set (BFormula V)} {π : List (BFormula V)},
        IsFregeProof P.rules ℱ π →
        ∃ π' : List (BFormula V),
          IsFregeProof P'.rules ℱ π' ∧
          (∀ A ∈ π, A ∈ π') ∧
          proofAltDepth π' ≤ proofAltDepth π + c_d ∧
          proofSteps π' ≤ c_κ * proofSteps π ∧
          proofWidth π' ≤ c_w * proofWidth π := by
  classical
  have hsim_ex : ∀ r ∈ P.rules, ∃ p : List (BFormula ℕ),
      IsFregeProofOf P'.rules (↑r.premises.toFinset) r.concl p := fun r hr =>
    P'.complete r.premises.toFinset r.concl fun α hα =>
      P.sound r hr α fun p hp => hα p (List.mem_toFinset.2 hp)
  choose sim hsim using hsim_ex
  let c_d : ℕ := P.rules.attach.foldr (fun r acc => max (proofAltDepth (sim r.1 r.2)) acc) 0
  let c_κ : ℕ := P.rules.attach.foldr (fun r acc => max (sim r.1 r.2).length acc) 1
  let c_w : ℕ := P.rules.attach.foldr (fun r acc => max (proofWidth (sim r.1 r.2)) acc) 1
  have hc_κ : 1 ≤ c_κ := by
    suffices ∀ l : List {r // r ∈ P.rules},
        1 ≤ l.foldr (fun r acc => max (sim r.1 r.2).length acc) 1 from this _
    intro l; induction l with
    | nil => exact le_rfl
    | cons _ _ ih => exact ih.trans (le_max_right _ _)
  have hc_w : 1 ≤ c_w := by
    suffices ∀ l : List {r // r ∈ P.rules},
        1 ≤ l.foldr (fun r acc => max (proofWidth (sim r.1 r.2)) acc) 1 from this _
    intro l; induction l with
    | nil => exact le_rfl
    | cons _ _ ih => exact ih.trans (le_max_right _ _)
  have hsim_d : ∀ r (hr : r ∈ P.rules), proofAltDepth (sim r hr) ≤ c_d := by
    intro r hr
    suffices ∀ l : List {x // x ∈ P.rules}, ∀ x ∈ l,
        proofAltDepth (sim x.1 x.2) ≤ l.foldr (fun y acc => max (proofAltDepth (sim y.1 y.2)) acc) 0
      from this P.rules.attach ⟨r, hr⟩ (List.mem_attach _ _)
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  have hsim_κ : ∀ r (hr : r ∈ P.rules), (sim r hr).length ≤ c_κ := by
    intro r hr
    suffices ∀ l : List {x // x ∈ P.rules}, ∀ x ∈ l,
        (sim x.1 x.2).length ≤ l.foldr (fun y acc => max (sim y.1 y.2).length acc) 1
      from this P.rules.attach ⟨r, hr⟩ (List.mem_attach _ _)
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  have hsim_w : ∀ r (hr : r ∈ P.rules), proofWidth (sim r hr) ≤ c_w := by
    intro r hr
    suffices ∀ l : List {x // x ∈ P.rules}, ∀ x ∈ l,
        proofWidth (sim x.1 x.2) ≤ l.foldr (fun y acc => max (proofWidth (sim y.1 y.2)) acc) 1
      from this P.rules.attach ⟨r, hr⟩ (List.mem_attach _ _)
    intro l; induction l with
    | nil => simp
    | cons a rest ih =>
      intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  refine ⟨c_d, c_κ, c_w, hc_κ, hc_w, ?_⟩
  intro V _ ℱ π hπ
  have hvar_d : ∀ {f : BFormula ℕ} {α : ℕ → BFormula V} {v : ℕ},
      v ∈ f.vars → (α v).altDepth ≤ (f.subst α).altDepth := by
    intro f α v hv
    induction f with
    | const _ => simp [vars] at hv
    | var u =>
      simp only [vars, Finset.mem_singleton] at hv
      subst hv; exact le_rfl
    | neg a ih =>
      have h1 := ih hv
      have h2 : (a.subst α).altDepth ≤ ((neg a).subst α).altDepth := by
        simp only [subst, altDepth, altDepthAux]
        cases ha : a.subst α <;> simp [altDepthAux]
      exact h1.trans h2
    | or a b iha ihb =>
      have hle_or : ∀ x y : BFormula V, x.altDepth ≤ (or x y).altDepth ∧
          y.altDepth ≤ (or x y).altDepth := by
        intro x y
        constructor <;> cases x <;> cases y <;> simp [altDepth, altDepthAux] <;> omega
      rcases Finset.mem_union.1 hv with hva | hvb
      · exact (iha hva).trans (hle_or _ _).1
      · exact (ihb hvb).trans (hle_or _ _).2
  have hvar_w : ∀ {f : BFormula ℕ} {α : ℕ → BFormula V} {v : ℕ},
      v ∈ f.vars → #(α v).vars ≤ #(f.subst α).vars := by
    intro f α v hv
    rw [vars_subst]
    exact Finset.card_le_card (Finset.subset_biUnion_of_mem (fun u => (α u).vars) hv)
  suffices hpref : ∀ m (hm : m ≤ π.length),
      ∃ π' : List (BFormula V),
        IsFregeProof P'.rules ℱ π' ∧
        (∀ i : Fin m, π[i.1]'(lt_of_lt_of_le i.2 hm) ∈ π') ∧
        proofAltDepth π' ≤ proofAltDepth π + c_d ∧
        π'.length ≤ c_κ * m ∧
        proofWidth π' ≤ c_w * proofWidth π by
    obtain ⟨π', h1, h2, h3, h4, h5⟩ := hpref π.length le_rfl
    refine ⟨π', h1, fun A hA => ?_, h3, h4, h5⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    exact h2 ⟨i, hi⟩
  intro m hm
  induction m with
  | zero =>
    exact ⟨[], fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [proofAltDepth], by simp,
      by simp [proofWidth]⟩
  | succ m ih =>
    obtain ⟨π', hπ', hmem', hd', hlen', hw'⟩ := ih (Nat.le_of_succ_le hm)
    rcases hπ ⟨m, hm⟩ with hℱ | ⟨r, hrP, α, hconcl, hprem⟩
    · have hsingle : IsFregeProof P'.rules ℱ [π[m]] := fun ⟨i, hi⟩ => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact Or.inl hℱ
      refine ⟨π' ++ [π[m]], hπ'.append hsingle, fun ⟨i, hi⟩ => ?_, ?_, ?_, ?_⟩
      · by_cases hlt : i < m
        · exact List.mem_append_left _ (hmem' ⟨i, hlt⟩)
        · have heq : i = m := by omega
          subst heq; exact List.mem_append_right _ List.mem_cons_self
      · apply proofAltDepth_le; intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact (altDepth_le_proofAltDepth hf).trans hd'
        · have hfeq := List.mem_singleton.1 hf
          rw [hfeq]
          exact (altDepth_le_proofAltDepth (List.getElem_mem hm)).trans (Nat.le_add_right _ _)
      · simp only [List.length_append, List.length_singleton]
        nlinarith
      · apply proofWidth_le; intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact (card_vars_le_proofWidth hf).trans hw'
        · have hfeq := List.mem_singleton.1 hf
          rw [hfeq]
          exact (card_vars_le_proofWidth (List.getElem_mem hm)).trans
            (Nat.le_mul_of_pos_left _ hc_w)
    · let usedVars : Finset ℕ := r.concl.vars ∪ r.premises.toFinset.biUnion BFormula.vars
      let α' : ℕ → BFormula V := fun v => if v ∈ usedVars then α v else BFormula.const false
      have hα'_concl : r.concl.subst α' = π[m] := by
        rw [hconcl]
        exact BFormula.subst_congr fun v hv => by simp [α', usedVars, hv]
      have hα'_prem : ∀ p ∈ r.premises, p.subst α' = p.subst α := fun p hp =>
        BFormula.subst_congr fun v hv => by
          have hmem : v ∈ usedVars := Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨p, List.mem_toFinset.2 hp, hv⟩)
          simp [α', hmem]
      have hα'_d : ∀ v : ℕ, (α' v).altDepth ≤ proofAltDepth π := by
        intro v
        by_cases hv : v ∈ usedVars
        · simp only [α', hv, ↓reduceIte]
          rcases Finset.mem_union.1 hv with hvc | hvp
          · exact (hvar_d hvc).trans (hconcl ▸ altDepth_le_proofAltDepth (List.getElem_mem hm))
          · obtain ⟨p, hp, hvp'⟩ := Finset.mem_biUnion.1 hvp
            obtain ⟨j, -, hjEq⟩ := hprem p (List.mem_toFinset.1 hp)
            exact (hvar_d hvp').trans (hjEq ▸ altDepth_le_proofAltDepth (List.getElem_mem j.2))
        · simp [α', hv, altDepth, altDepthAux]
      have hα'_w : ∀ v : ℕ, #(α' v).vars ≤ proofWidth π := by
        intro v
        by_cases hv : v ∈ usedVars
        · simp only [α', hv, ↓reduceIte]
          rcases Finset.mem_union.1 hv with hvc | hvp
          · exact (hvar_w hvc).trans (hconcl ▸ card_vars_le_proofWidth (List.getElem_mem hm))
          · obtain ⟨p, hp, hvp'⟩ := Finset.mem_biUnion.1 hvp
            obtain ⟨j, -, hjEq⟩ := hprem p (List.mem_toFinset.1 hp)
            exact (hvar_w hvp').trans (hjEq ▸ card_vars_le_proofWidth (List.getElem_mem j.2))
        · simp [α', hv, vars]
      let step := (sim r hrP).map (BFormula.subst α')
      have hstep_proof :
          IsFregeProof P'.rules ((fun A : BFormula ℕ => A.subst α') '' ↑r.premises.toFinset) step :=
        (hsim r hrP).1.subst α'
      have hstep_hyps :
          ∀ x ∈ (fun A : BFormula ℕ => A.subst α') '' ↑r.premises.toFinset, x ∈ π' := by
        rintro _ ⟨p, hp, rfl⟩
        dsimp only
        rw [hα'_prem p (List.mem_toFinset.1 hp)]
        obtain ⟨⟨j, hj⟩, hjm, hjEq⟩ := hprem p (List.mem_toFinset.1 hp)
        exact hjEq ▸ hmem' ⟨j, hjm⟩
      refine ⟨π' ++ step, fregeProof_replay hπ' hstep_proof hstep_hyps,
        fun ⟨i, hi⟩ => ?_, ?_, ?_, ?_⟩
      · by_cases hlt : i < m
        · exact List.mem_append_left _ (hmem' ⟨i, hlt⟩)
        · have heq : i = m := by omega
          subst heq
          refine List.mem_append_right _ ?_
          rw [← hα'_concl]
          exact List.mem_map_of_mem (hsim r hrP).2
      · apply proofAltDepth_le; intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact (altDepth_le_proofAltDepth hf).trans hd'
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
          have h1 := altDepth_subst_le α' g (proofAltDepth π) (fun v _ => hα'_d v)
          have h2 := (altDepth_le_proofAltDepth hg).trans (hsim_d r hrP)
          omega
      · simp only [List.length_append, step, List.length_map]
        have hlen_sim := hsim_κ r hrP
        nlinarith
      · apply proofWidth_le; intro f hf
        rcases List.mem_append.1 hf with hf | hf
        · exact (card_vars_le_proofWidth hf).trans hw'
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
          rw [vars_subst]
          calc #(g.vars.biUnion fun v => (α' v).vars)
              ≤ ∑ v ∈ g.vars, #(α' v).vars := Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ g.vars, proofWidth π := Finset.sum_le_sum fun v _ => hα'_w v
            _ = #g.vars * proofWidth π := by simp
            _ ≤ c_w * proofWidth π :=
                Nat.mul_le_mul_right _ ((card_vars_le_proofWidth hg).trans (hsim_w r hrP))

/-! ### Shoenfield's Frege system: soundness and implicational completeness -/

section Shoenfield

/-- Shoenfield's propositional rules in `{¬, ∨, 0, 1}`. -/
@[expose] def shoenfieldRules : List FregeRule :=
  [ ⟨[], (var 0).neg.or (var 0)⟩,
    ⟨[var 0], (var 1).or (var 0)⟩,
    ⟨[(var 0).or (var 1), (var 0).neg.or (var 2)], (var 1).or (var 2)⟩,
    ⟨[(var 0).or (var 0)], var 0⟩,
    ⟨[((var 0).or (var 1)).or (var 2)], (var 0).or ((var 1).or (var 2))⟩,
    ⟨[], const true⟩,
    ⟨[], (const false).neg⟩ ]

/-- Every rule of `shoenfieldRules` is semantically sound. -/
theorem shoenfieldRules_sound : ∀ r ∈ shoenfieldRules, r.IsSound := by
  intro r hr α hprem
  simp only [shoenfieldRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases h : α 0 <;> simp [BFormula.eval, h]
  · have h0 := hprem (var 0) List.mem_cons_self
    simp only [BFormula.eval] at h0 ⊢; simp [h0]
  · have h1 := hprem ((var 0).or (var 1)) List.mem_cons_self
    have h2 := hprem ((var 0).neg.or (var 2)) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [BFormula.eval] at h1 h2 ⊢
    cases h0 : α 0 <;> simp_all
  · have h0 := hprem ((var 0).or (var 0)) List.mem_cons_self
    simpa [BFormula.eval] using h0
  · have h0 := hprem (((var 0).or (var 1)).or (var 2)) List.mem_cons_self
    simp only [BFormula.eval] at h0 ⊢
    cases h1 : α 0 <;> cases h2 : α 1 <;> cases h3 : α 2 <;> simp_all
  · rfl
  · rfl

private def ShDerives {V : Type*} (Γ : Set (BFormula V)) (A : BFormula V) : Prop :=
  ∃ π : List (BFormula V), IsFregeProofOf shoenfieldRules Γ A π

private theorem sh_hyp {V : Type*} {Γ : Set (BFormula V)} {A : BFormula V} (h : A ∈ Γ) :
    ShDerives Γ A :=
  ⟨[A], fun ⟨i, hi⟩ => by
    have : i = 0 := by simp at hi; omega
    subst this; exact Or.inl h, List.mem_cons_self⟩

private theorem sh_mono {V : Type*} {Γ Δ : Set (BFormula V)} {A : BFormula V}
    (h : ShDerives Γ A) (hsub : Γ ⊆ Δ) : ShDerives Δ A :=
  let ⟨π, hπ, hA⟩ := h; ⟨π, hπ.mono_hyp hsub, hA⟩

private theorem sh_ax0 {V : Type*} {Γ : Set (BFormula V)} {r : FregeRule}
    (hr : r ∈ shoenfieldRules) (hprem : r.premises = []) (α : ℕ → BFormula V) :
    ShDerives Γ (r.concl.subst α) :=
  ⟨[r.concl.subst α], fun ⟨i, hi⟩ => by
    have : i = 0 := by simp at hi; omega
    subst this; exact Or.inr ⟨r, hr, α, rfl, by simp [hprem]⟩, List.mem_cons_self⟩

private theorem sh_step1 {V : Type*} {Γ : Set (BFormula V)} {r : FregeRule}
    (hr : r ∈ shoenfieldRules) {p : BFormula ℕ} (hprem : r.premises = [p])
    (α : ℕ → BFormula V) (h1 : ShDerives Γ (p.subst α)) :
    ShDerives Γ (r.concl.subst α) := by
  obtain ⟨π, hπ, hmem⟩ := h1
  obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hmem
  refine ⟨π ++ [r.concl.subst α], ?_, List.mem_append_right _ List.mem_cons_self⟩
  intro ⟨i, hi⟩
  by_cases hlt : i < π.length
  · rw [List.getElem_append_left hlt]
    rcases hπ ⟨i, hlt⟩ with hm | ⟨r', hr', α', hc', hp'⟩
    · exact Or.inl hm
    · refine Or.inr ⟨r', hr', α', hc', fun q hq => ?_⟩
      obtain ⟨⟨k, hk⟩, hki, hkEq⟩ := hp' q hq
      exact ⟨⟨k, by simp; omega⟩, hki, by rwa [List.getElem_append_left hk]⟩
  · have heq : i = π.length := by simp at hi; omega
    subst heq
    rw [List.getElem_append_right le_rfl]
    refine Or.inr ⟨r, hr, α, by simp, fun q hq => ?_⟩
    rw [hprem, List.mem_singleton] at hq; subst hq
    exact ⟨⟨j, by simp; omega⟩, hj, by rwa [List.getElem_append_left hj]⟩

private theorem sh_step2 {V : Type*} {Γ : Set (BFormula V)} {r : FregeRule}
    (hr : r ∈ shoenfieldRules) {p₁ p₂ : BFormula ℕ} (hprem : r.premises = [p₁, p₂])
    (α : ℕ → BFormula V) (h1 : ShDerives Γ (p₁.subst α)) (h2 : ShDerives Γ (p₂.subst α)) :
    ShDerives Γ (r.concl.subst α) := by
  obtain ⟨π₁, hπ₁, hmem₁⟩ := h1
  obtain ⟨π₂, hπ₂, hmem₂⟩ := h2
  set π := π₁ ++ π₂
  have hπ : IsFregeProof shoenfieldRules Γ π := hπ₁.append hπ₂
  have hm₁ : p₁.subst α ∈ π := List.mem_append_left π₂ hmem₁
  have hm₂ : p₂.subst α ∈ π := List.mem_append_right π₁ hmem₂
  obtain ⟨j₁, hj₁, hj₁Eq⟩ := List.getElem_of_mem hm₁
  obtain ⟨j₂, hj₂, hj₂Eq⟩ := List.getElem_of_mem hm₂
  refine ⟨π ++ [r.concl.subst α], ?_, List.mem_append_right _ List.mem_cons_self⟩
  intro ⟨i, hi⟩
  by_cases hlt : i < π.length
  · rw [List.getElem_append_left hlt]
    rcases hπ ⟨i, hlt⟩ with hm | ⟨r', hr', α', hc', hp'⟩
    · exact Or.inl hm
    · refine Or.inr ⟨r', hr', α', hc', fun q hq => ?_⟩
      obtain ⟨⟨k, hk⟩, hki, hkEq⟩ := hp' q hq
      exact ⟨⟨k, by simp; omega⟩, hki, by rwa [List.getElem_append_left hk]⟩
  · have heq : i = π.length := by simp at hi; omega
    subst heq
    rw [List.getElem_append_right le_rfl]
    refine Or.inr ⟨r, hr, α, by simp, fun q hq => ?_⟩
    rw [hprem, List.mem_cons, List.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact ⟨⟨j₁, by simp; omega⟩, hj₁, by rwa [List.getElem_append_left hj₁]⟩
    · exact ⟨⟨j₂, by simp; omega⟩, hj₂, by rwa [List.getElem_append_left hj₂]⟩

private theorem sh_em {V : Type*} (Γ : Set (BFormula V)) (A : BFormula V) :
    ShDerives Γ (A.neg.or A) :=
  sh_ax0 (r := ⟨[], (var 0).neg.or (var 0)⟩) (by simp [shoenfieldRules]) rfl (fun _ => A)

private theorem sh_true {V : Type*} (Γ : Set (BFormula V)) : ShDerives Γ (const true) :=
  sh_ax0 (r := ⟨[], const true⟩) (by simp [shoenfieldRules]) rfl (fun _ => const true)

private theorem sh_notFalse {V : Type*} (Γ : Set (BFormula V)) : ShDerives Γ (const false).neg :=
  sh_ax0 (r := ⟨[], (const false).neg⟩) (by simp [shoenfieldRules]) rfl (fun _ => const false)

private theorem sh_weaken {V : Type*} {Γ : Set (BFormula V)} {A B : BFormula V}
    (h : ShDerives Γ A) : ShDerives Γ (B.or A) :=
  sh_step1 (r := ⟨[var 0], (var 1).or (var 0)⟩) (by simp [shoenfieldRules]) rfl
    (fun n => if n = 0 then A else B) h

private theorem sh_cut {V : Type*} {Γ : Set (BFormula V)} {A B C : BFormula V}
    (h1 : ShDerives Γ (A.or B)) (h2 : ShDerives Γ (A.neg.or C)) : ShDerives Γ (B.or C) :=
  sh_step2 (r := ⟨[(var 0).or (var 1), (var 0).neg.or (var 2)], (var 1).or (var 2)⟩)
    (by simp [shoenfieldRules]) rfl
    (fun n => match n with | 0 => A | 1 => B | _ => C) h1 h2

private theorem sh_contract {V : Type*} {Γ : Set (BFormula V)} {A : BFormula V}
    (h : ShDerives Γ (A.or A)) : ShDerives Γ A :=
  sh_step1 (r := ⟨[(var 0).or (var 0)], var 0⟩) (by simp [shoenfieldRules]) rfl (fun _ => A) h

private theorem sh_assoc {V : Type*} {Γ : Set (BFormula V)} {A B C : BFormula V}
    (h : ShDerives Γ ((A.or B).or C)) : ShDerives Γ (A.or (B.or C)) :=
  sh_step1 (r := ⟨[((var 0).or (var 1)).or (var 2)], (var 0).or ((var 1).or (var 2))⟩)
    (by simp [shoenfieldRules]) rfl
    (fun n => match n with | 0 => A | 1 => B | _ => C) h

private theorem sh_comm {V : Type*} {Γ : Set (BFormula V)} {A B : BFormula V}
    (h : ShDerives Γ (A.or B)) : ShDerives Γ (B.or A) :=
  sh_cut h (sh_em Γ A)

private theorem sh_weakenR {V : Type*} {Γ : Set (BFormula V)} {A B : BFormula V}
    (h : ShDerives Γ A) : ShDerives Γ (A.or B) :=
  sh_comm (sh_weaken h)

private theorem sh_assocRev {V : Type*} {Γ : Set (BFormula V)} {A B C : BFormula V}
    (h : ShDerives Γ (A.or (B.or C))) : ShDerives Γ ((A.or B).or C) :=
  sh_comm (sh_assoc (sh_comm (sh_assoc (sh_comm h))))

private theorem sh_dni {V : Type*} {Γ : Set (BFormula V)} {A : BFormula V}
    (h : ShDerives Γ A) : ShDerives Γ A.neg.neg :=
  sh_contract (sh_cut (sh_weakenR h) (sh_comm (sh_em Γ A.neg)))

private theorem sh_exfalso {V : Type*} {Γ : Set (BFormula V)} {A B : BFormula V}
    (h1 : ShDerives Γ A) (h2 : ShDerives Γ A.neg) : ShDerives Γ B :=
  sh_contract (sh_cut (sh_weakenR h1) (sh_weakenR h2))

private theorem sh_imp_or_right {V : Type*} (Γ : Set (BFormula V)) (A B : BFormula V) :
    ShDerives Γ (A.neg.or (A.or B)) :=
  sh_assoc (sh_weakenR (sh_em Γ A))

private theorem sh_imp_or_left {V : Type*} (Γ : Set (BFormula V)) (A B : BFormula V) :
    ShDerives Γ (A.neg.or (B.or A)) :=
  sh_comm (sh_assocRev (sh_weaken (sh_comm (sh_em Γ A))))

private theorem sh_or_elim_imp {V : Type*} {Γ : Set (BFormula V)} {A B C : BFormula V}
    (h1 : ShDerives Γ (A.or B)) (hA : ShDerives Γ (A.neg.or C))
    (hB : ShDerives Γ (B.neg.or C)) : ShDerives Γ C :=
  sh_contract (sh_cut (sh_cut h1 hA) hB)

private theorem sh_or_map_right {V : Type*} {Γ : Set (BFormula V)} {P Q R : BFormula V}
    (hPQ : ShDerives Γ (P.or Q)) (hQR : ShDerives Γ (Q.neg.or R)) : ShDerives Γ (P.or R) :=
  sh_cut (sh_comm hPQ) hQR

private theorem sh_or_contract_right {V : Type*} {Γ : Set (BFormula V)} {P Q : BFormula V}
    (h : ShDerives Γ (P.or (Q.or Q))) : ShDerives Γ (P.or Q) :=
  sh_or_elim_imp (sh_assocRev h) (sh_em Γ (P.or Q)) (sh_imp_or_left Γ Q P)

private theorem sh_or_imp {V : Type*} {Γ : Set (BFormula V)} {P Q R : BFormula V}
    (hPR : ShDerives Γ (P.neg.or R)) (hQR : ShDerives Γ (Q.neg.or R)) :
    ShDerives Γ ((P.or Q).neg.or R) := by
  have h1 : ShDerives Γ (P.or (Q.or (P.or Q).neg)) := sh_assoc (sh_comm (sh_em Γ (P.or Q)))
  have h2 : ShDerives Γ (Q.or ((P.or Q).neg.or R)) := sh_assoc (sh_cut h1 hPR)
  have h3 : ShDerives Γ ((P.or Q).neg.or (R.or R)) := sh_assoc (sh_cut h2 hQR)
  exact sh_or_contract_right h3

private theorem sh_not_or_intro {V : Type*} {Γ : Set (BFormula V)} {A B : BFormula V}
    (hA : ShDerives Γ A.neg) (hB : ShDerives Γ B.neg) : ShDerives Γ (A.or B).neg :=
  sh_contract (sh_or_imp (sh_weakenR hA) (sh_weakenR hB))

/-- Deduction theorem for Shoenfield's system: `Γ, A ⊢ B` implies `Γ ⊢ ¬A ∨ B`. -/
private theorem sh_deduction {V : Type*} {Γ : Set (BFormula V)} {A B : BFormula V}
    (h : ShDerives (insert A Γ) B) : ShDerives Γ (A.neg.or B) := by
  obtain ⟨π, hπ, hB⟩ := h
  have hall : ∀ i : Fin π.length, ShDerives Γ (A.neg.or π[i.1]) := by
    intro i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rcases hπ i with hmem | ⟨r, hr, α, hconcl, hprem⟩
      · rcases Set.mem_insert_iff.1 hmem with hEq | hΓ
        · rw [hEq]; exact sh_em Γ A
        · exact sh_weaken (sh_hyp hΓ)
      · rw [hconcl]
        simp only [shoenfieldRules, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact sh_weaken (sh_em Γ (α 0))
        · obtain ⟨j, hj, hjEq⟩ := hprem (var 0) List.mem_cons_self
          have hj' : ShDerives Γ (A.neg.or (α 0)) := by
            simpa only [hjEq, BFormula.subst] using ih j hj
          exact sh_or_map_right hj' (sh_imp_or_left Γ (α 0) (α 1))
        · obtain ⟨j₁, hj₁, hj₁Eq⟩ := hprem ((var 0).or (var 1)) List.mem_cons_self
          obtain ⟨j₂, hj₂, hj₂Eq⟩ :=
            hprem ((var 0).neg.or (var 2)) (List.mem_cons_of_mem _ List.mem_cons_self)
          have h1' : ShDerives Γ (A.neg.or ((α 0).or (α 1))) := by
            simpa only [hj₁Eq, BFormula.subst] using ih j₁ hj₁
          have h2' : ShDerives Γ (A.neg.or ((α 0).neg.or (α 2))) := by
            simpa only [hj₂Eq, BFormula.subst] using ih j₂ hj₂
          have h1 : ShDerives Γ ((α 0).or ((α 1).or A.neg)) := sh_assoc (sh_comm h1')
          have h2 : ShDerives Γ ((α 0).neg.or ((α 2).or A.neg)) := sh_assoc (sh_comm h2')
          have h3 : ShDerives Γ (((α 1).or A.neg).or ((α 2).or A.neg)) := sh_cut h1 h2
          have hAR : ShDerives Γ (A.neg.neg.or (A.neg.or ((α 1).or (α 2)))) :=
            sh_imp_or_right Γ A.neg ((α 1).or (α 2))
          have hYR : ShDerives Γ ((α 1).neg.or (A.neg.or ((α 1).or (α 2)))) :=
            sh_or_map_right (sh_imp_or_right Γ (α 1) (α 2))
              (sh_imp_or_left Γ ((α 1).or (α 2)) A.neg)
          have hZR : ShDerives Γ ((α 2).neg.or (A.neg.or ((α 1).or (α 2)))) :=
            sh_or_map_right (sh_imp_or_left Γ (α 2) (α 1))
              (sh_imp_or_left Γ ((α 1).or (α 2)) A.neg)
          exact sh_or_elim_imp h3 (sh_or_imp hYR hAR) (sh_or_imp hZR hAR)
        · obtain ⟨j, hj, hjEq⟩ := hprem ((var 0).or (var 0)) List.mem_cons_self
          have hj' : ShDerives Γ (A.neg.or ((α 0).or (α 0))) := by
            simpa only [hjEq, BFormula.subst] using ih j hj
          exact sh_or_contract_right hj'
        · obtain ⟨j, hj, hjEq⟩ := hprem (((var 0).or (var 1)).or (var 2)) List.mem_cons_self
          have h1 : ShDerives Γ (A.neg.or (((α 0).or (α 1)).or (α 2))) := by
            simpa only [hjEq, BFormula.subst] using ih j hj
          have hAR : ShDerives Γ (A.neg.neg.or (A.neg.or ((α 0).or ((α 1).or (α 2))))) :=
            sh_imp_or_right Γ A.neg _
          have hXR : ShDerives Γ ((α 0).neg.or (A.neg.or ((α 0).or ((α 1).or (α 2))))) :=
            sh_or_map_right (sh_imp_or_right Γ (α 0) ((α 1).or (α 2)))
              (sh_imp_or_left Γ _ A.neg)
          have hYR : ShDerives Γ ((α 1).neg.or (A.neg.or ((α 0).or ((α 1).or (α 2))))) :=
            sh_or_map_right (sh_or_map_right (sh_imp_or_right Γ (α 1) (α 2))
              (sh_imp_or_left Γ ((α 1).or (α 2)) (α 0))) (sh_imp_or_left Γ _ A.neg)
          have hZR : ShDerives Γ ((α 2).neg.or (A.neg.or ((α 0).or ((α 1).or (α 2))))) :=
            sh_or_map_right (sh_or_map_right (sh_imp_or_left Γ (α 2) (α 1))
              (sh_imp_or_left Γ ((α 1).or (α 2)) (α 0))) (sh_imp_or_left Γ _ A.neg)
          exact sh_or_elim_imp h1 hAR (sh_or_imp (sh_or_imp hXR hYR) hZR)
        · exact sh_weaken (sh_true Γ)
        · exact sh_weaken (sh_notFalse Γ)
  obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hB
  exact hiEq ▸ hall ⟨i, hi⟩

/-- Case analysis in Shoenfield's system: if both `Γ, A ⊢ B` and `Γ, ¬A ⊢ B`, then `Γ ⊢ B`. -/
private theorem sh_cases {V : Type*} {Γ : Set (BFormula V)} {A B : BFormula V}
    (hpos : ShDerives (insert A Γ) B) (hneg : ShDerives (insert A.neg Γ) B) :
    ShDerives Γ B :=
  sh_contract (sh_cut (sh_deduction hpos) (sh_deduction hneg))

private def litSet {V : Type*} (α : V → Bool) (U : Finset V) : Set (BFormula V) :=
  {f | ∃ v ∈ U, f = if α v then BFormula.var v else (BFormula.var v).neg}

private theorem sh_eval_litSet {V : Type*} [DecidableEq V] (α : V → Bool) {U : Finset V}
    {f : BFormula V} (hfU : f.vars ⊆ U) :
    if f.eval α then ShDerives (litSet α U) f else ShDerives (litSet α U) f.neg := by
  induction f with
  | const b =>
    cases b
    · exact sh_notFalse _
    · exact sh_true _
  | var v =>
    have hvU : v ∈ U := hfU (by simp [BFormula.vars])
    cases h : α v
    · simp only [BFormula.eval, h, Bool.false_eq_true, ↓reduceIte]
      exact sh_hyp (show (BFormula.var v).neg ∈ litSet α U from ⟨v, hvU, by simp [h]⟩)
    · simp only [BFormula.eval, h, ↓reduceIte]
      exact sh_hyp (show BFormula.var v ∈ litSet α U from ⟨v, hvU, by simp [h]⟩)
  | neg a ih =>
    have ha := ih hfU
    cases h : a.eval α
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at ha
      simp only [BFormula.eval, h, Bool.not_false, ↓reduceIte]
      exact ha
    · simp only [h, ↓reduceIte] at ha
      simp only [BFormula.eval, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact sh_dni ha
  | or a b iha ihb =>
    have ha := iha (Finset.subset_union_left.trans hfU)
    have hb := ihb (Finset.subset_union_right.trans hfU)
    cases h1 : a.eval α <;> cases h2 : b.eval α
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at ha hb
      simp only [BFormula.eval, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact sh_not_or_intro ha hb
    · simp only [h2, ↓reduceIte] at hb
      simp only [BFormula.eval, h1, h2, Bool.false_or, ↓reduceIte]
      exact sh_weaken hb
    · simp only [h1, ↓reduceIte] at ha
      simp only [BFormula.eval, h1, h2, Bool.true_or, ↓reduceIte]
      exact sh_weakenR ha
    · simp only [h1, ↓reduceIte] at ha
      simp only [BFormula.eval, h1, h2, Bool.true_or, ↓reduceIte]
      exact sh_weakenR ha

/-- Implicational completeness of Shoenfield's system over `{¬, ∨, 0, 1}`. -/
theorem shoenfieldRules_complete (Γ : Finset (BFormula ℕ)) (A : BFormula ℕ)
    (hent : ∀ α : ℕ → Bool, (∀ g ∈ Γ, g.eval α = true) → A.eval α = true) :
    ∃ π : List (BFormula ℕ), IsFregeProofOf shoenfieldRules (↑Γ) A π := by
  let U : Finset ℕ := A.vars ∪ Γ.biUnion BFormula.vars
  have hbase : ∀ α : ℕ → Bool, ShDerives ((↑Γ : Set (BFormula ℕ)) ∪ litSet α U) A := by
    intro α
    by_cases hΓ : ∀ g ∈ Γ, g.eval α = true
    · have hA : A.eval α = true := hent α hΓ
      have hev := sh_eval_litSet α (U := U) Finset.subset_union_left
      rw [hA] at hev
      exact sh_mono hev Set.subset_union_right
    · push Not at hΓ
      obtain ⟨g, hgΓ, hgf⟩ := hΓ
      have hgf' : g.eval α = false := Bool.eq_false_iff.2 hgf
      have hgU : g.vars ⊆ U :=
        (Finset.subset_biUnion_of_mem BFormula.vars hgΓ).trans Finset.subset_union_right
      have hev := sh_eval_litSet α hgU
      rw [hgf'] at hev
      exact sh_exfalso (sh_hyp (Or.inl hgΓ)) (sh_mono hev Set.subset_union_right)
  suffices helim : ∀ S : Finset ℕ,
      (∀ α : ℕ → Bool, ShDerives ((↑Γ : Set (BFormula ℕ)) ∪ litSet α S) A) →
      ShDerives (↑Γ) A by
    exact helim U hbase
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro h
    have hempty : litSet (fun _ : ℕ => false) (∅ : Finset ℕ) = ∅ := by
      ext f; simp [litSet]
    have h0 := h (fun _ => false)
    rwa [hempty, Set.union_empty] at h0
  | @insert v S hvS ih =>
    intro h
    apply ih
    intro α
    have hpos : ShDerives (insert (BFormula.var v) ((↑Γ : Set (BFormula ℕ)) ∪ litSet α S)) A := by
      let α' := Function.update α v true
      refine sh_mono (h α') ?_
      intro f hf
      rcases hf with hfΓ | ⟨u, hu, rfl⟩
      · exact Or.inr (Or.inl hfΓ)
      · rcases Finset.mem_insert.1 hu with rfl | huS
        · simp [α']
        · have huv : u ≠ v := fun h => hvS (h ▸ huS)
          exact Or.inr (Or.inr ⟨u, huS, by simp [α', huv]⟩)
    have hneg :
        ShDerives (insert (BFormula.var v).neg ((↑Γ : Set (BFormula ℕ)) ∪ litSet α S)) A := by
      let α' := Function.update α v false
      refine sh_mono (h α') ?_
      intro f hf
      rcases hf with hfΓ | ⟨u, hu, rfl⟩
      · exact Or.inr (Or.inl hfΓ)
      · rcases Finset.mem_insert.1 hu with rfl | huS
        · simp [α']
        · have huv : u ≠ v := fun h => hvS (h ▸ huS)
          exact Or.inr (Or.inr ⟨u, huS, by simp [α', huv]⟩)
    exact sh_cases hpos hneg

/-- **Shoenfield's Frege system** packaged as a canonical `FregeSystem`. -/
def shoenfieldSystem : FregeSystem where
  rules := shoenfieldRules
  sound := shoenfieldRules_sound
  complete := shoenfieldRules_complete

/-- The rule list of `shoenfieldSystem` is `shoenfieldRules`. -/
@[simp] theorem shoenfieldSystem_rules : shoenfieldSystem.rules = shoenfieldRules := by
  simp [shoenfieldSystem]

end Shoenfield

end FregeSystems

end CslibFrontier.Logics.Propositional.Frege
