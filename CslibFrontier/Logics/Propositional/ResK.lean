module

public import CslibFrontier.Logics.Propositional.DNF
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# The Res(k) Propositional Proof System

Formalizes the `Res(k)` propositional refutation system over `k`-DNF lines on top of
`Cslib.Logic.PL.DNF`, together with its symbol-size measure, soundness, and closure under
literal-or-constant substitutions.

## Main definitions

* `DNF.IsKDnf`, `Clause.toDNF`: `k`-DNF lines and embedding of clauses as `1`-DNFs.
* `ResKStep`, `ResKProof`, `ResKRefutation`: the inference rules (input clause, Axiom `x ∨ ¬x`,
  Weakening, `∧`-introduction, Cut) and derivations of `Res(k)`.
* `termSymbolSize`, `dnfSymbolSize`, `resKProofSize`: symbol-size measures for `Res(k)`.
* `Subst`, `Term.substOpt`, `DNF.substOpt`, `CNF.substNonTaut`: literal-or-constant substitutions
  on terms, `k`-DNFs, and CNFs.

## Main results

* `ResKProof.eval_eq_true`, `ResKRefutation.not_satisfiable`: soundness of `Res(k)`.
* `ResKRefutation.of_subst`: literal-or-constant substitutions on `Res(k)` refutations increase
  symbol size by at most a factor of `2`.
-/

public section

namespace CslibFrontier.Logics.Propositional

open Cslib.Logic.PL

variable {V W : Type*}

/-! ### The Res(k) proof system -/

/-- A DNF is a `k`-DNF if every term has at most `k` literals. -/
def DNF.IsKDnf (k : ℕ) (d : DNF V) : Prop :=
  ∀ t ∈ d, t.length ≤ k

/-- Convert a clause into an equivalent `1`-DNF (each literal becomes a singleton term). -/
def Clause.toDNF (c : Clause V) : DNF V :=
  c.map fun l => [l]

/-- Evaluating `c.toDNF` agrees with `c.eval`. -/
@[simp] theorem Clause.eval_toDNF (σ : V → Bool) (c : Clause V) :
    (Clause.toDNF c).eval σ = c.eval σ := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [Clause.toDNF, List.map_cons, DNF.eval_cons, Clause.eval_cons, ← Clause.toDNF, ih]
    simp

/-- `c.toDNF` is a `k`-DNF whenever `1 ≤ k`. -/
theorem Clause.isKDnf_toDNF {k : ℕ} (hk : 1 ≤ k) (c : Clause V) :
    DNF.IsKDnf k (Clause.toDNF c) := by
  intro t ht
  obtain ⟨l, _, rfl⟩ := List.mem_map.1 ht
  simpa using hk

/-- A single inference step of `Res(k)`: input clause from `φ`, Axiom `x ∨ ¬x`, Weakening,
`∧`-introduction, and Cut. -/
inductive ResKStep (k : ℕ) (φ : CNF V) (prev : List (DNF V)) : DNF V → Prop
  /-- An input clause from `φ` viewed as a `1`-DNF. -/
  | input {c : Clause V} (hc : c ∈ φ) (hk : 1 ≤ k) : ResKStep k φ prev (Clause.toDNF c)
  /-- The axiom `x ∨ ¬x`. -/
  | axiomRule (x : V) (hk : 1 ≤ k) : ResKStep k φ prev [[(x, true)], [(x, false)]]
  /-- Weakening: any `k`-DNF containing all terms of a previous line `A`. -/
  | weaken {A D : DNF V} (hA : A ∈ prev) (hD : DNF.IsKDnf k D)
      (hsub : ∀ t ∈ A, t ∈ D) : ResKStep k φ prev D
  /-- `∧`-introduction: from `A ∨ l₁` and `B ∨ t₂` (`1 ≤ |t₂| < k`), derive
  `A ∨ B ∨ (l₁ ∧ t₂)`. -/
  | andIntro {A B D : DNF V} (l₁ : Literal V) (t₂ : Term V)
      (hA : A ∈ prev) (hB : B ∈ prev) (ht₂_pos : 1 ≤ t₂.length) (ht₂_lt : t₂.length < k)
      (hD : DNF.IsKDnf k D)
      (hA_sub : ∀ t ∈ A, t = [l₁] ∨ t ∈ D)
      (hB_sub : ∀ t ∈ B, t = t₂ ∨ t ∈ D)
      (hconj : (l₁ :: t₂) ∈ D) : ResKStep k φ prev D
  /-- Cut: from `A ∨ (l₁ ∧ ⋯ ∧ l_j)` and `B ∨ ¬l₁ ∨ ⋯ ∨ ¬l_j` (`1 ≤ j ≤ k`), derive `A ∨ B`. -/
  | cut {A B D : DNF V} (t : Term V)
      (hA : A ∈ prev) (hB : B ∈ prev) (ht_pos : 1 ≤ t.length) (ht_le : t.length ≤ k)
      (hD : DNF.IsKDnf k D)
      (hA_sub : ∀ u ∈ A, u = t ∨ u ∈ D)
      (hB_sub : ∀ u ∈ B, (∃ l ∈ t, u = [l.negate]) ∨ u ∈ D) : ResKStep k φ prev D

/-- A `Res(k)` derivation from `φ` (listed from last line to first). -/
inductive ResKProof (k : ℕ) (φ : CNF V) : List (DNF V) → Prop
  | nil : ResKProof k φ []
  | cons {prev : List (DNF V)} {D : DNF V}
      (hprev : ResKProof k φ prev) (hstep : ResKStep k φ prev D) :
      ResKProof k φ (D :: prev)

/-- A `Res(k)` refutation of `φ` is a `Res(k)` derivation containing the empty `k`-DNF. -/
def ResKRefutation (k : ℕ) (φ : CNF V) (π : List (DNF V)) : Prop :=
  ResKProof k φ π ∧ [] ∈ π

/-- Symbol size of a term (at least `1`). -/
def termSymbolSize (t : Term V) : ℕ :=
  max 1 t.length

/-- Symbol size of a `k`-DNF line (at least `1`). -/
def dnfSymbolSize (d : DNF V) : ℕ :=
  max 1 (d.map termSymbolSize).sum

/-- Total symbol size of a `Res(k)` derivation. -/
def resKProofSize (π : List (DNF V)) : ℕ :=
  (π.map dnfSymbolSize).sum

/-- Every line of a `Res(k)` proof is a `k`-DNF. -/
theorem ResKStep.isKDnf {k : ℕ} {φ : CNF V} {prev : List (DNF V)} {D : DNF V}
    (h : ResKStep k φ prev D) : DNF.IsKDnf k D := by
  cases h with
  | input _ hk => exact Clause.isKDnf_toDNF hk _
  | axiomRule x hk =>
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simpa using hk
  | weaken _ hD _ => exact hD
  | andIntro _ _ _ _ _ _ hD _ _ _ => exact hD
  | cut _ _ _ _ _ hD _ _ => exact hD

/-- Soundness of a single `Res(k)` step. -/
theorem ResKStep.eval_eq_true {k : ℕ} {φ : CNF V} {prev : List (DNF V)} {D : DNF V}
    (h : ResKStep k φ prev D) {σ : V → Bool} (hφ : φ.eval σ = true)
    (hprev : ∀ A ∈ prev, A.eval σ = true) : D.eval σ = true := by
  cases h with
  | input hc _ =>
    rw [Clause.eval_toDNF]
    exact (CNF.eval_eq_true_iff σ φ).1 hφ _ hc
  | axiomRule x _ =>
    rw [DNF.eval_eq_true_iff]
    cases hx : σ x
    · exact ⟨[(x, false)], by simp, by simp [hx]⟩
    · exact ⟨[(x, true)], by simp, by simp [hx]⟩
  | weaken hA _ hsub =>
    obtain ⟨t, htA, hte⟩ := (DNF.eval_eq_true_iff σ _).1 (hprev _ hA)
    exact (DNF.eval_eq_true_iff σ D).2 ⟨t, hsub t htA, hte⟩
  | andIntro l₁ t₂ hA hB _ _ _ hA_sub hB_sub hconj =>
    obtain ⟨tA, htA, hteA⟩ := (DNF.eval_eq_true_iff σ _).1 (hprev _ hA)
    obtain ⟨tB, htB, hteB⟩ := (DNF.eval_eq_true_iff σ _).1 (hprev _ hB)
    rcases hA_sub tA htA with heqA | htAD
    · rcases hB_sub tB htB with heqB | htBD
      · subst heqA heqB
        refine (DNF.eval_eq_true_iff σ D).2 ⟨l₁ :: tB, hconj, ?_⟩
        simp only [Term.eval_cons, Bool.and_eq_true]
        exact ⟨by simpa using hteA, hteB⟩
      · exact (DNF.eval_eq_true_iff σ D).2 ⟨tB, htBD, hteB⟩
    · exact (DNF.eval_eq_true_iff σ D).2 ⟨tA, htAD, hteA⟩
  | cut t hA hB _ _ _ hA_sub hB_sub =>
    obtain ⟨uA, huA, hteA⟩ := (DNF.eval_eq_true_iff σ _).1 (hprev _ hA)
    obtain ⟨uB, huB, hteB⟩ := (DNF.eval_eq_true_iff σ _).1 (hprev _ hB)
    rcases hA_sub uA huA with heqA | huAD
    · subst heqA
      rcases hB_sub uB huB with ⟨l, hlt, heqB⟩ | huBD
      · subst heqB
        have hl1 : σ l.1 = l.2 := (Term.eval_eq_true_iff σ uA).1 hteA l hlt
        have hl2 : Literal.eval σ l.negate = true := by simpa using hteB
        rw [Literal.eval_negate, Literal.eval_mk, hl1, beq_self_eq_true] at hl2
        simp at hl2
      · exact (DNF.eval_eq_true_iff σ D).2 ⟨uB, huBD, hteB⟩
    · exact (DNF.eval_eq_true_iff σ D).2 ⟨uA, huAD, hteA⟩

/-- Soundness of `Res(k)`: every line of a `Res(k)` proof evaluates to `true` under any satisfying
assignment of `φ`. -/
theorem ResKProof.eval_eq_true {k : ℕ} {φ : CNF V} {π : List (DNF V)}
    (h : ResKProof k φ π) {σ : V → Bool} (hφ : φ.eval σ = true) :
    ∀ D ∈ π, D.eval σ = true := by
  induction h with
  | nil => simp
  | cons _ hstep ih =>
    intro D hD
    rcases List.mem_cons.1 hD with rfl | hD
    · exact hstep.eval_eq_true hφ ih
    · exact ih D hD

/-- Refutation soundness of `Res(k)`: a formula admitting a `Res(k)` refutation is unsatisfiable. -/
theorem ResKRefutation.not_satisfiable {k : ℕ} {φ : CNF V} {π : List (DNF V)}
    (h : ResKRefutation k φ π) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  have := h.1.eval_eq_true hσ [] h.2
  simp at this

/-- Symbol size of a `k`-DNF is bounded by `max 1 (k * d.length)`. -/
theorem dnfSymbolSize_le_of_isKDnf {k : ℕ} {d : DNF V} (hd : DNF.IsKDnf k d) (hk : 1 ≤ k) :
    dnfSymbolSize d ≤ max 1 (k * d.length) := by
  unfold dnfSymbolSize
  apply max_le_max_left 1
  induction d with
  | nil => simp
  | cons t rest ih =>
    have ht : termSymbolSize t ≤ k := max_le hk (hd t List.mem_cons_self)
    have hr := ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-! ### Literal-or-constant substitutions on `Res(k)` -/

/-- Substitution mapping each variable in `V` to a Boolean constant or a literal over `W`. -/
abbrev Subst (V W : Type*) : Type _ := V → Sum Bool (Literal W)

/-- Apply a substitution `τ` to a literal `(v, b)`. -/
def Literal.applySubst (τ : Subst V W) (l : Literal V) : Sum Bool (Literal W) :=
  match τ l.1 with
  | .inl b => .inl (b == l.2)
  | .inr l' => .inr (if l.2 then l' else l'.negate)

/-- Apply a substitution `τ` to a clause, dropping falsified literals. -/
def Clause.applySubst (τ : Subst V W) (c : Clause V) : Clause W :=
  c.filterMap fun l =>
    match Literal.applySubst τ l with
    | .inr l' => some l'
    | .inl _ => none

/-- Whether a clause is satisfied by the constant part of `τ`. -/
def Clause.isSatSubst (τ : Subst V W) (c : Clause V) : Bool :=
  c.any fun l =>
    match Literal.applySubst τ l with
    | .inl true => true
    | _ => false

/-- Applying `τ` to a CNF, dropping satisfied and tautological clauses. -/
def CNF.substNonTaut [DecidableEq W] (φ : CNF V) (τ : Subst V W) : CNF W :=
  ((φ.filter fun c => !Clause.isSatSubst τ c).map (Clause.applySubst τ)).filter
    fun c => c.all fun l => decide (l.negate ∉ c)

/-- Substitute `τ` into a term: `none` if falsified, `some t'` otherwise. -/
def Term.substOpt (τ : Subst V W) (t : Term V) : Option (Term W) :=
  match t with
  | [] => some []
  | l :: rest =>
    match Literal.applySubst τ l, Term.substOpt τ rest with
    | .inl false, _ => none
    | .inl true, opt => opt
    | .inr l', some rest' => some (l' :: rest')
    | .inr _, none => none

/-- Substitute `τ` into a `k`-DNF: `none` if some term evaluates to `true`, `some d'` otherwise. -/
def DNF.substOpt (τ : Subst V W) (d : DNF V) : Option (DNF W) :=
  match d with
  | [] => some []
  | t :: rest =>
    match Term.substOpt τ t, DNF.substOpt τ rest with
    | some [], _ => none
    | none, opt => opt
    | some (l' :: t'), some rest' => some ((l' :: t') :: rest')
    | some (_ :: _), none => none

private theorem Literal.applySubst_negate (τ : Subst V W) (l : Literal V) :
    Literal.applySubst τ l.negate =
      match Literal.applySubst τ l with
      | .inl b => .inl (!b)
      | .inr l' => .inr l'.negate := by
  obtain ⟨v, b⟩ := l
  simp only [Literal.applySubst, Std.Sat.Literal.negate]
  cases τ v with
  | inl b' => cases b <;> cases b' <;> rfl
  | inr l' => cases b <;> simp

private theorem Term.length_substOpt_le {τ : Subst V W} {t : Term V} {t' : Term W}
    (h : Term.substOpt τ t = some t') : t'.length ≤ t.length := by
  induction t generalizing t' with
  | nil => simp only [Term.substOpt, Option.some.injEq] at h; subst h; exact le_rfl
  | cons l rest ih =>
    simp only [Term.substOpt] at h
    cases hs : Literal.applySubst τ l with
    | inl b =>
      cases b
      · simp [hs] at h
      · simp only [hs] at h; exact (ih h).trans (Nat.le_succ _)
    | inr l' =>
      cases hr : Term.substOpt τ rest with
      | none => simp [hs, hr] at h
      | some rest' =>
        simp only [hs, hr, Option.some.injEq] at h; subst h
        exact Nat.succ_le_succ (ih hr)

private theorem Term.mem_substOpt {τ : Subst V W} {t : Term V} {t' : Term W}
    (h : Term.substOpt τ t = some t') {l' : Literal W} :
    l' ∈ t' ↔ ∃ l ∈ t, Literal.applySubst τ l = .inr l' := by
  induction t generalizing t' with
  | nil => simp only [Term.substOpt, Option.some.injEq] at h; subst h; simp
  | cons l rest ih =>
    simp only [Term.substOpt] at h
    cases hs : Literal.applySubst τ l with
    | inl b =>
      cases b
      · simp [hs] at h
      · simp only [hs] at h; rw [ih h]
        constructor
        · rintro ⟨m, hm, hsm⟩; exact ⟨m, List.mem_cons_of_mem _ hm, hsm⟩
        · rintro ⟨m, hm, hsm⟩
          rcases List.mem_cons.1 hm with rfl | hm
          · rw [hs] at hsm; cases hsm
          · exact ⟨m, hm, hsm⟩
    | inr l₀ =>
      cases hr : Term.substOpt τ rest with
      | none => simp [hs, hr] at h
      | some rest' =>
        simp only [hs, hr, Option.some.injEq] at h; subst h
        simp only [List.mem_cons, ih hr]
        constructor
        · rintro (rfl | ⟨m, hm, hsm⟩)
          · exact ⟨l, Or.inl rfl, hs⟩
          · exact ⟨m, Or.inr hm, hsm⟩
        · rintro ⟨m, rfl | hm, hsm⟩
          · rw [hs] at hsm; exact Or.inl (Sum.inr.inj hsm).symm
          · exact Or.inr ⟨m, hm, hsm⟩

private theorem Term.substOpt_eq_none_iff {τ : Subst V W} {t : Term V} :
    Term.substOpt τ t = none ↔ ∃ l ∈ t, Literal.applySubst τ l = .inl false := by
  induction t with
  | nil => simp [Term.substOpt]
  | cons l rest ih =>
    simp only [Term.substOpt]
    cases hs : Literal.applySubst τ l with
    | inl b =>
      cases b
      · simp [hs]
      · simp only [ih, List.mem_cons]
        constructor
        · rintro ⟨m, hm, hsm⟩; exact ⟨m, Or.inr hm, hsm⟩
        · rintro ⟨m, rfl | hm, hsm⟩
          · rw [hs] at hsm; cases hsm
          · exact ⟨m, hm, hsm⟩
    | inr l₀ =>
      cases hr : Term.substOpt τ rest with
      | none =>
        simp only [true_iff]
        obtain ⟨m, hm, hsm⟩ := ih.1 hr
        exact ⟨m, List.mem_cons_of_mem _ hm, hsm⟩
      | some rest' =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro m hm hsm
        rcases List.mem_cons.1 hm with rfl | hm
        · rw [hs] at hsm; cases hsm
        · have : Term.substOpt τ rest = none := ih.2 ⟨m, hm, hsm⟩
          rw [hr] at this; cases this

private theorem Term.substOpt_eq_some_nil_iff {τ : Subst V W} {t : Term V} :
    Term.substOpt τ t = some [] ↔ ∀ l ∈ t, Literal.applySubst τ l = .inl true := by
  induction t with
  | nil => simp [Term.substOpt]
  | cons l rest ih =>
    simp only [Term.substOpt]
    cases hs : Literal.applySubst τ l with
    | inl b =>
      cases b
      · simp only [reduceCtorEq, false_iff, not_forall]
        exact ⟨l, List.mem_cons_self, by simp [hs]⟩
      · simp only [hs, ih, List.mem_cons, forall_eq_or_imp, true_and]
    | inr l₀ =>
      cases hr : Term.substOpt τ rest with
      | none =>
        simp only [reduceCtorEq, false_iff, not_forall]
        exact ⟨l, List.mem_cons_self, by simp [hs]⟩
      | some rest' =>
        simp only [Option.some.injEq, List.cons_ne_nil, false_iff, not_forall]
        exact ⟨l, List.mem_cons_self, by simp [hs]⟩

private theorem DNF.substOpt_eq_none_iff {τ : Subst V W} {d : DNF V} :
    DNF.substOpt τ d = none ↔ ∃ t ∈ d, Term.substOpt τ t = some [] := by
  induction d with
  | nil => simp [DNF.substOpt]
  | cons t rest ih =>
    simp only [DNF.substOpt]
    cases ht : Term.substOpt τ t with
    | none =>
      simp only [ih, List.mem_cons]
      constructor
      · rintro ⟨u, hu, hsu⟩; exact ⟨u, Or.inr hu, hsu⟩
      · rintro ⟨u, rfl | hu, hsu⟩
        · rw [ht] at hsu; cases hsu
        · exact ⟨u, hu, hsu⟩
    | some t' =>
      cases t' with
      | nil => simp [ht]
      | cons l' rest' =>
        cases hr : DNF.substOpt τ rest with
        | none =>
          simp only [true_iff]
          obtain ⟨u, hu, hsu⟩ := ih.1 hr
          exact ⟨u, List.mem_cons_of_mem _ hu, hsu⟩
        | some d' =>
          simp only [reduceCtorEq, false_iff, not_exists, not_and]
          intro u hu hsu
          rcases List.mem_cons.1 hu with rfl | hu
          · rw [ht] at hsu; cases hsu
          · have := ih.2 ⟨u, hu, hsu⟩; rw [hr] at this; cases this

private theorem DNF.mem_substOpt {τ : Subst V W} {d : DNF V} {d' : DNF W}
    (h : DNF.substOpt τ d = some d') {u : Term W} :
    u ∈ d' ↔ u ≠ [] ∧ ∃ t ∈ d, Term.substOpt τ t = some u := by
  induction d generalizing d' with
  | nil => simp only [DNF.substOpt, Option.some.injEq] at h; subst h; simp
  | cons t rest ih =>
    simp only [DNF.substOpt] at h
    cases ht : Term.substOpt τ t with
    | none =>
      simp only [ht] at h; rw [ih h]
      constructor
      · rintro ⟨hne, s, hs, hss⟩; exact ⟨hne, s, List.mem_cons_of_mem _ hs, hss⟩
      · rintro ⟨hne, s, hs, hss⟩
        rcases List.mem_cons.1 hs with rfl | hs
        · rw [ht] at hss; cases hss
        · exact ⟨hne, s, hs, hss⟩
    | some t' =>
      cases t' with
      | nil => simp [ht] at h
      | cons l' rest' =>
        cases hr : DNF.substOpt τ rest with
        | none => simp [ht, hr] at h
        | some d'' =>
          simp only [ht, hr, Option.some.injEq] at h; subst h
          simp only [List.mem_cons, ih hr]
          constructor
          · rintro (rfl | ⟨hne, s, hs, hss⟩)
            · exact ⟨List.cons_ne_nil _ _, t, Or.inl rfl, ht⟩
            · exact ⟨hne, s, Or.inr hs, hss⟩
          · rintro ⟨hne, s, rfl | hs, hss⟩
            · rw [ht] at hss; exact Or.inl (Option.some.inj hss).symm
            · exact Or.inr ⟨hne, s, hs, hss⟩

private theorem dnfSymbolSize_substOpt_le {τ : Subst V W} {d : DNF V} {d' : DNF W}
    (h : DNF.substOpt τ d = some d') : dnfSymbolSize d' ≤ dnfSymbolSize d := by
  suffices hsum : (d'.map termSymbolSize).sum ≤ (d.map termSymbolSize).sum by
    exact max_le_max_left 1 hsum
  induction d generalizing d' with
  | nil => simp only [DNF.substOpt, Option.some.injEq] at h; subst h; exact le_rfl
  | cons t rest ih =>
    simp only [DNF.substOpt] at h
    cases ht : Term.substOpt τ t with
    | none => simp only [ht] at h; exact (ih h).trans (by simp)
    | some t' =>
      cases t' with
      | nil => simp [ht] at h
      | cons l' rest' =>
        cases hr : DNF.substOpt τ rest with
        | none => simp [ht, hr] at h
        | some d'' =>
          simp only [ht, hr, Option.some.injEq] at h; subst h
          have hts : termSymbolSize (l' :: rest') ≤ termSymbolSize t :=
            max_le_max_left 1 (Term.length_substOpt_le ht)
          have hrest := ih hr
          simp only [List.map_cons, List.sum_cons]
          omega

private theorem Clause.isSatSubst_eq_true_iff {τ : Subst V W} {c : Clause V} :
    Clause.isSatSubst τ c = true ↔ ∃ l ∈ c, Literal.applySubst τ l = .inl true := by
  simp only [Clause.isSatSubst, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, h⟩
    cases hs : Literal.applySubst τ l with
    | inl b =>
      cases b
      · simp [hs] at h
      · exact ⟨l, hl, hs⟩
    | inr _ => simp [hs] at h
  · rintro ⟨l, hl, hs⟩; exact ⟨l, hl, by simp [hs]⟩

private theorem DNF.substOpt_toDNF_eq {τ : Subst V W} {c : Clause V}
    (hsat : Clause.isSatSubst τ c = false) :
    DNF.substOpt τ (Clause.toDNF c) = some (Clause.toDNF (Clause.applySubst τ c)) := by
  induction c with
  | nil => simp [Clause.toDNF, Clause.applySubst, DNF.substOpt]
  | cons l rest ih =>
    have hsat' : Clause.isSatSubst τ rest = false := by
      rw [Bool.eq_false_iff] at hsat ⊢
      intro hr
      obtain ⟨m, hm, hsm⟩ := Clause.isSatSubst_eq_true_iff.1 hr
      exact hsat (Clause.isSatSubst_eq_true_iff.2 ⟨m, List.mem_cons_of_mem _ hm, hsm⟩)
    have hnotl : Literal.applySubst τ l ≠ .inl true := fun hl => by
      have : Clause.isSatSubst τ (l :: rest) = true :=
        Clause.isSatSubst_eq_true_iff.2 ⟨l, List.mem_cons_self, hl⟩
      simp [hsat] at this
    have hih := ih hsat'
    cases hsl : Literal.applySubst τ l with
    | inl b =>
      cases b
      · rw [Clause.toDNF, List.map_cons, DNF.substOpt, ← Clause.toDNF, hih]
        simp [Term.substOpt, Clause.applySubst, hsl]
      · exact absurd hsl hnotl
    | inr l' =>
      rw [Clause.toDNF, List.map_cons, DNF.substOpt, ← Clause.toDNF, hih]
      simp [Term.substOpt, Clause.applySubst, Clause.toDNF, hsl]

/-- Literal-or-constant substitution for `Res(k)`: a `Res(k)` refutation of `φ` of size `S`
transforms into a `Res(k)` refutation of `CNF.substNonTaut φ τ` of size at most `2 * S`. -/
theorem ResKRefutation.of_subst [DecidableEq W] {k : ℕ} {φ : CNF V} {π : List (DNF V)}
    (h : ResKRefutation k φ π) (τ : Subst V W) :
    ∃ π' : List (DNF W), ResKRefutation k (CNF.substNonTaut φ τ) π' ∧
      resKProofSize π' ≤ 2 * resKProofSize π := by
  have hmain : ∀ {π₀ : List (DNF V)}, ResKProof k φ π₀ →
      ∃ π' : List (DNF W), ResKProof k (CNF.substNonTaut φ τ) π' ∧
        resKProofSize π' ≤ 2 * resKProofSize π₀ ∧
        ∀ D ∈ π₀, ∀ D', DNF.substOpt τ D = some D' → D' ∈ π' := by
    intro π₀ hπ
    induction hπ with
    | nil => exact ⟨[], .nil, le_rfl, by simp⟩
    | @cons prev D hprev hstep ih =>
      obtain ⟨π', hπ', hsize, hmap⟩ := ih
      cases hDopt : DNF.substOpt τ D with
      | none =>
        refine ⟨π', hπ', ?_, fun E hE E' hE' => ?_⟩
        · simp only [resKProofSize, List.map_cons, List.sum_cons] at hsize ⊢; omega
        · rcases List.mem_cons.1 hE with rfl | hE
          · rw [hDopt] at hE'; cases hE'
          · exact hmap E hE E' hE'
      | some D' =>
        have hD'k : DNF.IsKDnf k D' := fun u hu => by
          obtain ⟨_, t, ht, hst⟩ := (DNF.mem_substOpt hDopt).1 hu
          exact (Term.length_substOpt_le hst).trans (hstep.isKDnf t ht)
        have hD'sz : dnfSymbolSize D' ≤ dnfSymbolSize D := dnfSymbolSize_substOpt_le hDopt
        have hadd1 : ResKStep k (CNF.substNonTaut φ τ) π' D' →
            ∃ π'' : List (DNF W), ResKProof k (CNF.substNonTaut φ τ) π'' ∧
              resKProofSize π'' ≤ 2 * resKProofSize (D :: prev) ∧
              ∀ E ∈ D :: prev, ∀ E', DNF.substOpt τ E = some E' → E' ∈ π'' := by
          intro hst
          refine ⟨D' :: π', hπ'.cons hst, ?_, fun E hE E' hE' => ?_⟩
          · simp only [resKProofSize, List.map_cons, List.sum_cons] at hsize ⊢; omega
          · rcases List.mem_cons.1 hE with rfl | hE
            · rw [hDopt] at hE'; cases hE'; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmap E hE E' hE')
        have haddAx : ∀ (w : W) (hk : 1 ≤ k),
            [(w, true)] ∈ D' → [(w, false)] ∈ D' → 2 ≤ dnfSymbolSize D →
            ∃ π'' : List (DNF W), ResKProof k (CNF.substNonTaut φ τ) π'' ∧
              resKProofSize π'' ≤ 2 * resKProofSize (D :: prev) ∧
              ∀ E ∈ D :: prev, ∀ E', DNF.substOpt τ E = some E' → E' ∈ π'' := by
          intro w hk hwt hwf hsz2
          let axLine : DNF W := [[(w, true)], [(w, false)]]
          have hπ1 : ResKProof k (CNF.substNonTaut φ τ) (axLine :: π') :=
            hπ'.cons (.axiomRule w hk)
          have hπ2 : ResKProof k (CNF.substNonTaut φ τ) (D' :: axLine :: π') :=
            hπ1.cons (.weaken List.mem_cons_self hD'k fun u hu => by
              simp only [axLine, List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl <;> assumption)
          have hax_sz : dnfSymbolSize axLine = 2 := by
            simp [axLine, dnfSymbolSize, termSymbolSize]
          refine ⟨D' :: axLine :: π', hπ2, ?_, fun E hE E' hE' => ?_⟩
          · simp only [resKProofSize, List.map_cons, List.sum_cons, hax_sz] at hsize ⊢; omega
          · rcases List.mem_cons.1 hE with rfl | hE
            · rw [hDopt] at hE'; cases hE'; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmap E hE E' hE'))
        cases hstep with
        | @input c hc hk =>
          by_cases hsat : Clause.isSatSubst τ c = false
          · have heq := DNF.substOpt_toDNF_eq hsat
            rw [hDopt] at heq; cases heq
            by_cases hnt : (Clause.applySubst τ c).all fun l =>
              decide (l.negate ∉ Clause.applySubst τ c)
            · apply hadd1
              refine .input ?_ hk
              simp only [CNF.substNonTaut, List.mem_filter, List.mem_map, Bool.not_eq_true']
              exact ⟨⟨c, ⟨hc, hsat⟩, rfl⟩, hnt⟩
            · simp only [List.all_eq_true, decide_eq_true_eq, not_forall, Classical.not_not] at hnt
              obtain ⟨⟨w, b⟩, hwb, hneg⟩ := hnt
              have ⟨hwt, hwf⟩ : (w, true) ∈ Clause.applySubst τ c ∧
                  (w, false) ∈ Clause.applySubst τ c := by
                cases b
                · exact ⟨hneg, hwb⟩
                · exact ⟨hwb, hneg⟩
              have hwt' : [(w, true)] ∈ Clause.toDNF (Clause.applySubst τ c) :=
                List.mem_map.2 ⟨(w, true), hwt, rfl⟩
              have hwf' : [(w, false)] ∈ Clause.toDNF (Clause.applySubst τ c) :=
                List.mem_map.2 ⟨(w, false), hwf, rfl⟩
              have hne : ([(w, true)] : Term W) ≠ [(w, false)] := by simp
              have hlen2 : 2 ≤ (Clause.toDNF (Clause.applySubst τ c)).length := by
                have hcard : 2 ≤ (Clause.toDNF (Clause.applySubst τ c)).toFinset.card := by
                  have hsub : ({[(w, true)], [(w, false)]} : Finset (Term W)) ⊆
                      (Clause.toDNF (Clause.applySubst τ c)).toFinset := by
                    intro x hx
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with rfl | rfl <;> exact List.mem_toFinset.2 ‹_›
                  calc 2 = ({[(w, true)], [(w, false)]} : Finset (Term W)).card := by
                        rw [Finset.card_pair hne]
                    _ ≤ _ := Finset.card_le_card hsub
                exact hcard.trans (List.toFinset_card_le _)
              have hsz2 : 2 ≤ dnfSymbolSize (Clause.toDNF c) := by
                have hle : (Clause.toDNF (Clause.applySubst τ c)).length ≤
                    dnfSymbolSize (Clause.toDNF (Clause.applySubst τ c)) := by
                  have h1 : ∀ d : DNF W, d.length ≤ (d.map termSymbolSize).sum := by
                    intro d; induction d with
                    | nil => simp
                    | cons t rest ihd =>
                      have : 1 ≤ termSymbolSize t := le_max_left 1 _
                      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
                  exact (h1 _).trans (le_max_right 1 _)
                exact hlen2.trans (hle.trans hD'sz)
              exact haddAx w hk hwt' hwf' hsz2
          · exfalso
            have hsat' : Clause.isSatSubst τ c = true := by
              cases h : Clause.isSatSubst τ c <;> simp_all
            obtain ⟨l, hl, hsl⟩ := Clause.isSatSubst_eq_true_iff.1 hsat'
            have : DNF.substOpt τ (Clause.toDNF c) = none :=
              DNF.substOpt_eq_none_iff.2 ⟨[l], List.mem_map.2 ⟨l, hl, rfl⟩,
                by simp [Term.substOpt, hsl]⟩
            rw [hDopt] at this; cases this
        | axiomRule x hk =>
          cases hτx : τ x with
          | inl b =>
            exfalso
            have ht : Literal.applySubst τ (x, true) = .inl b := by
              simp [Literal.applySubst, hτx]
            have hf : Literal.applySubst τ (x, false) = .inl (!b) := by
              simp [Literal.applySubst, hτx]
            cases b
            · have : DNF.substOpt τ [[(x, true)], [(x, false)]] = none := by
                simp [DNF.substOpt, Term.substOpt, ht, hf]
              rw [hDopt] at this; cases this
            · have : DNF.substOpt τ [[(x, true)], [(x, false)]] = none := by
                simp [DNF.substOpt, Term.substOpt, ht, hf]
              rw [hDopt] at this; cases this
          | inr lw =>
            obtain ⟨w, p⟩ := lw
            have ht : Literal.applySubst τ (x, true) = .inr (w, p) := by
              simp [Literal.applySubst, hτx]
            have hf : Literal.applySubst τ (x, false) = .inr (w, !p) := by
              simp [Literal.applySubst, hτx, Std.Sat.Literal.negate]
            cases p
            · have hD'eq : D' = [[(w, false)], [(w, true)]] := by
                simp only [DNF.substOpt, Term.substOpt, ht, hf, Bool.not_false,
                  Option.some.injEq] at hDopt
                exact hDopt.symm
              subst hD'eq
              exact haddAx w hk (by simp) (by simp) (by simp [dnfSymbolSize, termSymbolSize])
            · have hD'eq : D' = [[(w, true)], [(w, false)]] := by
                simp only [DNF.substOpt, Term.substOpt, ht, hf, Bool.not_true,
                  Option.some.injEq] at hDopt
                exact hDopt.symm
              subst hD'eq
              exact hadd1 (.axiomRule w hk)
        | weaken hA _ hsub =>
          cases hAopt : DNF.substOpt τ _ with
          | none =>
            exfalso
            obtain ⟨t, htA, hst⟩ := DNF.substOpt_eq_none_iff.1 hAopt
            have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨t, hsub t htA, hst⟩
            rw [hDopt] at this; cases this
          | some A' =>
            apply hadd1
            refine .weaken (hmap _ hA A' hAopt) hD'k fun u hu => ?_
            obtain ⟨hne, t, htA, hst⟩ := (DNF.mem_substOpt hAopt).1 hu
            exact (DNF.mem_substOpt hDopt).2 ⟨hne, t, hsub t htA, hst⟩
        | @andIntro A B _ l₁ t₂ hA hB ht₂p ht₂l _ hAs hBs hconj =>
          cases hl₁ : Literal.applySubst τ l₁ with
          | inl b =>
            cases b
            · cases hAopt : DNF.substOpt τ A with
              | none =>
                exfalso
                obtain ⟨t, htA, hst⟩ := DNF.substOpt_eq_none_iff.1 hAopt
                rcases hAs t htA with rfl | htD
                · simp [Term.substOpt, hl₁] at hst
                · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨t, htD, hst⟩
                  rw [hDopt] at this; cases this
              | some A' =>
                apply hadd1
                refine .weaken (hmap A hA A' hAopt) hD'k fun u hu => ?_
                obtain ⟨hne, t, htA, hst⟩ := (DNF.mem_substOpt hAopt).1 hu
                rcases hAs t htA with rfl | htD
                · simp [Term.substOpt, hl₁] at hst
                · exact (DNF.mem_substOpt hDopt).2 ⟨hne, t, htD, hst⟩
            · cases hBopt : DNF.substOpt τ B with
              | none =>
                exfalso
                obtain ⟨t, htB, hst⟩ := DNF.substOpt_eq_none_iff.1 hBopt
                rcases hBs t htB with heq | htD
                · subst heq
                  have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2
                    ⟨l₁ :: t, hconj, by simp [Term.substOpt, hl₁, hst]⟩
                  rw [hDopt] at this; cases this
                · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨t, htD, hst⟩
                  rw [hDopt] at this; cases this
              | some B' =>
                apply hadd1
                refine .weaken (hmap B hB B' hBopt) hD'k fun u hu => ?_
                obtain ⟨hne, t, htB, hst⟩ := (DNF.mem_substOpt hBopt).1 hu
                rcases hBs t htB with heq | htD
                · subst heq
                  exact (DNF.mem_substOpt hDopt).2
                    ⟨hne, l₁ :: t, hconj, by simp [Term.substOpt, hl₁, hst]⟩
                · exact (DNF.mem_substOpt hDopt).2 ⟨hne, t, htD, hst⟩
          | inr l₁' =>
            cases ht₂ : Term.substOpt τ t₂ with
            | none =>
              cases hBopt : DNF.substOpt τ B with
              | none =>
                exfalso
                obtain ⟨t, htB, hst⟩ := DNF.substOpt_eq_none_iff.1 hBopt
                rcases hBs t htB with rfl | htD
                · rw [ht₂] at hst; cases hst
                · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨t, htD, hst⟩
                  rw [hDopt] at this; cases this
              | some B' =>
                apply hadd1
                refine .weaken (hmap B hB B' hBopt) hD'k fun u hu => ?_
                obtain ⟨hne, t, htB, hst⟩ := (DNF.mem_substOpt hBopt).1 hu
                rcases hBs t htB with rfl | htD
                · rw [ht₂] at hst; cases hst
                · exact (DNF.mem_substOpt hDopt).2 ⟨hne, t, htD, hst⟩
            | some t₂' =>
              cases t₂' with
              | nil =>
                cases hAopt : DNF.substOpt τ A with
                | none =>
                  exfalso
                  obtain ⟨t, htA, hst⟩ := DNF.substOpt_eq_none_iff.1 hAopt
                  rcases hAs t htA with rfl | htD
                  · simp [Term.substOpt, hl₁] at hst
                  · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨t, htD, hst⟩
                    rw [hDopt] at this; cases this
                | some A' =>
                  apply hadd1
                  refine .weaken (hmap A hA A' hAopt) hD'k fun u hu => ?_
                  obtain ⟨hne, t, htA, hst⟩ := (DNF.mem_substOpt hAopt).1 hu
                  rcases hAs t htA with rfl | htD
                  · simp only [Term.substOpt, hl₁, Option.some.injEq] at hst; subst hst
                    exact (DNF.mem_substOpt hDopt).2
                      ⟨List.cons_ne_nil _ _, l₁ :: t₂, hconj, by simp [Term.substOpt, hl₁, ht₂]⟩
                  · exact (DNF.mem_substOpt hDopt).2 ⟨hne, t, htD, hst⟩
              | cons l₂' r₂' =>
                cases hAopt : DNF.substOpt τ A with
                | none =>
                  exfalso
                  obtain ⟨t, htA, hst⟩ := DNF.substOpt_eq_none_iff.1 hAopt
                  rcases hAs t htA with rfl | htD
                  · simp [Term.substOpt, hl₁] at hst
                  · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨t, htD, hst⟩
                    rw [hDopt] at this; cases this
                | some A' =>
                  cases hBopt : DNF.substOpt τ B with
                  | none =>
                    exfalso
                    obtain ⟨t, htB, hst⟩ := DNF.substOpt_eq_none_iff.1 hBopt
                    rcases hBs t htB with rfl | htD
                    · rw [ht₂] at hst; cases hst
                    · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨t, htD, hst⟩
                      rw [hDopt] at this; cases this
                  | some B' =>
                    apply hadd1
                    refine .andIntro l₁' (l₂' :: r₂') (hmap A hA A' hAopt) (hmap B hB B' hBopt)
                      (by simp) ((Term.length_substOpt_le ht₂).trans_lt ht₂l) hD'k ?_ ?_ ?_
                    · intro u hu
                      obtain ⟨hne, t, htA, hst⟩ := (DNF.mem_substOpt hAopt).1 hu
                      rcases hAs t htA with rfl | htD
                      · left; simp only [Term.substOpt, hl₁, Option.some.injEq] at hst
                        exact hst.symm
                      · right; exact (DNF.mem_substOpt hDopt).2 ⟨hne, t, htD, hst⟩
                    · intro u hu
                      obtain ⟨hne, t, htB, hst⟩ := (DNF.mem_substOpt hBopt).1 hu
                      rcases hBs t htB with rfl | htD
                      · left; rw [ht₂] at hst; exact (Option.some.inj hst).symm
                      · right; exact (DNF.mem_substOpt hDopt).2 ⟨hne, t, htD, hst⟩
                    · exact (DNF.mem_substOpt hDopt).2
                        ⟨List.cons_ne_nil _ _, l₁ :: t₂, hconj, by simp [Term.substOpt, hl₁, ht₂]⟩
        | @cut A B _ t hA hB htp htl _ hAs hBs =>
          cases htopt : Term.substOpt τ t with
          | none =>
            cases hAopt : DNF.substOpt τ A with
            | none =>
              exfalso
              obtain ⟨u, huA, hsu⟩ := DNF.substOpt_eq_none_iff.1 hAopt
              rcases hAs u huA with rfl | huD
              · rw [htopt] at hsu; cases hsu
              · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨u, huD, hsu⟩
                rw [hDopt] at this; cases this
            | some A' =>
              apply hadd1
              refine .weaken (hmap A hA A' hAopt) hD'k fun u hu => ?_
              obtain ⟨hne, s, hsA, hss⟩ := (DNF.mem_substOpt hAopt).1 hu
              rcases hAs s hsA with rfl | hsD
              · rw [htopt] at hss; cases hss
              · exact (DNF.mem_substOpt hDopt).2 ⟨hne, s, hsD, hss⟩
          | some t' =>
            cases t' with
            | nil =>
              have hall := Term.substOpt_eq_some_nil_iff.1 htopt
              cases hBopt : DNF.substOpt τ B with
              | none =>
                exfalso
                obtain ⟨u, huB, hsu⟩ := DNF.substOpt_eq_none_iff.1 hBopt
                rcases hBs u huB with ⟨l, hlt, rfl⟩ | huD
                · have hl := hall l hlt
                  have hneg : Literal.applySubst τ l.negate = .inl false := by
                    rw [Literal.applySubst_negate, hl]; rfl
                  simp [Term.substOpt, hneg] at hsu
                · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨u, huD, hsu⟩
                  rw [hDopt] at this; cases this
              | some B' =>
                apply hadd1
                refine .weaken (hmap B hB B' hBopt) hD'k fun u hu => ?_
                obtain ⟨hne, s, hsB, hss⟩ := (DNF.mem_substOpt hBopt).1 hu
                rcases hBs s hsB with ⟨l, hlt, rfl⟩ | hsD
                · have hl := hall l hlt
                  have hneg : Literal.applySubst τ l.negate = .inl false := by
                    rw [Literal.applySubst_negate, hl]; rfl
                  simp [Term.substOpt, hneg] at hss
                · exact (DNF.mem_substOpt hDopt).2 ⟨hne, s, hsD, hss⟩
            | cons l' r' =>
              cases hAopt : DNF.substOpt τ A with
              | none =>
                exfalso
                obtain ⟨u, huA, hsu⟩ := DNF.substOpt_eq_none_iff.1 hAopt
                rcases hAs u huA with rfl | huD
                · rw [htopt] at hsu; cases hsu
                · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨u, huD, hsu⟩
                  rw [hDopt] at this; cases this
              | some A' =>
                cases hBopt : DNF.substOpt τ B with
                | none =>
                  exfalso
                  obtain ⟨u, huB, hsu⟩ := DNF.substOpt_eq_none_iff.1 hBopt
                  rcases hBs u huB with ⟨l, hlt, rfl⟩ | huD
                  · have hneg : Literal.applySubst τ l.negate = .inl true :=
                      (Term.substOpt_eq_some_nil_iff.1 hsu) l.negate List.mem_cons_self
                    have hl_false : Literal.applySubst τ l = .inl false := by
                      rw [Literal.applySubst_negate] at hneg
                      cases hsl : Literal.applySubst τ l with
                      | inl b => rw [hsl] at hneg; cases b <;> simp at hneg ⊢
                      | inr _ => rw [hsl] at hneg; cases hneg
                    have : Term.substOpt τ t = none :=
                      Term.substOpt_eq_none_iff.2 ⟨l, hlt, hl_false⟩
                    rw [htopt] at this; cases this
                  · have : DNF.substOpt τ D = none := DNF.substOpt_eq_none_iff.2 ⟨u, huD, hsu⟩
                    rw [hDopt] at this; cases this
                | some B' =>
                  apply hadd1
                  refine .cut (l' :: r') (hmap A hA A' hAopt) (hmap B hB B' hBopt)
                    (by simp) ((Term.length_substOpt_le htopt).trans htl) hD'k ?_ ?_
                  · intro u hu
                    obtain ⟨hne, s, hsA, hss⟩ := (DNF.mem_substOpt hAopt).1 hu
                    rcases hAs s hsA with rfl | hsD
                    · left; rw [htopt] at hss; exact (Option.some.inj hss).symm
                    · right; exact (DNF.mem_substOpt hDopt).2 ⟨hne, s, hsD, hss⟩
                  · intro u hu
                    obtain ⟨hne, s, hsB, hss⟩ := (DNF.mem_substOpt hBopt).1 hu
                    rcases hBs s hsB with ⟨l, hlt, rfl⟩ | hsD
                    · left
                      cases hsl : Literal.applySubst τ l with
                      | inl b =>
                        have hneg : Literal.applySubst τ l.negate = .inl (!b) := by
                          rw [Literal.applySubst_negate, hsl]
                        cases b
                        · simp only [Term.substOpt, hneg, Bool.not_false, Option.some.injEq] at hss
                          exact absurd hss.symm hne
                        · simp [Term.substOpt, hneg] at hss
                      | inr l₀ =>
                        have hneg : Literal.applySubst τ l.negate = .inr l₀.negate := by
                          rw [Literal.applySubst_negate, hsl]
                        simp only [Term.substOpt, hneg, Option.some.injEq] at hss
                        refine ⟨l₀, (Term.mem_substOpt htopt).2 ⟨l, hlt, hsl⟩, hss.symm⟩
                    · right; exact (DNF.mem_substOpt hDopt).2 ⟨hne, s, hsD, hss⟩
  obtain ⟨π', hπ', hsz, hmap⟩ := hmain h.1
  exact ⟨π', ⟨hπ', hmap [] h.2 [] rfl⟩, hsz⟩

end CslibFrontier.Logics.Propositional
