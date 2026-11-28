module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.UnitPropagation
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Tactic.Linarith

/-!
# Clause Set-Equivalence, Unit Propagation, and DRAT Proof Systems

This module develops propositional clausal proof systems built on top of `Cslib.Logic.PL.CNF`,
`Cslib.Logic.PL.CNF.unitPropagate`, and `Cslib.Logic.PL.CNF.IsProof`:

* **Clause set-equivalence** (`ClauseEquiv`) and size-preserving resolution transfer under
  clause equivalence and variable relabeling (`refutableInSize_of_forall_clauseEquiv`,
  `refutableInSize_congr`, `refutableInSize_relabel_equiv`).
* **Unit propagation refutation** (`UnitPropRefutes`), soundness
  (`UnitPropRefutes.not_satisfiable`), monotonicity, and restriction lemmas.
* **Asymmetric tautologies** (`IsAT`), **resolution asymmetric tautologies** (`IsRAT`),
  **DRAT** (`DRATStep`, `DRATDerives`, `DRATRefutesInSize`), and **DRAT⁻**
  (`DRATMinusDerives`, `DRATMinusRefutesInSize`, restricting variables to the original formula),
  together with soundness and zero-overhead Resolution-in-DRAT⁻ simulation
  (`dratMinusDerives_of_isProof`, `dratMinusRefutesInSize_of_refutableInSize`).
-/

public section

namespace CslibFrontier.Logics.Propositional.DRAT

open Cslib.Logic.PL

/-! ### Clause Set-Equivalence and Resolution Transfer -/

section ClauseEquiv

variable {V : Type*}

/-- Two clauses are *set-equivalent* if they contain the exact same literals. -/
def ClauseEquiv (c₁ c₂ : Clause V) : Prop :=
  ∀ l : Literal V, l ∈ c₁ ↔ l ∈ c₂

/-- Characterization of `ClauseEquiv` by literal membership. -/
theorem clauseEquiv_iff {c₁ c₂ : Clause V} : ClauseEquiv c₁ c₂ ↔ ∀ l : Literal V, l ∈ c₁ ↔ l ∈ c₂ :=
  Iff.rfl

/-- Literal membership transfers across set-equivalent clauses. -/
theorem ClauseEquiv.mem_iff {c₁ c₂ : Clause V} (h : ClauseEquiv c₁ c₂) (l : Literal V) :
    l ∈ c₁ ↔ l ∈ c₂ := h l

/-- Reflexivity of `ClauseEquiv`. -/
theorem ClauseEquiv.refl (c : Clause V) : ClauseEquiv c c := fun _ => Iff.rfl

/-- Symmetry of `ClauseEquiv`. -/
theorem ClauseEquiv.symm {c₁ c₂ : Clause V} (h : ClauseEquiv c₁ c₂) : ClauseEquiv c₂ c₁ :=
  fun l => (h l).symm

/-- Transitivity of `ClauseEquiv`. -/
theorem ClauseEquiv.trans {c₁ c₂ c₃ : Clause V} (h₁ : ClauseEquiv c₁ c₂)
    (h₂ : ClauseEquiv c₂ c₃) : ClauseEquiv c₁ c₃ :=
  fun l => (h₁ l).trans (h₂ l)

/-- Set-equivalent clauses evaluate identically under every assignment. -/
theorem ClauseEquiv.eval_eq {c₁ c₂ : Clause V} (h : ClauseEquiv c₁ c₂) (σ : V → Bool) :
    c₁.eval σ = c₂.eval σ := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  exact exists_congr fun l => and_congr_left fun _ => h l

/-- Resolution preserves set-equivalence of clauses. -/
theorem ClauseEquiv.resolvent [DecidableEq V] {c₁ c₁' c₂ c₂' : Clause V} {v : V}
    (h₁ : ClauseEquiv c₁ c₁') (h₂ : ClauseEquiv c₂ c₂') :
    ClauseEquiv (c₁.resolvent c₂ v) (c₁'.resolvent c₂' v) := by
  intro l
  simp only [Clause.mem_resolvent, h₁ l, h₂ l]

/-- A clause set-equivalent to `[]` is `[]`. -/
theorem ClauseEquiv.eq_nil {c : Clause V} (h : ClauseEquiv [] c) : c = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil ((h l).2 hl)

private theorem forall₂_exists_mem {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons hxy _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hR⟩ := ih hx'
      exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

/-- Resolution proof size is preserved when every clause of `φ` has a set-equivalent clause in
`ψ`. -/
theorem refutableInSize_of_forall_clauseEquiv [DecidableEq V] {φ ψ : CNF V} {s : ℕ}
    (hsub : ∀ c ∈ φ, ∃ d ∈ ψ, ClauseEquiv c d) (h : φ.RefutableInSize s) :
    ψ.RefutableInSize s := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  have hbuild : ∀ {ks : List (Clause V)}, φ.IsProof ks →
      ∃ ks', ψ.IsProof ks' ∧ List.Forall₂ ClauseEquiv ks ks' := by
    intro ks hpk
    induction hpk with
    | nil => exact ⟨[], .nil, .nil⟩
    | @mem ks c _ hc ih =>
      obtain ⟨ks', hp', hF⟩ := ih
      obtain ⟨d, hd, hcd⟩ := hsub c hc
      exact ⟨d :: ks', hp'.mem hd, .cons hcd hF⟩
    | @resolvent ks c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
      obtain ⟨ks', hp', hF⟩ := ih
      obtain ⟨d₁, hd₁, heq₁⟩ := forall₂_exists_mem hF h₁
      obtain ⟨d₂, hd₂, heq₂⟩ := forall₂_exists_mem hF h₂
      exact ⟨d₁.resolvent d₂ v :: ks',
        hp'.resolvent v hd₁ hd₂ ((heq₁ _).1 hv₁) ((heq₂ _).1 hv₂),
        .cons (heq₁.resolvent heq₂) hF⟩
  obtain ⟨ls', hp', hF⟩ := hbuild hp
  obtain ⟨d, hd, heq⟩ := forall₂_exists_mem hF hnil
  exact ⟨ls', hp', heq.eq_nil ▸ hd, hF.length_eq ▸ hlen⟩

/-- Resolution refutation size is invariant under replacing `φ` with a formula having set-equivalent
clauses. -/
theorem refutableInSize_congr [DecidableEq V] {φ ψ : CNF V} {s : ℕ}
    (h₁ : ∀ c ∈ φ, ∃ d ∈ ψ, ClauseEquiv c d)
    (h₂ : ∀ d ∈ ψ, ∃ c ∈ φ, ClauseEquiv d c) :
    φ.RefutableInSize s ↔ ψ.RefutableInSize s :=
  ⟨refutableInSize_of_forall_clauseEquiv h₁, refutableInSize_of_forall_clauseEquiv h₂⟩

/-- Relabelling along an equivalence preserves resolution refutation size in both directions. -/
theorem refutableInSize_relabel_equiv [DecidableEq V] {W : Type*} [DecidableEq W] (e : V ≃ W)
    {φ : CNF V} {s : ℕ} :
    (φ.relabel e).RefutableInSize s ↔ φ.RefutableInSize s := by
  refine ⟨CNF.RefutableInSize.of_relabel e.injective, fun h => ?_⟩
  have heq : (φ.relabel e).relabel e.symm = φ := by
    simp only [CNF.relabel, List.map_map]
    refine (List.map_congr_left fun c _ => ?_).trans (List.map_id φ)
    simp only [Function.comp_apply, Clause.relabel, List.map_map]
    refine (List.map_congr_left fun ⟨v, b⟩ _ => ?_).trans (List.map_id c)
    simp
  have h' : ((φ.relabel e).relabel e.symm).RefutableInSize s := by
    rw [heq]; exact h
  exact CNF.RefutableInSize.of_relabel e.symm.injective h'

end ClauseEquiv

/-! ### Unit Propagation, AT, RAT, DRAT, and DRAT⁻ -/

section DRAT

variable {V : Type*}

/-- The CNF formula `\bar{C}` representing the negation of a clause `C`: one unit clause
`[l.negate]` for each literal `l ∈ C`. -/
def negateClause (c : Clause V) : CNF V :=
  c.map fun l => [l.negate]

/-- A clause belongs to `negateClause c` iff it is `[l.negate]` for some `l ∈ c`. -/
theorem mem_negateClause {c : Clause V} {d : Clause V} :
    d ∈ negateClause c ↔ ∃ l ∈ c, d = [l.negate] := by
  simp only [negateClause, List.mem_map, eq_comm]

/-- `negateClause c` holds under `σ` iff `c` is falsified by `σ`. -/
theorem eval_negateClause_eq_true_iff (σ : V → Bool) (c : Clause V) :
    (negateClause c).eval σ = true ↔ c.eval σ = false := by
  rw [CNF.eval_eq_true_iff, Bool.eq_false_iff, ne_eq, Clause.eval_eq_true_iff]
  push Not
  constructor
  · intro h l hl hσ
    have hmem := h [l.negate] (mem_negateClause.2 ⟨l, hl, rfl⟩)
    rw [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate] at hmem
    simp [Literal.eval, hσ] at hmem
  · intro h d hd
    obtain ⟨l, hl, rfl⟩ := mem_negateClause.1 hd
    rw [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_negate]
    have hne := h l hl
    cases hval : σ l.1 <;> cases hb : l.2 <;> simp_all [Literal.eval]

private theorem literal_ne_negate (l : Literal V) : l ≠ Std.Sat.Literal.negate l := by
  rcases l with ⟨v, b⟩
  cases b <;> simp [Std.Sat.Literal.negate]

variable [DecidableEq V]

/-- **Unit propagation refutation (`F ⊢₁ ⊥`)**: inductively, either `[] ∈ F`, or `F` contains a
unit clause `c` whose unique
distinct literal is `l` (`l ∈ c` and every literal of `c` equals `l`) such that
`F.restrict l.1 l.2 ⊢₁ ⊥`. -/
inductive UnitPropRefutes : CNF V → Prop
  /-- The empty clause is already present. -/
  | nil {φ : CNF V} (h : [] ∈ φ) : UnitPropRefutes φ
  /-- Propagate a unit clause `c ∈ φ` whose only literal is `l`. -/
  | unit {φ : CNF V} {c : Clause V} {l : Literal V} (hc : c ∈ φ) (hl : l ∈ c)
      (honly : ∀ m ∈ c, m = l) (h : UnitPropRefutes (φ.restrict l.1 l.2)) : UnitPropRefutes φ

/-- Convenience constructor propagating a syntactic singleton unit clause `[l] ∈ φ`. -/
theorem UnitPropRefutes.singleton {φ : CNF V} {l : Literal V} (hl : [l] ∈ φ)
    (h : UnitPropRefutes (φ.restrict l.1 l.2)) : UnitPropRefutes φ :=
  .unit hl List.mem_cons_self (fun _ hm => List.mem_singleton.1 hm) h

/-- Iterated deterministic unit propagation (`Cslib.Logic.PL.CNF.unitPropagate`) finding `[]`
implies `UnitPropRefutes`. -/
theorem UnitPropRefutes.of_nil_mem_unitPropagate {φ : CNF V} (h : [] ∈ φ.unitPropagate) :
    UnitPropRefutes φ := by
  induction φ using CNF.unitPropagate_ind with
  | base φ hnone =>
    have hφ : φ.unitPropagate = φ := by
      rw [CNF.unitPropagate_eq_restrictList]
      have htrail : φ.unitTrail = [] := by
        rw [CNF.unitTrail, CNF.unitPropagateWithTrail]
        cases hn : φ.length with
        | zero => rfl
        | succ k => simp [CNF.unitPropagateWithTrailAux, hnone]
      simp [htrail]
    exact .nil (hφ ▸ h)
  | step φ l hsome ih =>
    have hstep : φ.unitPropagate = (φ.restrict l.1 l.2).unitPropagate := by
      have hmem := CNF.mem_of_findUnit?_eq_some hsome
      have hlt : (φ.restrict l.1 l.2).length < φ.length :=
        CNF.length_restrict_lt hmem List.mem_cons_self
      have hpos : 0 < φ.length := List.length_pos_of_mem hmem
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have haux : ∀ n m (ψ : CNF V), ψ.length ≤ n → ψ.length ≤ m →
          CNF.unitPropagateWithTrailAux n ψ = CNF.unitPropagateWithTrailAux m ψ := by
        intro n
        induction n with
        | zero =>
          intro m ψ hn _
          obtain rfl : ψ = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hn)
          cases m <;> rfl
        | succ n ih' =>
          intro m ψ hn hm
          cases hf : ψ.findUnit? with
          | none =>
            cases m <;> simp [CNF.unitPropagateWithTrailAux, hf]
          | some u =>
            have hmem' := CNF.mem_of_findUnit?_eq_some hf
            have hpos' : 0 < ψ.length := List.length_pos_of_mem hmem'
            obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
            have hlt' : (ψ.restrict u.1 u.2).length < ψ.length :=
              CNF.length_restrict_lt hmem' List.mem_cons_self
            simp only [CNF.unitPropagateWithTrailAux, hf]
            rw [ih' m' (ψ.restrict u.1 u.2) (by omega) (by omega)]
      simp only [CNF.unitPropagate, CNF.unitPropagateWithTrail]
      rw [hk, CNF.unitPropagateWithTrailAux, hsome]
      dsimp only
      exact congrArg Prod.snd (haux k (φ.restrict l.1 l.2).length _ (by omega) le_rfl)
    exact .singleton (CNF.mem_of_findUnit?_eq_some hsome) (ih (hstep ▸ h))

/-- Unit propagation refutation is sound: if `F ⊢₁ ⊥`, then `F` is unsatisfiable. -/
theorem UnitPropRefutes.not_satisfiable {φ : CNF V} (h : UnitPropRefutes φ) :
    ¬ φ.Satisfiable := by
  induction h with
  | nil hnil =>
    rintro ⟨σ, hσ⟩
    simpa using (CNF.eval_eq_true_iff σ _).1 hσ [] hnil
  | @unit φ c l hc hl honly _ ih =>
    rintro ⟨σ, hσ⟩
    have hcσ : c.eval σ = true := (CNF.eval_eq_true_iff σ φ).1 hσ c hc
    obtain ⟨m, hm, hσm⟩ := (Clause.eval_eq_true_iff σ c).1 hcσ
    have hσl : σ l.1 = l.2 := honly m hm ▸ hσm
    exact ih ⟨σ, (CNF.eval_restrict_of_eq hσl).trans hσ⟩

/-- Unit propagation refutation is monotone under subclause-wise inclusion. -/
theorem UnitPropRefutes.mono_subclause {φ ψ : CNF V} (h : UnitPropRefutes φ)
    (hsub : ∀ c ∈ φ, ∃ d ∈ ψ, ∀ l ∈ d, l ∈ c) : UnitPropRefutes ψ := by
  induction h generalizing ψ with
  | nil hnil =>
    obtain ⟨d, hd, hdnil⟩ := hsub [] hnil
    have : d = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => List.not_mem_nil (hdnil l hl)
    exact .nil (this ▸ hd)
  | @unit φ c l hc hl honly _ ih =>
    obtain ⟨d, hd, hdc⟩ := hsub c hc
    cases d with
    | nil => exact .nil hd
    | cons m ds =>
      have hml : m = l := honly m (hdc m List.mem_cons_self)
      refine .unit hd (hml ▸ List.mem_cons_self) (fun x hx => honly x (hdc x hx))
        (ih fun c' hc' => ?_)
      obtain ⟨c₀, hc₀, hlc₀, rfl⟩ := CNF.mem_restrict.1 hc'
      obtain ⟨e, he, hec₀⟩ := hsub c₀ hc₀
      have hle : l ∉ e := fun hmem => hlc₀ (hec₀ l hmem)
      refine ⟨e.filter (· ≠ (l.1, !l.2)), CNF.mem_restrict.2 ⟨e, he, hle, rfl⟩, fun x hx => ?_⟩
      obtain ⟨hxe, hxne⟩ := List.mem_filter.1 hx
      exact List.mem_filter.2 ⟨hec₀ x hxe, hxne⟩

/-- Unit propagation refutation survives adding clauses. -/
theorem UnitPropRefutes.mono {φ ψ : CNF V} (h : UnitPropRefutes φ) (hφψ : φ ⊆ ψ) :
    UnitPropRefutes ψ :=
  h.mono_subclause fun c hc => ⟨c, hφψ hc, fun _ hl => hl⟩

/-- If `φ.restrictList ls ⊢₁ ⊥`, then `φ ++ ls.map (fun l => [l]) ⊢₁ ⊥`. -/
theorem UnitPropRefutes.of_restrictList {φ : CNF V} {ls : List (Literal V)}
    (h : UnitPropRefutes (φ.restrictList ls)) :
    UnitPropRefutes (φ ++ ls.map fun l => [l]) := by
  induction hlen : ls.length using Nat.strong_induction_on generalizing ls φ with
  | ind n ih =>
    cases ls with
    | nil => simpa using h
    | cons l ls =>
      rw [CNF.restrictList_cons] at h
      refine .singleton (List.mem_append_right _ List.mem_cons_self) ?_
      by_cases hneg : Std.Sat.Literal.negate l ∈ ls
      · refine .nil ?_
        refine CNF.mem_restrict.2 ⟨[Std.Sat.Literal.negate l],
          List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, hneg, rfl⟩)),
          ?_, ?_⟩
        · simpa using literal_ne_negate l
        · simp [Std.Sat.Literal.negate]
      · have hclean : (φ.restrict l.1 l.2).restrictList (ls.filter (· ≠ l)) =
            (φ.restrict l.1 l.2).restrictList ls := by
          suffices ∀ (ψ : CNF V), l.1 ∉ ψ.vars →
              ψ.restrictList (ls.filter (· ≠ l)) = ψ.restrictList ls by
            exact this _ (CNF.notMem_vars_restrict φ l.1 l.2)
          clear h hneg ih hlen n
          induction ls with
          | nil => intro _ _; rfl
          | cons m ms ihm =>
            intro ψ hψ
            by_cases hml : m = l
            · subst hml
              simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                Bool.false_eq_true, ↓reduceIte, CNF.restrictList_cons,
                CNF.restrict_eq_self_of_notMem_vars hψ]
              exact ihm ψ hψ
            · simp only [List.filter_cons, ne_eq, hml, not_false_eq_true, decide_true, ↓reduceIte,
                CNF.restrictList_cons]
              refine ihm (ψ.restrict m.1 m.2) fun hmem => hψ ?_
              exact List.mem_toFinset.1 (Finset.mem_of_mem_erase
                (CNF.vars_restrict_subset (List.mem_toFinset.2 hmem)))
        have hlt : (ls.filter (· ≠ l)).length < n := by
          have := List.length_filter_le (· ≠ l) ls
          simp only [List.length_cons] at hlen
          omega
        have hih := ih _ hlt (hclean.symm ▸ h) rfl
        refine hih.mono fun c hc => ?_
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨d, hd, hld, rfl⟩ := CNF.mem_restrict.1 hc
          exact CNF.mem_restrict.2 ⟨d, List.mem_append_left _ hd, hld, rfl⟩
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hc
          obtain ⟨hmls, hmne⟩ := List.mem_filter.1 hm
          have hmne' : m ≠ l := of_decide_eq_true hmne
          have hm1 : m.1 ≠ l.1 := by
            intro heq
            rcases m with ⟨v, b⟩
            rcases l with ⟨u, a⟩
            dsimp only at heq
            subst heq
            cases a <;> cases b
            · exact hmne' rfl
            · exact hneg hmls
            · exact hneg hmls
            · exact hmne' rfl
          refine CNF.mem_restrict.2 ⟨[m],
            List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, hmls, rfl⟩)),
            ?_, ?_⟩
          · simp [hmne'.symm]
          · have hmneg : m ≠ (l.1, !l.2) := by
              intro heq
              exact hm1 (by simpa using congrArg Prod.fst heq)
            simp [hmneg]

/-- If `φ.restrictList (c.map Literal.negate) ⊢₁ ⊥`, then `φ ++ negateClause c ⊢₁ ⊥`. -/
theorem UnitPropRefutes.of_restrictList_negate {φ : CNF V} {c : Clause V}
    (h : UnitPropRefutes (φ.restrictList (c.map Std.Sat.Literal.negate))) :
    UnitPropRefutes (φ ++ negateClause c) := by
  have heq : (c.map Std.Sat.Literal.negate).map (fun l => [l]) = negateClause c := by
    simp [negateClause, List.map_map, Function.comp_def]
  exact heq ▸ UnitPropRefutes.of_restrictList h

/-- If a clause `c` is a tautology (contains both `l` and `l.negate`), then `φ ++ negateClause c`
is refuted by unit propagation. -/
theorem UnitPropRefutes.of_tautology {φ : CNF V} {c : Clause V} {l : Literal V}
    (h₁ : l ∈ c) (h₂ : Std.Sat.Literal.negate l ∈ c) :
    UnitPropRefutes (φ ++ negateClause c) := by
  refine .singleton (List.mem_append_right _ (mem_negateClause.2 ⟨l, h₁, rfl⟩)) ?_
  refine .nil (CNF.mem_restrict.2 ⟨[l], List.mem_append_right _ ?_, ?_, ?_⟩)
  · exact mem_negateClause.2 ⟨Std.Sat.Literal.negate l, h₂, by simp⟩
  · simpa using (literal_ne_negate l).symm
  · simp [Std.Sat.Literal.negate]

/-- If `ls` contains complementary literals `l` and `l.negate`, then
`φ ++ ls.map (fun l => [l]) ⊢₁ ⊥`. -/
theorem UnitPropRefutes.of_compl_mem {φ : CNF V} {ls : List (Literal V)} {l : Literal V}
    (h₁ : l ∈ ls) (h₂ : Std.Sat.Literal.negate l ∈ ls) :
    UnitPropRefutes (φ ++ ls.map fun m => [m]) := by
  refine .singleton (List.mem_append_right _ (List.mem_map.2 ⟨l, h₁, rfl⟩)) ?_
  refine .nil (CNF.mem_restrict.2 ⟨[Std.Sat.Literal.negate l],
    List.mem_append_right _ (List.mem_map.2 ⟨Std.Sat.Literal.negate l, h₂, rfl⟩),
    by simpa using literal_ne_negate l, by simp [Std.Sat.Literal.negate]⟩)

/-- Helper tracking a clause `d ∈ φ` through `restrictList ls` when no literal of `d` is satisfied
by `ls`. -/
private theorem mem_restrictList_filter {φ : CNF V} {d : Clause V} (hd : d ∈ φ)
    {ls : List (Literal V)} (hunsat : ∀ l ∈ d, l ∉ ls) :
    d.filter (fun l => decide (Std.Sat.Literal.negate l ∉ ls)) ∈ φ.restrictList ls := by
  induction ls generalizing φ d with
  | nil =>
    simpa [List.filter_eq_self] using hd
  | cons m ms ih =>
    rw [CNF.restrictList_cons]
    have hm : m ∉ d := fun hmd => hunsat m hmd List.mem_cons_self
    have hd' : d.filter (· ≠ (m.1, !m.2)) ∈ φ.restrict m.1 m.2 :=
      CNF.mem_restrict.2 ⟨d, hd, hm, rfl⟩
    have hunsat' : ∀ l ∈ d.filter (· ≠ (m.1, !m.2)), l ∉ ms := fun l hl hms =>
      hunsat l (List.mem_filter.1 hl).1 (List.mem_cons_of_mem _ hms)
    have hmem := ih hd' hunsat'
    have hfilt : (d.filter (· ≠ (m.1, !m.2))).filter
        (fun l => decide (Std.Sat.Literal.negate l ∉ ms)) =
        d.filter (fun l => decide (Std.Sat.Literal.negate l ∉ m :: ms)) := by
      rw [List.filter_filter]
      refine List.filter_congr fun l _ => ?_
      have hneq : (l ≠ (m.1, !m.2)) ↔ (Std.Sat.Literal.negate l ≠ m) := by
        rcases l with ⟨v, b⟩
        rcases m with ⟨u, a⟩
        simp only [Std.Sat.Literal.negate, ne_eq, Prod.mk.injEq]
        cases a <;> cases b <;> simp
      change (decide (Std.Sat.Literal.negate l ∉ ms) && decide (l ≠ (m.1, !m.2))) =
        decide (Std.Sat.Literal.negate l ∉ m :: ms)
      by_cases h1 : Std.Sat.Literal.negate l = m <;>
        by_cases h2 : Std.Sat.Literal.negate l ∈ ms
      · have hne : ¬ (l ≠ (m.1, !m.2)) := fun h => hneq.1 h h1
        simp [h1, hne]
      · have hne : ¬ (l ≠ (m.1, !m.2)) := fun h => hneq.1 h h1
        simp [h1, hne]
      · simp [h2]
      · have hne : l ≠ (m.1, !m.2) := hneq.2 h1
        simp [h1, h2, hne]
    exact hfilt ▸ hmem

/-- **Unit-propagation certificate (conflict)**: if `φ` contains a clause `d` whose literals are
all negated in `ls`, then `φ ++ ls.map (fun l => [l]) ⊢₁ ⊥`. -/
theorem UnitPropRefutes.of_mem_falsified {φ : CNF V} {d : Clause V} (hd : d ∈ φ)
    {ls : List (Literal V)} (hsub : ∀ l ∈ d, Std.Sat.Literal.negate l ∈ ls) :
    UnitPropRefutes (φ ++ ls.map fun l => [l]) := by
  by_cases hsat : ∃ l ∈ d, l ∈ ls
  · obtain ⟨l, hld, hlls⟩ := hsat
    exact .of_compl_mem hlls (hsub l hld)
  · push Not at hsat
    have hmem := mem_restrictList_filter hd hsat
    have hnil : d.filter (fun l => decide (Std.Sat.Literal.negate l ∉ ls)) = [] :=
      List.filter_eq_nil_iff.2 fun l hl => by simp [hsub l hl]
    exact .of_restrictList (.nil (hnil ▸ hmem))

/-- **Unit-propagation certificate (chained propagation)**: if `φ` contains a clause `d` whose
literals other than `u` are negated in `ls`, and `φ.restrictList (ls ++ [u]) ⊢₁ ⊥`, then
`φ.restrictList ls ⊢₁ ⊥` (assuming `ls` contains no complementary pair). -/
theorem UnitPropRefutes.restrictList_step {φ : CNF V} {d : Clause V} (hd : d ∈ φ)
    {ls : List (Literal V)} (u : Literal V)
    (hno : ∀ l ∈ ls, Std.Sat.Literal.negate l ∉ ls)
    (hother : ∀ l ∈ d, l ≠ u → Std.Sat.Literal.negate l ∈ ls)
    (hnext : UnitPropRefutes (φ.restrictList (ls ++ [u]))) :
    UnitPropRefutes (φ.restrictList ls) := by
  have hnext' : UnitPropRefutes ((φ.restrictList ls).restrict u.1 u.2) := by
    simpa [CNF.restrictList, List.foldl_append] using hnext
  by_cases huls : u ∈ ls
  · have hu_not : u.1 ∉ (φ.restrictList ls).vars := fun hv =>
      (Finset.mem_sdiff.1 (CNF.vars_restrictList_subset φ ls (List.mem_toFinset.2 hv))).2
        (List.mem_toFinset.2 (List.mem_map.2 ⟨u, huls, rfl⟩))
    rwa [CNF.restrict_eq_self_of_notMem_vars hu_not] at hnext'
  · have hunsat : ∀ l ∈ d, l ∉ ls := fun l hld hlls => by
      by_cases hlu : l = u
      · exact huls (hlu ▸ hlls)
      · exact hno l hlls (hother l hld hlu)
    have hmem := mem_restrictList_filter hd hunsat
    by_cases hu : u ∈ d ∧ Std.Sat.Literal.negate u ∉ ls
    · refine .unit hmem (List.mem_filter.2 ⟨hu.1, decide_eq_true hu.2⟩) ?_ hnext'
      intro m hm
      obtain ⟨hmd, hmnot⟩ := List.mem_filter.1 hm
      by_contra hne
      exact of_decide_eq_true hmnot (hother m hmd hne)
    · have hnil : d.filter (fun l => decide (Std.Sat.Literal.negate l ∉ ls)) = [] := by
        refine List.filter_eq_nil_iff.2 fun l hld => ?_
        simp only [decide_eq_true_eq, not_not]
        by_cases hlu : l = u
        · subst hlu
          by_contra hnot
          exact hu ⟨hld, hnot⟩
        · exact hother l hld hlu
      exact .nil (hnil ▸ hmem)

/-- A clause `c` is an *asymmetric tautology* (AT) with respect to a CNF formula `φ` if
`φ ++ negateClause c` is refuted by unit propagation. -/
def IsAT (φ : CNF V) (c : Clause V) : Prop :=
  UnitPropRefutes (φ ++ negateClause c)

/-- Unfolding characterization of `IsAT`. -/
theorem isAT_iff {φ : CNF V} {c : Clause V} :
    IsAT φ c ↔ UnitPropRefutes (φ ++ negateClause c) := by
  rfl

/-- An asymmetric tautology `c` w.r.t. `φ` holds under every satisfying assignment of `φ`. -/
theorem IsAT.eval_eq_true {φ : CNF V} {c : Clause V} (h : IsAT φ c) {σ : V → Bool}
    (hσ : φ.eval σ = true) : c.eval σ = true := by
  by_contra hc
  have hfalse : c.eval σ = false := Bool.eq_false_iff.2 hc
  exact h.not_satisfiable ⟨σ, by
    rw [CNF.eval_append, hσ, (eval_negateClause_eq_true_iff σ c).2 hfalse]
    rfl⟩

/-- `IsAT` is monotone in the formula `φ`. -/
theorem IsAT.mono {φ ψ : CNF V} {c : Clause V} (h : IsAT φ c) (hsub : φ ⊆ ψ) : IsAT ψ c :=
  UnitPropRefutes.mono h fun _ hd =>
    (List.mem_append.1 hd).elim (fun hd' => List.mem_append_left _ (hsub hd'))
      (List.mem_append_right _)

/-- Every clause containing a clause of `φ` as a literal subset is AT w.r.t. `φ`. -/
theorem isAT_of_subclause {φ : CNF V} {c d : Clause V} (hd : d ∈ φ) (hsub : ∀ l ∈ d, l ∈ c) :
    IsAT φ c := by
  have heq : (c.map Std.Sat.Literal.negate).map (fun l => [l]) = negateClause c := by
    simp [negateClause, List.map_map, Function.comp_def]
  rw [IsAT, ← heq]
  exact UnitPropRefutes.of_mem_falsified hd fun l hl =>
    List.mem_map.2 ⟨l, hsub l hl, rfl⟩

/-- Every clause already in `φ` is AT w.r.t. `φ`. -/
theorem isAT_of_mem {φ : CNF V} {c : Clause V} (hc : c ∈ φ) : IsAT φ c :=
  isAT_of_subclause hc fun _ hl => hl

/-- Every resolvent of two clauses in `φ` is an asymmetric tautology w.r.t. `φ`. -/
theorem isAT_resolvent {φ : CNF V} {c₁ c₂ : Clause V} {v : V}
    (h₁ : c₁ ∈ φ) (h₂ : c₂ ∈ φ) : IsAT φ (c₁.resolvent c₂ v) := by
  set c := c₁.resolvent c₂ v
  set ls := c.map Std.Sat.Literal.negate
  have heq : ls.map (fun l => [l]) = negateClause c := by
    simp [ls, negateClause, List.map_map, Function.comp_def]
  rw [IsAT, ← heq]
  by_cases hcontr : ∃ l ∈ ls, Std.Sat.Literal.negate l ∈ ls
  · obtain ⟨l, hl1, hl2⟩ := hcontr
    exact .of_compl_mem hl1 hl2
  · push Not at hcontr
    refine UnitPropRefutes.of_restrictList ?_
    refine UnitPropRefutes.restrictList_step h₁ (v, true) hcontr ?_ ?_
    · intro l hl hne
      exact List.mem_map.2 ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hne⟩), rfl⟩
    · by_cases hv : (v, false) ∈ ls
      · have h1all : ∀ l ∈ c₁, Std.Sat.Literal.negate l ∈ ls := fun l hl => by
          by_cases hlv : l = (v, true)
          · exact hlv ▸ hv
          · exact List.mem_map.2 ⟨l, Clause.mem_resolvent.2 (Or.inl ⟨hl, hlv⟩), rfl⟩
        have hunsat1 : ∀ l ∈ c₁, l ∉ ls := fun l hld hlls => hcontr l hlls (h1all l hld)
        have hmem1 := mem_restrictList_filter h₁ hunsat1
        have hnil1 : c₁.filter (fun l => decide (Std.Sat.Literal.negate l ∉ ls)) = [] :=
          List.filter_eq_nil_iff.2 fun l hl => by simp [h1all l hl]
        have hnil_ls : [] ∈ φ.restrictList ls := hnil1 ▸ hmem1
        have hnil_ext : [] ∈ (φ.restrictList ls).restrict v true :=
          CNF.mem_restrict.2 ⟨[], hnil_ls, by simp, rfl⟩
        exact .nil (by simpa [CNF.restrictList, List.foldl_append] using hnil_ext)
      · have hno' : ∀ l ∈ ls ++ [(v, true)],
            Std.Sat.Literal.negate l ∉ ls ++ [(v, true)] := by
          intro l hl hneg
          simp only [List.mem_append, List.mem_singleton] at hl hneg
          rcases hl with hl | rfl <;> rcases hneg with hneg | hneg
          · exact hcontr l hl hneg
          · rw [← negate_negate l, hneg] at hl
            exact hv hl
          · exact hv hneg
          · simp [Std.Sat.Literal.negate] at hneg
        have h2all : ∀ l ∈ c₂, Std.Sat.Literal.negate l ∈ ls ++ [(v, true)] := fun l hl => by
          by_cases hlv : l = (v, false)
          · subst hlv; simp [Std.Sat.Literal.negate]
          · exact List.mem_append_left _ (List.mem_map.2 ⟨l,
              Clause.mem_resolvent.2 (Or.inr ⟨hl, hlv⟩), rfl⟩)
        have hunsat2 : ∀ l ∈ c₂, l ∉ ls ++ [(v, true)] := fun l hl hmem =>
          hno' l hmem (h2all l hl)
        have hmem2 := mem_restrictList_filter h₂ hunsat2
        have hnil2 : c₂.filter
            (fun l => decide (Std.Sat.Literal.negate l ∉ ls ++ [(v, true)])) = [] :=
          List.filter_eq_nil_iff.2 fun l hl => by simp [h2all l hl]
        rw [hnil2] at hmem2
        exact .nil hmem2

/-- A clause `c` is a *resolution asymmetric tautology* (RAT) with respect to a CNF formula `φ`
if there exists a literal `l ∈ c` such that for every clause `e ∈ φ` containing `l.negate`,
letting `d = e.filter (· ≠ l.negate)`, unit propagation refutes
`φ ++ negateClause d ++ negateClause c`. -/
def IsRAT (φ : CNF V) (c : Clause V) : Prop :=
  ∃ l ∈ c, ∀ e ∈ φ, Std.Sat.Literal.negate l ∈ e →
    UnitPropRefutes (φ ++ negateClause (e.filter (· ≠ Std.Sat.Literal.negate l)) ++ negateClause c)

/-- Unfolding characterization of `IsRAT`. -/
theorem isRAT_iff {φ : CNF V} {c : Clause V} :
    IsRAT φ c ↔
      ∃ l ∈ c, ∀ e ∈ φ, Std.Sat.Literal.negate l ∈ e →
        UnitPropRefutes
          (φ ++ negateClause (e.filter (· ≠ Std.Sat.Literal.negate l)) ++ negateClause c) := by
  rfl

/-- Every clause `c` containing a literal `l` whose negation does not occur in `φ` is RAT w.r.t.
`φ`. -/
theorem isRAT_of_notMem_negate {φ : CNF V} {c : Clause V} {l : Literal V}
    (hl : l ∈ c) (habs : ∀ e ∈ φ, Std.Sat.Literal.negate l ∉ e) : IsRAT φ c :=
  ⟨l, hl, fun e he hmem => absurd hmem (habs e he)⟩

/-- Every nonempty asymmetric tautology is also a resolution asymmetric tautology. -/
theorem IsAT.isRAT {φ : CNF V} {c : Clause V} (h : IsAT φ c) (hne : c ≠ []) : IsRAT φ c := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil c hne
  refine ⟨l, hl, fun e _ _ => UnitPropRefutes.mono h fun d hd => ?_⟩
  rcases List.mem_append.1 hd with hd | hd
  · exact List.mem_append_left _ (List.mem_append_left _ hd)
  · exact List.mem_append_right _ hd

/-- **Soundness of RAT addition/elimination**: adding a RAT clause `c` to a satisfiable formula `φ`
preserves satisfiability. -/
theorem IsRAT.satisfiable_cons {φ : CNF V} {c : Clause V} (h : IsRAT φ c)
    (hsat : φ.Satisfiable) : CNF.Satisfiable (c :: φ) := by
  obtain ⟨l, hl, hrat⟩ := h
  obtain ⟨σ, hσ⟩ := hsat
  by_cases hc : c.eval σ = true
  · exact ⟨σ, by simp [hc, hσ]⟩
  · have hcfalse : c.eval σ = false := Bool.eq_false_iff.2 hc
    let σ' : V → Bool := Function.update σ l.1 l.2
    refine ⟨σ', ?_⟩
    rw [CNF.eval_cons, Bool.and_eq_true]
    refine ⟨(Clause.eval_eq_true_iff σ' c).2 ⟨l, hl, by simp [σ']⟩,
      (CNF.eval_eq_true_iff σ' φ).2 fun e he => ?_⟩
    by_cases hneg : Std.Sat.Literal.negate l ∈ e
    · have hDeval : Clause.eval σ (e.filter (· ≠ Std.Sat.Literal.negate l)) = true := by
        by_contra hD
        have hDfalse : Clause.eval σ (e.filter (· ≠ Std.Sat.Literal.negate l)) = false :=
          Bool.eq_false_iff.2 hD
        refine (hrat e he hneg).not_satisfiable ⟨σ, ?_⟩
        rw [CNF.eval_append, CNF.eval_append, hσ,
          (eval_negateClause_eq_true_iff σ _).2 hDfalse,
          (eval_negateClause_eq_true_iff σ _).2 hcfalse]
        rfl
      obtain ⟨m, hm, hσm⟩ := (Clause.eval_eq_true_iff σ _).1 hDeval
      obtain ⟨hme, hmne⟩ := List.mem_filter.1 hm
      have hmne' : m ≠ Std.Sat.Literal.negate l := of_decide_eq_true hmne
      refine (Clause.eval_eq_true_iff σ' e).2 ⟨m, hme, ?_⟩
      by_cases hmv : m.1 = l.1
      · rcases m with ⟨v, b⟩
        rcases l with ⟨u, a⟩
        dsimp only at hmv
        subst hmv
        have hba : b = a := by
          cases a <;> cases b
          · rfl
          · exact absurd rfl hmne'
          · exact absurd rfl hmne'
          · rfl
        subst hba
        simp [σ']
      · simpa [σ', Function.update_of_ne hmv] using hσm
    · have heσ : e.eval σ = true := (CNF.eval_eq_true_iff σ φ).1 hσ e he
      obtain ⟨m, hme, hσm⟩ := (Clause.eval_eq_true_iff σ e).1 heσ
      refine (Clause.eval_eq_true_iff σ' e).2 ⟨m, hme, ?_⟩
      by_cases hmv : m.1 = l.1
      · rcases m with ⟨v, b⟩
        rcases l with ⟨u, a⟩
        dsimp only at hmv
        subst hmv
        have hba : b = a := by
          cases a <;> cases b
          · rfl
          · exact absurd hme hneg
          · exact absurd hme hneg
          · rfl
        subst hba
        simp [σ']
      · simpa [σ', Function.update_of_ne hmv] using hσm

/-- A single **DRAT step** (`ATA`, `ATE`, `RATA`, or `RATE`) transforming CNF formula `φ` into
`ψ`. -/
inductive DRATStep : CNF V → CNF V → Prop
  /-- Asymmetric Tautology Addition (`ATA`): `F ↦ C :: F` when `C` is AT w.r.t. `F`. -/
  | ata {φ : CNF V} {c : Clause V} (h : IsAT φ c) : DRATStep φ (c :: φ)
  /-- Asymmetric Tautology Elimination (`ATE`): `F₁ ++ C :: F₂ ↦ F₁ ++ F₂` when `C` is AT w.r.t.
  `F₁ ++ F₂`. -/
  | ate {φ₁ φ₂ : CNF V} {c : Clause V} (h : IsAT (φ₁ ++ φ₂) c) :
      DRATStep (φ₁ ++ c :: φ₂) (φ₁ ++ φ₂)
  /-- Resolution Asymmetric Tautology Addition (`RATA`): `F ↦ C :: F` when `C` is RAT w.r.t. `F`. -/
  | rata {φ : CNF V} {c : Clause V} (h : IsRAT φ c) : DRATStep φ (c :: φ)
  /-- Resolution Asymmetric Tautology Elimination (`RATE`): `F₁ ++ C :: F₂ ↦ F₁ ++ F₂` when `C`
  is RAT w.r.t. `F₁ ++ F₂`. -/
  | rate {φ₁ φ₂ : CNF V} {c : Clause V} (h : IsRAT (φ₁ ++ φ₂) c) :
      DRATStep (φ₁ ++ c :: φ₂) (φ₁ ++ φ₂)

/-- Every DRAT step preserves satisfiability in both directions. -/
theorem DRATStep.satisfiable_iff {φ ψ : CNF V} (h : DRATStep φ ψ) :
    φ.Satisfiable ↔ ψ.Satisfiable := by
  cases h with
  | ata hat =>
    exact ⟨fun ⟨σ, hσ⟩ => ⟨σ, by simp [hat.eval_eq_true hσ, hσ]⟩,
      fun ⟨σ, hσ⟩ => ⟨σ, by simp only [CNF.eval_cons, Bool.and_eq_true] at hσ; exact hσ.2⟩⟩
  | ate hat =>
    constructor
    · rintro ⟨σ, hσ⟩
      simp only [CNF.eval_append, CNF.eval_cons, Bool.and_eq_true] at hσ
      exact ⟨σ, by simp [hσ.1, hσ.2.2]⟩
    · rintro ⟨σ, hσ⟩
      have hc := hat.eval_eq_true hσ
      simp only [CNF.eval_append, Bool.and_eq_true] at hσ
      exact ⟨σ, by simp [hσ.1, hc, hσ.2]⟩
  | rata hrat =>
    exact ⟨hrat.satisfiable_cons,
      fun ⟨σ, hσ⟩ => ⟨σ, by simp only [CNF.eval_cons, Bool.and_eq_true] at hσ; exact hσ.2⟩⟩
  | rate hrat =>
    constructor
    · rintro ⟨σ, hσ⟩
      simp only [CNF.eval_append, CNF.eval_cons, Bool.and_eq_true] at hσ
      exact ⟨σ, by simp [hσ.1, hσ.2.2]⟩
    · intro hsat
      obtain ⟨σ, hσ⟩ := hrat.satisfiable_cons hsat
      simp only [CNF.eval_cons, CNF.eval_append, Bool.and_eq_true] at hσ
      exact ⟨σ, by simp [hσ.1, hσ.2.1, hσ.2.2]⟩

/-- Multi-step **DRAT derivation** `DRATDerives φ ψ k`: `ψ` is reached from `φ` in `k` DRAT
steps. -/
inductive DRATDerives : CNF V → CNF V → ℕ → Prop
  /-- Zero steps. -/
  | refl (φ : CNF V) : DRATDerives φ φ 0
  /-- One DRAT step followed by `k` steps. -/
  | step {φ₁ φ₂ φ₃ : CNF V} {k : ℕ} (h₁ : DRATStep φ₁ φ₂) (h₂ : DRATDerives φ₂ φ₃ k) :
      DRATDerives φ₁ φ₃ (k + 1)

/-- Transitivity (composition) of DRAT derivations, summing step counts. -/
theorem DRATDerives.trans {φ₁ φ₂ φ₃ : CNF V} {k₁ k₂ : ℕ}
    (h₁ : DRATDerives φ₁ φ₂ k₁) (h₂ : DRATDerives φ₂ φ₃ k₂) :
    DRATDerives φ₁ φ₃ (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step s _ ih =>
    rw [Nat.succ_add]
    exact .step s (ih h₂)

/-- Every DRAT derivation preserves satisfiability. -/
theorem DRATDerives.satisfiable_iff {φ ψ : CNF V} {k : ℕ} (h : DRATDerives φ ψ k) :
    φ.Satisfiable ↔ ψ.Satisfiable := by
  induction h with
  | refl => exact Iff.rfl
  | step s _ ih => exact s.satisfiable_iff.trans ih

/-- A **DRAT refutation** of `φ` in at most `k` steps derives a formula containing the empty
clause `[]`. -/
@[expose] def DRATRefutesInSize (φ : CNF V) (k : ℕ) : Prop :=
  ∃ ψ m, m ≤ k ∧ DRATDerives φ ψ m ∧ [] ∈ ψ

/-- **Soundness of DRAT**: any formula with a DRAT refutation is unsatisfiable. -/
theorem DRATRefutesInSize.not_satisfiable {φ : CNF V} {k : ℕ} (h : DRATRefutesInSize φ k) :
    ¬ φ.Satisfiable := by
  obtain ⟨ψ, _, _, hd, hnil⟩ := h
  rw [hd.satisfiable_iff]
  rintro ⟨σ, hσ⟩
  simpa using (CNF.eval_eq_true_iff σ ψ).1 hσ [] hnil

/-- Multi-step **DRAT⁻ derivation** `DRATMinusDerives allowed φ ψ k`: `ψ` is reached from `φ` in
`k` DRAT steps, and every clause ever present uses only variables in `allowed` (no new variables
introduced when `allowed = φ.vars.toFinset`). -/
inductive DRATMinusDerives (allowed : Finset V) : CNF V → CNF V → ℕ → Prop
  /-- Zero steps. -/
  | refl (φ : CNF V) : DRATMinusDerives allowed φ φ 0
  /-- One DRAT step whose output clauses all lie in `allowed`, followed by `k` steps. -/
  | step {φ₁ φ₂ φ₃ : CNF V} {k : ℕ} (h₁ : DRATStep φ₁ φ₂)
      (hvars : ∀ c ∈ φ₂, ∀ l ∈ c, l.1 ∈ allowed)
      (h₂ : DRATMinusDerives allowed φ₂ φ₃ k) :
      DRATMinusDerives allowed φ₁ φ₃ (k + 1)

/-- Transitivity of `DRATMinusDerives`. -/
theorem DRATMinusDerives.trans {allowed : Finset V} {φ₁ φ₂ φ₃ : CNF V} {k₁ k₂ : ℕ}
    (h₁ : DRATMinusDerives allowed φ₁ φ₂ k₁) (h₂ : DRATMinusDerives allowed φ₂ φ₃ k₂) :
    DRATMinusDerives allowed φ₁ φ₃ (k₁ + k₂) := by
  induction h₁ with
  | refl => simpa using h₂
  | step s hv _ ih =>
    rw [Nat.succ_add]
    exact .step s hv (ih h₂)

/-- Every DRAT⁻ derivation is a DRAT derivation of the same length. -/
theorem DRATMinusDerives.toDRAT {allowed : Finset V} {φ ψ : CNF V} {k : ℕ}
    (h : DRATMinusDerives allowed φ ψ k) : DRATDerives φ ψ k := by
  induction h with
  | refl => exact .refl _
  | step s _ _ ih => exact .step s ih

/-- A **DRAT⁻ refutation** of `φ` in at most `k` steps uses no variables outside `φ.vars`. -/
@[expose] def DRATMinusRefutesInSize (φ : CNF V) (k : ℕ) : Prop :=
  ∃ ψ m, m ≤ k ∧ DRATMinusDerives φ.vars.toFinset φ ψ m ∧ [] ∈ ψ

/-- Every DRAT⁻ refutation is a DRAT refutation. -/
theorem DRATMinusRefutesInSize.toDRAT {φ : CNF V} {k : ℕ} (h : DRATMinusRefutesInSize φ k) :
    DRATRefutesInSize φ k :=
  let ⟨ψ, m, hm, hd, hnil⟩ := h; ⟨ψ, m, hm, hd.toDRAT, hnil⟩

/-- **Soundness of DRAT⁻**: any formula with a DRAT⁻ refutation is unsatisfiable. -/
theorem DRATMinusRefutesInSize.not_satisfiable {φ : CNF V} {k : ℕ}
    (h : DRATMinusRefutesInSize φ k) : ¬ φ.Satisfiable :=
  h.toDRAT.not_satisfiable

/-- Adding a single clause `c` that is AT w.r.t. `φ` (and uses only `allowed` variables) is a
1-step DRAT⁻ derivation, provided `φ` already uses only `allowed` variables. -/
theorem dratMinus_ata {allowed : Finset V} {φ : CNF V} {c : Clause V}
    (hφ : ∀ d ∈ φ, ∀ l ∈ d, l.1 ∈ allowed)
    (hc : ∀ l ∈ c, l.1 ∈ allowed) (hat : IsAT φ c) :
    DRATMinusDerives allowed φ (c :: φ) 1 :=
  .step (.ata hat) (by
    intro d hd l hl
    rcases List.mem_cons.1 hd with rfl | hd'
    · exact hc l hl
    · exact hφ d hd' l hl) (.refl _)

/-- **Resolution simulates in DRAT⁻ with no overhead**: any resolution proof `ls` from `φ`
translates into a DRAT⁻ derivation of `ls ++ φ` in `ls.length` ATA steps using no new variables. -/
theorem dratMinusDerives_of_isProof {allowed : Finset V} {φ : CNF V} {ls : List (Clause V)}
    (hφ : ∀ d ∈ φ, ∀ l ∈ d, l.1 ∈ allowed) (hp : φ.IsProof ls) :
    DRATMinusDerives allowed φ (ls ++ φ) ls.length := by
  have hvars_ls : ∀ {ks : List (Clause V)}, φ.IsProof ks →
      ∀ c ∈ ks, ∀ l ∈ c, l.1 ∈ allowed := fun hk c hc l hl => by
    obtain ⟨d, hd, b, hlb⟩ := CNF.mem_vars.1 (hk.fst_mem_vars hc hl)
    exact hφ d hd (l.1, b) hlb
  induction hp with
  | nil => exact .refl φ
  | @mem ls c hp' hc ih =>
    have h1 : DRATMinusDerives allowed (ls ++ φ) (c :: (ls ++ φ)) 1 :=
      dratMinus_ata
        (fun d hd l hl => (List.mem_append.1 hd).elim (hvars_ls hp' d · l hl) (hφ d · l hl))
        (fun l hl => hφ c hc l hl)
        (isAT_of_mem (List.mem_append_right _ hc))
    simpa [List.cons_append] using ih.trans h1
  | @resolvent ls c₁ c₂ v hp' h₁ h₂ _ _ ih =>
    have h1 : DRATMinusDerives allowed (ls ++ φ) (c₁.resolvent c₂ v :: (ls ++ φ)) 1 :=
      dratMinus_ata
        (fun d hd l hl => (List.mem_append.1 hd).elim (hvars_ls hp' d · l hl) (hφ d · l hl))
        (fun l hl => by
          rcases Clause.mem_resolvent.1 hl with ⟨hl₁, -⟩ | ⟨hl₂, -⟩
          · exact hvars_ls hp' c₁ h₁ l hl₁
          · exact hvars_ls hp' c₂ h₂ l hl₂)
        (isAT_resolvent (List.mem_append_left _ h₁) (List.mem_append_left _ h₂))
    simpa [List.cons_append] using ih.trans h1

/-- Any resolution refutation of `φ` of size `s` gives a DRAT⁻ refutation of `φ` in at most `s`
steps. -/
theorem dratMinusRefutesInSize_of_refutableInSize {φ : CNF V} {s : ℕ}
    (h : φ.RefutableInSize s) : DRATMinusRefutesInSize φ s := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  have hφ : ∀ d ∈ φ, ∀ l ∈ d, l.1 ∈ φ.vars.toFinset := fun d hd l hl =>
    List.mem_toFinset.2 (CNF.mem_vars.2 ⟨d, hd, l.2, hl⟩)
  exact ⟨ls ++ φ, ls.length, hlen, dratMinusDerives_of_isProof hφ hp, List.mem_append_left _ hnil⟩

end DRAT

end CslibFrontier.Logics.Propositional.DRAT
