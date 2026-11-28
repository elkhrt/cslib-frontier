module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.Parity
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Data.Finset.SymmDiff

/-!
# Extended Resolution and Clausal XOR Encodings

This module formalizes Extended Resolution together with canonical clausal XOR encodings and
XOR-derivation primitives on top of `Cslib.Logic.PL.CNF.IsProof` and
`Cslib.Logic.PL.CNF.parityOnEq`:

* **Extended Resolution** (`extAndClauses`, `ERProof`, `ERRefutesInSize`,
  `ERRefutesNoNewVarsInSize`): Tseitin binary AND-extension steps, soundness
  (`ERProof.exists_eval_eq_true`, `ERRefutesInSize.not_satisfiable`), exact equivalence between
  zero-new-variable Extended Resolution and Resolution
  (`erRefutesNoNewVarsInSize_iff_refutableInSize`), and resolution composition
  (`ERProof.comp_isProof`).
* **Canonical ternary and quaternary XOR CNFs** (`xor3`, `xor4`), their Boolean semantics, and
  set-equivalence to `Cslib.Logic.PL.CNF.parityOnEq` (`xor3_clauseEquiv_parityOnEq`).
* **Extended Resolution XOR-extension gadget** (`er_xor3_extension`): deriving a fresh ternary XOR
  definition from standard binary AND-extensions and binary resolution.
* **XOR-addition in Resolution** (`CoversParity`, `xorAdd_coversParity`, `xorAdd_resolution`):
  combining two parity constraints `(S₁, b₁)` and `(S₂, b₂)` in at most `2 ^ #(S₁ ∪ S₂)` new
  resolution steps.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution.Extended

open Cslib Cslib.Logic.PL Finset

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


end ClauseEquiv

/-! ### Extended Resolution -/

section ExtendedResolution

variable {V : Type*}

/-- The three Tseitin extension clauses defining a fresh variable `z` as the conjunction `l₁ ∧ l₂`:
`(¬l₁ ∨ ¬l₂ ∨ z)`, `(l₁ ∨ ¬z)`, and `(l₂ ∨ ¬z)`. -/
def extAndClauses (z : V) (l₁ l₂ : Literal V) : CNF V :=
  [[l₁.negate, l₂.negate, (z, true)], [l₁, (z, false)], [l₂, (z, false)]]

/-- Unfolding equation for `extAndClauses`. -/
theorem extAndClauses_eq (z : V) (l₁ l₂ : Literal V) :
    extAndClauses z l₁ l₂ =
      [[l₁.negate, l₂.negate, (z, true)], [l₁, (z, false)], [l₂, (z, false)]] := by
  rfl

/-- `extAndClauses` has 3 clauses. -/
@[simp] theorem length_extAndClauses (z : V) (l₁ l₂ : Literal V) :
    (extAndClauses z l₁ l₂).length = 3 := by
  rfl

/-- Under an assignment `σ`, `extAndClauses z l₁ l₂` holds iff `σ z = (l₁.eval σ && l₂.eval σ)`. -/
theorem eval_extAndClauses_eq_true_iff (σ : V → Bool) (z : V) (l₁ l₂ : Literal V) :
    CNF.eval σ (extAndClauses z l₁ l₂) = true ↔ σ z = (l₁.eval σ && l₂.eval σ) := by
  simp only [extAndClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_negate, Literal.eval_mk]
  cases Literal.eval σ l₁ <;> cases Literal.eval σ l₂ <;> cases σ z <;> decide

variable [DecidableEq V]

/-- **Extended Resolution proof**: a list of clauses (latest line first) built from clauses of
`φ`, binary resolution steps, and
Tseitin extension steps introducing a fresh variable `z` (absent from `φ` and all prior lines, and
distinct from `l₁.1, l₂.1`) via `extAndClauses z l₁ l₂`. -/
inductive ERProof (φ : CNF V) : CNF V → Prop
  /-- Empty proof. -/
  | nil : ERProof φ []
  /-- Include a clause of `φ`. -/
  | mem {ls : CNF V} {c : Clause V} (h : ERProof φ ls) (hc : c ∈ φ) :
      ERProof φ (c :: ls)
  /-- Binary resolution of two prior lines. -/
  | resolvent {ls : CNF V} {c₁ c₂ : Clause V} (v : V) (h : ERProof φ ls)
      (h₁ : c₁ ∈ ls) (h₂ : c₂ ∈ ls) (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
      ERProof φ (c₁.resolvent c₂ v :: ls)
  /-- Tseitin extension step introducing fresh `z ↔ l₁ ∧ l₂` (3 lines). -/
  | extend {ls : CNF V} (z : V) (l₁ l₂ : Literal V) (h : ERProof φ ls)
      (hzφ : z ∉ φ.vars) (hzls : ∀ c ∈ ls, ∀ l ∈ c, l.1 ≠ z)
      (hz1 : l₁.1 ≠ z) (hz2 : l₂.1 ≠ z) :
      ERProof φ (extAndClauses z l₁ l₂ ++ ls)

/-- Every resolution proof is an Extended Resolution proof with the exact same lines. -/
theorem ERProof.of_isProof {φ : CNF V} {ls : CNF V} (h : φ.IsProof ls) :
    ERProof φ ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih => exact ih.mem hc
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih => exact ih.resolvent v h₁ h₂ hv₁ hv₂

/-- **Soundness of Extended Resolution**: if `φ` is satisfiable, every `ERProof φ ls` has an
assignment satisfying both `φ` and all lines of `ls`. -/
theorem ERProof.exists_eval_eq_true {φ : CNF V} {ls : CNF V} (h : ERProof φ ls)
    (hsat : φ.Satisfiable) : ∃ σ : V → Bool, φ.eval σ = true ∧ ls.eval σ = true := by
  induction h with
  | nil =>
    obtain ⟨σ, hσ⟩ := hsat
    exact ⟨σ, hσ, rfl⟩
  | @mem ls c _ hc ih =>
    obtain ⟨σ, hφ, hls⟩ := ih
    exact ⟨σ, hφ, by simp [(CNF.eval_eq_true_iff σ φ).1 hφ c hc, hls]⟩
  | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
    obtain ⟨σ, hφ, hls⟩ := ih
    have he1 := (CNF.eval_eq_true_iff σ ls).1 hls c₁ h₁
    have he2 := (CNF.eval_eq_true_iff σ ls).1 hls c₂ h₂
    exact ⟨σ, hφ, by simp [Clause.eval_resolvent v he1 he2, hls]⟩
  | @extend ls z l₁ l₂ _ hzφ hzls hz1 hz2 ih =>
    obtain ⟨σ, hφ, hls⟩ := ih
    let b : Bool := l₁.eval σ && l₂.eval σ
    let σ' : V → Bool := Function.update σ z b
    have hφ' : φ.eval σ' = true := by
      rw [CNF.eval_congr (τ := σ) fun v hv =>
        Function.update_of_ne (fun (h : v = z) => hzφ (h ▸ hv)) _ _]
      exact hφ
    have hls' : ls.eval σ' = true := by
      rw [CNF.eval_congr (τ := σ) fun v hv => ?_]
      · exact hls
      · obtain ⟨c, hc, p, hp⟩ := CNF.mem_vars.1 hv
        exact Function.update_of_ne (hzls c hc (v, p) hp) _ _
    have hext : (extAndClauses z l₁ l₂).eval σ' = true := by
      rw [eval_extAndClauses_eq_true_iff]
      simp only [σ', Function.update_self, b, Literal.eval,
        Function.update_of_ne hz1, Function.update_of_ne hz2]
    exact ⟨σ', hφ', by simp [hext, hls']⟩

/-- An Extended Resolution proof deriving `[]` certifies unsatisfiability. -/
theorem ERProof.not_satisfiable {φ : CNF V} {ls : CNF V} (h : ERProof φ ls)
    (hnil : [] ∈ ls) : ¬ φ.Satisfiable := by
  intro hsat
  obtain ⟨σ, -, hls⟩ := h.exists_eval_eq_true hsat
  simpa using (CNF.eval_eq_true_iff σ ls).1 hls [] hnil

/-- Any Extended Resolution proof that uses no variables outside `φ.vars` is actually a pure
Resolution proof (no extension step can ever occur). -/
theorem ERProof.isProof_of_vars_subset {φ : CNF V} {ls : CNF V} (h : ERProof φ ls)
    (hvars : ∀ c ∈ ls, ∀ l ∈ c, l.1 ∈ φ.vars) : φ.IsProof ls := by
  induction h with
  | nil => exact .nil
  | mem _ hc ih =>
    exact (ih fun c hc' => hvars c (List.mem_cons_of_mem _ hc')).mem hc
  | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
    exact (ih fun c hc' => hvars c (List.mem_cons_of_mem _ hc')).resolvent v h₁ h₂ hv₁ hv₂
  | @extend ls z l₁ l₂ _ hzφ _ _ _ _ =>
    exfalso
    have hzmem : z ∈ φ.vars := hvars [l₁, (z, false)]
      (List.mem_append_left _ (by simp [extAndClauses])) (z, false) (by simp)
    exact hzφ hzmem

/-- **Extended Resolution refutation of size at most `s`** (working over `V ⊕ ℕ` so fresh
extension variables `Sum.inr k` are always available even when `V` is finite). -/
@[expose] def ERRefutesInSize (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls : CNF (V ⊕ ℕ),
    ERProof (φ.relabel Sum.inl) ls ∧ [] ∈ ls ∧ ls.length ≤ s

/-- **Extended Resolution refutation of size at most `s` with no new variables**: every literal
in the proof mentions only variables already in `φ`. -/
@[expose] def ERRefutesNoNewVarsInSize (φ : CNF V) (s : ℕ) : Prop :=
  ∃ ls : CNF (V ⊕ ℕ),
    ERProof (φ.relabel Sum.inl) ls ∧ [] ∈ ls ∧ ls.length ≤ s ∧
      ∀ c ∈ ls, ∀ l ∈ c, l.1 ∈ (φ.relabel Sum.inl).vars

/-- Soundness of `ERRefutesInSize`. -/
theorem ERRefutesInSize.not_satisfiable {φ : CNF V} {s : ℕ} (h : ERRefutesInSize φ s) :
    ¬ φ.Satisfiable := by
  obtain ⟨ls, hp, hnil, -⟩ := h
  rw [← CNF.satisfiable_relabel (f := (Sum.inl : V → V ⊕ ℕ)) Sum.inl_injective]
  exact hp.not_satisfiable hnil

/-- Extended Resolution with no new variables is identical to ordinary Resolution. -/
theorem erRefutesNoNewVarsInSize_iff_refutableInSize {φ : CNF V} {s : ℕ} :
    ERRefutesNoNewVarsInSize φ s ↔ φ.RefutableInSize s := by
  constructor
  · rintro ⟨ls, hp, hnil, hlen, hvars⟩
    exact CNF.RefutableInSize.of_relabel (f := (Sum.inl : V → V ⊕ ℕ)) Sum.inl_injective
      ⟨ls, hp.isProof_of_vars_subset hvars, hnil, hlen⟩
  · rintro ⟨ls, hp, hnil, hlen⟩
    refine ⟨ls.map (Clause.relabel Sum.inl), ?_, List.mem_map.2 ⟨[], hnil, rfl⟩,
      by simpa using hlen, fun c hc l hl => ?_⟩
    · have hproof : ∀ {ks : CNF V}, φ.IsProof ks →
          (φ.relabel (Sum.inl : V → V ⊕ ℕ)).IsProof (ks.map (Clause.relabel Sum.inl)) := by
        intro ks hpk
        induction hpk with
        | nil => exact .nil
        | mem _ hc ih => exact ih.mem (List.mem_map.2 ⟨_, hc, rfl⟩)
        | resolvent v _ h₁ h₂ hv₁ hv₂ ih =>
          rw [List.map_cons, Clause.relabel_resolvent Sum.inl_injective]
          exact ih.resolvent (Sum.inl v) (List.mem_map.2 ⟨_, h₁, rfl⟩)
            (List.mem_map.2 ⟨_, h₂, rfl⟩)
            (List.mem_map.2 ⟨(v, true), hv₁, rfl⟩)
            (List.mem_map.2 ⟨(v, false), hv₂, rfl⟩)
      exact ERProof.of_isProof (hproof hp)
    · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
      rw [CNF.vars_relabel]
      exact List.mem_map.2 ⟨l₀.1, hp.fst_mem_vars hc₀ hl₀, rfl⟩

/-- A resolution proof from clauses already present in `ls` replays on top of `ERProof φ ls`,
adding at most `ls'.length` lines. -/
theorem ERProof.comp_isProof {φ ψ : CNF V} {ls ls' : CNF V}
    (h : ERProof φ ls) (hψ : ψ.IsProof ls') (hsub : ∀ c ∈ ψ, c ∈ ls) :
    ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ ls'.length ∧
      (∀ c ∈ ls', c ∈ ext ++ ls) ∧
      (∀ c ∈ ext, ∀ l ∈ c, ∃ d ∈ ls, ∃ b, (l.1, b) ∈ d) := by
  induction hψ with
  | nil => exact ⟨[], h, le_rfl, by simp, by simp⟩
  | @mem ks c _ hc ih =>
    obtain ⟨ext, he, hlen, hup, hvars⟩ := ih
    exact ⟨ext, he, hlen.trans (Nat.le_succ _), fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd'
      · exact List.mem_append_right _ (hsub d hc)
      · exact hup d hd', hvars⟩
  | @resolvent ks c₁ c₂ v _ h₁ h₂ hv₁ hv₂ ih =>
    obtain ⟨ext, he, hlen, hup, hvars⟩ := ih
    refine ⟨c₁.resolvent c₂ v :: ext, he.resolvent v (hup c₁ h₁) (hup c₂ h₂) hv₁ hv₂,
      Nat.succ_le_succ hlen, fun d hd => ?_, fun d hd l hl => ?_⟩
    · rcases List.mem_cons.1 hd with rfl | hd'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hup d hd')
    · rcases List.mem_cons.1 hd with rfl | hd'
      · rcases Clause.mem_resolvent.1 hl with ⟨hl1, -⟩ | ⟨hl2, -⟩
        · rcases List.mem_append.1 (hup c₁ h₁) with hmem | hmem
          · exact hvars c₁ hmem l hl1
          · exact ⟨c₁, hmem, l.2, hl1⟩
        · rcases List.mem_append.1 (hup c₂ h₂) with hmem | hmem
          · exact hvars c₂ hmem l hl2
          · exact ⟨c₂, hmem, l.2, hl2⟩
      · exact hvars d hd' l hl

end ExtendedResolution

section XorClauses

variable {V : Type*}

/-- **Canonical 3-literal XOR CNF**: the 4 clauses of size 3 over `p, q, r` with an odd number
of negated literals, holding iff `p ⊕ q ⊕ r = 0`. -/
def xor3 (p q r : Literal V) : CNF V :=
  [ [p.negate, q.negate, r.negate],
    [p.negate, q, r],
    [p, q.negate, r],
    [p, q, r.negate] ]

/-- **Canonical 4-literal XOR CNF** (`x ⊕ y ⊕ z ⊕ q = 0`): all 8 clauses of size 4 with an odd
number of negated literals. -/
def xor4 (q x y z : Literal V) : CNF V :=
  [ [q.negate, x, y, z],
    [q.negate, x.negate, y.negate, z],
    [q.negate, x, y.negate, z.negate],
    [q.negate, x.negate, y, z.negate],
    [q, x.negate, y, z],
    [q, x, y.negate, z],
    [q, x, y, z.negate],
    [q, x.negate, y.negate, z.negate] ]

/-- Unfolding equation for `xor3`. -/
theorem xor3_eq (p q r : Literal V) :
    xor3 p q r =
      [ [p.negate, q.negate, r.negate],
        [p.negate, q, r],
        [p, q.negate, r],
        [p, q, r.negate] ] := by
  rfl

/-- Unfolding equation for `xor4`. -/
theorem xor4_eq (q x y z : Literal V) :
    xor4 q x y z =
      [ [q.negate, x, y, z],
        [q.negate, x.negate, y.negate, z],
        [q.negate, x, y.negate, z.negate],
        [q.negate, x.negate, y, z.negate],
        [q, x.negate, y, z],
        [q, x, y.negate, z],
        [q, x, y, z.negate],
        [q, x.negate, y.negate, z.negate] ] := by
  rfl

/-- Semantics of `xor3 p q r`: it holds under `σ` iff
`(p.eval σ ^^ q.eval σ ^^ r.eval σ) = false`. -/
theorem eval_xor3_eq_true_iff (σ : V → Bool) (p q r : Literal V) :
    (xor3 p q r).eval σ = true ↔ (p.eval σ ^^ q.eval σ ^^ r.eval σ) = false := by
  simp only [xor3, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Literal.eval_negate]
  cases Literal.eval σ p <;> cases Literal.eval σ q <;> cases Literal.eval σ r <;> decide

/-- Semantics of `xor4 q x y z`: it holds under `σ` iff
`(q.eval σ ^^ x.eval σ ^^ y.eval σ ^^ z.eval σ) = false`. -/
theorem eval_xor4_eq_true_iff (σ : V → Bool) (q x y z : Literal V) :
    (xor4 q x y z).eval σ = true ↔ (q.eval σ ^^ x.eval σ ^^ y.eval σ ^^ z.eval σ) = false := by
  simp only [xor4, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Literal.eval_negate]
  cases Literal.eval σ q <;> cases Literal.eval σ x <;>
    cases Literal.eval σ y <;> cases Literal.eval σ z <;> decide

/-- `xor3` has 4 clauses. -/
@[simp] theorem length_xor3 (p q r : Literal V) : (xor3 p q r).length = 4 := by
  simp [xor3]

/-- `xor4` has 8 clauses. -/
@[simp] theorem length_xor4 (q x y z : Literal V) : (xor4 q x y z).length = 8 := by
  simp [xor4]

/-- Relabelling commutes with `xor3`. -/
theorem relabel_xor3 {W : Type*} (f : V → W) (p q r : Literal V) :
    (xor3 p q r).relabel f = xor3 (f p.1, p.2) (f q.1, q.2) (f r.1, r.2) := by
  rcases p with ⟨vp, bp⟩
  rcases q with ⟨vq, bq⟩
  rcases r with ⟨vr, br⟩
  simp [xor3, CNF.relabel, Clause.relabel, Std.Sat.Literal.negate]

/-- Any clause of `xor3` on three distinct variables `a, b, c` (with signs `sa, sb, sc`) is
set-equivalent to a clause of `CNF.parityOnEq {a, b, c} (!sa ^^ !sb ^^ !sc)`, and vice versa. -/
theorem xor3_clauseEquiv_parityOnEq [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (sa sb sc : Bool) :
    (∀ cl ∈ xor3 (a, sa) (b, sb) (c, sc),
      ∃ d ∈ CNF.parityOnEq ({a, b, c} : Finset V) (!sa ^^ !sb ^^ !sc), ClauseEquiv cl d) ∧
    (∀ d ∈ CNF.parityOnEq ({a, b, c} : Finset V) (!sa ^^ !sb ^^ !sc),
      ∃ cl ∈ xor3 (a, sa) (b, sb) (c, sc), ClauseEquiv d cl) := by
  let B : Finset V := {a, b, c}
  let target : Bool := !sa ^^ !sb ^^ !sc
  have hpar : ∀ y : V → Bool, parityOn B y = (y a ^^ y b ^^ y c) := fun y => by
    have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
    have hb : b ∉ ({c} : Finset V) := by simp [hbc]
    simp only [B, parityOn_eq_sum, Finset.sum_insert ha, Finset.sum_insert hb,
      Finset.sum_singleton]
    cases y a <;> cases y b <;> cases y c <;> decide
  have hexcl : ∀ y : V → Bool, parityOn B y ≠ target →
      Clause.exclude B y ∈ CNF.parityOnEq B target := fun y hy => by
    let A : Finset V := {v ∈ B | y v = true}
    have hyA : ∀ v ∈ B, decide (v ∈ A) = y v := fun v hv => by
      cases h : y v <;> simp [A, hv, h]
    have hparA : parityOn B (fun v => decide (v ∈ A)) ≠ target :=
      (parityOn_congr hyA).symm ▸ hy
    have heq : Clause.exclude B y = Clause.exclude B (fun v => decide (v ∈ A)) := by
      simp only [Clause.exclude]
      refine List.map_congr_left fun v hv => ?_
      rw [hyA v (Finset.mem_toList.1 hv)]
    rw [heq]
    exact List.mem_map.2 ⟨A, Finset.mem_toList.2 (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hparA⟩), rfl⟩
  have hmem_excl : ∀ (y : V → Bool) (l : Literal V),
      l ∈ Clause.exclude B y ↔
        l = (a, !y a) ∨ l = (b, !y b) ∨ l = (c, !y c) := fun y ⟨v, p⟩ => by
    rw [Clause.mem_exclude]
    simp only [B, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  constructor
  · intro cl hcl
    have mkMatch : ∀ (pa pb pc : Bool),
        (pa ^^ pb ^^ pc) ≠ target →
        ClauseEquiv [(a, !pa), (b, !pb), (c, !pc)]
          (Clause.exclude B fun v => if v = a then pa else if v = b then pb else pc) ∧
        Clause.exclude B (fun v => if v = a then pa else if v = b then pb else pc) ∈
          CNF.parityOnEq B target := by
      intro pa pb pc hne
      let y : V → Bool := fun v => if v = a then pa else if v = b then pb else pc
      have hya : y a = pa := by simp [y]
      have hyb : y b = pb := by simp [y, hab.symm]
      have hyc : y c = pc := by simp [y, hac.symm, hbc.symm]
      refine ⟨clauseEquiv_iff.2 fun l => ?_, hexcl y (by rw [hpar y, hya, hyb, hyc]; exact hne)⟩
      rw [hmem_excl y l, hya, hyb, hyc]
      simp
    simp only [xor3, List.mem_cons, List.not_mem_nil, or_false, Std.Sat.Literal.negate] at hcl
    rcases hcl with rfl | rfl | rfl | rfl
    · obtain ⟨heq, hmem⟩ := mkMatch sa sb sc (by cases sa <;> cases sb <;> cases sc <;> decide)
      exact ⟨_, hmem, heq⟩
    · obtain ⟨heq, hmem⟩ :=
        mkMatch sa (!sb) (!sc) (by cases sa <;> cases sb <;> cases sc <;> decide)
      exact ⟨_, hmem, by simpa using heq⟩
    · obtain ⟨heq, hmem⟩ :=
        mkMatch (!sa) sb (!sc) (by cases sa <;> cases sb <;> cases sc <;> decide)
      exact ⟨_, hmem, by simpa using heq⟩
    · obtain ⟨heq, hmem⟩ :=
        mkMatch (!sa) (!sb) sc (by cases sa <;> cases sb <;> cases sc <;> decide)
      exact ⟨_, hmem, by simpa using heq⟩
  · intro d hd
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hd
    obtain ⟨-, hparA⟩ := Finset.mem_filter.1 (Finset.mem_toList.1 hA)
    let y : V → Bool := fun v => decide (v ∈ A)
    have hne : (y a ^^ y b ^^ y c) ≠ target := by rwa [hpar y] at hparA
    have hcase : ∀ (pa pb pc : Bool), (pa ^^ pb ^^ pc) ≠ target →
        (pa = sa ∧ pb = sb ∧ pc = sc) ∨
        (pa = sa ∧ pb = !sb ∧ pc = !sc) ∨
        (pa = !sa ∧ pb = sb ∧ pc = !sc) ∨
        (pa = !sa ∧ pb = !sb ∧ pc = sc) := by
      intro pa pb pc
      cases sa <;> cases sb <;> cases sc <;> cases pa <;> cases pb <;> cases pc <;> decide
    rcases hcase (y a) (y b) (y c) hne with
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · refine ⟨[(a, !sa), (b, !sb), (c, !sc)], by simp [xor3, Std.Sat.Literal.negate],
        clauseEquiv_iff.2 fun l => ?_⟩
      rw [hmem_excl y l, ha, hb, hc]; simp
    · refine ⟨[(a, !sa), (b, sb), (c, sc)], by simp [xor3, Std.Sat.Literal.negate],
        clauseEquiv_iff.2 fun l => ?_⟩
      rw [hmem_excl y l, ha, hb, hc]; simp
    · refine ⟨[(a, sa), (b, !sb), (c, sc)], by simp [xor3, Std.Sat.Literal.negate],
        clauseEquiv_iff.2 fun l => ?_⟩
      rw [hmem_excl y l, ha, hb, hc]; simp
    · refine ⟨[(a, sa), (b, sb), (c, !sc)], by simp [xor3, Std.Sat.Literal.negate],
        clauseEquiv_iff.2 fun l => ?_⟩
      rw [hmem_excl y l, ha, hb, hc]; simp

private theorem resolvent_three_two [DecidableEq V] {a b c : Literal V} {v : V}
    (ha : a ≠ (v, true)) (hb : b ≠ (v, true)) (hc : c ≠ (v, false)) :
    ClauseEquiv (Clause.resolvent [a, b, (v, true)] [(v, false), c] v) [a, b, c] :=
  clauseEquiv_iff.2 fun l => by
    simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, ha⟩
      · exact Or.inl ⟨Or.inr (Or.inl rfl), hb⟩
      · exact Or.inr ⟨Or.inr rfl, hc⟩

private theorem resolvent_three_two' [DecidableEq V] {a b c : Literal V} {v : V}
    (ha : a ≠ (v, true)) (hb : b ≠ (v, true)) (hc : c ≠ (v, false)) :
    ClauseEquiv (Clause.resolvent [(v, true), a, b] [c, (v, false)] v) [a, b, c] :=
  clauseEquiv_iff.2 fun l => by
    simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩)
      · exact absurd rfl hne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact Or.inl ⟨Or.inr (Or.inl rfl), ha⟩
      · exact Or.inl ⟨Or.inr (Or.inr rfl), hb⟩
      · exact Or.inr ⟨Or.inl rfl, hc⟩

private theorem resolvent_dup_three [DecidableEq V] {a b c : Literal V} {v : V}
    (ha : a ≠ (v, true)) (hb : b ≠ (v, false)) (hc : c ≠ (v, false)) :
    ClauseEquiv (Clause.resolvent [(v, true), (v, true), a] [b, c, (v, false)] v) [b, c, a] :=
  clauseEquiv_iff.2 fun l => by
    simp only [Clause.mem_resolvent, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨rfl | rfl | rfl, hne⟩ | ⟨rfl | rfl | rfl, hne⟩)
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hne
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨Or.inl rfl, hb⟩
      · exact Or.inr ⟨Or.inr (Or.inl rfl), hc⟩
      · exact Or.inl ⟨Or.inr (Or.inr rfl), ha⟩

private theorem lit_ne_of_fst_ne {l : Literal V} {v : V} {b : Bool} (h : l.1 ≠ v) :
    l ≠ (v, b) := fun heq => h (congrArg Prod.fst heq)

private theorem lit_negate_ne_of_fst_ne {l : Literal V} {v : V} {b : Bool} (h : l.1 ≠ v) :
    l.negate ≠ (v, b) := fun heq => h (by
  have := congrArg Prod.fst heq
  simpa [Std.Sat.Literal.negate] using this)

/-- **Extended Resolution XOR-extension gadget**: introducing 4 fresh Tseitin AND-extension
variables `u ↔ (y ∧ ¬z)`, `v ↔ (¬y ∧ z)`,
`w ↔ (¬u ∧ ¬v)`, `p ↔ (¬w ∧ ¬w)`, we derive all 4 clauses of `xor3 y z (p, true)` (up to
`ClauseEquiv`) in 21 Extended Resolution lines (using only standard binary AND-extensions and
binary resolution). -/
theorem er_xor3_extension [DecidableEq V] {φ : CNF V} {ls : CNF V} (h : ERProof φ ls)
    (y z : Literal V) (u v w p : V)
    (hfresh : ∀ x ∈ ({u, v, w, p} : Finset V), x ∉ φ.vars ∧ ∀ c ∈ ls, ∀ l ∈ c, l.1 ≠ x)
    (hdist : u ≠ v ∧ u ≠ w ∧ u ≠ p ∧ v ≠ w ∧ v ≠ p ∧ w ≠ p)
    (hy : y.1 ∉ ({u, v, w, p} : Finset V)) (hz : z.1 ∉ ({u, v, w, p} : Finset V)) :
    ∃ ext : CNF V, ERProof φ (ext ++ ls) ∧ ext.length ≤ 28 ∧
      (∀ c ∈ xor3 y z (p, true), ∃ d ∈ ext ++ ls, ClauseEquiv c d) ∧
      (∀ c ∈ ext, ∀ l ∈ c, l.1 ∈ ({u, v, w, p, y.1, z.1} : Finset V)) := by
  have hu := hfresh u (by simp)
  have hv := hfresh v (by simp)
  have hw := hfresh w (by simp)
  have hp := hfresh p (by simp)
  have hyu : y.1 ≠ u := fun heq => hy (by simp [heq])
  have hyv : y.1 ≠ v := fun heq => hy (by simp [heq])
  have hyw : y.1 ≠ w := fun heq => hy (by simp [heq])
  have hyp : y.1 ≠ p := fun heq => hy (by simp [heq])
  have hzu : z.1 ≠ u := fun heq => hz (by simp [heq])
  have hzv : z.1 ≠ v := fun heq => hz (by simp [heq])
  have hzw : z.1 ≠ w := fun heq => hz (by simp [heq])
  have hzp : z.1 ≠ p := fun heq => hz (by simp [heq])
  have hvars_ext : ∀ (a : V) (l₁ l₂ : Literal V) (c : Clause V),
      c ∈ extAndClauses a l₁ l₂ → ∀ l ∈ c, l.1 = a ∨ l.1 = l₁.1 ∨ l.1 = l₂.1 := by
    intro a l₁ l₂ c hc l hl
    simp only [extAndClauses_eq, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with rfl | rfl | rfl <;>
      simp [Std.Sat.Literal.negate]
  have h1 : ERProof φ (extAndClauses u y z.negate ++ ls) :=
    h.extend u y z.negate hu.1 hu.2 hyu (by simpa [Std.Sat.Literal.negate] using hzu)
  let ls2 : CNF V := extAndClauses v y.negate z ++ (extAndClauses u y z.negate ++ ls)
  have h2 : ERProof φ ls2 :=
    h1.extend v y.negate z hv.1 (fun c hc l hl => by
      rcases List.mem_append.1 hc with hc | hc
      · rcases hvars_ext u y z.negate c hc l hl with h | h | h
        · exact h ▸ hdist.1
        · exact h ▸ hyv
        · simp only [Std.Sat.Literal.negate] at h; exact h ▸ hzv
      · exact hv.2 c hc l hl)
      (by simpa [Std.Sat.Literal.negate] using hyv) hzv
  let ls3 : CNF V := extAndClauses w (u, false) (v, false) ++ ls2
  have h3 : ERProof φ ls3 :=
    h2.extend w (u, false) (v, false) hw.1 (fun c hc l hl => by
      rcases List.mem_append.1 hc with hc | hc
      · rcases hvars_ext v y.negate z c hc l hl with h | h | h
        · exact h ▸ hdist.2.2.2.1
        · simp only [Std.Sat.Literal.negate] at h; exact h ▸ hyw
        · exact h ▸ hzw
      · rcases List.mem_append.1 hc with hc | hc
        · rcases hvars_ext u y z.negate c hc l hl with h | h | h
          · exact h ▸ hdist.2.1
          · exact h ▸ hyw
          · simp only [Std.Sat.Literal.negate] at h; exact h ▸ hzw
        · exact hw.2 c hc l hl) hdist.2.1 hdist.2.2.2.1
  let ls4 : CNF V := extAndClauses p (w, false) (w, false) ++ ls3
  have h4 : ERProof φ ls4 :=
    h3.extend p (w, false) (w, false) hp.1 (fun c hc l hl => by
      rcases List.mem_append.1 hc with hc | hc
      · rcases hvars_ext w (u, false) (v, false) c hc l hl with h | h | h
        · exact h ▸ hdist.2.2.2.2.2
        · exact h ▸ hdist.2.2.1
        · exact h ▸ hdist.2.2.2.2.1
      · rcases List.mem_append.1 hc with hc | hc
        · rcases hvars_ext v y.negate z c hc l hl with h | h | h
          · exact h ▸ hdist.2.2.2.2.1
          · simp only [Std.Sat.Literal.negate] at h; exact h ▸ hyp
          · exact h ▸ hzp
        · rcases List.mem_append.1 hc with hc | hc
          · rcases hvars_ext u y z.negate c hc l hl with h | h | h
            · exact h ▸ hdist.2.2.1
            · exact h ▸ hyp
            · simp only [Std.Sat.Literal.negate] at h; exact h ▸ hzp
          · exact hp.2 c hc l hl) hdist.2.2.2.2.2 hdist.2.2.2.2.2
  have hp1 : ([(w, true), (w, true), (p, true)] : Clause V) ∈ ls4 := by
    simp [ls4, extAndClauses_eq, Std.Sat.Literal.negate]
  have hp2 : ([(w, false), (p, false)] : Clause V) ∈ ls4 := by simp [ls4, extAndClauses_eq]
  have hw1 : ([(u, true), (v, true), (w, true)] : Clause V) ∈ ls4 := by
    simp [ls4, ls3, extAndClauses_eq, Std.Sat.Literal.negate]
  have hw2 : ([(u, false), (w, false)] : Clause V) ∈ ls4 := by simp [ls4, ls3, extAndClauses_eq]
  have hw3 : ([(v, false), (w, false)] : Clause V) ∈ ls4 := by simp [ls4, ls3, extAndClauses_eq]
  have hu1 : ([y.negate, z, (u, true)] : Clause V) ∈ ls4 := by
    simp [ls4, ls3, ls2, extAndClauses_eq, negate_negate]
  have hu2 : ([y, (u, false)] : Clause V) ∈ ls4 := by simp [ls4, ls3, ls2, extAndClauses_eq]
  have hu3 : ([z.negate, (u, false)] : Clause V) ∈ ls4 := by simp [ls4, ls3, ls2, extAndClauses_eq]
  have hv1 : ([y, z.negate, (v, true)] : Clause V) ∈ ls4 := by
    simp [ls4, ls3, ls2, extAndClauses_eq, negate_negate]
  have hv2 : ([y.negate, (v, false)] : Clause V) ∈ ls4 := by simp [ls4, ls3, ls2, extAndClauses_eq]
  have hv3 : ([z, (v, false)] : Clause V) ∈ ls4 := by simp [ls4, ls3, ls2, extAndClauses_eq]
  have hstep : ∀ {ks : CNF V} {d₁ d₂ t : Clause V} (v : V),
      ERProof φ ks → d₁ ∈ ks → d₂ ∈ ks →
      (v, true) ∈ d₁ → (v, false) ∈ d₂ →
      ClauseEquiv (d₁.resolvent d₂ v) t →
      ∃ r : Clause V, ERProof φ (r :: ks) ∧ ClauseEquiv r t :=
    fun v hks h1 h2 hv1 hv2 heq => ⟨_, hks.resolvent v h1 h2 hv1 hv2, heq⟩
  obtain ⟨r1, hs1, hr1_eq⟩ := hstep w h4 hw1 hp2 (by simp) (by simp)
    (resolvent_three_two (lit_ne_of_fst_ne hdist.2.1) (lit_ne_of_fst_ne hdist.2.2.2.1)
      (lit_ne_of_fst_ne hdist.2.2.2.2.2.symm))
  obtain ⟨r2, hs2, hr2_eq⟩ := hstep u hs1 List.mem_cons_self (List.mem_cons_of_mem _ hu3)
    ((hr1_eq.mem_iff _).2 (by simp)) (by simp)
    ((hr1_eq.resolvent (ClauseEquiv.refl _)).trans
      (resolvent_three_two' (lit_ne_of_fst_ne hdist.1.symm) (lit_ne_of_fst_ne hdist.2.2.1.symm)
        (lit_negate_ne_of_fst_ne hzu)))
  obtain ⟨c1, hs3, hc1_eq⟩ := hstep v hs2 List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv2))
    ((hr2_eq.mem_iff _).2 (by simp)) (by simp)
    ((hr2_eq.resolvent (ClauseEquiv.refl _)).trans
      (resolvent_three_two' (lit_ne_of_fst_ne hdist.2.2.2.2.1.symm)
        (lit_negate_ne_of_fst_ne hzv) (lit_negate_ne_of_fst_ne hyv)))
  obtain ⟨r3, hs4, hr3_eq⟩ := hstep u hs3
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu1)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw2)))
    (by simp) (by simp)
    (resolvent_three_two (lit_negate_ne_of_fst_ne hyu) (lit_ne_of_fst_ne hzu)
      (lit_ne_of_fst_ne hdist.2.1.symm))
  obtain ⟨c2, hs5, hc2_eq⟩ := hstep w hs4
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hp1))))
    List.mem_cons_self (by simp) ((hr3_eq.mem_iff _).2 (by simp))
    (((ClauseEquiv.refl _).resolvent hr3_eq).trans
      (resolvent_dup_three (lit_ne_of_fst_ne hdist.2.2.2.2.2.symm)
        (lit_negate_ne_of_fst_ne hyw) (lit_ne_of_fst_ne hzw)))
  obtain ⟨r4, hs6, hr4_eq⟩ := hstep v hs5
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv1)))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw3)))))
    (by simp) (by simp)
    (resolvent_three_two (lit_ne_of_fst_ne hyv) (lit_negate_ne_of_fst_ne hzv)
      (lit_ne_of_fst_ne hdist.2.2.2.1.symm))
  obtain ⟨c3, hs7, hc3_eq⟩ := hstep w hs6
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp1))))))
    List.mem_cons_self (by simp) ((hr4_eq.mem_iff _).2 (by simp))
    (((ClauseEquiv.refl _).resolvent hr4_eq).trans
      (resolvent_dup_three (lit_ne_of_fst_ne hdist.2.2.2.2.2.symm)
        (lit_ne_of_fst_ne hyw) (lit_negate_ne_of_fst_ne hzw)))
  obtain ⟨r5, hs8, hr5_eq⟩ := hstep u hs7
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hu2)))))))
    ((hr1_eq.mem_iff _).2 (by simp)) (by simp)
    ((hr1_eq.resolvent (ClauseEquiv.refl _)).trans
      (resolvent_three_two' (lit_ne_of_fst_ne hdist.1.symm) (lit_ne_of_fst_ne hdist.2.2.1.symm)
        (lit_ne_of_fst_ne hyu)))
  obtain ⟨c4, hs9, hc4_eq⟩ := hstep v hs8 List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv3))))))))
    ((hr5_eq.mem_iff _).2 (by simp)) (by simp)
    ((hr5_eq.resolvent (ClauseEquiv.refl _)).trans
      (resolvent_three_two' (lit_ne_of_fst_ne hdist.2.2.2.2.1.symm) (lit_ne_of_fst_ne hyv)
        (lit_ne_of_fst_ne hzv)))
  let ext : CNF V :=
    [c4, r5, c3, r4, c2, r3, c1, r2, r1] ++
      extAndClauses p (w, false) (w, false) ++
      extAndClauses w (u, false) (v, false) ++
      extAndClauses v y.negate z ++
      extAndClauses u y z.negate
  have hext_eq : ext ++ ls = c4 :: r5 :: c3 :: r4 :: c2 :: r3 :: c1 :: r2 :: r1 :: ls4 := by
    simp [ext, ls4, ls3, ls2, List.append_assoc]
  refine ⟨ext, hext_eq.symm ▸ hs9, ?_, ?_, ?_⟩
  · simp [ext]
  · intro cl hcl
    rw [hext_eq]
    simp only [xor3, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl
    · refine ⟨c1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))))), clauseEquiv_iff.2 fun l => ?_⟩
      rw [hc1_eq.mem_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      change (l = y.negate ∨ l = z.negate ∨ l = (p, false)) ↔
        (l = (p, false) ∨ l = z.negate ∨ l = y.negate)
      exact ⟨fun h => h.elim (fun h => Or.inr (Or.inr h)) fun h =>
        h.elim (fun h => Or.inr (Or.inl h)) Or.inl,
        fun h => h.elim (fun h => Or.inr (Or.inr h)) fun h =>
          h.elim (fun h => Or.inr (Or.inl h)) Or.inl⟩
    · refine ⟨c2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))), clauseEquiv_iff.2 fun l => ?_⟩
      rw [hc2_eq.mem_iff]
    · refine ⟨c3, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        clauseEquiv_iff.2 fun l => ?_⟩
      rw [hc3_eq.mem_iff]
    · refine ⟨c4, List.mem_cons_self, clauseEquiv_iff.2 fun l => ?_⟩
      rw [hc4_eq.mem_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      change (l = y ∨ l = z ∨ l = (p, false)) ↔ (l = (p, false) ∨ l = y ∨ l = z)
      exact ⟨fun h => h.elim (fun h => Or.inr (Or.inl h)) fun h =>
        h.elim (fun h => Or.inr (Or.inr h)) Or.inl,
        fun h => h.elim (fun h => Or.inr (Or.inr h)) fun h =>
          h.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  · intro c hc l hl
    simp only [ext, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hc) | hc) | hc) | hc
    · rw [hc4_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp
    · rw [hr5_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp
    · rw [hc3_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate]
    · rw [hr4_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate]
    · rw [hc2_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate]
    · rw [hr3_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate]
    · rw [hc1_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate]
    · rw [hr2_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [Std.Sat.Literal.negate]
    · rw [hr1_eq.mem_iff] at hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp
    · rcases hvars_ext p (w, false) (w, false) c hc l hl with h | h | h <;> simp [h]
    · rcases hvars_ext w (u, false) (v, false) c hc l hl with h | h | h <;> simp [h]
    · rcases hvars_ext v y.negate z c hc l hl with h | h | h <;>
        simp [h, Std.Sat.Literal.negate]
    · rcases hvars_ext u y z.negate c hc l hl with h | h | h <;>
        simp [h, Std.Sat.Literal.negate]

/-- Parity of `S₁ ∆ S₂` equals XOR of the parities of `S₁` and `S₂`. -/
theorem parityOn_symmDiff [DecidableEq V] (S₁ S₂ : Finset V) (σ : V → Bool) :
    parityOn (symmDiff S₁ S₂) σ = (parityOn S₁ σ ^^ parityOn S₂ σ) := by
  have hd1 : Disjoint (S₁ \ S₂) (S₁ ∩ S₂) := Finset.disjoint_sdiff_inter S₁ S₂
  have hd2 : Disjoint (S₂ \ S₁) (S₁ ∩ S₂) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter S₂ S₁
  have hds : Disjoint (S₁ \ S₂) (S₂ \ S₁) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_sdiff.1 hx2).1
  have hs1 : parityOn S₁ σ = ((∑ i ∈ S₁ \ S₂, σ i) + (∑ i ∈ S₁ ∩ S₂, σ i)) := by
    rw [parityOn_eq_sum, ← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have hs2 : parityOn S₂ σ = ((∑ i ∈ S₂ \ S₁, σ i) + (∑ i ∈ S₁ ∩ S₂, σ i)) := by
    rw [parityOn_eq_sum, ← Finset.sum_union hd2, Finset.inter_comm, Finset.sdiff_union_inter]
  have hsd : parityOn (symmDiff S₁ S₂) σ = ((∑ i ∈ S₁ \ S₂, σ i) + (∑ i ∈ S₂ \ S₁, σ i)) := by
    rw [parityOn_eq_sum, symmDiff_def, Finset.sum_union hds]
  rw [hsd, hs1, hs2]
  set a : Bool := ∑ i ∈ S₁ \ S₂, σ i
  set b : Bool := ∑ i ∈ S₂ \ S₁, σ i
  set c : Bool := ∑ i ∈ S₁ ∩ S₂, σ i
  cases a <;> cases b <;> cases c <;> decide

/-- `CoversParity ls S b` means that for every assignment `y` falsifying the parity equation
`parityOn S y = b`, the clause list `ls` contains a subclause of `Clause.exclude S y`. -/
@[expose] def CoversParity (ls : CNF V) (S : Finset V) (b : Bool) : Prop :=
  ∀ y : V → Bool, parityOn S y ≠ b → ∃ d ∈ ls, ∀ l ∈ d, l ∈ Clause.exclude S y

/-- `CoversParity ls ∅ false` holds vacuously for every list `ls`. -/
theorem coversParity_empty_false (ls : CNF V) : CoversParity ls ∅ false := by
  intro y hy
  simp [parityOn] at hy

/-- `CoversParity ls ∅ true` implies the empty clause `[]` belongs to `ls`. -/
theorem nil_mem_of_coversParity_empty_true {ls : CNF V}
    (h : CoversParity ls ∅ true) : [] ∈ ls := by
  obtain ⟨d, hd, hsub⟩ := h (fun _ => false) (by simp [parityOn])
  have hdnil : d = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    have := Clause.mem_exclude.1 (hsub l hl)
    simp at this
  exact hdnil ▸ hd

/-- Every clause list containing all clauses of `CNF.parityOnEq S b` (up to subclauses) covers
`(S, b)`. -/
theorem coversParity_of_parityOnEq [DecidableEq V] {ls : CNF V} {S : Finset V} {b : Bool}
    (h : ∀ c ∈ CNF.parityOnEq S b, ∃ d ∈ ls, ∀ l ∈ d, l ∈ c) : CoversParity ls S b := by
  intro y hy
  let A : Finset V := {x ∈ S | y x = true}
  have hyA : ∀ x ∈ S, decide (x ∈ A) = y x := fun x hx => by
    cases hxy : y x <;> simp [A, hx, hxy]
  have hc : Clause.exclude S (fun x => decide (x ∈ A)) ∈ CNF.parityOnEq S b :=
    List.mem_map.2 ⟨A, Finset.mem_toList.2 (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), (parityOn_congr hyA).symm ▸ hy⟩), rfl⟩
  obtain ⟨d, hd, hdsub⟩ := h _ hc
  refine ⟨d, hd, fun l hl => ?_⟩
  have hm := Clause.mem_exclude.1 (hdsub l hl)
  rw [Clause.mem_exclude]
  exact ⟨hm.1, by rw [hm.2, hyA l.1 hm.1]⟩

/-- `CoversParity` is preserved by prepending clauses. -/
theorem CoversParity.mono {ls ls' : CNF V} {S : Finset V} {b : Bool}
    (h : CoversParity ls S b) (hsub : ls ⊆ ls') : CoversParity ls' S b := fun y hy =>
  let ⟨d, hd, hdl⟩ := h y hy; ⟨d, hsub hd, hdl⟩

private theorem isProof_of_forall_mem [DecidableEq V] {φ : CNF V} :
    ∀ {ks : CNF V}, (∀ c ∈ ks, c ∈ φ) → φ.IsProof ks
  | [], _ => .nil
  | c :: _, h =>
    (isProof_of_forall_mem fun d hd => h d (List.mem_cons_of_mem _ hd)).mem
      (h c List.mem_cons_self)

private theorem isProof_append_of_resolvents [DecidableEq V] {φ ks : CNF V}
    (hpk : φ.IsProof ks) : ∀ {es : CNF V},
    (∀ e ∈ es, ∃ c₁ ∈ ks, ∃ c₂ ∈ ks, ∃ v : V,
      (v, true) ∈ c₁ ∧ (v, false) ∈ c₂ ∧ e = c₁.resolvent c₂ v) →
    φ.IsProof (es ++ ks)
  | [], _ => hpk
  | e :: es, h => by
    have htail := isProof_append_of_resolvents hpk (es := es) fun d hd =>
      h d (List.mem_cons_of_mem _ hd)
    obtain ⟨c₁, hc₁, c₂, hc₂, v, hv₁, hv₂, rfl⟩ := h e List.mem_cons_self
    exact htail.resolvent v (List.mem_append_right _ hc₁) (List.mem_append_right _ hc₂) hv₁ hv₂

/-- **XOR-Addition in Resolution (`CoversParity` form)**: given a resolution proof `ls` from `φ`
that covers both `(S₁, b₁)` and `(S₂, b₂)`, we can extend `ls` by at most `2 ^ #(S₁ ∪ S₂)` new
resolution lines to cover `(S₁ ∆ S₂, b₁ ^^ b₂)`. -/
theorem xorAdd_coversParity [DecidableEq V] {φ : CNF V} {ls : CNF V} (hp : φ.IsProof ls)
    {S₁ S₂ : Finset V} {b₁ b₂ : Bool}
    (h₁ : CoversParity ls S₁ b₁) (h₂ : CoversParity ls S₂ b₂) :
    ∃ ext : CNF V, φ.IsProof (ext ++ ls) ∧
      ext.length ≤ 2 ^ #(S₁ ∪ S₂) ∧
      CoversParity (ext ++ ls) (symmDiff S₁ S₂) (b₁ ^^ b₂) := by
  let D := symmDiff S₁ S₂
  let I := S₁ ∩ S₂
  have hDI_disj : Disjoint D I := by
    rw [Finset.disjoint_left]
    intro x hxD hxI
    rw [Finset.mem_symmDiff] at hxD
    rw [Finset.mem_inter] at hxI
    tauto
  have hDI_union : D ∪ I = S₁ ∪ S₂ := by
    ext x
    simp only [D, I, Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have helim : ∀ (J : Finset V) (ks : CNF V), Disjoint D J →
      φ.IsProof ks →
      (∀ y : V → Bool, parityOn D y ≠ (b₁ ^^ b₂) →
        ∃ d ∈ ks, ∀ l ∈ d, l ∈ Clause.exclude (D ∪ J) y) →
      ∃ ext : CNF V, φ.IsProof (ext ++ ks) ∧
        ext.length ≤ 2 ^ #(D ∪ J) - 2 ^ #D ∧
        CoversParity (ext ++ ks) D (b₁ ^^ b₂) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro ks _ hpk hcov
      exact ⟨[], hpk, by simp, fun y hy => by simpa using hcov y hy⟩
    | @insert v J hvJ ih =>
      intro ks hdisj hpk hcov
      have hvD : v ∉ D := Finset.disjoint_right.1 hdisj (Finset.mem_insert_self v J)
      have hdisjJ : Disjoint D J := hdisj.mono_right (Finset.subset_insert v J)
      have hvDJ : v ∉ D ∪ J := by simp [hvD, hvJ]
      let U := D ∪ J
      let bad : Finset (Finset V) :=
        {A ∈ U.powerset | parityOn D (fun x => decide (x ∈ A)) ≠ (b₁ ^^ b₂)}
      have hres : ∀ A ∈ bad, ∃ c : Clause V,
          (c ∈ ks ∨ ∃ c₁ ∈ ks, ∃ c₂ ∈ ks, (v, true) ∈ c₁ ∧ (v, false) ∈ c₂ ∧
            c = c₁.resolvent c₂ v) ∧
          ∀ l ∈ c, l ∈ Clause.exclude U (fun x => decide (x ∈ A)) := by
        intro A hA
        have hpar : parityOn D (fun x => decide (x ∈ A)) ≠ (b₁ ^^ b₂) :=
          (Finset.mem_filter.1 hA).2
        let y0 : V → Bool := Function.update (fun x => decide (x ∈ A)) v false
        let y1 : V → Bool := Function.update (fun x => decide (x ∈ A)) v true
        have hy0_par : parityOn D y0 ≠ (b₁ ^^ b₂) := by
          have : parityOn D y0 = parityOn D (fun x => decide (x ∈ A)) :=
            parityOn_congr fun x hx =>
              Function.update_of_ne (fun (hxv : x = v) => hvD (hxv ▸ hx)) _ _
          rwa [this]
        have hy1_par : parityOn D y1 ≠ (b₁ ^^ b₂) := by
          have : parityOn D y1 = parityOn D (fun x => decide (x ∈ A)) :=
            parityOn_congr fun x hx =>
              Function.update_of_ne (fun (hxv : x = v) => hvD (hxv ▸ hx)) _ _
          rwa [this]
        obtain ⟨c₀, hc₀, hsub₀⟩ := hcov y0 hy0_par
        obtain ⟨c₁, hc₁, hsub₁⟩ := hcov y1 hy1_par
        have hsub0' : ∀ l ∈ c₀,
            l ∈ Clause.exclude U (fun x => decide (x ∈ A)) ∨ l = (v, true) := by
          intro l hl
          have hm := Clause.mem_exclude.1 (hsub₀ l hl)
          rw [Finset.union_insert, Finset.mem_insert] at hm
          rcases hm.1 with rfl | hU
          · right
            rcases l with ⟨x, b⟩
            dsimp only at hm ⊢
            rw [hm.2]
            simp [y0]
          · left
            rw [Clause.mem_exclude]
            have hne : l.1 ≠ v := fun heq => hvDJ (heq ▸ hU)
            exact ⟨hU, by rw [hm.2]; dsimp only [y0]; rw [Function.update_of_ne hne]⟩
        have hsub1' : ∀ l ∈ c₁,
            l ∈ Clause.exclude U (fun x => decide (x ∈ A)) ∨ l = (v, false) := by
          intro l hl
          have hm := Clause.mem_exclude.1 (hsub₁ l hl)
          rw [Finset.union_insert, Finset.mem_insert] at hm
          rcases hm.1 with rfl | hU
          · right
            rcases l with ⟨x, b⟩
            dsimp only at hm ⊢
            rw [hm.2]
            simp [y1]
          · left
            rw [Clause.mem_exclude]
            have hne : l.1 ≠ v := fun heq => hvDJ (heq ▸ hU)
            exact ⟨hU, by rw [hm.2]; dsimp only [y1]; rw [Function.update_of_ne hne]⟩
        by_cases h0v : (v, true) ∈ c₀
        · by_cases h1v : (v, false) ∈ c₁
          · refine ⟨c₀.resolvent c₁ v, Or.inr ⟨c₀, hc₀, c₁, hc₁, h0v, h1v, rfl⟩, fun l hl => ?_⟩
            rcases Clause.mem_resolvent.1 hl with ⟨hl0, hne⟩ | ⟨hl1, hne⟩
            · exact (hsub0' l hl0).resolve_right hne
            · exact (hsub1' l hl1).resolve_right hne
          · exact ⟨c₁, Or.inl hc₁, fun l hl =>
              (hsub1' l hl).resolve_right fun heq => h1v (heq ▸ hl)⟩
        · exact ⟨c₀, Or.inl hc₀, fun l hl =>
            (hsub0' l hl).resolve_right fun heq => h0v (heq ▸ hl)⟩
      choose f hfstep hfsub using hres
      let es : CNF V := bad.attach.toList.filterMap fun a =>
        if f a.1 a.2 ∈ ks then none else some (f a.1 a.2)
      have hp_ext : φ.IsProof (es ++ ks) := by
        refine isProof_append_of_resolvents hpk fun e he => ?_
        obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 he
        split_ifs at ha with hmem
        simp only [Option.some.injEq] at ha
        subst ha
        rcases hfstep a.1 a.2 with hmem' | ⟨c₁, hc₁, c₂, hc₂, hv₁, hv₂, hres_eq⟩
        · exact absurd hmem' hmem
        · exact ⟨c₁, hc₁, c₂, hc₂, v, hv₁, hv₂, hres_eq⟩
      have hcov_ext : ∀ y : V → Bool, parityOn D y ≠ (b₁ ^^ b₂) →
          ∃ d ∈ es ++ ks, ∀ l ∈ d, l ∈ Clause.exclude U y := by
        intro y hy
        let A : Finset V := {x ∈ U | y x = true}
        have hyA : ∀ x ∈ U, decide (x ∈ A) = y x := fun x hx => by
          cases h : y x <;> simp [A, hx, h]
        have hAbad : A ∈ bad := Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
            (parityOn_congr fun x hx => hyA x (Finset.mem_union_left J hx)).symm ▸ hy⟩
        have hmem_ext : f A hAbad ∈ es ++ ks := by
          by_cases hls : f A hAbad ∈ ks
          · exact List.mem_append_right _ hls
          · refine List.mem_append_left _ (List.mem_filterMap.2 ⟨⟨A, hAbad⟩,
              Finset.mem_toList.2 (Finset.mem_attach _ _), by simp [hls]⟩)
        refine ⟨f A hAbad, hmem_ext, fun l hl => ?_⟩
        have hm := Clause.mem_exclude.1 (hfsub A hAbad l hl)
        rw [Clause.mem_exclude]
        exact ⟨hm.1, by rw [hm.2, hyA l.1 hm.1]⟩
      have hes_len : es.length ≤ 2 ^ #(D ∪ J) := by
        have h1 : es.length ≤ bad.attach.toList.length := List.length_filterMap_le _ _
        have h2 : bad.attach.toList.length = #bad := by simp
        have h3 : #bad ≤ 2 ^ #U := by
          simpa [Finset.card_powerset] using Finset.card_filter_le U.powerset _
        exact h1.trans (h2.le.trans h3)
      obtain ⟨ext', hp', hlen', hcov'⟩ := ih (es ++ ks) hdisjJ hp_ext hcov_ext
      refine ⟨ext' ++ es, by simpa [List.append_assoc] using hp', ?_,
        by simpa [List.append_assoc] using hcov'⟩
      have hcard_ins : #(D ∪ insert v J) = #(D ∪ J) + 1 := by
        rw [Finset.union_insert, Finset.card_insert_of_notMem hvDJ]
      have hDleU : 2 ^ #D ≤ 2 ^ #(D ∪ J) := Nat.pow_le_pow_right (by decide)
        (Finset.card_le_card Finset.subset_union_left)
      have hpow : 2 ^ #(D ∪ insert v J) = 2 ^ #(D ∪ J) + 2 ^ #(D ∪ J) := by
        rw [hcard_ins, pow_succ, Nat.mul_two]
      rw [List.length_append]
      omega
  have hcov0 : ∀ y : V → Bool, parityOn D y ≠ (b₁ ^^ b₂) →
      ∃ d ∈ ls, ∀ l ∈ d, l ∈ Clause.exclude (D ∪ I) y := by
    intro y hy
    have hpar_eq : parityOn D y = (parityOn S₁ y ^^ parityOn S₂ y) := parityOn_symmDiff S₁ S₂ y
    have hne_or : parityOn S₁ y ≠ b₁ ∨ parityOn S₂ y ≠ b₂ := by
      by_contra hboth
      push Not at hboth
      rw [hpar_eq, hboth.1, hboth.2] at hy
      exact hy rfl
    rcases hne_or with hne1 | hne2
    · obtain ⟨d, hd, hdsub⟩ := h₁ y hne1
      refine ⟨d, hd, fun l hl => ?_⟩
      have hm := Clause.mem_exclude.1 (hdsub l hl)
      rw [Clause.mem_exclude, hDI_union]
      exact ⟨Finset.mem_union_left _ hm.1, hm.2⟩
    · obtain ⟨d, hd, hdsub⟩ := h₂ y hne2
      refine ⟨d, hd, fun l hl => ?_⟩
      have hm := Clause.mem_exclude.1 (hdsub l hl)
      rw [Clause.mem_exclude, hDI_union]
      exact ⟨Finset.mem_union_right _ hm.1, hm.2⟩
  obtain ⟨ext, hp', hlen, hcov⟩ := helim I ls hDI_disj hp hcov0
  refine ⟨ext, hp', ?_, hcov⟩
  rw [hDI_union] at hlen
  exact hlen.trans (Nat.sub_le _ _)

/-- **XOR-Addition in Resolution (exact `ClauseEquiv` form when `S₁ ∩ S₂` is nonempty)**:
from `CNF.parityOnEq S₁ b₁ ++ CNF.parityOnEq S₂ b₂`, every clause of
`CNF.parityOnEq (symmDiff S₁ S₂) (b₁ ^^ b₂)` (up to `ClauseEquiv`) is derived in at most
`3 * 2 ^ #(S₁ ∪ S₂)` resolution lines. -/
theorem xorAdd_resolution [DecidableEq V] {S₁ S₂ : Finset V} (hI : (S₁ ∩ S₂).Nonempty)
    (b₁ b₂ : Bool) :
    ∃ ls : CNF V,
      (CNF.parityOnEq S₁ b₁ ++ CNF.parityOnEq S₂ b₂).IsProof ls ∧
      ls.length ≤ 3 * 2 ^ #(S₁ ∪ S₂) ∧
      ∀ c ∈ CNF.parityOnEq (symmDiff S₁ S₂) (b₁ ^^ b₂), ∃ d ∈ ls, ClauseEquiv c d := by
  let φ := CNF.parityOnEq S₁ b₁ ++ CNF.parityOnEq S₂ b₂
  have hp0 : φ.IsProof φ := isProof_of_forall_mem fun _ h => h
  have h1 : CoversParity φ S₁ b₁ :=
    coversParity_of_parityOnEq fun c hc => ⟨c, List.mem_append_left _ hc, fun _ h => h⟩
  have h2 : CoversParity φ S₂ b₂ :=
    coversParity_of_parityOnEq fun c hc => ⟨c, List.mem_append_right _ hc, fun _ h => h⟩
  obtain ⟨ext, hp, hlen, hcov⟩ := xorAdd_coversParity hp0 h1 h2
  refine ⟨ext ++ φ, hp, ?_, ?_⟩
  · have hlen1 : (CNF.parityOnEq S₁ b₁).length ≤ 2 ^ #(S₁ ∪ S₂) :=
      (CNF.length_parityOnEq_le S₁ b₁).trans
        (Nat.pow_le_pow_right (by decide) (Finset.card_le_card Finset.subset_union_left))
    have hlen2 : (CNF.parityOnEq S₂ b₂).length ≤ 2 ^ #(S₁ ∪ S₂) :=
      (CNF.length_parityOnEq_le S₂ b₂).trans
        (Nat.pow_le_pow_right (by decide) (Finset.card_le_card Finset.subset_union_right))
    rw [List.length_append, List.length_append]
    omega
  · intro c hc
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hc
    obtain ⟨-, hparA⟩ := Finset.mem_filter.1 (Finset.mem_toList.1 hA)
    let D := symmDiff S₁ S₂
    let y : V → Bool := fun x => decide (x ∈ A)
    have hpar_y : parityOn D y ≠ (b₁ ^^ b₂) := hparA
    obtain ⟨d, hdls, hdsub⟩ := hcov y hparA
    refine ⟨d, hdls, clauseEquiv_iff.2 fun l => ⟨fun hl => ?_, fun hl => hdsub l hl⟩⟩
    by_contra hlnot
    have hl_excl := Clause.mem_exclude.1 hl
    let v := l.1
    have hvD : v ∈ D := hl_excl.1
    let y' : V → Bool := Function.update y v (!y v)
    have hpar_y' : parityOn D y' = (b₁ ^^ b₂) := by
      rw [parityOn_update_not hvD]
      cases hpD : parityOn D y <;> cases hb : (b₁ ^^ b₂) <;> simp_all
    obtain ⟨w, hwI⟩ := hI
    have hw1 : w ∈ S₁ := (Finset.mem_inter.1 hwI).1
    have hw2 : w ∈ S₂ := (Finset.mem_inter.1 hwI).2
    have hwD : w ∉ D := fun hmem => by
      rw [Finset.mem_symmDiff] at hmem
      tauto
    let σ : V → Bool :=
      if parityOn S₁ y' = b₁ then y' else Function.update y' w (!y' w)
    have hσD : ∀ x ∈ D, σ x = y' x := fun x hxD => by
      dsimp only [σ]
      split_ifs
      · rfl
      · exact Function.update_of_ne (fun (h : x = w) => hwD (h ▸ hxD)) _ _
    have hσ1 : parityOn S₁ σ = b₁ := by
      dsimp only [σ]
      split_ifs with h1'
      · exact h1'
      · rw [parityOn_update_not hw1]
        cases hp1 : parityOn S₁ y' <;> cases b₁ <;> simp_all
    have hσ2 : parityOn S₂ σ = b₂ := by
      have hsym_σ : parityOn D σ = (parityOn S₁ σ ^^ parityOn S₂ σ) := parityOn_symmDiff S₁ S₂ σ
      have hD_σ : parityOn D σ = (b₁ ^^ b₂) := (parityOn_congr hσD).trans hpar_y'
      rw [hD_σ, hσ1] at hsym_σ
      cases b₁ <;> cases b₂ <;> cases h2' : parityOn S₂ σ <;> simp_all
    have hφσ : φ.eval σ = true := by
      rw [CNF.eval_append, (CNF.eval_parityOnEq_eq_true_iff S₁ b₁ σ).2 hσ1,
        (CNF.eval_parityOnEq_eq_true_iff S₂ b₂ σ).2 hσ2]
      rfl
    have hdσ : d.eval σ = true := (hp.derives hdls).eval_eq_true hφσ
    obtain ⟨m, hmd, hσm⟩ := (Clause.eval_eq_true_iff σ d).1 hdσ
    have hm_excl := Clause.mem_exclude.1 (hdsub m hmd)
    have hmv : m.1 ≠ v := by
      intro hmv
      apply hlnot
      rcases l with ⟨u, a⟩
      rcases m with ⟨z, b⟩
      dsimp only [v] at hmv hl_excl hm_excl
      subst hmv
      have : a = b := by rw [hl_excl.2, hm_excl.2]
      subst this
      exact hmd
    have hσm' : σ m.1 = y m.1 := by
      rw [hσD m.1 hm_excl.1]
      dsimp only [y']
      rw [Function.update_of_ne hmv]
    rw [hσm', hm_excl.2] at hσm
    cases h : y m.1 <;> simp [h] at hσm

end XorClauses

end CslibFrontier.Logics.Propositional.Resolution.Extended
