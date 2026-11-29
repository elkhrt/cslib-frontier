module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Post 2-Tag Systems and Paired-Token Round Homomorphism

This module formalizes nondeterministic and deterministic Post 2-tag systems over an arbitrary
alphabet `Γ`, together with single-step transitions, exact-step reachability, bounded halting,
determinism lemmas, alphabet embeddings, and a general paired-token round homomorphism for
analyzing parity-sensitive 2-tag sweeps.

## Main definitions

* `CslibFrontier.Computability.Machines.TagSystem.TagSystem2`: a nondeterministic 2-tag system
  assigning each symbol a finite list of allowed appendants.
* `TagSystem2.IsDeterministic`, `TagSystem2.Step`, `TagSystem2.IsHalting`, `TagSystem2.ReachesIn`,
  `TagSystem2.HaltsIn`, `TagSystem2.HaltsWithin`, `TagSystem2.Halts`, `TagSystem2.ofDet`.
* `PairedToken`, `PairedSym`, `encodeToken`, `encodeTokens`, `compilePaired`, `pairedRound`,
  `PairedSafe`.

## Main results

* `TagSystem2.Step.det`, `TagSystem2.ReachesIn.det`, `TagSystem2.ReachesIn.det_of_isHalting`:
  uniqueness of deterministic 2-tag computations and halting configurations.
* `TagSystem2.reachesIn_map`: functoriality of 2-tag reachability under rule-preserving alphabet
  maps.
* `pairedRound_reachesIn_aux`, `pairedRound_reachesIn`: lockstep simulation of paired-token
  sweeps with exact step counts and reading-frame parity tracking.
* `reachesIn_rotate_idle`: cyclic rotation of idle paired-token prefixes.
-/

public section

namespace CslibFrontier.Computability.Machines.TagSystem

/-! ## Nondeterministic and Deterministic 2-Tag Systems -/

/-- A nondeterministic 2-tag system over alphabet `Γ`.
Each symbol `a : Γ` maps to a finite list of allowed appendants `rules a : List (List Γ)`.
If `rules a = []`, the symbol `a` is halting. -/
structure TagSystem2 (Γ : Type*) where
  /-- Production rules mapping each symbol to its finite list of allowed appendants. -/
  rules : Γ → List (List Γ)

namespace TagSystem2

variable {Γ : Type*}

/-- A 2-tag system is deterministic if every symbol has at most one production rule. -/
@[expose] def IsDeterministic (T : TagSystem2 Γ) : Prop :=
  ∀ a : Γ, (T.rules a).length ≤ 1

theorem isDeterministic_iff (T : TagSystem2 Γ) :
    T.IsDeterministic ↔ ∀ a : Γ, (T.rules a).length ≤ 1 := Iff.rfl

/-- Single-step relation of a 2-tag system: delete the first two symbols `a, b` and append
an appendant `w ∈ T.rules a` to the right end of the remaining word. -/
inductive Step (T : TagSystem2 Γ) : List Γ → List Γ → Prop where
  | mk {a b : Γ} {rest w : List Γ} (hw : w ∈ T.rules a) :
      Step T (a :: b :: rest) (rest ++ w)

/-- A word is halting for `T` if no single step is possible (either length `< 2` or the leading
symbol has no production rule). -/
@[expose] def IsHalting (T : TagSystem2 Γ) (word : List Γ) : Prop :=
  ∀ word', ¬ T.Step word word'

theorem isHalting_iff_no_step (T : TagSystem2 Γ) (word : List Γ) :
    T.IsHalting word ↔ ∀ word', ¬ T.Step word word' := Iff.rfl

theorem isHalting_iff (T : TagSystem2 Γ) (word : List Γ) :
    T.IsHalting word ↔
      match word with
      | a :: _ :: _ => T.rules a = []
      | _ => True := by
  cases word with
  | nil =>
    simp only [IsHalting, iff_true]
    intro _ h
    cases h
  | cons a tl =>
    cases tl with
    | nil =>
      simp only [IsHalting, iff_true]
      intro _ h
      cases h
    | cons b rest =>
      simp only [IsHalting]
      constructor
      · intro h
        by_contra hne
        obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
        exact h (rest ++ w) (.mk hw)
      · intro h _ hs
        cases hs with
        | mk hw => simp [h] at hw

/-- Exact `k`-step reachability relation for a 2-tag system. -/
inductive ReachesIn (T : TagSystem2 Γ) : ℕ → List Γ → List Γ → Prop where
  | zero (word : List Γ) : ReachesIn T 0 word word
  | succ {k : ℕ} {u v w : List Γ} (h1 : T.Step u v) (h2 : ReachesIn T k v w) :
      ReachesIn T (k + 1) u w

/-- Multi-step reachability (in some finite number of steps). -/
@[expose] def Reaches (T : TagSystem2 Γ) (u v : List Γ) : Prop :=
  ∃ k, T.ReachesIn k u v

/-- `T` halts from `u` in exactly `k` steps. -/
@[expose] def HaltsIn (T : TagSystem2 Γ) (k : ℕ) (u : List Γ) : Prop :=
  ∃ v, T.ReachesIn k u v ∧ T.IsHalting v

/-- `T` halts from `u` within at most `B` steps. -/
@[expose] def HaltsWithin (T : TagSystem2 Γ) (B : ℕ) (u : List Γ) : Prop :=
  ∃ k ≤ B, T.HaltsIn k u

/-- `T` halts from `u` in some finite number of steps. -/
@[expose] def Halts (T : TagSystem2 Γ) (u : List Γ) : Prop :=
  ∃ k, T.HaltsIn k u

theorem ReachesIn.trans {T : TagSystem2 Γ} {k₁ k₂ : ℕ} {u v w : List Γ}
    (h1 : T.ReachesIn k₁ u v) (h2 : T.ReachesIn k₂ v w) :
    T.ReachesIn (k₁ + k₂) u w := by
  induction h1 with
  | zero _ => simpa using h2
  | succ hs _ ih =>
    rw [Nat.succ_add]
    exact .succ hs (ih h2)

theorem ReachesIn.single {T : TagSystem2 Γ} {u v : List Γ} (h : T.Step u v) :
    T.ReachesIn 1 u v :=
  .succ h (.zero v)

theorem Step.det {T : TagSystem2 Γ} (hdet : T.IsDeterministic) {u v₁ v₂ : List Γ}
    (h1 : T.Step u v₁) (h2 : T.Step u v₂) : v₁ = v₂ := by
  cases h1 with
  | mk hw1 =>
    cases h2 with
    | mk hw2 =>
      rename_i a b rest w1 w2
      have hlen := hdet a
      cases hrules : T.rules a with
      | nil => simp [hrules] at hw1
      | cons x xs =>
        rw [hrules] at hlen hw1 hw2
        cases xs with
        | nil =>
          simp only [List.mem_singleton] at hw1 hw2
          rw [hw1, hw2]
        | cons _ _ =>
          simp at hlen

theorem ReachesIn.det {T : TagSystem2 Γ} (hdet : T.IsDeterministic) {k : ℕ} {u v₁ v₂ : List Γ}
    (h1 : T.ReachesIn k u v₁) (h2 : T.ReachesIn k u v₂) : v₁ = v₂ := by
  induction h1 generalizing v₂ with
  | zero _ =>
    cases h2
    rfl
  | succ hs1 _ ih =>
    cases h2 with
    | succ hs2 hr2 =>
      have heq := Step.det hdet hs1 hs2
      subst heq
      exact ih hr2

theorem ReachesIn.det_of_isHalting {T : TagSystem2 Γ} (hdet : T.IsDeterministic)
    {k₁ k₂ : ℕ} {u v₁ v₂ : List Γ}
    (h1 : T.ReachesIn k₁ u v₁) (hh1 : T.IsHalting v₁)
    (h2 : T.ReachesIn k₂ u v₂) (hh2 : T.IsHalting v₂) :
    k₁ = k₂ ∧ v₁ = v₂ := by
  induction h1 generalizing k₂ v₂ with
  | zero _ =>
    cases h2 with
    | zero _ => exact ⟨rfl, rfl⟩
    | succ hs2 _ => exact (hh1 _ hs2).elim
  | succ hs1 _ ih =>
    cases h2 with
    | zero _ => exact (hh2 _ hs1).elim
    | succ hs2 hr2 =>
      have heq := Step.det hdet hs1 hs2
      subst heq
      obtain ⟨hk, hv⟩ := ih hh1 hr2 hh2
      exact ⟨congrArg (· + 1) hk, hv⟩

/-- Deterministic 2-tag system specified by a partial rule map `detRule : Γ → Option (List Γ)`. -/
def ofDet (detRule : Γ → Option (List Γ)) : TagSystem2 Γ where
  rules a := match detRule a with
    | none => []
    | some w => [w]

theorem ofDet_isDeterministic (detRule : Γ → Option (List Γ)) :
    (ofDet detRule).IsDeterministic := by
  intro a
  simp only [ofDet]
  cases detRule a <;> simp

theorem step_ofDet_iff (detRule : Γ → Option (List Γ)) (u v : List Γ) :
    (ofDet detRule).Step u v ↔
      ∃ a b rest w, u = a :: b :: rest ∧ detRule a = some w ∧ v = rest ++ w := by
  constructor
  · intro h
    cases h with
    | @mk a b rest w hw =>
      simp only [ofDet] at hw
      cases hr : detRule a with
      | none => simp [hr] at hw
      | some w' =>
        simp only [hr, List.mem_singleton] at hw
        exact ⟨a, b, rest, w, rfl, hw ▸ hr, rfl⟩
  · rintro ⟨a, b, rest, w, rfl, hr, rfl⟩
    refine .mk ?_
    simp [ofDet, hr]

/-- Functoriality of single steps under a rule-preserving alphabet map `ι`. -/
theorem step_map {Γ₁ Γ₂ : Type*} {T₁ : TagSystem2 Γ₁} {T₂ : TagSystem2 Γ₂}
    (ι : Γ₁ → Γ₂) (hsim : ∀ a w, w ∈ T₁.rules a → w.map ι ∈ T₂.rules (ι a))
    {u v : List Γ₁} (h : T₁.Step u v) : T₂.Step (u.map ι) (v.map ι) := by
  cases h with
  | mk hw =>
    simpa [List.map_append] using Step.mk (hsim _ _ hw)

/-- Functoriality of `k`-step reachability under a rule-preserving alphabet map `ι`. -/
theorem reachesIn_map {Γ₁ Γ₂ : Type*} {T₁ : TagSystem2 Γ₁} {T₂ : TagSystem2 Γ₂}
    (ι : Γ₁ → Γ₂) (hsim : ∀ a w, w ∈ T₁.rules a → w.map ι ∈ T₂.rules (ι a))
    {k : ℕ} {u v : List Γ₁} (h : T₁.ReachesIn k u v) :
    T₂.ReachesIn k (u.map ι) (v.map ι) := by
  induction h with
  | zero _ => exact .zero _
  | succ hs _ ih => exact .succ (step_map ι hsim hs) ih

end TagSystem2

/-! ## Paired-Token Framework for Parity-Sensitive 2-Tag Sweeps -/

/-- A paired token over base alphabet `A`: either `none` (a single-symbol parity changer)
or `some a` (the pair of symbols `(a, false), (a, true)`). -/
abbrev PairedToken (A : Type*) := Option A

/-- The underlying 2-tag symbol alphabet for paired tokens over `A`:
`none` is the parity changer, `some (a, false)` is the even-phase symbol, and `some (a, true)` is
the odd-phase symbol. -/
abbrev PairedSym (A : Type*) := Option (A × Bool)

/-- Encode a single paired token into 1 or 2 underlying 2-tag symbols. -/
def encodeToken {A : Type*} : PairedToken A → List (PairedSym A)
  | none => [none]
  | some a => [some (a, false), some (a, true)]

/-- Encode a list of paired tokens into a 2-tag word. -/
def encodeTokens {A : Type*} (ts : List (PairedToken A)) : List (PairedSym A) :=
  ts.flatMap encodeToken

@[simp]
theorem encodeTokens_nil {A : Type*} :
    encodeTokens ([] : List (PairedToken A)) = [] := by
  simp [encodeTokens]

@[simp]
theorem encodeTokens_cons_none {A : Type*} (ts : List (PairedToken A)) :
    encodeTokens (none :: ts) = none :: encodeTokens ts := by
  simp [encodeTokens, encodeToken]

@[simp]
theorem encodeTokens_cons_some {A : Type*} (a : A) (ts : List (PairedToken A)) :
    encodeTokens (some a :: ts) = some (a, false) :: some (a, true) :: encodeTokens ts := by
  simp [encodeTokens, encodeToken]

@[simp]
theorem encodeTokens_append {A : Type*} (ts₁ ts₂ : List (PairedToken A)) :
    encodeTokens (ts₁ ++ ts₂) = encodeTokens ts₁ ++ encodeTokens ts₂ := by
  simp [encodeTokens, List.flatMap_append]

theorem encodeTokens_eq_nil_iff {A : Type*} (ts : List (PairedToken A)) :
    encodeTokens ts = [] ↔ ts = [] := by
  cases ts with
  | nil => simp
  | cons t rest => cases t <;> simp

theorem length_encodeTokens_le {A : Type*} (ts : List (PairedToken A)) :
    (encodeTokens ts).length ≤ 2 * ts.length := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    cases t <;> simp only [encodeTokens_cons_none, encodeTokens_cons_some, List.length_cons] <;>
      omega

/-- Compile deterministic paired-token production rules `(r0, r1)` into a 2-tag system
where `none` maps to `[]`, and `some (a, false)` / `some (a, true)` map to
`encodeTokens <$> r0 a` / `encodeTokens <$> r1 a`. -/
def compilePaired {A : Type*}
    (r0 r1 : A → Option (List (PairedToken A))) : TagSystem2 (PairedSym A) :=
  TagSystem2.ofDet fun
    | none => some []
    | some (a, false) => (r0 a).map encodeTokens
    | some (a, true) => (r1 a).map encodeTokens

theorem compilePaired_isDeterministic {A : Type*}
    (r0 r1 : A → Option (List (PairedToken A))) :
    (compilePaired r0 r1).IsDeterministic :=
  TagSystem2.ofDet_isDeterministic _

/-- Total paired-token round execution: returns `(emitted_tokens, exit_parity, tag_steps_taken)`. -/
def pairedRound {A : Type*} (r0 r1 : A → List (PairedToken A)) :
    Bool → List (PairedToken A) → List (PairedToken A) × Bool × ℕ
  | p, [] => ([], p, 0)
  | false, none :: rest =>
      let (out, p', s) := pairedRound r0 r1 true rest
      (out, p', s + 1)
  | true, none :: rest =>
      pairedRound r0 r1 false rest
  | false, some a :: rest =>
      let (out, p', s) := pairedRound r0 r1 false rest
      (r0 a ++ out, p', s + 1)
  | true, some a :: rest =>
      let (out, p', s) := pairedRound r0 r1 true rest
      (r1 a ++ out, p', s + 1)

/-- Drop the first symbol if parity `p = true`, otherwise keep the word unchanged. -/
def tailIf {α : Type*} (p : Bool) (w : List α) : List α :=
  if p then w.tail else w

@[simp]
theorem tailIf_false {α : Type*} (w : List α) : tailIf false w = w := by
  simp [tailIf]

@[simp]
theorem tailIf_true {α : Type*} (w : List α) : tailIf true w = w.tail := by
  simp [tailIf]

theorem pairedRound_steps_le {A : Type*} (r0 r1 : A → List (PairedToken A))
    (p : Bool) (ts : List (PairedToken A)) :
    (pairedRound r0 r1 p ts).2.2 ≤ ts.length := by
  induction ts generalizing p with
  | nil => simp [pairedRound]
  | cons t rest ih =>
    cases t with
    | none =>
      cases p <;> simp only [pairedRound, List.length_cons]
      · exact Nat.add_le_add_right (ih true) 1
      · exact (ih false).trans (Nat.le_succ _)
    | some a =>
      cases p <;> simp only [pairedRound, List.length_cons]
      · exact Nat.add_le_add_right (ih false) 1
      · exact Nat.add_le_add_right (ih true) 1

theorem pairedRound_append {A : Type*} (r0 r1 : A → List (PairedToken A))
    (p : Bool) (ts₁ ts₂ : List (PairedToken A)) :
    pairedRound r0 r1 p (ts₁ ++ ts₂) =
      ((pairedRound r0 r1 p ts₁).1 ++
          (pairedRound r0 r1 (pairedRound r0 r1 p ts₁).2.1 ts₂).1,
        (pairedRound r0 r1 (pairedRound r0 r1 p ts₁).2.1 ts₂).2.1,
        (pairedRound r0 r1 p ts₁).2.2 +
          (pairedRound r0 r1 (pairedRound r0 r1 p ts₁).2.1 ts₂).2.2) := by
  induction ts₁ generalizing p with
  | nil => simp [pairedRound]
  | cons t rest ih =>
    cases t with
    | none =>
      cases p
      · simp only [List.cons_append, pairedRound]
        rw [ih true]
        rcases pairedRound r0 r1 true rest with ⟨o1, p1, s1⟩
        rcases pairedRound r0 r1 p1 ts₂ with ⟨o2, p2, s2⟩
        simp only [Prod.mk.injEq, true_and]
        omega
      · simp only [List.cons_append, pairedRound]
        exact ih false
    | some a =>
      cases p
      · simp only [List.cons_append, pairedRound]
        rw [ih false]
        rcases pairedRound r0 r1 false rest with ⟨o1, p1, s1⟩
        rcases pairedRound r0 r1 p1 ts₂ with ⟨o2, p2, s2⟩
        simp only [List.append_assoc, Prod.mk.injEq, true_and]
        omega
      · simp only [List.cons_append, pairedRound]
        rw [ih true]
        rcases pairedRound r0 r1 true rest with ⟨o1, p1, s1⟩
        rcases pairedRound r0 r1 p1 ts₂ with ⟨o2, p2, s2⟩
        simp only [List.append_assoc, Prod.mk.injEq, true_and]
        omega

/-- A paired-token round `(p, ts)` with accumulator non-emptiness flag `hasAcc` never starves
a 2-tag step (whenever a step consumes a lookahead symbol, the remaining word is nonempty). -/
def PairedSafe {A : Type*} (r0 r1 : A → List (PairedToken A)) :
    Bool → List (PairedToken A) → Bool → Prop
  | _, [], _ => True
  | false, none :: rest, hasAcc =>
      (rest ≠ [] ∨ hasAcc = true) ∧ PairedSafe r0 r1 true rest hasAcc
  | true, none :: rest, hasAcc =>
      PairedSafe r0 r1 false rest hasAcc
  | false, some a :: rest, hasAcc =>
      PairedSafe r0 r1 false rest (hasAcc || !(r0 a).isEmpty)
  | true, some a :: rest, hasAcc =>
      (rest ≠ [] ∨ hasAcc = true) ∧ PairedSafe r0 r1 true rest (hasAcc || !(r1 a).isEmpty)

theorem pairedSafe_true {A : Type*} (r0 r1 : A → List (PairedToken A))
    (p : Bool) (ts : List (PairedToken A)) :
    PairedSafe r0 r1 p ts true := by
  induction ts generalizing p with
  | nil => trivial
  | cons t rest ih =>
    cases t with
    | none =>
      cases p
      · exact ⟨Or.inr rfl, ih true⟩
      · exact ih false
    | some a =>
      cases p
      · simpa [PairedSafe] using ih false
      · exact ⟨Or.inr rfl, by simpa [PairedSafe] using ih true⟩

/-- Paired-round homomorphism with accumulator: if `T` contains the paired-token rules for every
symbol appearing in `ts` and `PairedSafe` holds, then `T` executes `pairedRound` in exact
lockstep with `(pairedRound r0 r1 p ts).2.2` steps. -/
theorem pairedRound_reachesIn_aux {A : Type*} {T : TagSystem2 (PairedSym A)}
    {r0 r1 : A → List (PairedToken A)}
    (hlam : [] ∈ T.rules none)
    (ts : List (PairedToken A)) (p : Bool) (acc : List (PairedSym A))
    (hrule0 : ∀ a, some a ∈ ts → encodeTokens (r0 a) ∈ T.rules (some (a, false)))
    (hrule1 : ∀ a, some a ∈ ts → encodeTokens (r1 a) ∈ T.rules (some (a, true)))
    (hsafe : PairedSafe r0 r1 p ts (!acc.isEmpty)) :
    T.ReachesIn (pairedRound r0 r1 p ts).2.2
      (tailIf p (encodeTokens ts ++ acc))
      (tailIf (pairedRound r0 r1 p ts).2.1 (acc ++ encodeTokens (pairedRound r0 r1 p ts).1)) := by
  induction ts generalizing p acc with
  | nil =>
    simp only [pairedRound, encodeTokens_nil, List.nil_append, List.append_nil]
    exact .zero _
  | cons t rest ih =>
    cases t with
    | none =>
      cases p
      · simp only [PairedSafe] at hsafe
        obtain ⟨hguard, hsafe'⟩ := hsafe
        have hstep_ne : encodeTokens rest ++ acc ≠ [] := by
          intro hempty
          simp only [List.append_eq_nil_iff, encodeTokens_eq_nil_iff] at hempty
          obtain ⟨rfl, rfl⟩ := hempty
          simp at hguard
        obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hstep_ne
        have h1 : T.Step (none :: (encodeTokens rest ++ acc)) (encodeTokens rest ++ acc).tail := by
          rw [hxs]
          simpa using TagSystem2.Step.mk (b := x) (rest := xs) hlam
        have hrest := ih true acc
          (fun a ha => hrule0 a (List.mem_cons_of_mem _ ha))
          (fun a ha => hrule1 a (List.mem_cons_of_mem _ ha))
          hsafe'
        simp only [pairedRound, tailIf_false, encodeTokens_cons_none, List.cons_append]
        rw [Nat.add_comm]
        exact (TagSystem2.ReachesIn.single h1).trans hrest
      · simp only [PairedSafe] at hsafe
        simp only [pairedRound, tailIf_true, encodeTokens_cons_none, List.cons_append,
          List.tail_cons]
        exact ih false acc
          (fun a ha => hrule0 a (List.mem_cons_of_mem _ ha))
          (fun a ha => hrule1 a (List.mem_cons_of_mem _ ha))
          hsafe
    | some a =>
      cases p
      · simp only [PairedSafe] at hsafe
        have ha0 := hrule0 a List.mem_cons_self
        have h1 : T.Step (some (a, false) :: some (a, true) :: (encodeTokens rest ++ acc))
            (encodeTokens rest ++ (acc ++ encodeTokens (r0 a))) := by
          simpa [List.append_assoc] using
            TagSystem2.Step.mk (b := some (a, true)) (rest := encodeTokens rest ++ acc) ha0
        have hflag : (!(acc ++ encodeTokens (r0 a)).isEmpty) =
            (!acc.isEmpty || !(r0 a).isEmpty) := by
          cases acc with
          | nil =>
            cases h0 : r0 a with
            | nil => simp
            | cons x xs => cases x <;> simp
          | cons _ _ => simp
        have hrest := ih false (acc ++ encodeTokens (r0 a))
          (fun x hx => hrule0 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hrule1 x (List.mem_cons_of_mem _ hx))
          (hflag ▸ hsafe)
        simp only [pairedRound, tailIf_false, encodeTokens_cons_some, List.cons_append]
        rw [Nat.add_comm]
        simpa [encodeTokens_append, List.append_assoc] using
          (TagSystem2.ReachesIn.single h1).trans hrest
      · simp only [PairedSafe] at hsafe
        obtain ⟨hguard, hsafe'⟩ := hsafe
        have hstep_ne : encodeTokens rest ++ acc ≠ [] := by
          intro hempty
          simp only [List.append_eq_nil_iff, encodeTokens_eq_nil_iff] at hempty
          obtain ⟨rfl, rfl⟩ := hempty
          simp at hguard
        obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hstep_ne
        have ha1 := hrule1 a List.mem_cons_self
        have h1 : T.Step (some (a, true) :: (encodeTokens rest ++ acc))
            ((encodeTokens rest ++ (acc ++ encodeTokens (r1 a))).tail) := by
          have htail : (encodeTokens rest ++ acc).tail ++ encodeTokens (r1 a) =
              (encodeTokens rest ++ (acc ++ encodeTokens (r1 a))).tail := by
            rw [← List.append_assoc, List.tail_append_of_ne_nil hstep_ne]
          rw [← htail, hxs]
          simpa using TagSystem2.Step.mk (b := x) (rest := xs) ha1
        have hflag : (!(acc ++ encodeTokens (r1 a)).isEmpty) =
            (!acc.isEmpty || !(r1 a).isEmpty) := by
          cases acc with
          | nil =>
            cases h1' : r1 a with
            | nil => simp
            | cons x xs => cases x <;> simp
          | cons _ _ => simp
        have hrest := ih true (acc ++ encodeTokens (r1 a))
          (fun x hx => hrule0 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hrule1 x (List.mem_cons_of_mem _ hx))
          (hflag ▸ hsafe')
        simp only [pairedRound, tailIf_true, encodeTokens_cons_some, List.cons_append,
          List.tail_cons]
        rw [Nat.add_comm]
        simpa [encodeTokens_append, List.append_assoc] using
          (TagSystem2.ReachesIn.single h1).trans hrest

/-- Full-round paired-token homomorphism (starting with empty accumulator). -/
theorem pairedRound_reachesIn {A : Type*} {T : TagSystem2 (PairedSym A)}
    {r0 r1 : A → List (PairedToken A)}
    (hlam : [] ∈ T.rules none)
    (ts : List (PairedToken A)) (p : Bool)
    (hrule0 : ∀ a, some a ∈ ts → encodeTokens (r0 a) ∈ T.rules (some (a, false)))
    (hrule1 : ∀ a, some a ∈ ts → encodeTokens (r1 a) ∈ T.rules (some (a, true)))
    (hsafe : PairedSafe r0 r1 p ts false) :
    T.ReachesIn (pairedRound r0 r1 p ts).2.2
      (tailIf p (encodeTokens ts))
      (tailIf (pairedRound r0 r1 p ts).2.1 (encodeTokens (pairedRound r0 r1 p ts).1)) := by
  simpa using pairedRound_reachesIn_aux hlam ts p [] hrule0 hrule1 (by simpa using hsafe)

/-- Cyclic rotation lemma: if every pair `a` in `ts₁` is an idle copy rule, then
`encodeTokens (ts₁ ++ ts₂)` reaches `encodeTokens (ts₂ ++ ts₁)` in `ts₁.length` steps. -/
theorem reachesIn_rotate_idle {A : Type*} {T : TagSystem2 (PairedSym A)}
    (ts₁ ts₂ : List (PairedToken A))
    (hidle : ∀ t ∈ ts₁,
      ∃ a, t = some a ∧ [some (a, false), some (a, true)] ∈ T.rules (some (a, false))) :
    T.ReachesIn ts₁.length
      (encodeTokens (ts₁ ++ ts₂))
      (encodeTokens (ts₂ ++ ts₁)) := by
  induction ts₁ generalizing ts₂ with
  | nil =>
    simp only [List.length_nil, List.nil_append, List.append_nil]
    exact .zero _
  | cons t rest ih =>
    obtain ⟨a, rfl, ha⟩ := hidle t List.mem_cons_self
    have h1 : T.Step (encodeTokens (some a :: rest ++ ts₂))
        (encodeTokens (rest ++ (ts₂ ++ [some a]))) := by
      simp only [List.cons_append, encodeTokens_cons_some, encodeTokens_append, encodeTokens_nil]
      rw [← List.append_assoc]
      exact .mk ha
    have hrest := ih (ts₂ ++ [some a]) (fun x hx => hidle x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons]
    rw [Nat.add_comm]
    simpa [List.append_assoc] using (TagSystem2.ReachesIn.single h1).trans hrest

end CslibFrontier.Computability.Machines.TagSystem
