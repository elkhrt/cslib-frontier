module

public import CslibFrontier.Computability.Languages.StarFree
public import CslibFrontier.Computability.Languages.FiniteMonoids
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.Linarith

/-!
# Schützenberger's Theorem

Proves Schützenberger's theorem (`aperiodic_semigroup_evalOpt_isStarFree`,
`aperiodic_preimage_isStarFree`): every language recognized by a finite aperiodic semigroup or
monoid over a finite alphabet is star-free (`Cslib.Language.IsStarFree`).

The proof proceeds by lexicographic strong induction on `(|S|, |α|)` for finite aperiodic
semigroups `S` and finite alphabets `α`: choosing a letter `a : α` with image `x = f a`, either
`x` is a left identity of `S` (allowing non-trailing occurrences of `a` to be erased while
preserving star-freeness), or the right ideal `x * S` is a strictly smaller finite aperiodic
subsemigroup (allowing alternating `a⁺ B⁺` block decoding while preserving star-freeness).
-/

public section

namespace CslibFrontier.Computability.Languages

open Cslib.Language

/-! ### Star-free closure under bijection, letter erasure, and alternating-block decoding -/

/-- Reindexing an alphabet by an equivalence preserves `IsStarFree`. -/
theorem isStarFree_comap_equiv {α β : Type*} (e : α ≃ β) {L : _root_.Language β}
    (hL : IsStarFree L) :
    IsStarFree ({ w : List α | w.map e ∈ L } : _root_.Language α) := by
  obtain ⟨expr, rfl⟩ := hL
  induction expr with
  | zero =>
    let L₀ : _root_.Language α := { w : List α | w.map e ∈ (StarFreeExpression.zero).matches' }
    have heq : L₀ = 0 := by
      ext w; change w.map e ∈ (0 : _root_.Language β) ↔ w ∈ (0 : _root_.Language α)
      simp
    change IsStarFree L₀; rw [heq]; exact IsStarFree.zero
  | char b =>
    let Lb : _root_.Language α := { w : List α | w.map e ∈ (StarFreeExpression.char b).matches' }
    have heq : ({[e.symm b]} : _root_.Language α) = Lb := by
      ext w
      change w = [e.symm b] ↔ w.map e = [b]
      constructor
      · rintro rfl; simp
      · intro h
        cases w with
        | nil => simp at h
        | cons a t =>
          simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h
          obtain ⟨rfl, rfl⟩ := h
          simp
    change IsStarFree Lb; rw [← heq]; exact IsStarFree.char (e.symm b)
  | plus e₁ e₂ ih₁ ih₂ =>
    let L₁ : _root_.Language α := { w : List α | w.map e ∈ e₁.matches' }
    let L₂ : _root_.Language α := { w : List α | w.map e ∈ e₂.matches' }
    let L₁₂ : _root_.Language α := { w : List α | w.map e ∈ (e₁.plus e₂).matches' }
    have heq : L₁ + L₂ = L₁₂ := by ext w; rfl
    change IsStarFree L₁₂; rw [← heq]; exact ih₁.add ih₂
  | compl e₁ ih =>
    let L₁ : _root_.Language α := { w : List α | w.map e ∈ e₁.matches' }
    let Lc : _root_.Language α := { w : List α | w.map e ∈ e₁.compl.matches' }
    have heq : L₁ᶜ = Lc := by ext w; rfl
    change IsStarFree Lc; rw [← heq]; exact ih.compl
  | comp e₁ e₂ ih₁ ih₂ =>
    let L₁ : _root_.Language α := { w : List α | w.map e ∈ e₁.matches' }
    let L₂ : _root_.Language α := { w : List α | w.map e ∈ e₂.matches' }
    let L₁₂ : _root_.Language α := { w : List α | w.map e ∈ (e₁.comp e₂).matches' }
    have heq : L₁ * L₂ = L₁₂ := by
      ext w
      rw [Language.mem_mul]
      change (∃ u, u.map e ∈ e₁.matches' ∧ ∃ v, v.map e ∈ e₂.matches' ∧ u ++ v = w) ↔
        w.map e ∈ e₁.matches' * e₂.matches'
      rw [Language.mem_mul]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨u.map e, hu, v.map e, hv, (List.map_append).symm⟩
      · rintro ⟨p, hp, q, hq, hpq⟩
        refine ⟨p.map e.symm, ?_, q.map e.symm, ?_, ?_⟩
        · simpa [List.map_map] using hp
        · simpa [List.map_map] using hq
        · have := congrArg (List.map e.symm) hpq
          simpa [List.map_append, List.map_map] using this
    change IsStarFree L₁₂; rw [← heq]; exact ih₁.mul ih₂

/-- Erase all occurrences of `a` from a word, landing in `List { b : α // b ≠ a }`. -/
private def eraseLetter {α : Type*} [DecidableEq α] (a : α) : List α → List { b : α // b ≠ a }
  | [] => []
  | x :: xs => if h : x = a then eraseLetter a xs else ⟨x, h⟩ :: eraseLetter a xs

private theorem eraseLetter_append {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    eraseLetter a (u ++ v) = eraseLetter a u ++ eraseLetter a v := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, eraseLetter]
    split_ifs <;> simp [ih]

private theorem isStarFree_replicate_star {α : Type*} [Finite α] (a : α) :
    IsStarFree ({ w : List α | ∀ x ∈ w, x = a } : _root_.Language α) := by
  let bad : _root_.Language α := ⨆ b : { b : α // b ≠ a }, ⊤ * ({[b.1]} : _root_.Language α) * ⊤
  have hbad : IsStarFree bad :=
    IsStarFree.iSup fun b => (IsStarFree.top.mul (IsStarFree.char b.1)).mul IsStarFree.top
  let target : _root_.Language α := { w : List α | ∀ x ∈ w, x = a }
  have heq : badᶜ = target := by
    ext w
    change (¬ w ∈ bad) ↔ ∀ x ∈ w, x = a
    simp only [bad, Language.mem_iSup, Language.mem_mul]
    constructor
    · intro h x hx
      by_contra hne
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hx
      exact h ⟨⟨x, hne⟩, u ++ [x], ⟨u, trivial, [x], rfl, rfl⟩, v, trivial, by simp⟩
    · rintro hall ⟨⟨b, hb⟩, _, ⟨u, -, _, rfl, rfl⟩, v, -, rfl⟩
      exact hb (hall b (by simp))
  change IsStarFree target; rw [← heq]; exact hbad.compl

private theorem isStarFree_preimage_eraseLetter {α : Type*} [Finite α] [DecidableEq α] (a : α)
    {L : _root_.Language { b : α // b ≠ a }} (hL : IsStarFree L) :
    IsStarFree ({ w : List α | eraseLetter a w ∈ L } : _root_.Language α) := by
  obtain ⟨e, rfl⟩ := hL
  induction e with
  | zero =>
    let L₀ : _root_.Language α :=
      { w : List α | eraseLetter a w ∈ (StarFreeExpression.zero).matches' }
    have heq : L₀ = 0 := by
      ext w
      change eraseLetter a w ∈ (0 : _root_.Language _) ↔ w ∈ (0 : _root_.Language α)
      simp
    change IsStarFree L₀; rw [heq]; exact IsStarFree.zero
  | char b =>
    let Astar : _root_.Language α := { w : List α | ∀ x ∈ w, x = a }
    have hA : IsStarFree Astar := isStarFree_replicate_star a
    let Lb : _root_.Language α :=
      { w : List α | eraseLetter a w ∈ (StarFreeExpression.char b).matches' }
    have heq : Astar * ({[b.1]} : _root_.Language α) * Astar = Lb := by
      ext w
      change w ∈ Astar * ({[b.1]} : _root_.Language α) * Astar ↔ eraseLetter a w = [b]
      simp only [Language.mem_mul]
      constructor
      · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, v, hv, rfl⟩
        have her : ∀ z : List α, (∀ x ∈ z, x = a) → eraseLetter a z = [] := by
          intro z hz
          induction z with
          | nil => rfl
          | cons y ys ih =>
            simp only [eraseLetter, hz y List.mem_cons_self, ↓reduceDIte]
            exact ih fun x hx => hz x (List.mem_cons_of_mem _ hx)
        change eraseLetter a ((u ++ [b.1]) ++ v) = [b]
        rw [eraseLetter_append, eraseLetter_append, her u hu, her v hv]
        simp [eraseLetter, b.2]
      · intro h
        induction w with
        | nil => simp [eraseLetter] at h
        | cons x xs ih =>
          by_cases hxa : x = a
          · subst hxa
            simp only [eraseLetter, ↓reduceDIte] at h
            obtain ⟨_, ⟨u, hu, _, rfl, rfl⟩, v, hv, rfl⟩ := ih h
            refine ⟨(x :: u) ++ [b.1], ⟨x :: u, fun y hy => ?_, [b.1], rfl, rfl⟩, v, hv, by simp⟩
            rcases List.mem_cons.mp hy with rfl | hy
            · rfl
            · exact hu y hy
          · simp only [eraseLetter, hxa, ↓reduceDIte, List.cons.injEq] at h
            obtain ⟨rfl, hnil⟩ := h
            have hv : ∀ y ∈ xs, y = a := by
              clear ih
              induction xs with
              | nil => simp
              | cons y ys ih2 =>
                by_cases hya : y = a
                · subst hya
                  simp only [eraseLetter, ↓reduceDIte] at hnil
                  intro z hz
                  rcases List.mem_cons.mp hz with rfl | hz
                  · rfl
                  · exact ih2 hnil z hz
                · simp [eraseLetter, hya] at hnil
            exact ⟨[] ++ [x], ⟨[], by intro y hy; simp at hy, [x], rfl, rfl⟩, xs, hv, by simp⟩
    change IsStarFree Lb; rw [← heq]; exact (hA.mul (IsStarFree.char b.1)).mul hA
  | plus e₁ e₂ ih₁ ih₂ =>
    let L₁ : _root_.Language α := { w : List α | eraseLetter a w ∈ e₁.matches' }
    let L₂ : _root_.Language α := { w : List α | eraseLetter a w ∈ e₂.matches' }
    let L₁₂ : _root_.Language α := { w : List α | eraseLetter a w ∈ (e₁.plus e₂).matches' }
    have heq : L₁ + L₂ = L₁₂ := by ext w; rfl
    change IsStarFree L₁₂; rw [← heq]; exact ih₁.add ih₂
  | compl e ih =>
    let L₁ : _root_.Language α := { w : List α | eraseLetter a w ∈ e.matches' }
    let Lc : _root_.Language α := { w : List α | eraseLetter a w ∈ e.compl.matches' }
    have heq : L₁ᶜ = Lc := by ext w; rfl
    change IsStarFree Lc; rw [← heq]; exact ih.compl
  | comp e₁ e₂ ih₁ ih₂ =>
    let L₁ : _root_.Language α := { w : List α | eraseLetter a w ∈ e₁.matches' }
    let L₂ : _root_.Language α := { w : List α | eraseLetter a w ∈ e₂.matches' }
    let L₁₂ : _root_.Language α := { w : List α | eraseLetter a w ∈ (e₁.comp e₂).matches' }
    have heq : L₁ * L₂ = L₁₂ := by
      ext w
      rw [Language.mem_mul]
      change (∃ u, eraseLetter a u ∈ e₁.matches' ∧ ∃ v, eraseLetter a v ∈ e₂.matches' ∧
          u ++ v = w) ↔ eraseLetter a w ∈ e₁.matches' * e₂.matches'
      rw [Language.mem_mul]
      constructor
      · rintro ⟨u, hu, v, hv, rfl⟩
        exact ⟨eraseLetter a u, hu, eraseLetter a v, hv, (eraseLetter_append a u v).symm⟩
      · rintro ⟨p, hp, q, hq, hpq⟩
        have hsplit : ∀ w : List α, ∀ p q : List { b : α // b ≠ a },
            p ++ q = eraseLetter a w →
            ∃ u v : List α, eraseLetter a u = p ∧ eraseLetter a v = q ∧ u ++ v = w := by
          intro w
          induction w with
          | nil =>
            intro p q h
            simp only [eraseLetter] at h
            obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
            exact ⟨[], [], rfl, rfl, rfl⟩
          | cons x xs ih =>
            intro p q h
            by_cases hxa : x = a
            · subst hxa
              simp only [eraseLetter, ↓reduceDIte] at h
              obtain ⟨u, v, hu, hv, rfl⟩ := ih p q h
              exact ⟨x :: u, v, by simp [eraseLetter, hu], hv, rfl⟩
            · simp only [eraseLetter, hxa, ↓reduceDIte] at h
              cases p with
              | nil =>
                exact ⟨[], x :: xs, rfl, by simpa [eraseLetter, hxa] using h.symm, rfl⟩
              | cons c ps =>
                simp only [List.cons_append, List.cons.injEq] at h
                obtain ⟨rfl, htail⟩ := h
                obtain ⟨u, v, hu, hv, rfl⟩ := ih ps q htail
                exact ⟨x :: u, v, by simp [eraseLetter, hxa, hu], hv, rfl⟩
        obtain ⟨u, v, hu, hv, rfl⟩ := hsplit w p q hpq
        exact ⟨u, hu ▸ hp, v, hv ▸ hq, rfl⟩
    change IsStarFree L₁₂; rw [← heq]; exact ih₁.mul ih₂

/-! ### Alternating-block parser for `({a}⁺ · B⁺)*` -/

private def takeARun {α : Type*} [DecidableEq α] (a : α) : List α → ℕ × List α
  | [] => (0, [])
  | y :: ys =>
    if y = a then
      let p := takeARun a ys
      (p.1 + 1, p.2)
    else (0, y :: ys)

private def takeBRun {α : Type*} [DecidableEq α] (a : α) :
    List α → List { b : α // b ≠ a } × List α
  | [] => ([], [])
  | y :: ys =>
    if h : y = a then ([], y :: ys)
    else
      let p := takeBRun a ys
      (⟨y, h⟩ :: p.1, p.2)

private theorem takeARun_spec {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    l = List.replicate (takeARun a l).1 a ++ (takeARun a l).2 ∧
    ∀ y ys, (takeARun a l).2 = y :: ys → y ≠ a := by
  induction l with
  | nil => simp [takeARun]
  | cons y ys ih =>
    simp only [takeARun]
    split_ifs with hy
    · subst hy
      exact ⟨by rw [List.replicate_succ, List.cons_append, ← ih.1], ih.2⟩
    · exact ⟨by simp, fun _ _ h => by cases h; exact hy⟩

private theorem takeBRun_spec {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    l = (takeBRun a l).1.map Subtype.val ++ (takeBRun a l).2 ∧
    ∀ y ys, (takeBRun a l).2 = y :: ys → y = a := by
  induction l with
  | nil => simp [takeBRun]
  | cons y ys ih =>
    simp only [takeBRun]
    split_ifs with hy
    · exact ⟨by simp, fun _ _ h => by cases h; exact hy⟩
    · exact ⟨by rw [List.map_cons, List.cons_append]; exact congrArg (y :: ·) ih.1, ih.2⟩

private theorem takeARun_length_le {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    (takeARun a l).2.length ≤ l.length := by
  have h := congrArg List.length (takeARun_spec a l).1
  rw [List.length_append, List.length_replicate] at h
  omega

private theorem takeBRun_length_le {α : Type*} [DecidableEq α] (a : α) (l : List α) :
    (takeBRun a l).2.length ≤ l.length := by
  have h := congrArg List.length (takeBRun_spec a l).1
  rw [List.length_append, List.length_map] at h
  omega

/-- Parse a word in `({a}⁺ · B⁺)*` into its maximal `(k, bs)` blocks. -/
private def parseABlocks {α : Type*} [DecidableEq α] (a : α) :
    List α → Option (List (ℕ × List { b : α // b ≠ a }))
  | [] => some []
  | x :: xs =>
    if x ≠ a then none
    else
      let pA := takeARun a xs
      let pB := takeBRun a pA.2
      if pB.1.isEmpty then none
      else
        match parseABlocks a pB.2 with
        | none => none
        | some blks => some ((pA.1, pB.1) :: blks)
termination_by w => w.length
decreasing_by
  have h1 := takeARun_length_le a xs
  have h2 := takeBRun_length_le a (takeARun a xs).2
  simp only [List.length_cons]
  omega

private theorem parseABlocks_nil {α : Type*} [DecidableEq α] (a : α) :
    parseABlocks a [] = some [] := by
  rw [parseABlocks]

private theorem parseABlocks_cons {α : Type*} [DecidableEq α] (a x : α) (xs : List α) :
    parseABlocks a (x :: xs) =
      if x ≠ a then none
      else
        let pA := takeARun a xs
        let pB := takeBRun a pA.2
        if pB.1.isEmpty then none
        else
          match parseABlocks a pB.2 with
          | none => none
          | some blks => some ((pA.1, pB.1) :: blks) := by
  rw [parseABlocks]

/-- Reconstruct a word from a list of `(k, bs)` blocks. -/
private def renderABlocks {α : Type*} (a : α)
    (blks : List (ℕ × List { b : α // b ≠ a })) : List α :=
  blks.flatMap fun p => List.replicate (p.1 + 1) a ++ p.2.map Subtype.val

private theorem renderABlocks_append {α : Type*} (a : α)
    (l₁ l₂ : List (ℕ × List { b : α // b ≠ a })) :
    renderABlocks a (l₁ ++ l₂) = renderABlocks a l₁ ++ renderABlocks a l₂ :=
  List.flatMap_append

private theorem takeARun_replicate_cons {α : Type*} [DecidableEq α] (a : α) (k : ℕ)
    (b : { b : α // b ≠ a }) (t : List α) :
    takeARun a (List.replicate k a ++ b.1 :: t) = (k, b.1 :: t) := by
  induction k with
  | zero => simp [takeARun, b.2]
  | succ k ih => simp [List.replicate_succ, takeARun, ih]

private theorem takeBRun_map_append {α : Type*} [DecidableEq α] (a : α)
    (bs : List { b : α // b ≠ a }) (rest : List α)
    (hrest : rest = [] ∨ ∃ r, rest = a :: r) :
    takeBRun a (bs.map Subtype.val ++ rest) = (bs, rest) := by
  induction bs with
  | nil =>
    rcases hrest with rfl | ⟨r, rfl⟩ <;> simp [takeBRun]
  | cons b bs ih =>
    simp only [List.map_cons, List.cons_append, takeBRun, b.2, ↓reduceDIte, ih]

private theorem renderABlocks_cons {α : Type*} (a : α)
    (p : ℕ × List { b : α // b ≠ a }) (ps : List (ℕ × List { b : α // b ≠ a })) :
    renderABlocks a (p :: ps) =
      List.replicate (p.1 + 1) a ++ p.2.map Subtype.val ++ renderABlocks a ps := by
  simp [renderABlocks, List.append_assoc]

private theorem parseABlocks_renderABlocks {α : Type*} [DecidableEq α] (a : α)
    (blks : List (ℕ × List { b : α // b ≠ a }))
    (hne : ∀ p ∈ blks, p.2 ≠ []) :
    parseABlocks a (renderABlocks a blks) = some blks := by
  induction blks with
  | nil => exact parseABlocks_nil a
  | cons p ps ih =>
    obtain ⟨k, bs⟩ := p
    have hbs : bs ≠ [] := hne (k, bs) List.mem_cons_self
    obtain ⟨b, bs', rfl⟩ := List.exists_cons_of_ne_nil hbs
    have hrest : renderABlocks a ps = [] ∨ ∃ r, renderABlocks a ps = a :: r := by
      cases ps with
      | nil => exact .inl rfl
      | cons q qs =>
        right
        rw [renderABlocks_cons, List.replicate_succ, List.cons_append, List.cons_append]
        exact ⟨_, rfl⟩
    rw [renderABlocks_cons, List.replicate_succ, List.cons_append, List.cons_append,
      parseABlocks_cons]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, List.append_assoc, List.map_cons,
      List.cons_append]
    rw [takeARun_replicate_cons a k b (bs'.map Subtype.val ++ renderABlocks a ps)]
    have htb := takeBRun_map_append a (b :: bs') (renderABlocks a ps) hrest
    simp only [List.map_cons, List.cons_append] at htb
    rw [htb]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [ih fun q hq => hne q (List.mem_cons_of_mem _ hq)]

private theorem parseABlocks_eq_some_iff {α : Type*} [DecidableEq α] (a : α) (w : List α)
    (blks : List (ℕ × List { b : α // b ≠ a })) :
    parseABlocks a w = some blks ↔
      (∀ p ∈ blks, p.2 ≠ []) ∧ renderABlocks a blks = w := by
  constructor
  · intro h
    suffices ∀ n : ℕ, ∀ w : List α, w.length ≤ n → ∀ blks,
        parseABlocks a w = some blks → (∀ p ∈ blks, p.2 ≠ []) ∧ renderABlocks a blks = w from
      this w.length w le_rfl blks h
    intro n
    induction n with
    | zero =>
      intro w hlen blks hw
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hnil
      rw [parseABlocks_nil, Option.some.injEq] at hw
      subst hw
      exact ⟨by simp, rfl⟩
    | succ n ih =>
      intro w hlen blks hw
      cases w with
      | nil =>
        rw [parseABlocks_nil, Option.some.injEq] at hw
        subst hw
        exact ⟨by simp, rfl⟩
      | cons x xs =>
        rw [parseABlocks_cons] at hw
        by_cases hxa : x = a
        · subst hxa
          simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hw
          set pA := takeARun x xs
          set pB := takeBRun x pA.2
          by_cases hemp : pB.1.isEmpty = true
          · simp [hemp] at hw
          · have hemp' : pB.1.isEmpty = false := Bool.eq_false_iff.mpr hemp
            simp only [hemp', Bool.false_eq_true, ↓reduceIte] at hw
            cases hrec : parseABlocks x pB.2 with
            | none => simp [hrec] at hw
            | some restBlks =>
              simp only [hrec, Option.some.injEq] at hw
              subst hw
              have hlen1 : pA.2.length ≤ xs.length := takeARun_length_le x xs
              have hlen2 : pB.2.length ≤ pA.2.length := takeBRun_length_le x pA.2
              have hle : pB.2.length ≤ n := by
                simp only [List.length_cons] at hlen; omega
              obtain ⟨hrest_ne, hrest_eq⟩ := ih pB.2 hle restBlks hrec
              refine ⟨?_, ?_⟩
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact List.isEmpty_eq_false_iff.mp hemp'
                · exact hrest_ne q hq
              · rw [renderABlocks_cons, List.replicate_succ, List.cons_append, List.cons_append,
                  List.append_assoc]
                congr 1
                have hxs := (takeARun_spec x xs).1
                have hpA2 := (takeBRun_spec x pA.2).1
                rw [hrest_eq, ← hpA2, ← hxs]
        · simp [hxa] at hw
  · rintro ⟨hne, rfl⟩
    exact parseABlocks_renderABlocks a blks hne

private theorem parseABlocks_isSome_iff {α : Type*} [DecidableEq α] (a : α) (w : List α) :
    (parseABlocks a w).isSome ↔
      w = [] ∨ (∃ u, w = a :: u) ∧ (∃ u b, b ≠ a ∧ w = u ++ [b]) := by
  constructor
  · intro h
    obtain ⟨blks, hblks⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hne, rfl⟩ := (parseABlocks_eq_some_iff a w blks).mp hblks
    cases blks with
    | nil => exact .inl rfl
    | cons p ps =>
      right
      constructor
      · simp only [renderABlocks, List.flatMap_cons, List.replicate_succ, List.cons_append]
        exact ⟨_, rfl⟩
      · rcases List.eq_nil_or_concat (p :: ps) with hnil | ⟨init, last, heq⟩
        · exact absurd hnil (List.cons_ne_nil p ps)
        · rw [heq, List.concat_eq_append, renderABlocks_append]
          have hlast_ne : last.2 ≠ [] := hne last (by rw [heq]; simp)
          rcases List.eq_nil_or_concat last.2 with hnil2 | ⟨bs', b, hbeq⟩
          · exact absurd hnil2 hlast_ne
          · refine ⟨renderABlocks a init ++ List.replicate (last.1 + 1) a ++ bs'.map Subtype.val,
              b.1, b.2, ?_⟩
            simp [renderABlocks, hbeq, List.append_assoc]
  · rintro (rfl | ⟨⟨u, rfl⟩, ⟨v, b, hb, hvb⟩⟩)
    · rw [parseABlocks_nil]; rfl
    · suffices ∀ n : ℕ, ∀ w : List α, w.length ≤ n →
          (∃ u, w = a :: u) → (∃ v b, b ≠ a ∧ w = v ++ [b]) → (parseABlocks a w).isSome from
        this (a :: u).length (a :: u) le_rfl ⟨u, rfl⟩ ⟨v, b, hb, hvb⟩
      intro n
      induction n with
      | zero => rintro w hlen ⟨u, rfl⟩ _; simp at hlen
      | succ n ih =>
        rintro w hlen ⟨u, rfl⟩ ⟨v, b, hb, hvb⟩
        rw [parseABlocks_cons]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        obtain ⟨huA, huA_hd⟩ := takeARun_spec a u
        set pA := takeARun a u
        obtain ⟨hpB, hpB_hd⟩ := takeBRun_spec a pA.2
        set pB := takeBRun a pA.2
        have hpA_ne : pA.2 ≠ [] := by
          intro hnil
          rw [hnil, List.append_nil] at huA
          have hlast : a :: u = List.replicate (pA.1 + 1) a := by
            rw [List.replicate_succ, huA]
          have hmem : b ∈ a :: u := by rw [hvb]; simp
          rw [hlast] at hmem
          exact hb (List.eq_of_mem_replicate hmem)
        obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil hpA_ne
        have hca : c ≠ a := huA_hd c cs hc
        have hpB1_ne : pB.1 ≠ [] := by
          intro hnil
          rw [hnil, List.map_nil, List.nil_append] at hpB
          exact hca (hpB_hd c cs (hpB.symm.trans hc))
        have hemp : pB.1.isEmpty = false := List.isEmpty_eq_false_iff.mpr hpB1_ne
        simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        cases hrest : pB.2 with
        | nil => rw [parseABlocks_nil]; rfl
        | cons r rs =>
          have hra : r = a := hpB_hd r rs hrest
          subst hra
          have hlen_rest : (r :: rs).length ≤ n := by
            have h1 : pA.2.length ≤ u.length := takeARun_length_le r u
            have h2 : pB.2.length ≤ pA.2.length := takeBRun_length_le r pA.2
            rw [hrest] at h2
            simp only [List.length_cons] at hlen h2 ⊢
            omega
          have hlast_rest : ∃ v' b', b' ≠ r ∧ r :: rs = v' ++ [b'] := by
            have hEq : r :: u =
                (r :: List.replicate pA.1 r ++ pB.1.map Subtype.val) ++ (r :: rs) := by
              rw [huA, hpB, hrest]; simp [List.append_assoc]
            have hlast1 := congrArg List.getLast? hvb
            have hlast2 := congrArg List.getLast? hEq
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil r rs)] at hlast2
            rw [List.getLast?_concat] at hlast1
            have hlast_eq : (r :: rs).getLast? = some b := hlast2.symm.trans hlast1
            rcases List.eq_nil_or_concat (r :: rs) with hnil | ⟨v', b', hv'⟩
            · exact absurd hnil (List.cons_ne_nil r rs)
            · rw [hv', List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hlast_eq
              subst hlast_eq
              exact ⟨v', b', hb, by rw [hv', List.concat_eq_append]⟩
          have hsub := ih (r :: rs) hlen_rest ⟨rs, rfl⟩ hlast_rest
          obtain ⟨blks', hblks'⟩ := Option.isSome_iff_exists.mp hsub
          rw [hblks']; rfl

private theorem mapM_option_cons_eq_some {α β : Type*} (f : α → Option β) (a : α)
    (l : List α) (r : List β) :
    (a :: l).mapM f = some r ↔ ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ r = b :: bs := by
  simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  constructor
  · rintro ⟨b, hb, bs, hbs, rfl⟩; exact ⟨b, bs, hb, hbs, rfl⟩
  · rintro ⟨b, bs, hb, hbs, rfl⟩; exact ⟨b, hb, bs, hbs, rfl⟩

private theorem isStarFree_blockDomain {α : Type*} [Finite α] [DecidableEq α] (a : α) :
    IsStarFree ({ w : List α | (parseABlocks a w).isSome } : _root_.Language α) := by
  let Bchar : _root_.Language α := ⨆ b : { b : α // b ≠ a }, ({[b.1]} : _root_.Language α)
  have hB : IsStarFree Bchar := IsStarFree.iSup fun b => IsStarFree.char b.1
  let Z : _root_.Language α := 1 + ((({[a]} : _root_.Language α) * ⊤) ⊓ (⊤ * Bchar))
  have hZ : IsStarFree Z :=
    IsStarFree.one.add (((IsStarFree.char a).mul IsStarFree.top).inf (IsStarFree.top.mul hB))
  let target : _root_.Language α := { w : List α | (parseABlocks a w).isSome }
  have heq : Z = target := by
    ext w
    change (w ∈ (1 : _root_.Language α) ∨
        (w ∈ ({[a]} : _root_.Language α) * ⊤ ∧ w ∈ ⊤ * Bchar)) ↔ (parseABlocks a w).isSome = true
    rw [parseABlocks_isSome_iff]
    simp only [Language.mem_one, Language.mem_mul, Bchar, Language.mem_iSup]
    constructor
    · rintro (rfl | ⟨⟨_, rfl, u, -, rfl⟩, ⟨v, -, _, ⟨⟨b, hb⟩, rfl⟩, hvb⟩⟩)
      · exact .inl rfl
      · exact .inr ⟨⟨u, rfl⟩, ⟨v, b, hb, hvb.symm⟩⟩
    · rintro (rfl | ⟨⟨u, rfl⟩, ⟨v, b, hb, hvb⟩⟩)
      · exact .inl rfl
      · exact .inr ⟨⟨[a], rfl, u, trivial, rfl⟩, ⟨v, trivial, [b], ⟨⟨b, hb⟩, rfl⟩, hvb.symm⟩⟩
  change IsStarFree target; rw [← heq]; exact hZ

/-! ### Schützenberger's Theorem -/

/-- Type-0 core of Schützenberger's theorem by strong induction on `(|S|, |α|)`. -/
private theorem aperiodic_semigroup_evalOpt_isStarFree_type0 :
    ∀ nS nA : ℕ, ∀ (S : Type) (_ : Semigroup S) (_ : Fintype S),
      Fintype.card S = nS → IsAperiodicSemigroup S →
      ∀ (α : Type) (_ : Fintype α), Fintype.card α = nA →
      ∀ (f : α → S) (m : S),
        IsStarFree ({ w : List α | evalOpt f w = some m } : _root_.Language α) := by
  intro nS
  induction nS using Nat.strongRecOn with
  | ind nS ihS =>
    intro nA
    induction nA using Nat.strongRecOn with
    | ind nA ihA =>
      intro S _ _ hcardS hAp α _ hcardA f m
      classical
      by_cases hAemp : IsEmpty α
      · let target : _root_.Language α := { w : List α | evalOpt f w = some m }
        have heq : target = 0 := by
          ext w
          change evalOpt f w = some m ↔ w ∈ (0 : _root_.Language α)
          cases w with
          | nil => simp
          | cons a _ => exact hAemp.elim a
        change IsStarFree target; rw [heq]; exact IsStarFree.zero
      rw [not_isEmpty_iff] at hAemp
      let a : α := Classical.arbitrary α
      let x : S := f a
      let B := { b : α // b ≠ a }
      let fB : B → S := fun b => f b.1
      have hcardB : Fintype.card B < nA := by
        rw [← hcardA]
        exact Fintype.card_subtype_lt (x := a) (by simp)
      have hB_sf : ∀ s : S,
          IsStarFree ({ u : List B | evalOpt fB u = some s } : _root_.Language B) :=
        fun s => ihA (Fintype.card B) hcardB S inferInstance inferInstance hcardS hAp
          B inferInstance rfl fB s
      let Astar : _root_.Language α := { w : List α | ∀ c ∈ w, c = a }
      have hAstar : IsStarFree Astar := isStarFree_replicate_star a
      let Aplus : _root_.Language α := Astar ⊓ (1 : _root_.Language α)ᶜ
      have hAplus : IsStarFree Aplus := hAstar.inf IsStarFree.one.compl
      let Bchar : _root_.Language α := ⨆ b : B, ({[b.1]} : _root_.Language α)
      have hBchar : IsStarFree Bchar := IsStarFree.iSup fun b => IsStarFree.char b.1
      let Bstar : _root_.Language α := (⊤ * ({[a]} : _root_.Language α) * ⊤)ᶜ
      have hBstar : IsStarFree Bstar :=
        ((IsStarFree.top.mul (IsStarFree.char a)).mul IsStarFree.top).compl
      have hmem_Bstar : ∀ w : List α, w ∈ Bstar ↔ ∀ c ∈ w, c ≠ a := by
        intro w
        change (¬ w ∈ ⊤ * ({[a]} : _root_.Language α) * ⊤) ↔ ∀ c ∈ w, c ≠ a
        simp only [Language.mem_mul]
        constructor
        · intro h c hc hca
          subst hca
          obtain ⟨u, v, rfl⟩ := List.append_of_mem hc
          exact h ⟨u ++ [a], ⟨u, trivial, [a], rfl, rfl⟩, v, trivial, by simp⟩
        · rintro hall ⟨_, ⟨u, -, _, rfl, rfl⟩, v, -, rfl⟩
          exact hall a (by simp) rfl
      let Lbs : S → _root_.Language α := fun s =>
        { w : List α | (∀ c ∈ w, c ≠ a) ∧ evalOpt f w = some s }
      have hBs_lift : ∀ s : S, IsStarFree (Lbs s) := by
        intro s
        let LB : _root_.Language B := { u : List B | evalOpt fB u = some s }
        let pre : _root_.Language α := { w : List α | eraseLetter a w ∈ LB }
        have hpre : IsStarFree pre := isStarFree_preimage_eraseLetter a (hB_sf s)
        have heq : Bstar ⊓ pre = Lbs s := by
          ext w
          change (w ∈ Bstar ∧ eraseLetter a w ∈ LB) ↔ (∀ c ∈ w, c ≠ a) ∧ evalOpt f w = some s
          rw [hmem_Bstar]
          refine and_congr_right fun hall => ?_
          have hsame : evalOpt fB (eraseLetter a w) = evalOpt f w := by
            induction w with
            | nil => simp [eraseLetter]
            | cons c cs ih =>
              have hca : c ≠ a := hall c List.mem_cons_self
              simp only [eraseLetter, hca, ↓reduceDIte, evalOpt_cons, fB]
              rw [ih fun y hy => hall y (List.mem_cons_of_mem _ hy)]
          change evalOpt fB (eraseLetter a w) = some s ↔ evalOpt f w = some s
          rw [hsame]
        rw [← heq]; exact hBstar.inf hpre
      by_cases hlid : ∀ s : S, x * s = s
      · -- Case 1: `x` is a left identity of `S`.
        have h_erase : ∀ w : List α, (∃ u b, b ≠ a ∧ w = u ++ [b]) →
            evalOpt f w = evalOpt fB (eraseLetter a w) := by
          rintro w ⟨u, b, hb, rfl⟩
          induction u with
          | nil => simp [eraseLetter, hb, fB]
          | cons c cs ih =>
            simp only [List.cons_append, evalOpt_cons, eraseLetter]
            by_cases hca : c = a
            · subst hca
              simp only [↓reduceDIte]
              rw [← ih]
              have hne : evalOpt f (cs ++ [b]) ≠ none := by
                rw [ne_eq, evalOpt_eq_none_iff]; simp
              obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
              rw [hs]; exact congrArg some (hlid s)
            · simp only [hca, ↓reduceDIte, evalOpt_cons, fB, ih]
        let EndB : _root_.Language α := ⊤ * Bchar
        have hEndB : IsStarFree EndB := IsStarFree.top.mul hBchar
        have hmem_EndB : ∀ w : List α, w ∈ EndB ↔ ∃ u b, b ≠ a ∧ w = u ++ [b] := by
          intro w
          simp only [EndB, Language.mem_mul, Bchar, Language.mem_iSup]
          constructor
          · rintro ⟨u, -, _, ⟨⟨b, hb⟩, rfl⟩, rfl⟩; exact ⟨u, b, hb, rfl⟩
          · rintro ⟨u, b, hb, rfl⟩; exact ⟨u, trivial, [b], ⟨⟨b, hb⟩, rfl⟩, rfl⟩
        let P1 : _root_.Language α := if x = m then Aplus else 0
        have hP1 : IsStarFree P1 := by
          dsimp only [P1]; split_ifs; exacts [hAplus, IsStarFree.zero]
        let erasePre : S → _root_.Language α := fun s =>
          { w : List α | eraseLetter a w ∈ ({ u : List B | evalOpt fB u = some s } :
            _root_.Language B) }
        let P2 : _root_.Language α := EndB ⊓ erasePre m
        have hP2 : IsStarFree P2 := hEndB.inf (isStarFree_preimage_eraseLetter a (hB_sf m))
        let P3 : _root_.Language α :=
          ⨆ s : { s : S // s * x = m }, (EndB ⊓ erasePre s.1) * Aplus
        have hP3 : IsStarFree P3 :=
          IsStarFree.iSup fun s =>
            (hEndB.inf (isStarFree_preimage_eraseLetter a (hB_sf s.1))).mul hAplus
        have hAplus_eval : ∀ w : List α, w ∈ Aplus → evalOpt f w = some x := by
          intro w ⟨hw, hne⟩
          have hne' : w ≠ [] := fun h0 => hne ((_root_.Language.mem_one w).mpr h0)
          have hrep : w = List.replicate w.length a := List.eq_replicate_iff.mpr ⟨rfl, hw⟩
          have hlen : 1 ≤ w.length := List.length_pos_of_ne_nil hne'
          rw [hrep, show w.length = (w.length - 1) + 1 by omega, evalOpt_replicate]
          congr 1
          clear hrep hlen hne hne' hw
          induction (w.length - 1) with
          | zero => exact spow_zero x
          | succ k ih => rw [spow_succ, ih]; exact hlid x
        let target : _root_.Language α := { w : List α | evalOpt f w = some m }
        have heq : P1 + P2 + P3 = target := by
          ext w
          change w ∈ P1 + P2 + P3 ↔ evalOpt f w = some m
          simp only [Language.mem_add]
          constructor
          · rintro ((h1 | h2) | h3)
            · simp only [P1] at h1
              split_ifs at h1 with hxm
              · subst hxm; exact hAplus_eval w h1
              · exact absurd h1 (Language.notMem_zero w)
            · obtain ⟨hend, her⟩ := h2
              rw [h_erase w ((hmem_EndB w).mp hend)]
              exact her
            · simp only [P3, Language.mem_iSup, Language.mem_mul] at h3
              obtain ⟨⟨s, hsx⟩, v, ⟨hend, her⟩, z, hz, rfl⟩ := h3
              have her' : evalOpt fB (eraseLetter a v) = some s := her
              rw [evalOpt_append, h_erase v ((hmem_EndB v).mp hend), her', hAplus_eval z hz]
              exact congrArg some hsx
          · intro hm
            have hne : w ≠ [] := by intro h0; subst h0; simp at hm
            by_cases hall : ∀ c ∈ w, c = a
            · left; left
              have hA : w ∈ Aplus := ⟨hall, fun h0 => hne ((_root_.Language.mem_one w).mp h0)⟩
              have hxm : x = m := Option.some.inj ((hAplus_eval w hA).symm.trans hm)
              simp [P1, hxm, hA]
            · push Not at hall
              have hsplit : ∃ v z : List α, v ∈ EndB ∧ z ∈ Astar ∧ w = v ++ z := by
                clear hm
                induction w using List.reverseRecOn with
                | nil => exact absurd rfl hne
                | append_singleton u c ih =>
                  by_cases hca : c = a
                  · subst hca
                    have hu : ∃ y ∈ u, y ≠ a := by
                      obtain ⟨y, hy, hyne⟩ := hall
                      rcases List.mem_append.mp hy with hy | hy
                      · exact ⟨y, hy, hyne⟩
                      · simp only [List.mem_singleton] at hy; exact absurd hy hyne
                    have hune : u ≠ [] := by rintro rfl; simp at hu
                    obtain ⟨v, z, hv, hz, rfl⟩ := ih hune hu
                    refine ⟨v, z ++ [a], hv, ?_, by simp⟩
                    intro y hy
                    rcases List.mem_append.mp hy with hy | hy
                    · exact hz y hy
                    · exact List.mem_singleton.mp hy
                  · exact ⟨u ++ [c], [], (hmem_EndB _).mpr ⟨u, c, hca, rfl⟩,
                      by intro y hy; simp at hy, by simp⟩
              obtain ⟨v, z, hv, hz, rfl⟩ := hsplit
              by_cases hz0 : z = []
              · subst hz0; simp only [List.append_nil] at hm ⊢
                left; right
                exact ⟨hv, by change evalOpt fB (eraseLetter a v) = some m
                              rw [← h_erase v ((hmem_EndB v).mp hv)]; exact hm⟩
              · right
                have hzA : z ∈ Aplus := ⟨hz, fun h0 => hz0 ((_root_.Language.mem_one z).mp h0)⟩
                have hv_ne : evalOpt f v ≠ none := by
                  rw [ne_eq, evalOpt_eq_none_iff]
                  obtain ⟨u, b, _, rfl⟩ := (hmem_EndB v).mp hv
                  simp
                obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hv_ne
                rw [evalOpt_append, hs, hAplus_eval z hzA] at hm
                have hsm : s * x = m := Option.some.inj hm
                simp only [P3, Language.mem_iSup, Language.mem_mul]
                exact ⟨⟨s, hsm⟩, v, ⟨hv, by change evalOpt fB (eraseLetter a v) = some s
                                            rw [← h_erase v ((hmem_EndB v).mp hv)]; exact hs⟩,
                  z, hzA, rfl⟩
        change IsStarFree target; rw [← heq]; exact (hP1.add hP2).add hP3
      · -- Case 2: `x` is NOT a left identity, so `T = x * S` has strictly smaller cardinality!
        push Not at hlid
        obtain ⟨s₀, hs₀⟩ := hlid
        let T := { t : S // ∃ s : S, x * s = t }
        let : Semigroup T :=
          { mul := fun t₁ t₂ => ⟨t₁.1 * t₂.1, by
              obtain ⟨s₁, hs₁⟩ := t₁.2
              exact ⟨s₁ * t₂.1, by rw [← mul_assoc, hs₁]⟩⟩
            mul_assoc := fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1) }
        have hT_ap : IsAperiodicSemigroup T := by
          obtain ⟨k, hk⟩ := hAp
          refine ⟨k, fun t => Subtype.ext ?_⟩
          have hsp : ∀ n : ℕ, (spow t n).1 = spow t.1 n := by
            intro n; induction n with
            | zero => simp [spow_zero]
            | succ n ih => rw [spow_succ, spow_succ]; exact congrArg (· * t.1) ih
          rw [hsp, hsp, hk t.1]
        have hcardT : Fintype.card T < nS := by
          rw [← hcardS]
          have hnot_surj : ¬ Function.Surjective (fun s : S => x * s) := by
            intro hsurj
            have hinj : Function.Injective (fun s : S => x * s) :=
              Finite.injective_iff_surjective.mpr hsurj
            obtain ⟨k, hk⟩ := hAp
            have hiter : ∀ n : ℕ, ∀ s : S, (fun y => x * y)^[n + 1] s = spow x n * s := by
              intro n
              induction n with
              | zero => intro s; simp [spow_zero]
              | succ n ih =>
                intro s
                rw [Function.iterate_succ_apply', ih, spow_succ, ← spow_mul_comm, mul_assoc]
            have hEq : (fun y => x * y)^[k + 1] (x * s₀) = (fun y => x * y)^[k + 1] s₀ := by
              rw [hiter k (x * s₀), hiter k s₀, ← mul_assoc, ← spow_succ, hk x]
            exact hs₀ (hinj.iterate (k + 1) hEq)
          simp only [Function.Surjective, not_forall] at hnot_surj
          obtain ⟨y, hy⟩ := hnot_surj
          exact Fintype.card_subtype_lt (x := y) (by rintro ⟨s, hs⟩; exact hy ⟨s, hs⟩)
        obtain ⟨ω, hω⟩ := hAp
        have hspow_ge : ∀ (z : S) (k : ℕ), ω ≤ k → spow z k = spow z ω := by
          intro z k hk
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
          clear hk
          induction d with
          | zero => simp
          | succ d ih => rw [← Nat.add_assoc, spow_succ, ih, ← spow_succ, hω z]
        let C := Fin (ω + 1) × S
        let g : C → T := fun c => ⟨spow x c.1.val * c.2, by
          cases h0 : c.1.val with
          | zero => exact ⟨c.2, by simp [spow_zero]⟩
          | succ k =>
            refine ⟨spow x k * c.2, ?_⟩
            rw [← mul_assoc, spow_mul_comm, ← spow_succ]⟩
        let blkToC : ℕ × List B → Option C := fun p =>
          (evalOpt fB p.2).map fun s => (⟨min p.1 ω, by omega⟩, s)
        let Lblk : C → _root_.Language α := fun c =>
          (if c.1.val < ω then ({List.replicate (c.1.val + 1) a} : _root_.Language α)
            else ({List.replicate (ω + 1) a} : _root_.Language α) * Astar) * Lbs c.2
        have hLblk_sf : ∀ c : C, IsStarFree (Lblk c) := by
          intro c
          refine IsStarFree.mul ?_ (hBs_lift c.2)
          split_ifs
          · exact IsStarFree.singleton _
          · exact (IsStarFree.singleton _).mul hAstar
        have hmem_Lblk : ∀ (c : C) (w : List α), w ∈ Lblk c ↔
            ∃ k bs, bs ≠ [] ∧ w = List.replicate (k + 1) a ++ bs.map Subtype.val ∧
              min k ω = c.1.val ∧ evalOpt fB bs = some c.2 := by
          intro c w
          change w ∈ _ * _ ↔ _
          rw [Language.mem_mul]
          constructor
          · rintro ⟨p, hp, q, ⟨hq_ne, hq_ev⟩, rfl⟩
            have hq_bs : ∃ bs : List B, bs.map Subtype.val = q := by
              clear hp hq_ev
              induction q with
              | nil => exact ⟨[], rfl⟩
              | cons y ys ih =>
                obtain ⟨bs, hbs⟩ := ih fun z hz => hq_ne z (List.mem_cons_of_mem _ hz)
                exact ⟨⟨y, hq_ne y List.mem_cons_self⟩ :: bs, by simp [hbs]⟩
            obtain ⟨bs, rfl⟩ := hq_bs
            have hbs_ev : evalOpt fB bs = some c.2 := by
              rw [← evalOpt_map Subtype.val f bs]; exact hq_ev
            have hbs_ne : bs ≠ [] := by intro h0; subst h0; simp at hbs_ev
            split_ifs at hp with hlt
            · change p = List.replicate (c.1.val + 1) a at hp
              subst hp
              exact ⟨c.1.val, bs, hbs_ne, rfl, Nat.min_eq_left (le_of_lt hlt), hbs_ev⟩
            · rw [Language.mem_mul] at hp
              obtain ⟨p1, hp1, z, hz, rfl⟩ := hp
              change p1 = List.replicate (ω + 1) a at hp1
              subst hp1
              have hz_rep : z = List.replicate z.length a := List.eq_replicate_iff.mpr ⟨rfl, hz⟩
              refine ⟨ω + z.length, bs, hbs_ne, ?_, ?_, hbs_ev⟩
              · nth_rw 1 [hz_rep]
                rw [← List.replicate_add, show ω + 1 + z.length = ω + z.length + 1 by omega]
              · have hcω : c.1.val = ω := by omega
                rw [hcω, Nat.min_eq_right (Nat.le_add_right ω z.length)]
          · rintro ⟨k, bs, hbs_ne, rfl, hmin, hev⟩
            have hq_ne : ∀ y ∈ bs.map Subtype.val, y ≠ a := by
              intro y hy
              obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
              exact b.2
            have hq_ev : evalOpt f (bs.map Subtype.val) = some c.2 := by
              rw [evalOpt_map Subtype.val f bs]; exact hev
            refine ⟨List.replicate (k + 1) a, ?_, bs.map Subtype.val, ⟨hq_ne, hq_ev⟩, rfl⟩
            split_ifs with hlt
            · have hkc : k = c.1.val := by omega
              change List.replicate (k + 1) a = List.replicate (c.1.val + 1) a
              rw [hkc]
            · have hkω : ω ≤ k := by omega
              rw [Language.mem_mul]
              refine ⟨List.replicate (ω + 1) a, rfl, List.replicate (k - ω) a,
                fun y hy => List.eq_of_mem_replicate hy, ?_⟩
              rw [← List.replicate_add]
              congr 1; omega
        let decodeC : List α → Option (List C) := fun w =>
          (parseABlocks a w).bind fun blks => blks.mapM blkToC
        have hdecodeC_eq_some : ∀ (w : List α) (cs : List C),
            decodeC w = some cs ↔
              ∃ blks : List (ℕ × List B),
                (∀ p ∈ blks, p.2 ≠ []) ∧ renderABlocks a blks = w ∧
                blks.mapM blkToC = some cs := by
          intro w cs
          simp only [decodeC, Option.bind_eq_some_iff, parseABlocks_eq_some_iff]
          tauto
        let Zdom : _root_.Language α := { w : List α | (parseABlocks a w).isSome }
        have hZ_sf : IsStarFree Zdom := isStarFree_blockDomain a
        have hdecode_isSome : ∀ w : List α, (decodeC w).isSome ↔ (parseABlocks a w).isSome := by
          intro w
          simp only [decodeC, Option.isSome_iff_exists, Option.bind_eq_some_iff]
          constructor
          · rintro ⟨cs, blks, hblks, _⟩; exact ⟨blks, hblks⟩
          · rintro ⟨blks, hblks⟩
            obtain ⟨hne, _⟩ := (parseABlocks_eq_some_iff a w blks).mp hblks
            have hmap : ∀ l : List (ℕ × List B), (∀ p ∈ l, p.2 ≠ []) →
                ∃ cs, l.mapM blkToC = some cs := by
              intro l hl
              induction l with
              | nil => exact ⟨[], rfl⟩
              | cons p ps ih =>
                have hp : p.2 ≠ [] := hl p List.mem_cons_self
                have hne' : evalOpt fB p.2 ≠ none := by
                  rw [ne_eq, evalOpt_eq_none_iff]; exact hp
                obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne'
                obtain ⟨cs, hcs⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
                refine ⟨(⟨min p.1 ω, by omega⟩, s) :: cs, ?_⟩
                rw [mapM_option_cons_eq_some]
                exact ⟨_, cs, by simp [blkToC, hs], hcs, rfl⟩
            obtain ⟨cs, hcs⟩ := hmap blks hne
            exact ⟨cs, blks, hblks, hcs⟩
        have hdecode_sf : ∀ K : _root_.Language C, IsStarFree K →
            IsStarFree ({ w : List α | ∃ cs, decodeC w = some cs ∧ cs ∈ K } :
              _root_.Language α) := by
          intro K ⟨e, he⟩
          subst he
          induction e with
          | zero =>
            let L₀ : _root_.Language α :=
              { w : List α | ∃ cs, decodeC w = some cs ∧ cs ∈ (StarFreeExpression.zero).matches' }
            have heq : L₀ = 0 := by
              ext w
              change (∃ cs, decodeC w = some cs ∧ cs ∈ (0 : _root_.Language C)) ↔
                w ∈ (0 : _root_.Language α)
              simp
            change IsStarFree L₀; rw [heq]; exact IsStarFree.zero
          | char c =>
            let Lc : _root_.Language α :=
              { w : List α | ∃ cs, decodeC w = some cs ∧
                cs ∈ (StarFreeExpression.char c).matches' }
            have heq : Lblk c = Lc := by
              ext w
              change w ∈ Lblk c ↔ ∃ cs, decodeC w = some cs ∧ cs = [c]
              simp only [exists_eq_right, hdecodeC_eq_some, hmem_Lblk]
              constructor
              · rintro ⟨k, bs, hbs_ne, rfl, hmin, hev⟩
                refine ⟨[(k, bs)], by simpa, by simp [renderABlocks], ?_⟩
                rw [mapM_option_cons_eq_some]
                refine ⟨c, [], ?_, rfl, rfl⟩
                simp only [blkToC, hev, Option.map_some, Option.some.injEq]
                exact Prod.ext (Fin.ext hmin) rfl
              · rintro ⟨blks, hne, rfl, hmap⟩
                cases blks with
                | nil => simp at hmap
                | cons p ps =>
                  rw [mapM_option_cons_eq_some] at hmap
                  obtain ⟨c', rest, hc', hrest, hcons⟩ := hmap
                  simp only [List.cons.injEq] at hcons
                  obtain ⟨rfl, rfl⟩ := hcons
                  cases ps with
                  | cons q qs =>
                    rw [mapM_option_cons_eq_some] at hrest
                    obtain ⟨_, _, _, _, hbad⟩ := hrest
                    cases hbad
                  | nil =>
                    simp only [blkToC, Option.map_eq_some_iff] at hc'
                    obtain ⟨s, hs, rfl⟩ := hc'
                    exact ⟨p.1, p.2, hne p List.mem_cons_self, by simp [renderABlocks], rfl, hs⟩
            change IsStarFree Lc; rw [← heq]; exact hLblk_sf c
          | plus e₁ e₂ ih₁ ih₂ =>
            let L₁ : _root_.Language α := { w | ∃ cs, decodeC w = some cs ∧ cs ∈ e₁.matches' }
            let L₂ : _root_.Language α := { w | ∃ cs, decodeC w = some cs ∧ cs ∈ e₂.matches' }
            let L₁₂ : _root_.Language α :=
              { w | ∃ cs, decodeC w = some cs ∧ cs ∈ (e₁.plus e₂).matches' }
            have heq : L₁ + L₂ = L₁₂ := by
              ext w
              change (∃ cs, decodeC w = some cs ∧ cs ∈ e₁.matches') ∨
                (∃ cs, decodeC w = some cs ∧ cs ∈ e₂.matches') ↔
                ∃ cs, decodeC w = some cs ∧ (cs ∈ e₁.matches' ∨ cs ∈ e₂.matches')
              constructor
              · rintro (⟨cs, h, h1⟩ | ⟨cs, h, h2⟩)
                · exact ⟨cs, h, .inl h1⟩
                · exact ⟨cs, h, .inr h2⟩
              · rintro ⟨cs, h, h1 | h2⟩
                · exact .inl ⟨cs, h, h1⟩
                · exact .inr ⟨cs, h, h2⟩
            change IsStarFree L₁₂; rw [← heq]; exact ih₁.add ih₂
          | compl e ih =>
            let L₁ : _root_.Language α := { w | ∃ cs, decodeC w = some cs ∧ cs ∈ e.matches' }
            let Lc : _root_.Language α := { w | ∃ cs, decodeC w = some cs ∧ cs ∈ e.compl.matches' }
            have heq : Zdom ⊓ L₁ᶜ = Lc := by
              ext w
              change ((parseABlocks a w).isSome = true ∧
                ¬ ∃ cs, decodeC w = some cs ∧ cs ∈ e.matches') ↔
                ∃ cs, decodeC w = some cs ∧ cs ∉ e.matches'
              rw [← hdecode_isSome, Option.isSome_iff_exists]
              constructor
              · rintro ⟨⟨cs, hcs⟩, hnot⟩
                exact ⟨cs, hcs, fun hmem => hnot ⟨cs, hcs, hmem⟩⟩
              · rintro ⟨cs, hcs, hnot⟩
                refine ⟨⟨cs, hcs⟩, fun ⟨cs', hcs', hmem⟩ => ?_⟩
                rw [hcs, Option.some.injEq] at hcs'
                exact hnot (hcs' ▸ hmem)
            change IsStarFree Lc; rw [← heq]; exact hZ_sf.inf ih.compl
          | comp e₁ e₂ ih₁ ih₂ =>
            let L₁ : _root_.Language α := { w | ∃ cs, decodeC w = some cs ∧ cs ∈ e₁.matches' }
            let L₂ : _root_.Language α := { w | ∃ cs, decodeC w = some cs ∧ cs ∈ e₂.matches' }
            let L₁₂ : _root_.Language α :=
              { w | ∃ cs, decodeC w = some cs ∧ cs ∈ (e₁.comp e₂).matches' }
            have heq : L₁ * L₂ = L₁₂ := by
              ext w
              rw [Language.mem_mul]
              change (∃ u, (∃ cs₁, decodeC u = some cs₁ ∧ cs₁ ∈ e₁.matches') ∧
                  ∃ v, (∃ cs₂, decodeC v = some cs₂ ∧ cs₂ ∈ e₂.matches') ∧ u ++ v = w) ↔
                ∃ cs, decodeC w = some cs ∧ cs ∈ e₁.matches' * e₂.matches'
              constructor
              · rintro ⟨u, ⟨cs₁, h₁, he₁⟩, v, ⟨cs₂, h₂, he₂⟩, rfl⟩
                obtain ⟨blks₁, hne₁, rfl, hmap₁⟩ := (hdecodeC_eq_some u cs₁).mp h₁
                obtain ⟨blks₂, hne₂, rfl, hmap₂⟩ := (hdecodeC_eq_some v cs₂).mp h₂
                refine ⟨cs₁ ++ cs₂, (hdecodeC_eq_some _ _).mpr ⟨blks₁ ++ blks₂, ?_,
                  renderABlocks_append a blks₁ blks₂, ?_⟩,
                  Language.mem_mul.mpr ⟨cs₁, he₁, cs₂, he₂, rfl⟩⟩
                · intro p hp
                  rcases List.mem_append.mp hp with hp | hp
                  · exact hne₁ p hp
                  · exact hne₂ p hp
                · rw [List.mapM_append, hmap₁, hmap₂]; rfl
              · rintro ⟨cs, hcs, hmul⟩
                obtain ⟨cs₁, he₁, cs₂, he₂, rfl⟩ := Language.mem_mul.mp hmul
                obtain ⟨blks, hne, rfl, hmap⟩ := (hdecodeC_eq_some w (cs₁ ++ cs₂)).mp hcs
                have hsplit : ∀ (blks : List (ℕ × List B)) (cs₁ cs₂ : List C),
                    blks.mapM blkToC = some (cs₁ ++ cs₂) →
                    ∃ b₁ b₂, blks = b₁ ++ b₂ ∧
                      b₁.mapM blkToC = some cs₁ ∧ b₂.mapM blkToC = some cs₂ := by
                  intro blks
                  induction blks with
                  | nil =>
                    intro cs₁ cs₂ h
                    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
                    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
                    exact ⟨[], [], rfl, rfl, rfl⟩
                  | cons p ps ih =>
                    intro cs₁ cs₂ h
                    cases cs₁ with
                    | nil =>
                      exact ⟨[], p :: ps, rfl, rfl, by simpa using h⟩
                    | cons c₁ cs₁' =>
                      rw [mapM_option_cons_eq_some] at h
                      obtain ⟨c', rest, hc', hrest, hcons⟩ := h
                      simp only [List.cons_append, List.cons.injEq] at hcons
                      obtain ⟨rfl, rfl⟩ := hcons
                      obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := ih cs₁' cs₂ hrest
                      refine ⟨p :: b₁, b₂, rfl, ?_, hb₂⟩
                      rw [mapM_option_cons_eq_some]
                      exact ⟨c₁, cs₁', hc', hb₁, rfl⟩
                obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := hsplit blks cs₁ cs₂ hmap
                refine ⟨renderABlocks a b₁, ⟨cs₁, (hdecodeC_eq_some _ _).mpr ⟨b₁,
                  fun p hp => hne p (List.mem_append_left _ hp), rfl, hb₁⟩, he₁⟩,
                  renderABlocks a b₂, ⟨cs₂, (hdecodeC_eq_some _ _).mpr ⟨b₂,
                  fun p hp => hne p (List.mem_append_right _ hp), rfl, hb₂⟩, he₂⟩,
                  (renderABlocks_append a b₁ b₂).symm⟩
            change IsStarFree L₁₂; rw [← heq]; exact ih₁.mul ih₂
        have heval_decode : ∀ (w : List α) (cs : List C), decodeC w = some cs →
            evalOpt f w = (evalOpt g cs).map Subtype.val := by
          intro w cs h
          obtain ⟨blks, hne, rfl, hmap⟩ := (hdecodeC_eq_some w cs).mp h
          clear h
          induction blks generalizing cs with
          | nil =>
            simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
            subst hmap; simp [renderABlocks]
          | cons p ps ih =>
            rw [mapM_option_cons_eq_some] at hmap
            obtain ⟨c, rest, hc, hrest, rfl⟩ := hmap
            simp only [blkToC, Option.map_eq_some_iff] at hc
            obtain ⟨s, hs, rfl⟩ := hc
            have hhead : evalOpt f (List.replicate (p.1 + 1) a ++ p.2.map Subtype.val) =
                some (g (⟨min p.1 ω, by omega⟩, s)).1 := by
              have hp2 : evalOpt f (p.2.map Subtype.val) = some s := by
                rw [evalOpt_map Subtype.val f p.2]; exact hs
              rw [evalOpt_append, evalOpt_replicate, hp2]
              dsimp only [g]
              congr 2
              by_cases hlt : p.1 < ω
              · rw [Nat.min_eq_left (le_of_lt hlt)]
              · rw [Nat.min_eq_right (not_lt.mp hlt), hspow_ge x p.1 (not_lt.mp hlt)]
            rw [renderABlocks_cons, evalOpt_append, hhead,
              ih rest (fun q hq => hne q (List.mem_cons_of_mem _ hq)) hrest, evalOpt_cons]
            cases evalOpt g rest with
            | none => rfl
            | some t => rfl
        have hZt_sf : ∀ t : T,
            IsStarFree ({ w : List α | ∃ cs, decodeC w = some cs ∧ evalOpt g cs = some t } :
              _root_.Language α) := fun t =>
          hdecode_sf _ (ihS (Fintype.card T) hcardT (Fintype.card C) T inferInstance
            inferInstance rfl hT_ap C inferInstance rfl g t)
        let Lu : Option S → _root_.Language α
          | none => 1
          | some s => Lbs s
        have hLu_sf : ∀ o : Option S, IsStarFree (Lu o) := by
          rintro (_ | s); exacts [IsStarFree.one, hBs_lift s]
        let Lz : Option T → _root_.Language α
          | none => 1
          | some t => { w : List α | ∃ cs, decodeC w = some cs ∧ evalOpt g cs = some t }
        have hLz_sf : ∀ o : Option T, IsStarFree (Lz o) := by
          rintro (_ | t); exacts [IsStarFree.one, hZt_sf t]
        let Lk : Option (Fin (ω + 1)) → _root_.Language α
          | none => 1
          | some i =>
            if i.val < ω then ({List.replicate (i.val + 1) a} : _root_.Language α)
            else ({List.replicate (ω + 1) a} : _root_.Language α) * Astar
        have hLk_sf : ∀ o : Option (Fin (ω + 1)), IsStarFree (Lk o) := by
          rintro (_ | i)
          · exact IsStarFree.one
          · dsimp only [Lk]
            split_ifs
            · exact IsStarFree.singleton _
            · exact (IsStarFree.singleton _).mul hAstar
        let optMul : Option S → Option S → Option S
          | none, y => y
          | x, none => x
          | some x, some y => some (x * y)
        let evalTriple (o₁ : Option S) (o₂ : Option T) (o₃ : Option (Fin (ω + 1))) : Option S :=
          optMul (optMul o₁ (o₂.map Subtype.val)) (o₃.map fun i => spow x i.val)
        let Triples :=
          { p : Option S × Option T × Option (Fin (ω + 1)) //
            evalTriple p.1 p.2.1 p.2.2 = some m }
        let U : _root_.Language α := ⨆ p : Triples, Lu p.1.1 * Lz p.1.2.1 * Lk p.1.2.2
        have hU_sf : IsStarFree U :=
          IsStarFree.iSup fun p => ((hLu_sf p.1.1).mul (hLz_sf p.1.2.1)).mul (hLk_sf p.1.2.2)
        have hLu_ev : ∀ (o : Option S) (w : List α), w ∈ Lu o → evalOpt f w = o := by
          rintro (_ | s) w hw
          · rw [(_root_.Language.mem_one w).mp hw]; simp
          · exact hw.2
        have hLz_ev : ∀ (o : Option T) (w : List α), w ∈ Lz o →
            evalOpt f w = o.map Subtype.val := by
          rintro (_ | t) w hw
          · rw [(_root_.Language.mem_one w).mp hw]; simp
          · obtain ⟨cs, hcs, hev⟩ := hw
            rw [heval_decode w cs hcs, hev]
        have hLk_ev : ∀ (o : Option (Fin (ω + 1))) (w : List α), w ∈ Lk o →
            evalOpt f w = o.map fun i => spow x i.val := by
          rintro (_ | i) w hw
          · rw [(_root_.Language.mem_one w).mp hw]; simp
          · dsimp only [Lk] at hw
            split_ifs at hw with hlt
            · change w = List.replicate (i.val + 1) a at hw
              rw [hw, evalOpt_replicate]; rfl
            · obtain ⟨p1, hp1, z, hz, rfl⟩ := Language.mem_mul.mp hw
              change p1 = List.replicate (ω + 1) a at hp1
              subst hp1
              have hz_rep : z = List.replicate z.length a := List.eq_replicate_iff.mpr ⟨rfl, hz⟩
              rw [hz_rep, ← List.replicate_add,
                show ω + 1 + z.length = (ω + z.length) + 1 by omega, evalOpt_replicate,
                hspow_ge x (ω + z.length) (Nat.le_add_right ω z.length)]
              have hiω : i.val = ω := by omega
              simp [hiω]
        let target : _root_.Language α := { w : List α | evalOpt f w = some m }
        have heq : U = target := by
          ext w
          change w ∈ U ↔ evalOpt f w = some m
          simp only [U, Language.mem_iSup, Language.mem_mul]
          constructor
          · rintro ⟨⟨⟨o₁, o₂, o₃⟩, htr⟩, _, ⟨u, hu, z, hz, rfl⟩, v, hv, rfl⟩
            rw [evalOpt_append, evalOpt_append, hLu_ev o₁ u hu, hLz_ev o₂ z hz, hLk_ev o₃ v hv]
            exact htr
          · intro hm
            have hsplit : ∃ u z v : List α,
                (∀ y ∈ u, y ≠ a) ∧ (parseABlocks a z).isSome ∧ (∀ y ∈ v, y = a) ∧
                w = u ++ z ++ v := by
              have hsplit_head : ∀ l : List α, ∃ u r : List α,
                  (∀ y ∈ u, y ≠ a) ∧ (r = [] ∨ ∃ t, r = a :: t) ∧ l = u ++ r := by
                intro l
                induction l with
                | nil => exact ⟨[], [], by simp, .inl rfl, rfl⟩
                | cons y ys ih =>
                  by_cases hya : y = a
                  · subst hya; exact ⟨[], a :: ys, by simp, .inr ⟨ys, rfl⟩, rfl⟩
                  · obtain ⟨u, r, hu, hr, rfl⟩ := ih
                    refine ⟨y :: u, r, ?_, hr, rfl⟩
                    intro z hz
                    rcases List.mem_cons.mp hz with rfl | hz
                    · exact hya
                    · exact hu z hz
              obtain ⟨u, r, hu_ne, hr_hd, hur⟩ := hsplit_head w
              have hsplit_r : ∀ l : List α,
                  ∃ z v : List α, (∀ y ∈ v, y = a) ∧
                    (z = [] ∨ ∃ p b, b ≠ a ∧ z = p ++ [b]) ∧ l = z ++ v := by
                intro l
                induction l using List.reverseRecOn with
                | nil => exact ⟨[], [], by simp, .inl rfl, rfl⟩
                | append_singleton xs c ih =>
                  by_cases hca : c = a
                  · subst hca
                    obtain ⟨z, v, hv, hz, rfl⟩ := ih
                    refine ⟨z, v ++ [a], ?_, hz, by simp⟩
                    intro y hy
                    rcases List.mem_append.mp hy with hy | hy
                    · exact hv y hy
                    · exact List.mem_singleton.mp hy
                  · exact ⟨xs ++ [c], [], by simp, .inr ⟨xs, c, hca, rfl⟩, by simp⟩
              obtain ⟨z, v, hv, hz_end, hrzv⟩ := hsplit_r r
              refine ⟨u, z, v, hu_ne, ?_, hv, by rw [hur, hrzv, List.append_assoc]⟩
              rw [parseABlocks_isSome_iff]
              rcases hz_end with rfl | ⟨p, b, hb, rfl⟩
              · exact .inl rfl
              · right
                refine ⟨?_, ⟨p, b, hb, rfl⟩⟩
                rcases hr_hd with rfl | ⟨t, hrt⟩
                · simp at hrzv
                · cases p with
                  | nil =>
                    simp only [List.nil_append, List.cons_append] at hrzv
                    rw [hrt] at hrzv; cases hrzv
                    exact absurd rfl hb
                  | cons y ys =>
                    simp only [List.cons_append] at hrzv
                    rw [hrt] at hrzv; cases hrzv
                    exact ⟨ys ++ [b], rfl⟩
            obtain ⟨u, z, v, hu_ne, hz_ok, hv_eq, rfl⟩ := hsplit
            let o₁ : Option S := evalOpt f u
            have hu_mem : u ∈ Lu o₁ := by
              cases hu0 : evalOpt f u with
              | none =>
                have hnil := (evalOpt_eq_none_iff f).mp hu0
                simp [o₁, hu0, Lu, hnil, Language.mem_one]
              | some s =>
                simp only [o₁, hu0, Lu, Lbs]
                exact ⟨hu_ne, hu0⟩
            obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp ((hdecode_isSome z).mpr hz_ok)
            let o₂ : Option T := evalOpt g cs
            have hz_mem : z ∈ Lz o₂ := by
              cases hcs0 : evalOpt g cs with
              | none =>
                have hcs_nil : cs = [] := (evalOpt_eq_none_iff g).mp hcs0
                subst hcs_nil
                obtain ⟨blks, _, rfl, hmap⟩ := (hdecodeC_eq_some z []).mp hcs
                cases blks with
                | nil => simp [o₂, hcs0, Lz, renderABlocks, Language.mem_one]
                | cons p ps =>
                  rw [mapM_option_cons_eq_some] at hmap
                  obtain ⟨_, _, _, _, hbad⟩ := hmap
                  cases hbad
              | some t =>
                simp only [o₂, hcs0, Lz]
                exact ⟨cs, hcs, hcs0⟩
            let o₃ : Option (Fin (ω + 1)) :=
              if h : v = [] then none else some ⟨min (v.length - 1) ω, by omega⟩
            have hv_mem : v ∈ Lk o₃ := by
              by_cases hv0 : v = []
              · simp [o₃, hv0, Lk, Language.mem_one]
              · simp only [o₃, hv0, ↓reduceDIte, Lk]
                have hv_rep : v = List.replicate v.length a :=
                  List.eq_replicate_iff.mpr ⟨rfl, hv_eq⟩
                have hv_pos : 1 ≤ v.length := List.length_pos_of_ne_nil hv0
                split_ifs with hlt
                · have hmin : min (v.length - 1) ω + 1 = v.length := by omega
                  change v = List.replicate (min (v.length - 1) ω + 1) a
                  rw [hmin]; exact hv_rep
                · have hlen : ω + 1 + (v.length - (ω + 1)) = v.length := by omega
                  rw [Language.mem_mul]
                  refine ⟨List.replicate (ω + 1) a, rfl, List.replicate (v.length - (ω + 1)) a,
                    fun y hy => List.eq_of_mem_replicate hy, ?_⟩
                  rw [← List.replicate_add, hlen, ← hv_rep]
            have htr : evalTriple o₁ o₂ o₃ = some m := by
              have h1 := hLu_ev o₁ u hu_mem
              have h2 := hLz_ev o₂ z hz_mem
              have h3 := hLk_ev o₃ v hv_mem
              rw [evalOpt_append, evalOpt_append, h1, h2, h3] at hm
              exact hm
            exact ⟨⟨(o₁, o₂, o₃), htr⟩, u ++ z, ⟨u, hu_mem, z, hz_mem, rfl⟩, v, hv_mem, rfl⟩
        change IsStarFree target; rw [← heq]; exact hU_sf

/-- **Schützenberger's Theorem (Semigroup Form)**: Every language recognized by a finite aperiodic
semigroup over a finite alphabet is star-free. -/
theorem aperiodic_semigroup_evalOpt_isStarFree {α S : Type*} [Finite α] [Semigroup S] [Finite S]
    (hAp : IsAperiodicSemigroup S) (f : α → S) (m : S) :
    IsStarFree ({ w : List α | evalOpt f w = some m } : _root_.Language α) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype S := Fintype.ofFinite S
  let eA : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let : Semigroup (Fin (Fintype.card S)) :=
    { mul := fun x y => eS (eS.symm x * eS.symm y)
      mul_assoc := fun a b c => by
        change eS (eS.symm (eS (eS.symm a * eS.symm b)) * eS.symm c) =
          eS (eS.symm a * eS.symm (eS (eS.symm b * eS.symm c)))
        simp [mul_assoc] }
  have hspow_tr : ∀ (x : Fin (Fintype.card S)) (n : ℕ),
      spow x n = eS (spow (eS.symm x) n) := by
    intro x n
    induction n with
    | zero => simp [spow_zero]
    | succ n ih =>
      rw [spow_succ, ih, spow_succ]
      change eS (eS.symm (eS (spow (eS.symm x) n)) * eS.symm x) = _
      simp
  have hApFin : IsAperiodicSemigroup (Fin (Fintype.card S)) := by
    obtain ⟨n, hn⟩ := hAp
    exact ⟨n, fun x => by rw [hspow_tr, hspow_tr, hn (eS.symm x)]⟩
  let fFin : Fin (Fintype.card α) → Fin (Fintype.card S) := fun i => eS (f (eA.symm i))
  have hsf := aperiodic_semigroup_evalOpt_isStarFree_type0
    (Fintype.card S) (Fintype.card α) (Fin (Fintype.card S)) inferInstance inferInstance
    (Fintype.card_fin _) hApFin (Fin (Fintype.card α)) inferInstance (Fintype.card_fin _)
    fFin (eS m)
  have htr : ∀ w : List α, evalOpt fFin (w.map eA) = (evalOpt f w).map eS := by
    intro w
    induction w with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, evalOpt_cons, ih, fFin, Equiv.symm_apply_apply]
      cases evalOpt f t with
      | none => rfl
      | some s =>
        simp only [Option.map_some, Option.some.injEq]
        change eS (eS.symm (eS (f a)) * eS.symm (eS s)) = eS (f a * s)
        simp
  let Lfin : _root_.Language (Fin (Fintype.card α)) := { u | evalOpt fFin u = some (eS m) }
  let L₁ : _root_.Language α := { w : List α | w.map eA ∈ Lfin }
  let L₂ : _root_.Language α := { w : List α | evalOpt f w = some m }
  have heq : L₁ = L₂ := by
    ext w
    change evalOpt fFin (w.map eA) = some (eS m) ↔ evalOpt f w = some m
    rw [htr]
    cases evalOpt f w with
    | none => simp
    | some s => simp
  change IsStarFree L₂; rw [← heq]; exact isStarFree_comap_equiv eA hsf

/-- **Schützenberger's Theorem (Monoid Form)**: Every language recognized by a homomorphism into a
finite aperiodic monoid is star-free. -/
theorem aperiodic_preimage_isStarFree {α M : Type*} [Finite α] [Monoid M] [Finite M]
    (hAp : IsAperiodicMonoid M) (h : FreeMonoid α →* M) (F : Set M) :
    IsStarFree ({ w : List α | h (FreeMonoid.ofList w) ∈ F } : _root_.Language α) := by
  classical
  have hApS : IsAperiodicSemigroup M := (isAperiodicMonoid_iff_semigroup M).mp hAp
  let f : α → M := fun a => h (FreeMonoid.of a)
  have hsingle : ∀ m : M,
      IsStarFree ({ w : List α | h (FreeMonoid.ofList w) = m } : _root_.Language α) := by
    intro m
    have hne := aperiodic_semigroup_evalOpt_isStarFree hApS f m
    by_cases hm1 : m = 1
    · subst hm1
      let Lne : _root_.Language α := { w : List α | evalOpt f w = some 1 }
      let Ltot : _root_.Language α := { w : List α | h (FreeMonoid.ofList w) = 1 }
      have heq : (1 : _root_.Language α) + Lne = Ltot := by
        ext w
        change (w = [] ∨ evalOpt f w = some 1) ↔ h (FreeMonoid.ofList w) = 1
        rw [evalOpt_of_monoidHom]
        cases hw : evalOpt f w with
        | none => simp [(evalOpt_eq_none_iff f).mp hw]
        | some s =>
          have hne' : w ≠ [] := by intro h0; subst h0; simp at hw
          simp [hne']
      change IsStarFree Ltot; rw [← heq]; exact IsStarFree.one.add hne
    · let Lne : _root_.Language α := { w : List α | evalOpt f w = some m }
      let Ltot : _root_.Language α := { w : List α | h (FreeMonoid.ofList w) = m }
      have heq : Lne = Ltot := by
        ext w
        change evalOpt f w = some m ↔ h (FreeMonoid.ofList w) = m
        rw [evalOpt_of_monoidHom]
        cases hw : evalOpt f w with
        | none => simp [Ne.symm hm1]
        | some s => simp
      change IsStarFree Ltot; rw [← heq]; exact hne
  let Ltot : _root_.Language α := { w : List α | h (FreeMonoid.ofList w) ∈ F }
  have heq : (⨆ m : { m : M // m ∈ F },
      ({ w : List α | h (FreeMonoid.ofList w) = m.1 } : _root_.Language α)) = Ltot := by
    ext w
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion]
    exact ⟨fun ⟨⟨m, hm⟩, hw⟩ => by change h (FreeMonoid.ofList w) ∈ F; rw [hw]; exact hm,
      fun hw => ⟨⟨_, hw⟩, rfl⟩⟩
  change IsStarFree Ltot; rw [← heq]; exact IsStarFree.iSup fun m => hsingle m.1

end CslibFrontier.Computability.Languages
