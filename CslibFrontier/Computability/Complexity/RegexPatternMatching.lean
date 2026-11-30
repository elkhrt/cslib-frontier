/-
Copyright (c) 2026 Cslib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cslib Contributors
-/

module

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrainedReduction
public import Mathlib.Computability.RegularExpressions
import Mathlib.Tactic

/-!
# Regular Expression Pattern Matching and Orthogonal Vectors Hardness

This module formalizes the Regular Expression Pattern Matching problem over Mathlib's
`RegularExpression` type and proves its conditional quadratic lower bound under the
Orthogonal Vectors Conjecture.

## Main definitions

* `CslibFrontier.Complexity.regexSize`: syntax-tree size of a `RegularExpression`.
* `CslibFrontier.Complexity.IsStarFree`: predicate for Kleene-star-free regular expressions.
* `CslibFrontier.Complexity.RegexPatternMatch`: whether a text contains a contiguous
  substring matching a regular expression.
* `CslibFrontier.Complexity.RegexSym`, `coordRegex`, `vecRegex`, `setRegex`, `encodeVec`,
  `encodeText`, `ovToRegex`: the linear-size reduction from Orthogonal Vectors to
  star-free Regular Expression Pattern Matching over a three-symbol alphabet.

## Main results

* `CslibFrontier.Complexity.isInfix_append_singleton_append`: separator-splitting lemma
  for contiguous substrings (`List.IsInfix`).
* `CslibFrontier.Complexity.vecRegex_matches_iff` and
  `CslibFrontier.Complexity.setRegex_matches_iff`: exact language characterizations of
  vector and set regular expressions in terms of Boolean vector orthogonality.
* `CslibFrontier.Complexity.ovToRegex_correct`: `OV inst ↔ RegexPatternMatch (ovToRegex inst)`.
* `CslibFrontier.Complexity.isStarFree_ovToRegex`: the reduced regular expression is star-free.
* `CslibFrontier.Complexity.ovToRegex_size_bound` and
  `CslibFrontier.Complexity.ovToRegex_rpow_bound`: linear `O(N · D)` size bound and
  sub-quadratic exponent bound.
* `CslibFrontier.Complexity.regexPatternMatch_lower_bound`: under the Orthogonal Vectors
  Conjecture, Regular Expression Pattern Matching has no `O((m + n) ^ (2 - ε))`-time
  algorithm for any `ε > 0`.
-/

@[expose] public section

namespace CslibFrontier.Complexity

/-! ### Regular Expression Size, Star-Freeness, and Pattern Matching -/

/-- Syntax-tree size of a regular expression (number of constructors / operations). -/
def regexSize {α : Type*} : RegularExpression α → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char _ => 1
  | .plus r₁ r₂ => regexSize r₁ + regexSize r₂ + 1
  | .comp r₁ r₂ => regexSize r₁ + regexSize r₂ + 1
  | .star r => regexSize r + 1

/-- Every regular expression has size at least `1`. -/
theorem one_le_regexSize {α : Type*} (r : RegularExpression α) : 1 ≤ regexSize r := by
  cases r <;> simp [regexSize]

/-- A regular expression is star-free if it uses no Kleene star (`RegularExpression.star`). -/
def IsStarFree {α : Type*} : RegularExpression α → Prop
  | .zero => True
  | .epsilon => True
  | .char _ => True
  | .plus r₁ r₂ => IsStarFree r₁ ∧ IsStarFree r₂
  | .comp r₁ r₂ => IsStarFree r₁ ∧ IsStarFree r₂
  | .star _ => False

/-- **Regular Expression Pattern Matching**: given `(r, text)`, decide whether some
contiguous substring (`List.IsInfix`) of `text` belongs to the language `r.matches'`. -/
def RegexPatternMatch {α : Type*} (inst : RegularExpression α × List α) : Prop :=
  ∃ sub : List α, sub <:+: inst.2 ∧ sub ∈ inst.1.matches'

/-- Unfolded characterization of `RegexPatternMatch` via prefix/suffix decomposition. -/
theorem regexPatternMatch_iff {α : Type*} (r : RegularExpression α) (text : List α) :
    RegexPatternMatch (r, text) ↔
      ∃ u sub v : List α, u ++ sub ++ v = text ∧ sub ∈ r.matches' := by
  simp only [RegexPatternMatch, List.IsInfix]
  constructor
  · rintro ⟨sub, ⟨u, v, huv⟩, hmatch⟩
    exact ⟨u, sub, v, huv, hmatch⟩
  · rintro ⟨u, sub, v, huv, hmatch⟩
    exact ⟨sub, ⟨u, v, huv⟩, hmatch⟩

/-- No text matches the empty regular expression `0`. -/
theorem regexPatternMatch_zero {α : Type*} (text : List α) :
    ¬ RegexPatternMatch ((0 : RegularExpression α), text) := by
  rintro ⟨sub, -, hmatch⟩
  exact hmatch

/-- Every text matches the empty-string regular expression `1`. -/
theorem regexPatternMatch_epsilon {α : Type*} (text : List α) :
    RegexPatternMatch ((1 : RegularExpression α), text) :=
  ⟨[], List.nil_infix, rfl⟩

/-- Pattern matching a single character `.char c` is equivalent to membership `c ∈ text`. -/
theorem regexPatternMatch_char {α : Type*} (c : α) (text : List α) :
    RegexPatternMatch (.char c, text) ↔ c ∈ text := by
  constructor
  · rintro ⟨sub, ⟨u, v, huv⟩, hmatch⟩
    have hsub : sub = [c] := hmatch
    subst hsub
    dsimp only at huv
    rw [← huv]
    simp
  · intro hc
    obtain ⟨u, v, huv⟩ := List.append_of_mem hc
    exact ⟨[c], ⟨u, v, by simpa [List.append_assoc] using huv.symm⟩, rfl⟩

/-- Pattern matching distributes over alternation `+`. -/
theorem regexPatternMatch_add {α : Type*} (r₁ r₂ : RegularExpression α) (text : List α) :
    RegexPatternMatch (r₁ + r₂, text) ↔
      RegexPatternMatch (r₁, text) ∨ RegexPatternMatch (r₂, text) := by
  simp only [RegexPatternMatch, RegularExpression.matches'_add, Language.mem_add]
  constructor
  · rintro ⟨sub, hsub, h₁ | h₂⟩
    · exact Or.inl ⟨sub, hsub, h₁⟩
    · exact Or.inr ⟨sub, hsub, h₂⟩
  · rintro (⟨sub, hsub, h₁⟩ | ⟨sub, hsub, h₂⟩)
    · exact ⟨sub, hsub, Or.inl h₁⟩
    · exact ⟨sub, hsub, Or.inr h₂⟩

/-- A full-string match implies a pattern match. -/
theorem RegexPatternMatch.of_mem {α : Type*} {r : RegularExpression α} {text : List α}
    (h : text ∈ r.matches') : RegexPatternMatch (r, text) :=
  ⟨text, List.infix_rfl, h⟩

/-- Pattern matching is monotone with respect to contiguous substrings (`List.IsInfix`). -/
theorem RegexPatternMatch.mono_infix {α : Type*} {r : RegularExpression α}
    {sub text : List α} (hsub : sub <:+: text) (hm : RegexPatternMatch (r, sub)) :
    RegexPatternMatch (r, text) := by
  obtain ⟨w, hw, hmatch⟩ := hm
  exact ⟨w, hw.trans hsub, hmatch⟩

/-- **Separator-splitting lemma for `List.IsInfix`**: if a contiguous substring `sub` of
`L₁ ++ [x] ++ L₂` does not contain the separator `x`, then `sub` lies wholly inside `L₁` or
wholly inside `L₂`. -/
theorem isInfix_append_singleton_append {α : Type*} {sub L₁ L₂ : List α} {x : α}
    (hsub : sub <:+: L₁ ++ [x] ++ L₂) (hx : x ∉ sub) :
    sub <:+: L₁ ∨ sub <:+: L₂ := by
  rcases hsub with ⟨u, v, huv⟩
  simp only [List.append_assoc] at huv
  rcases List.append_eq_append_iff.mp huv with ⟨s, rfl, hs⟩ | ⟨s, rfl, hs⟩
  · rcases List.append_eq_append_iff.mp hs with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
    · left
      exact ⟨u, t, by simp [List.append_assoc]⟩
    · cases t with
      | nil =>
        left
        exact ⟨u, [], by simp⟩
      | cons a t' =>
        simp only [List.cons_append, List.cons.injEq] at ht
        rcases ht with ⟨rfl, _⟩
        exact absurd (by simp) hx
  · cases s with
    | nil =>
      cases sub with
      | nil =>
        left
        exact ⟨[], L₁, by simp⟩
      | cons a sub' =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs
        rcases hs with ⟨rfl, _⟩
        exact absurd (by simp) hx
    | cons a s' =>
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨_, rfl⟩
      right
      exact ⟨s', v, by simp [List.append_assoc]⟩

/-! ### Reduction from Orthogonal Vectors to Regular Expression Pattern Matching -/

/-- Three-symbol alphabet `{0, 1, #}` for encoding Orthogonal Vectors instances. -/
inductive RegexSym where
  /-- Binary symbol `0`. -/
  | zero
  /-- Binary symbol `1`. -/
  | one
  /-- Vector delimiter symbol `#`. -/
  | sep
  deriving DecidableEq, Repr

/-- Coordinate-level regular expression: `CR(true) := 0`, `CR(false) := 0 + 1`. -/
def coordRegex (x : Bool) : RegularExpression RegexSym :=
  if x then .char .zero else .char .zero + .char .one

/-- Vector-level regular expression: concatenation of coordinate expressions. -/
def vecRegex : List Bool → RegularExpression RegexSym
  | [] => .char .sep
  | [x] => coordRegex x
  | x :: xs => coordRegex x * vecRegex xs

/-- Set-level regular expression: alternation of vector expressions. -/
def setRegex : List (List Bool) → RegularExpression RegexSym
  | [] => .char .sep
  | [b] => vecRegex b
  | b :: bs => vecRegex b + setRegex bs

/-- Encode a Boolean vector as a string over `{0, 1}`. -/
def encodeVec (a : List Bool) : List RegexSym :=
  a.map (fun b => if b then .one else .zero)

/-- Encode a list of Boolean vectors as `a₁ # a₂ # ... # a_N`. -/
def encodeText : List (List Bool) → List RegexSym
  | [] => []
  | [a] => encodeVec a
  | a :: as => encodeVec a ++ [.sep] ++ encodeText as

/-- Linear-size reduction from Orthogonal Vectors to Regular Expression Pattern Matching. -/
def ovToRegex (inst : OVInstance) : RegularExpression RegexSym × List RegexSym :=
  if inst.left.isEmpty || inst.right.isEmpty then
    (.char .zero, [.sep])
  else if inst.dim = 0 then
    (.char .zero, [.zero])
  else
    (setRegex inst.right, encodeText inst.left)

/-- `coordRegex x` is star-free. -/
theorem isStarFree_coordRegex (x : Bool) : IsStarFree (coordRegex x) := by
  cases x <;> simp [coordRegex, IsStarFree]

/-- `vecRegex b` is star-free. -/
theorem isStarFree_vecRegex (b : List Bool) : IsStarFree (vecRegex b) := by
  induction b with
  | nil => simp [vecRegex, IsStarFree]
  | cons x xs ih =>
    cases xs with
    | nil => exact isStarFree_coordRegex x
    | cons y ys => exact ⟨isStarFree_coordRegex x, ih⟩

/-- `setRegex B` is star-free. -/
theorem isStarFree_setRegex (B : List (List Bool)) : IsStarFree (setRegex B) := by
  induction B with
  | nil => simp [setRegex, IsStarFree]
  | cons b bs ih =>
    cases bs with
    | nil => exact isStarFree_vecRegex b
    | cons b' bs' => exact ⟨isStarFree_vecRegex b, ih⟩

/-- The regular expression produced by `ovToRegex` is always star-free. -/
theorem isStarFree_ovToRegex (inst : OVInstance) : IsStarFree (ovToRegex inst).1 := by
  unfold ovToRegex
  split_ifs
  · trivial
  · trivial
  · exact isStarFree_setRegex inst.right

/-- Exact language characterization of `coordRegex`: it matches `[y]` iff `!(x && y)`. -/
theorem coordRegex_matches_iff (x : Bool) (s : List RegexSym) :
    s ∈ (coordRegex x).matches' ↔
      ∃ y : Bool, s = [if y then .one else .zero] ∧ !(x && y) = true := by
  cases x
  · simp only [coordRegex, Bool.false_eq_true, ↓reduceIte, RegularExpression.matches'_add,
      RegularExpression.matches'_char, Language.mem_add]
    constructor
    · rintro (h | h)
      · have hs : s = [.zero] := h
        exact ⟨false, hs, rfl⟩
      · have hs : s = [.one] := h
        exact ⟨true, hs, rfl⟩
    · rintro ⟨y, rfl, -⟩
      cases y
      · exact Or.inl rfl
      · exact Or.inr rfl
  · simp only [coordRegex, ↓reduceIte, RegularExpression.matches'_char]
    constructor
    · intro h
      have hs : s = [.zero] := h
      exact ⟨false, hs, rfl⟩
    · rintro ⟨y, rfl, hy⟩
      cases y
      · rfl
      · simp at hy

/-- Exact language characterization of `vecRegex`: for nonempty `b`, `vecRegex b` matches `s`
iff `s = encodeVec a` for some Boolean vector `a` of the same length orthogonal to `b`. -/
theorem vecRegex_matches_iff {b : List Bool} (hb : b ≠ []) (s : List RegexSym) :
    s ∈ (vecRegex b).matches' ↔
      ∃ a : List Bool, a.length = b.length ∧ s = encodeVec a ∧ AreOrthogonal a b := by
  induction b generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [vecRegex, coordRegex_matches_iff, List.length_singleton]
      constructor
      · rintro ⟨y, rfl, hxy⟩
        refine ⟨[y], rfl, rfl, ?_⟩
        intro p hp
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
        rcases hp with rfl
        simpa [Bool.and_comm] using hxy
      · rintro ⟨a, ha, rfl, horth⟩
        rcases a with _ | ⟨y, _ | _⟩
        · simp at ha
        · refine ⟨y, rfl, ?_⟩
          have h := horth (y, x) (by simp)
          simpa [Bool.and_comm] using h
        · simp at ha
    | cons x' xs' =>
      simp only [vecRegex, RegularExpression.matches'_mul, Language.mem_mul]
      constructor
      · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        rw [coordRegex_matches_iff] at hs₁
        obtain ⟨y, rfl, hxy⟩ := hs₁
        rw [ih (by simp) s₂] at hs₂
        obtain ⟨a', ha', rfl, horth'⟩ := hs₂
        refine ⟨y :: a', by simp [ha'], by simp [encodeVec], ?_⟩
        intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simpa [Bool.and_comm] using hxy
        · exact horth' p hp
      · rintro ⟨a, ha, rfl, horth⟩
        rcases a with _ | ⟨y, a'⟩
        · simp at ha
        · refine ⟨[if y then .one else .zero], ?_, encodeVec a', ?_, by simp [encodeVec]⟩
          · rw [coordRegex_matches_iff]
            refine ⟨y, rfl, ?_⟩
            have h := horth (y, x) (by simp)
            simpa [Bool.and_comm] using h
          · rw [ih (by simp)]
            refine ⟨a', by simp_all, rfl, ?_⟩
            intro p hp
            exact horth p (by simp [hp])

/-- Exact language characterization of `setRegex`: for nonempty `B` of uniform positive
dimension `D`, `setRegex B` matches `s` iff `s = encodeVec a` for a length-`D` vector `a`
orthogonal to some `b ∈ B`. -/
theorem setRegex_matches_iff {B : List (List Bool)} {D : ℕ}
    (hB : B ≠ []) (hD : 0 < D) (hlen : ∀ b ∈ B, b.length = D) (s : List RegexSym) :
    s ∈ (setRegex B).matches' ↔
      ∃ a : List Bool, a.length = D ∧ s = encodeVec a ∧ ∃ b ∈ B, AreOrthogonal a b := by
  induction B with
  | nil => exact absurd rfl hB
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hb_len : b.length = D := hlen b (by simp)
      have hb_ne : b ≠ [] := by
        intro h
        rw [h] at hb_len
        simp at hb_len
        omega
      simp only [setRegex, vecRegex_matches_iff hb_ne s, hb_len, List.mem_singleton,
        exists_eq_left]
    | cons b' bs' =>
      have hb_len : b.length = D := hlen b (by simp)
      have hb_ne : b ≠ [] := by
        intro h
        rw [h] at hb_len
        simp at hb_len
        omega
      have hbs_ne : b' :: bs' ≠ [] := List.cons_ne_nil _ _
      have hbs_len : ∀ x ∈ b' :: bs', x.length = D := fun x hx => hlen x (by simp [hx])
      simp only [setRegex, RegularExpression.matches'_add, Language.mem_add,
        vecRegex_matches_iff hb_ne s, hb_len, ih hbs_ne hbs_len]
      constructor
      · rintro (⟨a, ha, hs, h⟩ | ⟨a, ha, hs, b₀, hb₀, h⟩)
        · exact ⟨a, ha, hs, b, by simp, h⟩
        · exact ⟨a, ha, hs, b₀, by simp [hb₀], h⟩
      · rintro ⟨a, ha, hs, b₀, hb₀, h⟩
        rw [List.mem_cons] at hb₀
        rcases hb₀ with rfl | hb₀
        · exact Or.inl ⟨a, ha, hs, h⟩
        · exact Or.inr ⟨a, ha, hs, b₀, hb₀, h⟩

/-- Any separator-free contiguous substring of `encodeText A` of length `D > 0` equals
`encodeVec a` for some `a ∈ A`. -/
theorem substring_encodeText_of_no_sep {A : List (List Bool)} {D : ℕ}
    (hD : 0 < D) (hlen : ∀ a ∈ A, a.length = D)
    {sub : List RegexSym} (hsub : sub <:+: encodeText A)
    (hno : RegexSym.sep ∉ sub) (hsublen : sub.length = D) :
    ∃ a ∈ A, sub = encodeVec a := by
  induction A with
  | nil =>
    obtain ⟨u, v, huv⟩ := hsub
    simp only [encodeText, List.append_eq_nil_iff] at huv
    rcases huv with ⟨⟨_, rfl⟩, _⟩
    simp only [List.length_nil] at hsublen
    omega
  | cons a as ih =>
    cases as with
    | nil =>
      obtain ⟨u, v, huv⟩ := hsub
      simp only [encodeText] at huv
      have ha : a.length = D := hlen a (by simp)
      have hlen_eq : (u ++ sub ++ v).length = (encodeVec a).length := by rw [huv]
      simp only [List.length_append, encodeVec, List.length_map, ha, hsublen] at hlen_eq
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      simp only [List.nil_append, List.append_nil] at huv
      exact ⟨a, by simp, huv⟩
    | cons b bs =>
      have hsplit := isInfix_append_singleton_append hsub hno
      rcases hsplit with hleft | hright
      · obtain ⟨u, v, huv⟩ := hleft
        have ha : a.length = D := hlen a (by simp)
        have hlen_eq : (u ++ sub ++ v).length = (encodeVec a).length := by rw [huv]
        simp only [List.length_append, encodeVec, List.length_map, ha, hsublen] at hlen_eq
        have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu hv
        simp only [List.nil_append, List.append_nil] at huv
        exact ⟨a, by simp, huv⟩
      · obtain ⟨x, hx, hxeq⟩ := ih (fun x hx => hlen x (List.mem_cons_of_mem a hx)) hright
        exact ⟨x, List.mem_cons_of_mem a hx, hxeq⟩

/-- **Correctness of the Orthogonal Vectors to Regular Expression Pattern Matching reduction**:
`OV inst` holds iff the text in `ovToRegex inst` contains a substring matching its regular
expression. -/
theorem ovToRegex_correct (inst : OVInstance) :
    OV inst ↔ RegexPatternMatch (ovToRegex inst) := by
  unfold ovToRegex
  by_cases hempty : inst.left.isEmpty || inst.right.isEmpty
  · rw [ite_eq_left hempty]
    simp only [Bool.or_eq_true, List.isEmpty_iff] at hempty
    constructor
    · rintro ⟨a, ha, b, hb, _⟩
      rcases hempty with h | h <;> simp [h] at ha hb
    · rintro ⟨sub, ⟨u, v, huv⟩, hmatch⟩
      simp only [RegularExpression.matches'_char] at hmatch
      have hsub : sub = [.zero] := hmatch
      subst hsub
      dsimp only at huv
      have hmem : RegexSym.zero ∈ [RegexSym.sep] := by
        rw [← huv]
        simp
      simp at hmem
  · rw [ite_eq_right hempty]
    simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hempty
    obtain ⟨hleft_ne, hright_ne⟩ := hempty
    by_cases hdim : inst.dim = 0
    · rw [ite_eq_left hdim]
      constructor
      · intro _
        exact ⟨[.zero], ⟨[], [], rfl⟩, rfl⟩
      · intro _
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil inst.left hleft_ne
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil inst.right hright_ne
        refine ⟨a, ha, b, hb, ?_⟩
        have ha0 : a = [] :=
          List.eq_nil_of_length_eq_zero (by simpa [hdim] using inst.left_len a ha)
        have hb0 : b = [] :=
          List.eq_nil_of_length_eq_zero (by simpa [hdim] using inst.right_len b hb)
        subst ha0; subst hb0
        simp [AreOrthogonal]
    · rw [ite_eq_right hdim]
      have hD : 0 < inst.dim := Nat.pos_of_ne_zero hdim
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        refine ⟨encodeVec a, ?_, ?_⟩
        · have hsub : ∀ A : List (List Bool), a ∈ A → encodeVec a <:+: encodeText A := by
            intro A hA
            induction A with
            | nil => simp at hA
            | cons x xs ih =>
              cases xs with
              | nil =>
                simp only [List.mem_singleton] at hA
                subst hA
                exact ⟨[], [], by simp [encodeText]⟩
              | cons y ys =>
                rcases List.mem_cons.mp hA with rfl | hA
                · exact ⟨[], [.sep] ++ encodeText (y :: ys), by simp [encodeText]⟩
                · obtain ⟨u, v, huv⟩ := ih hA
                  exact ⟨encodeVec x ++ [.sep] ++ u, v, by
                    simp only [encodeText, List.append_assoc]
                    rw [← huv]
                    simp [List.append_assoc]⟩
          exact hsub inst.left ha
        · rw [setRegex_matches_iff hright_ne hD inst.right_len]
          exact ⟨a, inst.left_len a ha, rfl, b, hb, hab⟩
      · rintro ⟨sub, hsub, hmatch⟩
        rw [setRegex_matches_iff hright_ne hD inst.right_len] at hmatch
        obtain ⟨a', ha'_len, rfl, b, hb, hab⟩ := hmatch
        have hno_sep : RegexSym.sep ∉ encodeVec a' := by
          simp only [encodeVec, List.mem_map, not_exists, not_and]
          intro x _ hx
          cases x <;> simp at hx
        have hlen : (encodeVec a').length = inst.dim := by
          simp [encodeVec, ha'_len]
        obtain ⟨a, ha, heq⟩ := substring_encodeText_of_no_sep hD inst.left_len hsub hno_sep hlen
        have hinj : Function.Injective
            (fun x : Bool => if x then RegexSym.one else RegexSym.zero) := by
          decide
        have haa' : a' = a := (List.map_injective_iff.mpr hinj) heq
        subst haa'
        exact ⟨a', ha, b, hb, hab⟩

/-! ### Size Bounds and Conditional Quadratic Lower Bound -/

/-- The syntax-tree size of `vecRegex b` is at most `4 * b.length + 1`. -/
theorem vecRegex_size_le (b : List Bool) : regexSize (vecRegex b) ≤ 4 * b.length + 1 := by
  induction b with
  | nil => simp [vecRegex, regexSize]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x <;> simp [vecRegex, coordRegex, regexSize]
    | cons y ys =>
      simp only [vecRegex, regexSize, List.length_cons] at ih ⊢
      cases x <;> simp [coordRegex, regexSize] <;> omega

/-- The syntax-tree size of `setRegex B` on dimension-`D` vectors is at most
`(4 * D + 2) * B.length + 1`. -/
theorem setRegex_size_le {B : List (List Bool)} {D : ℕ} (hlen : ∀ b ∈ B, b.length = D) :
    regexSize (setRegex B) ≤ (4 * D + 2) * B.length + 1 := by
  induction B with
  | nil => simp [setRegex, regexSize]
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [setRegex, List.length_singleton, mul_one]
      have hb := hlen b (by simp)
      have h := vecRegex_size_le b
      omega
    | cons b' bs' =>
      simp only [setRegex, regexSize]
      have hb := hlen b (by simp)
      have h := vecRegex_size_le b
      have ih' := ih (fun x hx => hlen x (by simp [hx]))
      simp only [List.length_cons] at ih' ⊢
      have h_mul : (4 * D + 2) * (bs'.length + 1 + 1) =
          (4 * D + 2) * (bs'.length + 1) + (4 * D + 2) := by ring
      omega

/-- The text `encodeText A` on dimension-`D` vectors has length at most `(D + 1) * A.length`. -/
theorem encodeText_length_le {A : List (List Bool)} {D : ℕ} (hlen : ∀ a ∈ A, a.length = D) :
    (encodeText A).length ≤ (D + 1) * A.length := by
  induction A with
  | nil => simp [encodeText]
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [encodeText, encodeVec, List.length_map, List.length_cons, List.length_nil]
      have ha : a.length = D := hlen a (by simp)
      omega
    | cons b bs =>
      simp only [encodeText, encodeVec, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      have ha : a.length = D := hlen a (by simp)
      have hih : (encodeText (b :: bs)).length ≤ (D + 1) * (b :: bs).length :=
        ih (fun x hx => hlen x (by simp [hx]))
      simp only [List.length_cons] at hih ⊢
      have h_eq : (D + 1) * (bs.length + 1 + 1) = D + 1 + (D + 1) * (bs.length + 1) := by ring
      omega

/-- The combined pattern-plus-text size `m + n` of `ovToRegex inst` is `O(N · D + 1)`. -/
theorem ovToRegex_size_bound (inst : OVInstance) :
    (regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℝ) ≤
      10 * ((inst.size : ℝ) * (inst.dim : ℝ) + 1) := by
  have h_nat : regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length ≤
      10 * (inst.size * inst.dim + 1) := by
    unfold ovToRegex
    split_ifs with h₁ h₂
    · simp [regexSize]
      omega
    · simp [regexSize]
      omega
    · have h1 := setRegex_size_le inst.right_len
      have h2 := encodeText_length_le inst.left_len
      have h3 : inst.left.length ≤ inst.size := le_max_left _ _
      have h4 : inst.right.length ≤ inst.size := le_max_right _ _
      have hdim : 1 ≤ inst.dim := Nat.pos_of_ne_zero h₂
      nlinarith
  exact_mod_cast h_nat

/-- Sub-quadratic exponent bound for `ovToRegex`: for `0 < ε ≤ 1`,
`(m + n) ^ (2 - ε) + (N · D + 1) ≤ 500 * (N ^ (2 - ε) * D ^ 2 + 1)`. -/
theorem ovToRegex_rpow_bound (inst : OVInstance) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) :
    ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε) +
      ((inst.size : ℝ) * (inst.dim : ℝ) + 1) ≤
      500 * ((inst.size : ℝ) ^ (2 - ε) * (inst.dim : ℝ) ^ 2 + 1) := by
  have hbound := ovToRegex_size_bound inst
  have hS0 : (0 : ℝ) ≤ (regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) := by
    positivity
  have hS_le : ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ≤
      10 * ((inst.size : ℝ) * (inst.dim : ℝ) + 1) := by
    simpa [Nat.cast_add] using hbound
  have hexp0 : (0 : ℝ) ≤ 2 - ε := by linarith
  have hexp1 : (1 : ℝ) ≤ 2 - ε := by linarith
  have hexp2 : 2 - ε ≤ (2 : ℝ) := by linarith
  by_cases hzero : inst.size = 0 ∨ inst.dim = 0
  · have hnd : (inst.size : ℝ) * (inst.dim : ℝ) = 0 := by
      rcases hzero with h | h <;> simp [h]
    have hS10 : ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ≤ 10 := by
      linarith
    have hpow :
        ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε) ≤ 100 := by
      calc ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε)
          ≤ (10 : ℝ) ^ (2 - ε) := Real.rpow_le_rpow hS0 hS10 hexp0
        _ ≤ (10 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2
        _ = 100 := by norm_num
    have hnonneg : (0 : ℝ) ≤ (inst.size : ℝ) ^ (2 - ε) * (inst.dim : ℝ) ^ 2 := by positivity
    linarith
  · push Not at hzero
    have hn1 : (1 : ℝ) ≤ (inst.size : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero.1
    have hd1 : (1 : ℝ) ≤ (inst.dim : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero.2
    have hnd1 : (1 : ℝ) ≤ (inst.size : ℝ) * (inst.dim : ℝ) := by nlinarith
    have hS20 : ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ≤
        20 * ((inst.size : ℝ) * (inst.dim : ℝ)) := by linarith
    have hn0 : (0 : ℝ) ≤ (inst.size : ℝ) := by positivity
    have hd0 : (0 : ℝ) ≤ (inst.dim : ℝ) := by positivity
    have hpow :
        ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε) ≤
        400 * ((inst.size : ℝ) ^ (2 - ε) * (inst.dim : ℝ) ^ 2) := by
      calc ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε)
          ≤ (20 * ((inst.size : ℝ) * (inst.dim : ℝ))) ^ (2 - ε) :=
            Real.rpow_le_rpow hS0 hS20 hexp0
        _ = (20 : ℝ) ^ (2 - ε) * ((inst.size : ℝ) * (inst.dim : ℝ)) ^ (2 - ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = (20 : ℝ) ^ (2 - ε) * ((inst.size : ℝ) ^ (2 - ε) * (inst.dim : ℝ) ^ (2 - ε)) := by
            rw [Real.mul_rpow hn0 hd0]
        _ ≤ (20 : ℝ) ^ (2 : ℝ) * ((inst.size : ℝ) ^ (2 - ε) * (inst.dim : ℝ) ^ (2 : ℝ)) := by
            refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2)
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hd1 hexp2) (by positivity))
              (by positivity) (by positivity)
        _ = 400 * ((inst.size : ℝ) ^ (2 - ε) * (inst.dim : ℝ) ^ 2) := by norm_num
    have hn_le : (inst.size : ℝ) ≤ (inst.size : ℝ) ^ (2 - ε) := by
      calc (inst.size : ℝ) = (inst.size : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (inst.size : ℝ) ^ (2 - ε) := Real.rpow_le_rpow_of_exponent_le hn1 hexp1
    have hd_le : (inst.dim : ℝ) ≤ (inst.dim : ℝ) ^ 2 := by nlinarith
    have hnd_le : (inst.size : ℝ) * (inst.dim : ℝ)
        ≤ (inst.size : ℝ) ^ (2 - ε) * (inst.dim : ℝ) ^ 2 :=
      mul_le_mul hn_le hd_le hd0 (by positivity)
    linarith

/-- **Conditional quadratic lower bound for Regular Expression Pattern Matching**:
in any computation model `M` that computes `ovToRegex` in time `O(N · D + 1)`, the Orthogonal
Vectors Conjecture implies that Regular Expression Pattern Matching over `{0, 1, #}` has no
`O((m + n) ^ (2 - ε))`-time algorithm for any `ε > 0`. -/
theorem regexPatternMatch_lower_bound (M : CompModel)
    (h_red : ComputableInBigO M ovToRegex
      (fun inst => ((inst.size : ℝ) * (inst.dim : ℝ) + 1)))
    (h_ovh : OVConjecture M) :
    ∀ ε : ℝ, 0 < ε →
      ¬ DecidableInBigO M (RegexPatternMatch (α := RegexSym))
        (fun inst => ((regexSize inst.1 + inst.2.length : ℕ) : ℝ) ^ (2 - ε)) := by
  intro ε hε h_alg
  set ε' : ℝ := min ε 1
  have hε'₀ : 0 < ε' := lt_min hε zero_lt_one
  have hε'₁ : ε' ≤ 1 := min_le_right ε 1
  have hε'ε : ε' ≤ ε := min_le_left ε 1
  obtain ⟨C₁, t_Q, hC₁, ht_Q_dec, ht_Q_bound⟩ := h_alg
  obtain ⟨C₂, t_f, hC₂, ht_f_comp, ht_f_bound⟩ := h_red
  obtain ⟨C₃, hC₃, h_comp⟩ := M.comp_decidable ovToRegex_correct ht_f_comp ht_Q_dec
  apply h_ovh ε' 2 hε'₀ (by norm_num)
  refine ⟨C₃ * (500 * (C₁ + C₂) + C₁ + C₂ + 1),
    fun x => C₃ * (t_f x + t_Q (ovToRegex x) + 1),
    by positivity, h_comp, ?_⟩
  intro inst
  dsimp only
  have h_rsize : 1 ≤ regexSize (ovToRegex inst).1 := one_le_regexSize _
  have h_one_le :
      (1 : ℝ) ≤ ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length)
  have h_rpow_le :
      ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε) ≤
        ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε') := by
    apply Real.rpow_le_rpow_of_exponent_le h_one_le
    linarith
  have h_bound := ovToRegex_rpow_bound inst hε'₀ hε'₁
  have h_tf := ht_f_bound inst
  have h_tq := ht_Q_bound (ovToRegex inst)
  dsimp only at h_tf h_tq
  have h_tq' : (t_Q (ovToRegex inst) : ℝ) ≤
      (C₁ : ℝ) * ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε')
          + (C₁ : ℝ) :=
    h_tq.trans (by gcongr)
  have h_dim : (inst.dim : ℝ) ^ (2 : ℝ) = (inst.dim : ℝ) ^ (2 : ℕ) := by
    simp
  rw [h_dim]
  push_cast
  calc (C₃ : ℝ) * ((t_f inst : ℝ) + (t_Q (ovToRegex inst) : ℝ) + 1)
      ≤ (C₃ : ℝ) * ((C₂ : ℝ) * ((inst.size : ℝ) * (inst.dim : ℝ) + 1) + (C₂ : ℝ) +
          ((C₁ : ℝ) *
            ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε')
              + (C₁ : ℝ)) + 1) := by
        gcongr
    _ ≤ (C₃ : ℝ) * (((C₁ : ℝ) + (C₂ : ℝ)) *
          (500 * ((inst.size : ℝ) ^ (2 - ε') * (inst.dim : ℝ) ^ (2 : ℕ) + 1)) +
          (C₁ : ℝ) + (C₂ : ℝ) + 1) := by
        have h1 : (C₂ : ℝ) * ((inst.size : ℝ) * (inst.dim : ℝ) + 1) +
            (C₁ : ℝ) *
              ((regexSize (ovToRegex inst).1 + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε') ≤
            ((C₁ : ℝ) + (C₂ : ℝ)) * (((regexSize (ovToRegex inst).1
                + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε') +
              ((inst.size : ℝ) * (inst.dim : ℝ) + 1)) := by
          have ha : 0 ≤ (C₁ : ℝ) * ((inst.size : ℝ) * (inst.dim : ℝ) + 1) := by positivity
          have hb : 0 ≤ (C₂ : ℝ) * ((regexSize (ovToRegex inst).1
              + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε') := by positivity
          linarith
        have h2 : ((C₁ : ℝ) + (C₂ : ℝ)) * (((regexSize (ovToRegex inst).1
            + (ovToRegex inst).2.length : ℕ) : ℝ) ^ (2 - ε') +
              ((inst.size : ℝ) * (inst.dim : ℝ) + 1)) ≤
            ((C₁ : ℝ) + (C₂ : ℝ)) *
              (500 * ((inst.size : ℝ) ^ (2 - ε') * (inst.dim : ℝ) ^ (2 : ℕ) + 1)) := by
          gcongr
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ = (C₃ : ℝ) * (500 * ((C₁ : ℝ) + (C₂ : ℝ))) *
          ((inst.size : ℝ) ^ (2 - ε') * (inst.dim : ℝ) ^ (2 : ℕ)) +
          (C₃ : ℝ) * (500 * ((C₁ : ℝ) + (C₂ : ℝ)) + (C₁ : ℝ) + (C₂ : ℝ) + 1) := by
        ring
    _ ≤ (C₃ : ℝ) * (500 * ((C₁ : ℝ) + (C₂ : ℝ)) + (C₁ : ℝ) + (C₂ : ℝ) + 1) *
          ((inst.size : ℝ) ^ (2 - ε') * (inst.dim : ℝ) ^ (2 : ℕ)) +
          (C₃ : ℝ) * (500 * ((C₁ : ℝ) + (C₂ : ℝ)) + (C₁ : ℝ) + (C₂ : ℝ) + 1) := by
        gcongr
        linarith

end CslibFrontier.Complexity
