module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Log

import Cslib.Computability.Circuit.Synthesis
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Alternating Number, Negation Complexity, and `k`-Monotone Boolean Functions

This module develops the alternating number `a(f)` of a Boolean function along strictly increasing
chains in the Boolean hypercube, the classes of `k`-alternating and `k`-monotone Boolean functions,
and the negation-gate complexity `N(f)` of De Morgan Boolean circuits.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.alternatingCount`: number of
  adjacent value flips of a Boolean function along a list of inputs.
* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.alternatingNumber`: maximum
  alternating count `a(f)` over all strictly increasing chains in `{0, 1}ⁿ`.
* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.negationCount`,
  `negationComplexity`: number of negation gates in a De Morgan Boolean circuit and the minimum
  negation complexity `N(f)`.
* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.IsKAlternating`: `a(f) ≤ k`.
* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.IsKMonotone`,
  `IsKMonotoneSign`: `k`-monotone Boolean functions in `{0, 1}` and `{±1}` encodings.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.markov_theorem`: exact negation
  complexity `N(f) = ⌈log₂ (a(f) + 1)⌉ - 1` for every non-zero `f` with `f(0ⁿ) = 0`.
* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.blais_kAlternating_iff`:
  characterization of `k`-alternating functions as parities (or negated parities) of `k` monotone
  Boolean functions.
* `CslibFrontier.Computability.Circuit.Boolean.NegationComplexity.all_boolean_isKMonotone_succ`:
  every `n`-variable Boolean function is `(n + 1)`-monotone.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.NegationComplexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString

/-! ### Chains and alternating number -/

/-- Number of adjacent value flips of `f` along a list `l` of inputs. -/
def alternatingCount {n : ℕ} (f : BooleanFunction n) : List (BitString n) → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: rest => (if f x ≠ f y then 1 else 0) + alternatingCount f (y :: rest)

@[simp]
theorem alternatingCount_nil {n : ℕ} (f : BooleanFunction n) :
    alternatingCount f [] = 0 := by rfl

@[simp]
theorem alternatingCount_singleton {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    alternatingCount f [x] = 0 := by rfl

@[simp]
theorem alternatingCount_cons_cons {n : ℕ} (f : BooleanFunction n)
    (x y : BitString n) (rest : List (BitString n)) :
    alternatingCount f (x :: y :: rest) =
      (if f x ≠ f y then 1 else 0) + alternatingCount f (y :: rest) := by rfl

/-- The alternating count along a list is at most its length minus one. -/
theorem alternatingCount_le_pred_length {n : ℕ} (f : BooleanFunction n)
    (l : List (BitString n)) : alternatingCount f l ≤ l.length - 1 := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y tl =>
      simp only [alternatingCount_cons_cons, List.length_cons] at ih ⊢
      split_ifs <;> omega

/-- Alternating count along `l` equals the number of indices `i` with `f l[i] ≠ f l[i+1]`. -/
theorem alternatingCount_eq_card_flips {n : ℕ} (f : BooleanFunction n)
    (l : List (BitString n)) :
    alternatingCount f l =
      (Finset.univ.filter fun i : Fin (l.length - 1) =>
        f (l[i.1]'(by omega)) ≠ f (l[i.1 + 1]'(by omega))).card := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y tl =>
      rw [alternatingCount_cons_cons, ih]
      symm
      rw [Finset.card_filter]
      change (∑ i : Fin (tl.length + 1),
        if f ((x :: y :: tl)[i.1]'(by simp)) ≠ f ((x :: y :: tl)[i.1 + 1]'(by simp; omega))
        then 1 else 0) = _
      rw [Fin.sum_univ_succ]
      simp [Finset.card_filter]

/-- Appending a single element at the end adds one iff the value flips from the last element. -/
theorem alternatingCount_append_singleton {n : ℕ} (f : BooleanFunction n)
    (l : List (BitString n)) (y : BitString n) :
    alternatingCount f (l ++ [y]) =
      alternatingCount f l +
        match l.getLast? with
        | none => 0
        | some x => if f x ≠ f y then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tl =>
      simp only [List.cons_append, alternatingCount_cons_cons, List.getLast?_cons_cons]
      have hih : alternatingCount f (b :: (tl ++ [y])) =
          alternatingCount f (b :: tl) +
            match (b :: tl).getLast? with
            | none => 0
            | some x => if f x ≠ f y then 1 else 0 := ih
      rw [hih]
      omega

/-- Splitting a list `l₁ ++ l₂` adds at most `1` across the boundary. -/
theorem alternatingCount_append_le {n : ℕ} (f : BooleanFunction n)
    (l₁ l₂ : List (BitString n)) :
    alternatingCount f (l₁ ++ l₂) ≤ alternatingCount f l₁ + alternatingCount f l₂ + 1 := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b tl =>
        simp only [List.singleton_append, alternatingCount_cons_cons,
          alternatingCount_singleton, zero_add]
        split_ifs <;> omega
    | cons b tl =>
      simp only [List.cons_append, alternatingCount_cons_cons] at ih ⊢
      omega

/-- Equal functions on all elements of `l` have the same alternating count on `l`. -/
theorem alternatingCount_congr {n : ℕ} {f g : BooleanFunction n}
    {l : List (BitString n)} (h : ∀ x ∈ l, f x = g x) :
    alternatingCount f l = alternatingCount g l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      simp only [alternatingCount_cons_cons]
      rw [h a (by simp), h b (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Strictly increasing chains in `{0, 1}ⁿ` have strictly increasing Hamming weights. -/
private theorem weight_lt_of_lt {n : ℕ} {x y : BitString n} (hxy : x < y) :
    weight x < weight y := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hxy
  have hsub : Finset.univ.filter (fun i : Fin n => x i = true) ⊂
      Finset.univ.filter (fun i : Fin n => y i = true) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi => ?_, fun heq => hne (funext fun i => ?_)⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_antisymm (Bool.le_true _) (hi ▸ hle i)
    · have hmem : i ∈ Finset.univ.filter (fun j : Fin n => x j = true) ↔
          i ∈ Finset.univ.filter (fun j : Fin n => y j = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact Bool.eq_iff_iff.mpr hmem
  exact Finset.card_lt_card hsub

/-- Every strictly increasing chain in `{0, 1}ⁿ` has length at most `n + 1`. -/
theorem length_le_of_pairwise_lt {n : ℕ} {l : List (BitString n)} (hl : l.Pairwise (· < ·)) :
    l.length ≤ n + 1 := by
  have hbound : ∀ (m : ℕ) (xs : List (BitString n)),
      xs.Pairwise (· < ·) → (∀ x ∈ xs, weight x ≤ m) → xs.length ≤ m + 1 := by
    intro m
    induction m with
    | zero =>
      intro xs hxs hwt
      cases xs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tl =>
          have hab : a < b := (List.pairwise_cons.mp hxs).1 b (by simp)
          have := weight_lt_of_lt hab
          have := hwt b (by simp)
          omega
    | succ m ih =>
      intro xs hxs hwt
      cases xs with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b tl =>
          have hlast_ne : (a :: b :: tl) ≠ [] := by simp
          have hinit_wt : ∀ x ∈ (a :: b :: tl).dropLast, weight x ≤ m := by
            intro x hx
            have hlt : x < (a :: b :: tl).getLast hlast_ne := by
              rw [← List.dropLast_append_getLast hlast_ne] at hxs
              exact (List.pairwise_append.mp hxs).2.2 x hx _ (by simp)
            have h1 := weight_lt_of_lt hlt
            have h2 := hwt _ (List.getLast_mem hlast_ne)
            omega
          have hlen := ih (a :: b :: tl).dropLast (hxs.sublist (List.dropLast_sublist _)) hinit_wt
          simp only [List.length_dropLast, List.length_cons] at hlen ⊢
          omega
  exact hbound n l hl (fun x _ => weight_le_length x)

/-- The alternating count along any strictly increasing chain in `{0, 1}ⁿ` is at most `n`. -/
theorem alternatingCount_le_dim {n : ℕ} (f : BooleanFunction n) {l : List (BitString n)}
    (hl : l.Pairwise (· < ·)) : alternatingCount f l ≤ n := by
  have h1 := alternatingCount_le_pred_length f l
  have h2 := length_le_of_pairwise_lt hl
  omega

/-- The alternating number `a(f)` of a Boolean function `f : {0, 1}ⁿ → {0, 1}`. -/
noncomputable def alternatingNumber {n : ℕ} (f : BooleanFunction n) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ l : List (BitString n), l.Pairwise (· < ·) ∧
    alternatingCount f l = k) n

/-- Every strictly increasing chain has alternating count at most `alternatingNumber f`. -/
theorem alternatingCount_le_alternatingNumber {n : ℕ} (f : BooleanFunction n)
    {l : List (BitString n)} (hl : l.Pairwise (· < ·)) :
    alternatingCount f l ≤ alternatingNumber f := by
  classical
  unfold alternatingNumber
  exact Nat.le_findGreatest (alternatingCount_le_dim f hl) ⟨l, hl, rfl⟩

/-- There exists a strictly increasing chain attaining `alternatingNumber f`. -/
theorem exists_chain_alternatingCount_eq {n : ℕ} (f : BooleanFunction n) :
    ∃ l : List (BitString n), l.Pairwise (· < ·) ∧ alternatingCount f l = alternatingNumber f := by
  classical
  unfold alternatingNumber
  have h0 : ∃ l : List (BitString n), l.Pairwise (· < ·) ∧ alternatingCount f l = 0 :=
    ⟨[], List.Pairwise.nil, rfl⟩
  exact Nat.findGreatest_spec
    (P := fun k => ∃ l : List (BitString n), l.Pairwise (· < ·) ∧ alternatingCount f l = k)
    (m := 0) (Nat.zero_le n) h0

/-- Characterization of upper bounds on `alternatingNumber f`. -/
theorem alternatingNumber_le_iff {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    alternatingNumber f ≤ k ↔
      ∀ l : List (BitString n), l.Pairwise (· < ·) → alternatingCount f l ≤ k := by
  constructor
  · intro h l hl
    exact (alternatingCount_le_alternatingNumber f hl).trans h
  · intro h
    obtain ⟨l, hl, hEq⟩ := exists_chain_alternatingCount_eq f
    exact hEq ▸ h l hl

/-- The alternating number of an `n`-variable Boolean function is at most `n`. -/
theorem alternatingNumber_le_dim {n : ℕ} (f : BooleanFunction n) :
    alternatingNumber f ≤ n := by
  classical
  unfold alternatingNumber
  exact Nat.findGreatest_le n

/-- Every monotone Boolean function has alternating number at most `1`. -/
theorem alternatingNumber_le_one_of_monotone {n : ℕ} {f : BooleanFunction n} (hf : Monotone f) :
    alternatingNumber f ≤ 1 := by
  rw [alternatingNumber_le_iff]
  intro l hl
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tl =>
      rw [alternatingCount_cons_cons]
      have hab : a < b := (List.pairwise_cons.mp hl).1 b (by simp)
      have hpw : (b :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
      have hfab : f a ≤ f b := hf hab.le
      by_cases hne : f a ≠ f b
      · have hfb : f b = true := by
          cases ha : f a <;> cases hb : f b
          · exact (hne (ha.trans hb.symm)).elim
          · rfl
          · rw [ha, hb] at hfab; exact absurd hfab (by decide)
          · rfl
        have hzero : ∀ xs : List (BitString n),
            (∀ z ∈ xs, f z = true) → alternatingCount f xs = 0 := by
          intro xs hall
          induction xs with
          | nil => rfl
          | cons u vs ihv =>
            cases vs with
            | nil => rfl
            | cons v ws =>
              rw [alternatingCount_cons_cons, hall u (by simp), hall v (by simp)]
              simp [ihv (fun z hz => hall z (by simp [hz]))]
        have hall : ∀ z ∈ b :: tl, f z = true := by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact hfb
          · have hbz : b < z := (List.pairwise_cons.mp hpw).1 z hzt
            exact le_antisymm (Bool.le_true _) (hfb ▸ hf hbz.le)
        rw [ite_eq_left hne, hzero (b :: tl) hall]
      · rw [ite_eq_right hne, zero_add]
        exact ih hpw

/-- If `f 0 = false` and `f` is not identically `false`, then `1 ≤ alternatingNumber f`. -/
theorem one_le_alternatingNumber_of_ne_zero {n : ℕ} {f : BooleanFunction n}
    (hf0 : f (fun _ => false) = false) (hfne : ∃ x, f x = true) :
    1 ≤ alternatingNumber f := by
  obtain ⟨x, hx⟩ := hfne
  have h0x : (fun _ : Fin n => false) < x := by
    refine lt_iff_le_and_ne.mpr ⟨fun _ => Bool.false_le _, fun hEq => ?_⟩
    rw [← hEq, hf0] at hx
    exact Bool.false_ne_true hx
  have hpw : [fun _ : Fin n => false, x].Pairwise (· < ·) := by simp [h0x]
  have hcnt : alternatingCount f [fun _ : Fin n => false, x] = 1 := by
    simp [hf0, hx]
  exact hcnt ▸ alternatingCount_le_alternatingNumber f hpw

/-! ### Alternating rank and Blais et al.'s decomposition -/

/-- Parity invariant of `alternatingCount`: the value at the last element equals the XOR of the
value at the first element and the parity of the flip count. -/
private theorem eval_last_eq_xor_alternatingCount {n : ℕ} (f : BooleanFunction n)
    (l : List (BitString n)) (a b : BitString n)
    (hhead : l.head? = some a) (hlast : l.getLast? = some b) :
    f b = xor (f a) (decide (Odd (alternatingCount f l))) := by
  induction l generalizing a with
  | nil => simp at hhead
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp
    | cons y tl =>
      simp only [List.getLast?_cons_cons] at hlast
      have hih := ih y rfl hlast
      rw [hih, alternatingCount_cons_cons]
      by_cases hxy : f x = f y
      · simp [hxy]
      · rw [ite_eq_left hxy]
        have hfy : f y = !f x := by
          cases h1 : f x <;> cases h2 : f y <;> simp_all
        have hodd : decide (Odd (1 + alternatingCount f (y :: tl))) =
            !decide (Odd (alternatingCount f (y :: tl))) := by
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.odd_iff]
          omega
        rw [hfy, hodd]
        cases f x <;> cases decide (Odd (alternatingCount f (y :: tl))) <;> rfl

/-- A valid chain starting at `0ⁿ` and ending at `x`. -/
private def IsChainFromZeroTo {n : ℕ} (x : BitString n) (l : List (BitString n)) : Prop :=
  l.Pairwise (· < ·) ∧ l.head? = some (fun _ => false) ∧ l.getLast? = some x

private theorem exists_chainFromZeroTo {n : ℕ} (x : BitString n) :
    ∃ l : List (BitString n), IsChainFromZeroTo x l := by
  by_cases hx : x = fun _ => false
  · subst hx
    exact ⟨[fun _ => false], by simp [IsChainFromZeroTo]⟩
  · have h0x : (fun _ : Fin n => false) < x :=
      lt_iff_le_and_ne.mpr ⟨fun _ => Bool.false_le _, Ne.symm hx⟩
    exact ⟨[fun _ => false, x], by simp [IsChainFromZeroTo, h0x]⟩

/-- Maximum alternating count of `f` on chains from `0ⁿ` to `x`. -/
private noncomputable def altRank {n : ℕ} (f : BooleanFunction n) (x : BitString n) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => ∃ l : List (BitString n),
    IsChainFromZeroTo x l ∧ alternatingCount f l = k) n

private theorem altRank_spec {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    ∃ l : List (BitString n), IsChainFromZeroTo x l ∧ alternatingCount f l = altRank f x := by
  classical
  unfold altRank
  obtain ⟨l₀, hl₀⟩ := exists_chainFromZeroTo x
  exact Nat.findGreatest_spec
    (P := fun k => ∃ l : List (BitString n), IsChainFromZeroTo x l ∧ alternatingCount f l = k)
    (m := alternatingCount f l₀)
    (alternatingCount_le_dim f hl₀.1) ⟨l₀, hl₀, rfl⟩

private theorem altRank_le_alternatingNumber {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    altRank f x ≤ alternatingNumber f := by
  obtain ⟨l, hl, hEq⟩ := altRank_spec f x
  exact hEq ▸ alternatingCount_le_alternatingNumber f hl.1

private theorem altRank_monotone {n : ℕ} (f : BooleanFunction n) : Monotone (altRank f) := by
  classical
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨l, ⟨hpw, hhead, hlast⟩, hEq⟩ := altRank_spec f x
    have hlt_all : ∀ z ∈ l, z < y := by
      intro z hz
      have hne : l ≠ [] := by intro h; simp [h] at hhead
      have hzl : z ≤ x := by
        rw [← List.dropLast_append_getLast hne] at hpw
        have hgx : l.getLast hne = x := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        rw [← List.dropLast_append_getLast hne] at hz
        rcases List.mem_append.mp hz with hzd | hzl'
        · exact ((List.pairwise_append.mp hpw).2.2 z hzd _ (by simp)).le.trans hgx.le
        · simp only [List.mem_singleton] at hzl'
          exact hzl' ▸ hgx.le
      exact lt_of_le_of_lt hzl hlt
    have hpw' : (l ++ [y]).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      exact ⟨hpw, by simp, fun z hz w hw => by
        simp only [List.mem_singleton] at hw
        exact hw ▸ hlt_all z hz⟩
    have hhead' : (l ++ [y]).head? = some (fun _ => false) := by
      cases l with
      | nil => simp at hhead
      | cons a tl => simpa using hhead
    have hlast' : (l ++ [y]).getLast? = some y := by simp
    have hcnt : altRank f x ≤ alternatingCount f (l ++ [y]) := by
      rw [alternatingCount_append_singleton, hEq]
      omega
    unfold altRank
    exact hcnt.trans (Nat.le_findGreatest (alternatingCount_le_dim f hpw')
      ⟨l ++ [y], ⟨hpw', hhead', hlast'⟩, rfl⟩)

private theorem eval_eq_xor_odd_altRank {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    f x = xor (f (fun _ => false)) (decide (Odd (altRank f x))) := by
  obtain ⟨l, ⟨_, hhead, hlast⟩, hEq⟩ := altRank_spec f x
  rw [← hEq]
  exact eval_last_eq_xor_alternatingCount f l (fun _ => false) x hhead hlast

/-- Parity (XOR) of `k` Boolean values. -/
def boolParity {k : ℕ} (v : Fin k → Bool) : Bool :=
  (Finset.univ.filter fun i : Fin k => v i = true).card % 2 == 1

theorem boolParity_threshold {k m : ℕ} (hm : m ≤ k) :
    boolParity (fun i : Fin k => decide (i.1 + 1 ≤ m)) = decide (Odd m) := by
  have hcard : (Finset.univ.filter fun i : Fin k => decide (i.1 + 1 ≤ m) = true).card = m := by
    have hset : (Finset.univ.filter fun i : Fin k => decide (i.1 + 1 ≤ m) = true) =
        (Finset.range m).attach.map
          ⟨fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hm⟩,
           fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_map, Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi
        exact ⟨i.1, by omega, rfl⟩
      · rintro ⟨j, hj, hEq⟩
        have : j = i.1 := congrArg Fin.val hEq
        omega
    rw [hset, Finset.card_map, Finset.card_attach, Finset.card_range]
  rw [boolParity, hcard, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, Nat.odd_iff]

/-- A Boolean function is `k`-alternating if `a(f) ≤ k`. -/
def IsKAlternating {n : ℕ} (k : ℕ) (f : BooleanFunction n) : Prop :=
  alternatingNumber f ≤ k

/-- **Blais et al.'s Decomposition Theorem**: `f` is `k`-alternating if and
only if `f(x) = b ⊕ m₁(x) ⊕ ⋯ ⊕ m_k(x)` for a bit `b` (parity or its negation) and `k` monotone
Boolean functions `m₁, …, m_k`. -/
theorem blais_kAlternating_iff {n : ℕ} (k : ℕ) (f : BooleanFunction n) :
    IsKAlternating k f ↔
      ∃ (b : Bool) (m : Fin k → BooleanFunction n),
        (∀ i, Monotone (m i)) ∧ ∀ x, f x = xor b (boolParity fun i => m i x) := by
  constructor
  · intro hk
    refine ⟨f (fun _ => false), fun i x => decide (i.1 + 1 ≤ altRank f x), ?_, ?_⟩
    · intro i x y hxy
      have hmono := altRank_monotone f hxy
      by_cases h : i.1 + 1 ≤ altRank f x
      · simp [h, le_trans h hmono]
      · simp [h]
    · intro x
      have hle : altRank f x ≤ k := (altRank_le_alternatingNumber f x).trans hk
      rw [boolParity_threshold hle, ← eval_eq_xor_odd_altRank]
  · rintro ⟨b, m, hm, hf⟩
    rw [IsKAlternating, alternatingNumber_le_iff]
    intro l hl
    have hstep : ∀ xs : List (BitString n), xs.Pairwise (· < ·) →
        alternatingCount f xs ≤ ∑ i : Fin k, alternatingCount (m i) xs := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        cases rest with
        | nil => simp
        | cons y tl =>
          have hpw : (y :: tl).Pairwise (· < ·) := (List.pairwise_cons.mp hxs).2
          have hih := ih hpw
          rw [alternatingCount_cons_cons]
          have hsum : ∑ i : Fin k, alternatingCount (m i) (x :: y :: tl) =
              (∑ i : Fin k, if m i x ≠ m i y then 1 else 0) +
                ∑ i : Fin k, alternatingCount (m i) (y :: tl) := by
            simp_rw [alternatingCount_cons_cons, Finset.sum_add_distrib]
          rw [hsum]
          have hdiff : (if f x ≠ f y then 1 else 0) ≤
              ∑ i : Fin k, if m i x ≠ m i y then 1 else 0 := by
            by_cases hne : f x ≠ f y
            · rw [ite_eq_left hne]
              have hex : ∃ i : Fin k, m i x ≠ m i y := by
                by_contra hall
                push Not at hall
                apply hne
                rw [hf x, hf y]
                congr 2
                funext i
                exact hall i
              obtain ⟨i₀, hi₀⟩ := hex
              calc 1 = (if m i₀ x ≠ m i₀ y then 1 else 0) := by simp [hi₀]
                _ ≤ ∑ i : Fin k, if m i x ≠ m i y then 1 else 0 :=
                    Finset.single_le_sum (f := fun i => if m i x ≠ m i y then 1 else 0)
                      (fun _ _ => by split_ifs <;> omega) (Finset.mem_univ i₀)
            · simp [hne]
          omega
    calc alternatingCount f l
        ≤ ∑ i : Fin k, alternatingCount (m i) l := hstep l hl
      _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ =>
          (alternatingCount_le_alternatingNumber (m i) hl).trans
            (alternatingNumber_le_one_of_monotone (hm i))
      _ = k := by simp

/-- A Boolean function `f : {0, 1}ⁿ → {0, 1}` is `k`-monotone if it is the parity of `k` monotone
Boolean functions. -/
def IsKMonotone {n : ℕ} (k : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ m : Fin k → BooleanFunction n,
    (∀ i, Monotone (m i)) ∧ ∀ x, f x = boolParity fun i => m i x

/-- Equivalence unfolding `IsKMonotone`. -/
theorem isKMonotone_iff {n : ℕ} (k : ℕ) (f : BooleanFunction n) :
    IsKMonotone k f ↔
      ∃ m : Fin k → BooleanFunction n,
        (∀ i, Monotone (m i)) ∧ ∀ x, f x = boolParity fun i => m i x := Iff.rfl

/-- Monotonicity of `k`-monotonicity in `k` (padding with constant-`false` monotone functions). -/
theorem IsKMonotone.mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : BooleanFunction n}
    (hf : IsKMonotone k₁ f) : IsKMonotone k₂ f := by
  obtain ⟨m, hm, hEq⟩ := hf
  let m' : Fin k₂ → BooleanFunction n := fun i =>
    if h : i.1 < k₁ then m ⟨i.1, h⟩ else fun _ => false
  refine ⟨m', fun i => ?_, fun x => ?_⟩
  · dsimp only [m']
    split_ifs with h
    · exact hm ⟨i.1, h⟩
    · exact monotone_const
  · rw [hEq x]
    unfold boolParity
    congr 2
    refine Finset.card_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
      (fun i hi => by
        have hmt : m i x = true := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change (if h : i.1 < k₁ then m ⟨i.1, h⟩ else fun _ => false) x = true
        rw [dite_eq_left_of_eq_true (eq_true i.2)]
        exact hmt)
      (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj => by
        have hmt : (if h : j.1 < k₁ then m ⟨j.1, h⟩ else fun _ => false) x = true :=
          (Finset.mem_filter.mp hj).2
        have hlt : j.1 < k₁ := by
          by_contra hge
          rw [dite_eq_right_of_eq_false (eq_false hge)] at hmt
          exact Bool.false_ne_true hmt
        rw [dite_eq_left_of_eq_true (eq_true hlt)] at hmt
        exact ⟨⟨j.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt⟩, Fin.ext rfl⟩)

/-- A `{±1}`-valued function `f : {0, 1}ⁿ → ℝ` is `k`-monotone if it is the sign encoding
`x ↦ 1 - 2 g(x)` of a `k`-monotone Boolean function `g`. -/
def IsKMonotoneSign {n : ℕ} (k : ℕ) (f : BitString n → ℝ) : Prop :=
  ∃ g : BooleanFunction n, IsKMonotone k g ∧ ∀ x, f x = signVal (g x)

/-- Sign encoding of a `k`-monotone Boolean function is `k`-monotone in `{±1}` encoding. -/
theorem IsKMonotone.toSign {n k : ℕ} {f : BooleanFunction n} (hf : IsKMonotone k f) :
    IsKMonotoneSign k (fun x => signVal (f x)) :=
  ⟨f, hf, fun _ => rfl⟩

/-- Product-of-signs characterization of `k`-monotone functions in `{±1}` encoding. -/
theorem signVal_boolParity {k : ℕ} (v : Fin k → Bool) :
    signVal (boolParity v) = ∏ i : Fin k, signVal (v i) := by
  have hprod : ∏ i : Fin k, signVal (v i) =
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin k => v i = true).card := by
    calc ∏ i : Fin k, signVal (v i)
        = ∏ i : Fin k, if v i = true then (-1 : ℝ) else 1 :=
          Finset.prod_congr rfl fun i _ => by cases v i <;> simp
      _ = ∏ i ∈ Finset.univ.filter (fun i : Fin k => v i = true), (-1 : ℝ) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      _ = (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin k => v i = true).card := by
          rw [Finset.prod_const]
  rw [hprod, boolParity]
  set c := (Finset.univ.filter fun i : Fin k => v i = true).card
  rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hmod : c % 2 = 0 := by omega
    rw [hmod]
    change signVal false = (-1 : ℝ) ^ c
    rw [signVal_false, hm, ← two_mul, pow_mul]
    norm_num
  · have hmod : c % 2 = 1 := by omega
    rw [hmod]
    simp only [beq_self_eq_true, signVal_true]
    rw [hm, pow_add, pow_mul]
    norm_num

/-- Every `k`-monotone function in `{±1}` encoding is a product of `k` monotone-encoded `{±1}`
functions. -/
theorem isKMonotoneSign_iff {n : ℕ} (k : ℕ) (f : BitString n → ℝ) :
    IsKMonotoneSign k f ↔
      ∃ m : Fin k → BooleanFunction n,
        (∀ i, Monotone (m i)) ∧ ∀ x, f x = ∏ i : Fin k, signVal (m i x) := by
  constructor
  · rintro ⟨g, ⟨m, hm, hg⟩, hf⟩
    exact ⟨m, hm, fun x => by rw [hf x, hg x, signVal_boolParity]⟩
  · rintro ⟨m, hm, hf⟩
    refine ⟨fun x => boolParity fun i => m i x, ⟨m, hm, fun _ => rfl⟩, fun x => ?_⟩
    rw [hf x, signVal_boolParity]

/-- Every `k`-monotone Boolean function is `k`-alternating. -/
theorem IsKMonotone.isKAlternating {n k : ℕ} {f : BooleanFunction n} (hf : IsKMonotone k f) :
    IsKAlternating k f := by
  obtain ⟨m, hm, hEq⟩ := hf
  exact (blais_kAlternating_iff k f).mpr ⟨false, m, hm, fun x => by simp [hEq x]⟩

/-- Every `n`-variable Boolean function is `(n + 1)`-monotone. -/
theorem all_boolean_isKMonotone_succ {n : ℕ} (f : BooleanFunction n) :
    IsKMonotone (n + 1) f := by
  obtain ⟨b, m, hm, hf⟩ := (blais_kAlternating_iff n f).mp (alternatingNumber_le_dim f)
  let m' : Fin (n + 1) → BooleanFunction n := Fin.cons (fun _ => b) m
  refine ⟨m', ?_, fun x => ?_⟩
  · intro i
    refine Fin.cases ?_ hm i
    exact monotone_const
  · have hpar : boolParity (fun i : Fin (n + 1) => m' i x) =
        xor b (boolParity fun i : Fin n => m i x) := by
      have hcard :
          (Finset.univ.filter fun i : Fin (n + 1) => m' i x = true).card =
          b.toNat + (Finset.univ.filter fun i : Fin n => m i x = true).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp only [m', Fin.cons_zero, Fin.cons_succ]
        cases b <;> simp
      simp only [boolParity, hcard]
      cases b <;> cases h : (Finset.univ.filter fun i : Fin n => m i x = true).card % 2 with
      | zero => simp [Nat.add_mod, h]
      | succ r =>
        have hr : (Finset.univ.filter fun i : Fin n => m i x = true).card % 2 < 2 :=
          Nat.mod_lt _ (by norm_num)
        have : r = 0 := by omega
        subst this
        simp [Nat.add_mod, h]
    rw [hpar, ← hf x]

/-! ### Negation complexity and Markov's Theorem -/

/-- Number of negation (`Op.not`) gates in a De Morgan straight-line program. -/
def negationCountProgram {n : ℕ} : ∀ {g : ℕ}, Program Boolean.signature n g → ℕ
  | _, .empty => 0
  | _, .gate p line => negationCountProgram p + if line.op = .not then 1 else 0

/-- Number of negation gates in a De Morgan Boolean circuit. -/
def negationCount {n o : ℕ} (c : Circuit Boolean.signature n o) : ℕ :=
  negationCountProgram c.program

/-- The negation complexity `N(f)` of a Boolean function: minimum number of negation gates in any
De Morgan circuit computing `f`. -/
noncomputable def negationComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  sInf {t : ℕ | ∃ c : Circuit Boolean.signature n 1,
    c.Computes Boolean.interpretation (single f) ∧ negationCount c ≤ t}

/-- Helper: trace at the last gate wire of `p.gate line`. -/
private theorem trace_gate_last_wire {n g : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (x : BitString n) :
    (p.gate line).trace Boolean.interpretation x (.gate (Fin.last g)) =
      Boolean.interpretation line.op (fun a => p.trace Boolean.interpretation x (line.wires a)) :=
  Program.eval_gate_last p line Boolean.interpretation x

/-- Helper: trace at an earlier gate wire of `p.gate line`. -/
private theorem trace_gate_castSucc_wire {n g : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (x : BitString n) (j : Fin g) :
    (p.gate line).trace Boolean.interpretation x (.gate j.castSucc) =
      p.trace Boolean.interpretation x (.gate j) :=
  Program.trace_gate_castSucc p line Boolean.interpretation x (.gate j)

private theorem interpretation_const (b : Bool) (x : Fin 0 → Bool) :
    Boolean.interpretation (.const b) x = b := rfl

private theorem interpretation_not (x : Fin 1 → Bool) :
    Boolean.interpretation .not x = !x 0 := rfl

private theorem interpretation_and (x : Fin 2 → Bool) :
    Boolean.interpretation .and x = (x 0 && x 1) := rfl

private theorem interpretation_or (x : Fin 2 → Bool) :
    Boolean.interpretation .or x = (x 0 || x 1) := rfl

/-- A program with zero negation gates computes a monotone function on every wire. -/
private theorem trace_monotone_of_negationCountProgram_eq_zero {n g : ℕ}
    (p : Program Boolean.signature n g) (hp : negationCountProgram p = 0) (w : Wire n g) :
    Monotone (fun x => p.trace Boolean.interpretation x w) := by
  induction p with
  | empty =>
    cases w with
    | input i => exact fun x y hxy => hxy i
    | gate j => exact j.elim0
  | gate q line ih =>
    simp only [negationCountProgram] at hp
    have hq0 : negationCountProgram q = 0 := by omega
    have hnot : line.op ≠ .not := by
      intro h; simp [h] at hp
    cases w with
    | input i => exact fun x y hxy => hxy i
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro x y hxy
        dsimp only
        rw [trace_gate_last_wire, trace_gate_last_wire]
        have harg : ∀ a, q.trace Boolean.interpretation x (line.wires a) ≤
            q.trace Boolean.interpretation y (line.wires a) :=
          fun a => ih hq0 (line.wires a) hxy
        rcases line with ⟨op, wires⟩
        dsimp only at hnot harg ⊢
        cases op with
        | const b => simp [interpretation_const]
        | not => exact (hnot rfl).elim
        | and =>
          have h0 := harg 0
          have h1 := harg 1
          simp only [interpretation_and]
          cases hx0 : q.trace Boolean.interpretation x (wires 0) <;>
            cases hx1 : q.trace Boolean.interpretation x (wires 1) <;>
            cases hy0 : q.trace Boolean.interpretation y (wires 0) <;>
            cases hy1 : q.trace Boolean.interpretation y (wires 1) <;>
            simp_all
        | or =>
          have h0 := harg 0
          have h1 := harg 1
          simp only [interpretation_or]
          cases hx0 : q.trace Boolean.interpretation x (wires 0) <;>
            cases hx1 : q.trace Boolean.interpretation x (wires 1) <;>
            cases hy0 : q.trace Boolean.interpretation y (wires 0) <;>
            cases hy1 : q.trace Boolean.interpretation y (wires 1) <;>
            simp_all
      · intro x y hxy
        dsimp only
        rw [trace_gate_castSucc_wire, trace_gate_castSucc_wire]
        exact ih hq0 (.gate j') hxy

/-- Replace a single gate in a program by a constant gate `b`. -/
private def replaceGateWithConst {n : ℕ} :
    ∀ {g : ℕ}, Program Boolean.signature n g → Fin g → Bool → Program Boolean.signature n g
  | _, .empty, idx, _ => idx.elim0
  | _ + 1, .gate p line, idx, b =>
    Fin.lastCases
      (.gate p ⟨.const b, Fin.elim0⟩)
      (fun j => .gate (replaceGateWithConst p j b) line)
      idx

/-- Replacing a `.not` gate with a constant strictly decreases `negationCountProgram` by `1`. -/
private theorem negationCountProgram_replaceGateWithConst {n : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (idx : Fin g) (b : Bool),
      (p.lines idx).op = .not →
      negationCountProgram (replaceGateWithConst p idx b) + 1 = negationCountProgram p
  | _, .empty, idx, _, _ => idx.elim0
  | g + 1, .gate p line, idx, b, hnot => by
    revert hnot
    refine Fin.lastCases ?_ (fun j => ?_) idx <;> intro hnot
    · simp only [replaceGateWithConst, Fin.lastCases_last, negationCountProgram]
      have hline : line.op = .not := by
        simpa [Program.lines, Fin.lastCases_last] using hnot
      simp [hline]
    · simp only [replaceGateWithConst, Fin.lastCases_castSucc, negationCountProgram]
      have hnot' : (p.lines j).op = .not := by
        simpa [Program.lines, Fin.lastCases_castSucc] using hnot
      have ih := negationCountProgram_replaceGateWithConst p j b hnot'
      omega

/-- Every program with at least one `.not` gate has a first `.not` gate, before which all wires
are monotone. -/
private theorem exists_first_not_gate {n : ℕ} :
    ∀ {g : ℕ} (p : Program Boolean.signature n g),
      0 < negationCountProgram p →
      ∃ (idx : Fin g) (h : BooleanFunction n),
        Monotone h ∧ (p.lines idx).op = .not ∧
        ∀ (x : BitString n) (w : Wire n g),
          p.trace Boolean.interpretation x w =
            (replaceGateWithConst p idx (!h x)).trace Boolean.interpretation x w
  | _, .empty, hp => by simp [negationCountProgram] at hp
  | g + 1, .gate p line, hp => by
    by_cases hq : 0 < negationCountProgram p
    · obtain ⟨idx, h, hmono, hnot, heval⟩ := exists_first_not_gate p hq
      refine ⟨idx.castSucc, h, hmono, by simpa [Program.lines] using hnot, fun x w => ?_⟩
      simp only [replaceGateWithConst, Fin.lastCases_castSucc]
      cases w with
      | input i => rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [trace_gate_last_wire, trace_gate_last_wire]
          congr 1
          funext a
          exact heval x (line.wires a)
        · rw [trace_gate_castSucc_wire, trace_gate_castSucc_wire]
          exact heval x (.gate j')
    · have hq0 : negationCountProgram p = 0 := by omega
      have hline : line.op = .not := by
        simp only [negationCountProgram, hq0, zero_add] at hp
        by_contra hne
        simp [hne] at hp
      let w0 : Wire n g := line.wires ⟨0, by simp [hline]⟩
      refine ⟨Fin.last g, fun x => p.trace Boolean.interpretation x w0,
        trace_monotone_of_negationCountProgram_eq_zero p hq0 w0,
        by simpa [Program.lines] using hline, fun x w => ?_⟩
      simp only [replaceGateWithConst, Fin.lastCases_last]
      cases w with
      | input i => rfl
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [trace_gate_last_wire, trace_gate_last_wire]
          rcases line with ⟨op, wires⟩
          dsimp only at hline w0
          subst hline
          rfl
        · rw [trace_gate_castSucc_wire, trace_gate_castSucc_wire]

/-- **Lower bound half of Markov's theorem**: any function computed by a De Morgan circuit with at
most `t` negation gates has alternating number at most `2 ^ (t + 1) - 1`. -/
theorem alternatingNumber_le_of_negationCount_le {n : ℕ} :
    ∀ (t : ℕ) {f : BooleanFunction n} (c : Circuit Boolean.signature n 1),
      c.Computes Boolean.interpretation (single f) →
      negationCount c ≤ t →
      alternatingNumber f ≤ 2 ^ (t + 1) - 1 := by
  intro t
  induction t with
  | zero =>
    intro f c hc hneg
    have h0 : negationCountProgram c.program = 0 := Nat.le_zero.mp hneg
    have hmono : Monotone f := by
      intro x y hxy
      have hx := congrFun (hc x) 0
      have hy := congrFun (hc y) 0
      simp only [Circuit.eval, Function.comp_apply, single] at hx hy
      rw [← hx, ← hy]
      exact trace_monotone_of_negationCountProgram_eq_zero c.program h0 (c.outputs 0) hxy
    simpa using alternatingNumber_le_one_of_monotone hmono
  | succ t ih =>
    intro f c hc hneg
    by_cases hle : negationCount c ≤ t
    · exact (ih c hc hle).trans (by
        have : 2 ^ (t + 1) ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    · have hpos : 0 < negationCountProgram c.program := by
        dsimp [negationCount] at hle
        omega
      obtain ⟨idx, h, hmono, hnot, heval⟩ := exists_first_not_gate c.program hpos
      let cTrue : Circuit Boolean.signature n 1 :=
        ⟨replaceGateWithConst c.program idx true, c.outputs⟩
      let cFalse : Circuit Boolean.signature n 1 :=
        ⟨replaceGateWithConst c.program idx false, c.outputs⟩
      let fTrue : BooleanFunction n := fun x => cTrue.eval Boolean.interpretation x 0
      let fFalse : BooleanFunction n := fun x => cFalse.eval Boolean.interpretation x 0
      have hcTrue : cTrue.Computes Boolean.interpretation (single fTrue) :=
        fun x => funext fun i => by fin_cases i; rfl
      have hcFalse : cFalse.Computes Boolean.interpretation (single fFalse) :=
        fun x => funext fun i => by fin_cases i; rfl
      have hnegTrue : negationCount cTrue ≤ t := by
        have := negationCountProgram_replaceGateWithConst c.program idx true hnot
        dsimp [negationCount, cTrue] at hneg ⊢
        omega
      have hnegFalse : negationCount cFalse ≤ t := by
        have := negationCountProgram_replaceGateWithConst c.program idx false hnot
        dsimp [negationCount, cFalse] at hneg ⊢
        omega
      have haTrue := ih cTrue hcTrue hnegTrue
      have haFalse := ih cFalse hcFalse hnegFalse
      rw [alternatingNumber_le_iff]
      intro l hl
      let l₀ := l.takeWhile (fun x => !h x)
      let l₁ := l.dropWhile (fun x => !h x)
      have hsplit : l = l₀ ++ l₁ := (List.takeWhile_append_dropWhile).symm
      have hl₀_pw : l₀.Pairwise (· < ·) := (List.pairwise_append.mp (hsplit ▸ hl)).1
      have hl₁_pw : l₁.Pairwise (· < ·) := (List.pairwise_append.mp (hsplit ▸ hl)).2.1
      have hl₀_h : ∀ x ∈ l₀, h x = false := by
        have htw : ∀ (xs : List (BitString n)) {x},
            x ∈ xs.takeWhile (fun z => !h z) → (!h x) = true := by
          intro xs
          induction xs with
          | nil => simp
          | cons a tl ih_xs =>
            intro x hx
            rw [List.takeWhile_cons] at hx
            split_ifs at hx with ha
            · rcases List.mem_cons.mp hx with rfl | hmem
              · exact ha
              · exact ih_xs hmem
            · simp at hx
        intro x hx
        have := htw l hx
        cases hxu : h x <;> simp_all
      have hl₁_h : ∀ x ∈ l₁, h x = true := by
        intro x hx
        cases hdrop : l₁ with
        | nil => rw [hdrop] at hx; simp at hx
        | cons u rest =>
          have hu : h u = true := by
            have hdw := List.head_dropWhile_not (p := fun z => !h z) (l := l) (by simp [l₁, hdrop])
            simp only [l₁, hdrop, List.head_cons] at hdw
            cases hhu : h u <;> simp_all
          rw [hdrop] at hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hu
          · have hpw' : (u :: rest).Pairwise (· < ·) := hdrop ▸ hl₁_pw
            have hux : u < x := (List.pairwise_cons.mp hpw').1 x hmem
            exact le_antisymm (Bool.le_true _) (hu ▸ hmono hux.le)
      have hcongr₀ : alternatingCount f l₀ = alternatingCount fTrue l₀ := by
        refine alternatingCount_congr fun x hx => ?_
        have hfx := congrFun (hc x) 0
        simp only [Circuit.eval, Function.comp_apply, single] at hfx
        rw [← hfx, heval x (c.outputs 0), hl₀_h x hx]
        rfl
      have hcongr₁ : alternatingCount f l₁ = alternatingCount fFalse l₁ := by
        refine alternatingCount_congr fun x hx => ?_
        have hfx := congrFun (hc x) 0
        simp only [Circuit.eval, Function.comp_apply, single] at hfx
        rw [← hfx, heval x (c.outputs 0), hl₁_h x hx]
        rfl
      have hbound₀ := alternatingCount_le_alternatingNumber fTrue hl₀_pw
      have hbound₁ := alternatingCount_le_alternatingNumber fFalse hl₁_pw
      have hpow : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
      have hpow2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ]; ring
      calc alternatingCount f l
          = alternatingCount f (l₀ ++ l₁) := by rw [← hsplit]
        _ ≤ alternatingCount f l₀ + alternatingCount f l₁ + 1 :=
            alternatingCount_append_le f l₀ l₁
        _ = alternatingCount fTrue l₀ + alternatingCount fFalse l₁ + 1 := by
            rw [hcongr₀, hcongr₁]
        _ ≤ (2 ^ (t + 1) - 1) + (2 ^ (t + 1) - 1) + 1 := by omega
        _ = 2 ^ (t + 2) - 1 := by omega

/-! ### Upper bound of Markov's Theorem via negation-budget synthesis -/

/-- `NegSynth n s t k` means `t` can be synthesized from `s` using at most `k` negation gates
(with arbitrary constants, AND, and OR gates). -/
private def NegSynth (n : ℕ) (s t : Set (BooleanFunction n)) (k : ℕ) : Prop :=
  ∀ (g₁ : ℕ) (p₁ : Program Boolean.signature n g₁),
    s ⊆ available Boolean.interpretation p₁ →
    ∃ (g₂ : ℕ) (p₂ : Program Boolean.signature n g₂),
      negationCountProgram p₂ ≤ negationCountProgram p₁ + k ∧
      available Boolean.interpretation p₁ ⊆ available Boolean.interpretation p₂ ∧
      t ⊆ available Boolean.interpretation p₂

private theorem negSynth_of_subset {n : ℕ} {s t : Set (BooleanFunction n)} (h : t ⊆ s) :
    NegSynth n s t 0 :=
  fun g p hp => ⟨g, p, by omega, Set.Subset.rfl, h.trans hp⟩

private theorem negSynth_of_mem {n : ℕ} {s : Set (BooleanFunction n)} {f : BooleanFunction n}
    (hf : f ∈ s) : NegSynth n s {f} 0 :=
  negSynth_of_subset (Set.singleton_subset_iff.mpr hf)

private theorem negSynth_mono {n : ℕ} {s s' t t' : Set (BooleanFunction n)} {a b : ℕ}
    (h : NegSynth n s t a) (hs : s ⊆ s') (ht : t' ⊆ t) (hab : a ≤ b) :
    NegSynth n s' t' b := by
  intro g₁ p₁ hp₁
  obtain ⟨g₂, p₂, hneg, hkeep, hout⟩ := h g₁ p₁ (hs.trans hp₁)
  exact ⟨g₂, p₂, by omega, hkeep, ht.trans hout⟩

private theorem negSynth_comp {n : ℕ} {s t t₁ : Set (BooleanFunction n)} {a b : ℕ}
    (h : NegSynth n s t a) (h' : NegSynth n (s ∪ t) t₁ b) :
    NegSynth n s (t ∪ t₁) (a + b) := by
  intro g₁ p₁ hp₁
  obtain ⟨g₂, p₂, hneg₂, hkeep₂, ht₂⟩ := h g₁ p₁ hp₁
  obtain ⟨g₃, p₃, hneg₃, hkeep₃, hu₃⟩ := h' g₂ p₂ (Set.union_subset (hp₁.trans hkeep₂) ht₂)
  exact ⟨g₃, p₃, by omega, hkeep₂.trans hkeep₃, Set.union_subset (ht₂.trans hkeep₃) hu₃⟩

private theorem negSynth_trans {n : ℕ} {s t t₁ : Set (BooleanFunction n)} {a b : ℕ}
    (h : NegSynth n s t a) (h' : NegSynth n (s ∪ t) t₁ b) :
    NegSynth n s t₁ (a + b) :=
  negSynth_mono (negSynth_comp h h') Set.Subset.rfl Set.subset_union_right le_rfl

private theorem negSynth_gate {n : ℕ} {s : Set (BooleanFunction n)} (op : Boolean.Op)
    (args : Fin (Boolean.signature.Arity op) → BooleanFunction n)
    (hargs : ∀ i, args i ∈ s) :
    NegSynth n s {fun x => Boolean.interpretation op (fun i => args i x)}
      (if op = .not then 1 else 0) := by
  intro g₁ p₁ hp₁
  classical
  choose wires hw using fun i => mem_available.mp (hp₁ (hargs i))
  let line : Line Boolean.signature n g₁ := ⟨op, wires⟩
  refine ⟨g₁ + 1, p₁.gate line, le_rfl, ?_, ?_⟩
  · intro f hf
    obtain ⟨w, hw'⟩ := mem_available.mp hf
    exact mem_available.mpr
      ⟨w.castSucc, fun x => (Program.trace_gate_castSucc _ _ _ _ _).trans (hw' x)⟩
  · rw [Set.singleton_subset_iff, mem_available]
    refine ⟨.gate (Fin.last g₁), fun x => (Program.eval_gate_last p₁ line _ x).trans ?_⟩
    change Boolean.interpretation op (fun i => p₁.trace Boolean.interpretation x (wires i)) = _
    simp only [hw]

private theorem negSynth_const {n : ℕ} {s : Set (BooleanFunction n)} (b : Bool) :
    NegSynth n s {fun _ => b} 0 := by
  have h := negSynth_gate (s := s) (.const b) (fun i => i.elim0) (fun i => i.elim0)
  simpa [interpretation_const] using h

private theorem negSynth_and {n : ℕ} {s : Set (BooleanFunction n)} {f g : BooleanFunction n}
    (hf : NegSynth n s {f} 0) (hg : NegSynth n s {g} 0) :
    NegSynth n s {fun x => f x && g x} 0 := by
  have hfg : NegSynth n s ({f} ∪ {g}) 0 :=
    negSynth_comp hf (negSynth_mono hg Set.subset_union_left Set.Subset.rfl le_rfl)
  have hstep : NegSynth n (s ∪ ({f} ∪ {g})) {fun x => f x && g x} 0 := by
    have h := negSynth_gate (s := s ∪ ({f} ∪ {g})) .and
      (fun i => if i.1 = 0 then f else g) (fun i => by fin_cases i <;> simp)
    simpa [interpretation_and] using h
  exact negSynth_trans hfg hstep

private theorem negSynth_or {n : ℕ} {s : Set (BooleanFunction n)} {f g : BooleanFunction n}
    (hf : NegSynth n s {f} 0) (hg : NegSynth n s {g} 0) :
    NegSynth n s {fun x => f x || g x} 0 := by
  have hfg : NegSynth n s ({f} ∪ {g}) 0 :=
    negSynth_comp hf (negSynth_mono hg Set.subset_union_left Set.Subset.rfl le_rfl)
  have hstep : NegSynth n (s ∪ ({f} ∪ {g})) {fun x => f x || g x} 0 := by
    have h := negSynth_gate (s := s ∪ ({f} ∪ {g})) .or
      (fun i => if i.1 = 0 then f else g) (fun i => by fin_cases i <;> simp)
    simpa [interpretation_or] using h
  exact negSynth_trans hfg hstep

private theorem negSynth_not {n : ℕ} {s : Set (BooleanFunction n)} {f : BooleanFunction n}
    (hf : NegSynth n s {f} 0) : NegSynth n s {fun x => !f x} 1 := by
  have hstep : NegSynth n (s ∪ {f}) {fun x => !f x} 1 := by
    have := negSynth_gate (s := s ∪ {f}) .not (fun _ => f) (fun _ => by simp)
    simpa [interpretation_not] using this
  simpa using negSynth_trans hf hstep

/-- Every monotone Boolean function can be synthesized from the inputs with `0` negation gates. -/
private theorem negSynth_monotone {n : ℕ} {f : BooleanFunction n} (hf : Monotone f) :
    NegSynth n (inputs n) {f} 0 := by
  classical
  have hand_finset : ∀ (S : Finset (Fin n)),
      NegSynth n (inputs n) {fun x => decide (∀ i ∈ S, x i = true)} 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa using (negSynth_const (s := inputs n) true)
    | @insert i S hi ih =>
      have hi_in : NegSynth n (inputs n) {fun x : BitString n => x i} 0 :=
        negSynth_of_mem ⟨i, rfl⟩
      have hcomb := negSynth_and hi_in ih
      have heq : (fun x : BitString n => x i && decide (∀ j ∈ S, x j = true)) =
          fun x => decide (∀ j ∈ insert i S, x j = true) := by
        funext x
        simp
      rwa [heq] at hcomb
  have hor_finset : ∀ (T : Finset (BitString n)),
      NegSynth n (inputs n)
        {fun x => decide (∃ y ∈ T, ∀ i, y i = true → x i = true)} 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      simpa using (negSynth_const (s := inputs n) false)
    | @insert y T hy ih =>
      let Sy : Finset (Fin n) := Finset.univ.filter fun i => y i = true
      have hy_conj : NegSynth n (inputs n) {fun x => decide (∀ i, y i = true → x i = true)} 0 := by
        have h := hand_finset Sy
        have heq : (fun x : BitString n => decide (∀ i ∈ Sy, x i = true)) =
            fun x => decide (∀ i, y i = true → x i = true) := by
          funext x
          simp [Sy]
        rwa [heq] at h
      have hcomb := negSynth_or hy_conj ih
      have heq : (fun x : BitString n =>
          decide (∀ i, y i = true → x i = true) ||
            decide (∃ z ∈ T, ∀ i, z i = true → x i = true)) =
          fun x => decide (∃ z ∈ insert y T, ∀ i, z i = true → x i = true) := by
        funext x
        simp
      rwa [heq] at hcomb
  let T : Finset (BitString n) := Finset.univ.filter fun y => f y = true
  have hT := hor_finset T
  have heq : (fun x : BitString n => decide (∃ y ∈ T, ∀ i, y i = true → x i = true)) = f := by
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hfy : f y = true := (Finset.mem_filter.mp hy).2
      have hle : y ≤ x := fun i => by
        cases hyi : y i
        · exact Bool.false_le _
        · rw [hyx i hyi]
      exact le_antisymm (Bool.le_true _) (hfy ▸ hf hle)
    · intro hfx
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩, fun _ h => h⟩
  rwa [heq] at hT

/-- Binary extraction: if `r x < 2 ^ (t + 1)` and every threshold predicate `k ≤ r x` is
synthesizable with `0` negations from `s`, then `Odd (r x)` is synthesizable with `≤ t`
negations from `s`. -/
private theorem negSynth_odd_of_thresholds {n : ℕ} :
    ∀ (t : ℕ) (s : Set (BooleanFunction n)) (r : BitString n → ℕ),
      (∀ x, r x < 2 ^ (t + 1)) →
      (∀ k, k < 2 ^ (t + 1) → NegSynth n s {fun x => decide (k ≤ r x)} 0) →
      NegSynth n s {fun x => decide (Odd (r x))} t := by
  intro t
  induction t with
  | zero =>
    intro s r hlt hthr
    have h1 := hthr 1 (by norm_num)
    have heq : (fun x => decide (1 ≤ r x)) = fun x => decide (Odd (r x)) := by
      funext x
      have hx := hlt x
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      simp only [Nat.odd_iff]
      omega
    rwa [heq] at h1
  | succ t ih =>
    intro s r hlt hthr
    let M := 2 ^ (t + 1)
    have hM2 : 2 ^ (t + 2) = 2 * M := by dsimp [M]; rw [pow_succ]; ring
    have hM_lt : M < 2 ^ (t + 2) := by
      have hpos : 0 < M := Nat.two_pow_pos (t + 1)
      omega
    let hi : BooleanFunction n := fun x => decide (M ≤ r x)
    let nhi : BooleanFunction n := fun x => !hi x
    have hnhi : NegSynth n s {nhi} 1 := negSynth_not (hthr M hM_lt)
    let r' : BitString n → ℕ := fun x => r x % M
    have hr'_lt : ∀ x, r' x < 2 ^ (t + 1) :=
      fun x => Nat.mod_lt (r x) (Nat.two_pow_pos (t + 1))
    have hthr' : ∀ k, k < 2 ^ (t + 1) →
        NegSynth n (s ∪ {nhi}) {fun x => decide (k ≤ r' x)} 0 := by
      intro k hk
      have hk1 : NegSynth n (s ∪ {nhi}) {fun x => decide (k ≤ r x)} 0 :=
        negSynth_mono (hthr k (hk.trans hM_lt)) Set.subset_union_left Set.Subset.rfl le_rfl
      have hk2 : NegSynth n (s ∪ {nhi}) {fun x => decide (M + k ≤ r x)} 0 :=
        negSynth_mono (hthr (M + k) (by omega))
          Set.subset_union_left Set.Subset.rfl le_rfl
      have hnhi_mem : NegSynth n (s ∪ {nhi}) {nhi} 0 := negSynth_of_mem (by simp)
      have hcomb := negSynth_or (negSynth_and hk1 hnhi_mem) hk2
      have heq : (fun x => (decide (k ≤ r x) && nhi x) || decide (M + k ≤ r x)) =
          fun x => decide (k ≤ r' x) := by
        funext x
        have hrx : r x < 2 * M := hM2 ▸ hlt x
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, nhi, hi,
          Bool.not_eq_true', decide_eq_false_iff_not, not_le, r']
        by_cases hge : M ≤ r x
        · have hmod : r x % M = r x - M := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          omega
        · have hmod : r x % M = r x := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
          omega
      rwa [heq] at hcomb
    have hrec := ih (s ∪ {nhi}) r' hr'_lt hthr'
    have hfinal : NegSynth n s {fun x => decide (Odd (r' x))} (1 + t) :=
      negSynth_trans hnhi hrec
    have hodd : (fun x => decide (Odd (r' x))) = fun x => decide (Odd (r x)) := by
      funext x
      have hdiv : 2 ∣ M := by
        dsimp [M]; rw [pow_succ]; exact dvd_mul_left 2 _
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, Nat.odd_iff, Nat.odd_iff]
      have hmod2 : (r x % M) % 2 = r x % 2 := Nat.mod_mod_of_dvd (r x) hdiv
      simp [r', hmod2]
    rw [hodd, add_comm] at hfinal
    exact hfinal

/-- **Upper bound half of Markov's theorem**: if `f(0ⁿ) = false` and `a(f) ≤ 2 ^ (t + 1) - 1`,
then `f` can be computed by a De Morgan circuit with at most `t` negation gates. -/
theorem exists_circuit_negationCount_le {n t : ℕ} {f : BooleanFunction n}
    (hf0 : f (fun _ => false) = false) (ha : alternatingNumber f ≤ 2 ^ (t + 1) - 1) :
    ∃ c : Circuit Boolean.signature n 1,
      c.Computes Boolean.interpretation (single f) ∧ negationCount c ≤ t := by
  have hlt : ∀ x, altRank f x < 2 ^ (t + 1) := by
    intro x
    have h1 := altRank_le_alternatingNumber f x
    have h2 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
    omega
  have hthr : ∀ k, k < 2 ^ (t + 1) →
      NegSynth n (inputs n) {fun x => decide (k ≤ altRank f x)} 0 := by
    intro k _
    refine negSynth_monotone fun x y hxy => ?_
    have hm := altRank_monotone f hxy
    by_cases hk : k ≤ altRank f x
    · simp [hk, le_trans hk hm]
    · simp [hk]
  have hsyn := negSynth_odd_of_thresholds t (inputs n) (altRank f) hlt hthr
  have hfeq : (fun x => decide (Odd (altRank f x))) = f := by
    funext x
    rw [eval_eq_xor_odd_altRank f x, hf0]
    simp
  rw [hfeq] at hsyn
  obtain ⟨g, p, hneg, _, hout⟩ := hsyn 0 .empty (inputs_subset_available .empty)
  obtain ⟨w, hw⟩ := mem_available.mp (hout (Set.mem_singleton f))
  refine ⟨⟨p, fun _ => w⟩, fun x => funext fun i => ?_, ?_⟩
  · fin_cases i
    simpa [Circuit.eval, single] using hw x
  · simpa [negationCount, negationCountProgram] using hneg

/-- **Markov's Theorem**: for every Boolean function
`f : {0, 1}ⁿ → {0, 1}` that is not identically `0` with `f(0ⁿ) = 0`, the minimum number of negation
gates required to compute `f` is `⌈log₂ (a(f) + 1)⌉ - 1`. -/
theorem markov_theorem {n : ℕ} {f : BooleanFunction n}
    (hf0 : f (fun _ => false) = false) (hfne : ∃ x, f x = true) :
    negationComplexity f = Nat.clog 2 (alternatingNumber f + 1) - 1 := by
  have ha1 : 1 ≤ alternatingNumber f := one_le_alternatingNumber_of_ne_zero hf0 hfne
  have hclog1 : 1 ≤ Nat.clog 2 (alternatingNumber f + 1) := by
    have : 1 < alternatingNumber f + 1 := by omega
    exact Nat.clog_pos (by norm_num) this
  set t := Nat.clog 2 (alternatingNumber f + 1) - 1 with ht_def
  have ht1 : t + 1 = Nat.clog 2 (alternatingNumber f + 1) := by omega
  have hupper_le : alternatingNumber f ≤ 2 ^ (t + 1) - 1 := by
    have hpow := Nat.le_pow_clog (b := 2) (by norm_num) (alternatingNumber f + 1)
    rw [← ht1] at hpow
    omega
  have hmem : t ∈ {k : ℕ | ∃ c : Circuit Boolean.signature n 1,
      c.Computes Boolean.interpretation (single f) ∧ negationCount c ≤ k} :=
    exists_circuit_negationCount_le hf0 hupper_le
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨t, hmem⟩ ?_)
  rintro k ⟨c, hc, hck⟩
  have ha_le := alternatingNumber_le_of_negationCount_le k c hc hck
  have hpow : alternatingNumber f + 1 ≤ 2 ^ (k + 1) := by
    have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    omega
  have hclog_le : Nat.clog 2 (alternatingNumber f + 1) ≤ k + 1 :=
    Nat.clog_le_of_le_pow hpow
  omega

end CslibFrontier.Computability.Circuit.Boolean.NegationComplexity
