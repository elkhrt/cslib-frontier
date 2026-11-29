/-
Adapted Lean 4 library module, licensed under CC-BY-4.0
(https://creativecommons.org/licenses/by/4.0/).
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Discrepancy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternation-depth decision lists and blocky-matrix discrepancy bounds

This module provides a self-contained textbook formalization of Boolean decision lists with
explicit alternation depth and layer decompositions, together with the Cauchy-Schwarz discrepancy
bound on blocky families of combinatorial rectangles.

## Main definitions

* `CslibFrontier.Computability.DecisionListEntry`: a single entry `(query, trigger, output)`.
* `CslibFrontier.Computability.DecisionList`: an ordered list of entries with a `default` output.
* `CslibFrontier.Computability.DecisionList.eval`, `size`, `altDepth`, `trim`, `groupLayers`,
  `layers`: semantics, alternation depth, trailing-entry trimming, and alternating layer partition.
* `CslibFrontier.Computability.IsBlockyFamily`, `IsBlockyMatrix`: finite families of combinatorial
  rectangles whose row sets and column sets are both pairwise disjoint.
* `CslibFrontier.Computability.advantage`: correlation advantage `|∑ p ∈ S, (-1)^{f p}|` of a
  Boolean function `f` over a finite set `S : Finset (X × Y)`.

## Main results

* `CslibFrontier.Computability.DecisionList.trim_eval`, `trim_altDepth`, `layers_length`:
  correctness of trailing-entry normalization and the exact layer decomposition.
* `CslibFrontier.Computability.advantage_rect_le_card_mul_discrepancy`: combinatorial-rectangle
  advantage bound via uniform-distribution discrepancy (`Cslib.Communication.discrepancy`).
* `CslibFrontier.Computability.advantage_blocky_le`: for any blocky matrix `q`, the uniform
  advantage of `f` on `{p | q p = true}` is at most `|X| · |Y| · √(Disc_U(f))`.
-/

@[expose] public section

namespace CslibFrontier.Computability

open Cslib Cslib.BitString Cslib.Probability Finset

/-! ### Blocky families of combinatorial rectangles -/

/-- A combinatorial rectangle `A × B` is `b`-monochromatic for `f`. -/
def IsMonochromaticRect {X Y : Type*} (f : X × Y → Bool) (b : Bool)
    (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, f (x, y) = b

/-- A finite blocky family of combinatorial rectangles: a family `i ↦ A i × B i` whose row sets
`A i` are pairwise disjoint and whose column sets `B i` are pairwise disjoint. -/
def IsBlockyFamily {X Y ι : Type*} (A : ι → Set X) (B : ι → Set Y) : Prop :=
  Pairwise (fun i j => Disjoint (A i) (A j)) ∧ Pairwise (fun i j => Disjoint (B i) (B j))

/-- A Boolean matrix `f : X × Y → Bool` is a blocky matrix if its `true` entries are partitioned by
a finite blocky family of rectangles. -/
def IsBlockyMatrix {X Y : Type*} (f : X × Y → Bool) : Prop :=
  ∃ (m : ℕ) (A : Fin m → Set X) (B : Fin m → Set Y),
    IsBlockyFamily A B ∧ ∀ p : X × Y, f p = true ↔ ∃ i : Fin m, p.1 ∈ A i ∧ p.2 ∈ B i

/-! ### Discrepancy advantage on rectangles and blocky matrices -/

/-- The advantage `|#{p ∈ S | f p = true} - #{p ∈ S | f p = false}|` of `f : X × Y → Bool`
on a finite set `S : Finset (X × Y)`. -/
noncomputable def advantage {X Y : Type*}
    (S : Finset (X × Y)) (f : X × Y → Bool) : ℝ :=
  |∑ p ∈ S, signVal (f p)|

/-- `advantage S f` equals `|#{p ∈ S | f p = true} - #{p ∈ S | f p = false}|`. -/
theorem advantage_eq_abs_sub {X Y : Type*} (S : Finset (X × Y)) (f : X × Y → Bool) :
    advantage S f =
      |((S.filter fun p => f p = true).card : ℝ) - ((S.filter fun p => f p = false).card : ℝ)| := by
  classical
  have hsum : ∑ p ∈ S, signVal (f p) =
      ((S.filter fun p => f p = false).card : ℝ) - ((S.filter fun p => f p = true).card : ℝ) := by
    have hpt : ∀ p ∈ S, signVal (f p) =
        (if f p = false then (1 : ℝ) else 0) - (if f p = true then (1 : ℝ) else 0) := by
      intro p _
      cases f p <;> simp [signVal]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  unfold advantage
  rw [hsum, abs_sub_comm]

/-- Trivial upper bound: `advantage S f ≤ S.card`. -/
theorem advantage_le_card {X Y : Type*} (S : Finset (X × Y)) (f : X × Y → Bool) :
    advantage S f ≤ (S.card : ℝ) := by
  unfold advantage
  calc |∑ p ∈ S, signVal (f p)|
      ≤ ∑ p ∈ S, |signVal (f p)| := Finset.abs_sum_le_sum_abs ..
    _ = ∑ _p ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun p _ => by simp
    _ = (S.card : ℝ) := by simp

/-- On a monochromatic set `S`, `advantage S f = S.card`. -/
theorem advantage_eq_card_of_mono {X Y : Type*} {S : Finset (X × Y)} {f : X × Y → Bool} {b : Bool}
    (hmono : ∀ p ∈ S, f p = b) : advantage S f = (S.card : ℝ) := by
  unfold advantage
  have hsum : ∑ p ∈ S, signVal (f p) = (S.card : ℝ) * signVal b := by
    rw [Finset.sum_congr rfl fun p hp => by rw [hmono p hp], Finset.sum_const, nsmul_eq_mul]
  rw [hsum, abs_mul, abs_signVal, mul_one, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Advantage on a combinatorial rectangle `A ×ˢ B` is bounded by `|X| · |Y| · Disc_U(f)`. -/
theorem advantage_rect_le_card_mul_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X × Y → Bool) (A : Finset X) (B : Finset Y) :
    advantage (A ×ˢ B) f ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) *
        Cslib.Communication.discrepancy (PMF.uniformOfFintype (X × Y)) (Function.curry f) := by
  have hdisc := Cslib.Communication.abs_sum_le_discrepancy
    (PMF.uniformOfFintype (X × Y)) (Function.curry f) A B
  have hcard_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by positivity
  have hpmf : ∀ p : X × Y,
      (PMF.uniformOfFintype (X × Y) p).toReal =
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ := by
    intro p
    simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv]
    rw [ENNReal.toReal_natCast, Nat.cast_mul]
  have hsum_eq :
      ∑ x ∈ A, ∑ y ∈ B, (PMF.uniformOfFintype (X × Y) (x, y)).toReal *
          signVal (Function.curry f x y) =
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
          ∑ p ∈ A ×ˢ B, signVal (f p) := by
    simp_rw [hpmf, ← Finset.mul_sum, Finset.sum_product]
    rfl
  rw [hsum_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)] at hdisc
  unfold advantage
  exact (inv_mul_le_iff₀ hcard_pos).mp hdisc

/-- If `Disc_U(f) ≤ d`, then `f` has advantage at most `|X| · |Y| · √d` on the support of any
blocky matrix `q`. -/
theorem advantage_blocky_le {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f q : X × Y → Bool} {d : ℝ} (hd : 0 ≤ d)
    (hdisc : Cslib.Communication.discrepancy (PMF.uniformOfFintype (X × Y)) (Function.curry f) ≤ d)
    (hq : IsBlockyMatrix q) :
    advantage (Finset.univ.filter fun p => q p = true) f ≤
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) * Real.sqrt d := by
  classical
  obtain ⟨m, A, B, ⟨hdisjA, hdisjB⟩, hiff⟩ := hq
  let Af (i : Fin m) : Finset X := Finset.univ.filter fun x => x ∈ A i
  let Bf (i : Fin m) : Finset Y := Finset.univ.filter fun y => y ∈ B i
  have hpart : (Finset.univ.filter fun p : X × Y => q p = true) =
      Finset.univ.biUnion fun i : Fin m => Af i ×ˢ Bf i := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Af, Bf, hiff]
  have hdisjR : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) (fun i => Af i ×ˢ Bf i) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, Af, Bf] at h1 h2
    exact Set.disjoint_left.mp (hdisjA hij) h1.1 h2.1
  let N : ℝ := (Fintype.card X : ℝ) * (Fintype.card Y : ℝ)
  have hN_nonneg : 0 ≤ N := by positivity
  have htri : advantage (Finset.univ.filter fun p => q p = true) f ≤
      ∑ i : Fin m, advantage (Af i ×ˢ Bf i) f := by
    unfold advantage
    rw [hpart, Finset.sum_biUnion hdisjR]
    exact Finset.abs_sum_le_sum_abs ..
  have hrect : ∀ i : Fin m,
      advantage (Af i ×ˢ Bf i) f ≤
        Real.sqrt (N * d) * (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) := by
    intro i
    have h1 : advantage (Af i ×ˢ Bf i) f ≤ ((Af i).card : ℝ) * ((Bf i).card : ℝ) := by
      have := advantage_le_card (Af i ×ˢ Bf i) f
      simpa [Finset.card_product] using this
    have h2 : advantage (Af i ×ˢ Bf i) f ≤ N * d :=
      (advantage_rect_le_card_mul_discrepancy f (Af i) (Bf i)).trans
        (mul_le_mul_of_nonneg_left hdisc hN_nonneg)
    have hnn : 0 ≤ advantage (Af i ×ˢ Bf i) f := abs_nonneg _
    have hsq : (advantage (Af i ×ˢ Bf i) f) ^ 2 ≤
        (Real.sqrt (N * d) * (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hN_nonneg hd),
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), sq]
      exact mul_le_mul h2 h1 hnn (mul_nonneg hN_nonneg hd)
    have hrhs_nn : 0 ≤ Real.sqrt (N * d) *
        (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) := by positivity
    nlinarith [sq_nonneg (advantage (Af i ×ˢ Bf i) f -
      Real.sqrt (N * d) * (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)))]
  have hsumA : ∑ i : Fin m, ((Af i).card : ℝ) ≤ (Fintype.card X : ℝ) := by
    have hdisjAf : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Af := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact Set.disjoint_left.mp (hdisjA hij) h1' h2'
    have hnat : ∑ i : Fin m, (Af i).card ≤ Fintype.card X := by
      rw [← Finset.card_biUnion hdisjAf]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  have hsumB : ∑ i : Fin m, ((Bf i).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
    have hdisjBf : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m)) Bf := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact Set.disjoint_left.mp (hdisjB hij) h1' h2'
    have hnat : ∑ i : Fin m, (Bf i).card ≤ Fintype.card Y := by
      rw [← Finset.card_biUnion hdisjBf]
      exact Finset.card_le_univ _
    exact_mod_cast hnat
  have hcs_sq : (∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) ^ 2 ≤
      N := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun i => Real.sqrt ((Af i).card : ℝ)) (fun i => Real.sqrt ((Bf i).card : ℝ))
    have h2 : ∑ i : Fin m, (Real.sqrt ((Af i).card : ℝ)) ^ 2 =
        ∑ i : Fin m, ((Af i).card : ℝ) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)
    have h3 : ∑ i : Fin m, (Real.sqrt ((Bf i).card : ℝ)) ^ 2 =
        ∑ i : Fin m, ((Bf i).card : ℝ) :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)
    rw [h2, h3] at h1
    exact h1.trans (mul_le_mul hsumA hsumB (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (Nat.cast_nonneg _))
  have hcs : ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ) ≤
      Real.sqrt N := by
    have hnn : 0 ≤ ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq : (∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) ^ 2 ≤
        (Real.sqrt N) ^ 2 := by rw [Real.sq_sqrt hN_nonneg]; exact hcs_sq
    nlinarith [sq_nonneg (Real.sqrt N -
      ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)),
      Real.sqrt_nonneg N]
  calc advantage (Finset.univ.filter fun p => q p = true) f
      ≤ ∑ i : Fin m, advantage (Af i ×ˢ Bf i) f := htri
    _ ≤ ∑ i : Fin m, Real.sqrt (N * d) *
          (Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ)) :=
        Finset.sum_le_sum fun i _ => hrect i
    _ = Real.sqrt (N * d) *
          ∑ i : Fin m, Real.sqrt ((Af i).card : ℝ) * Real.sqrt ((Bf i).card : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ Real.sqrt (N * d) * Real.sqrt N :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = N * Real.sqrt d := by
        rw [Real.sqrt_mul hN_nonneg d]
        calc Real.sqrt N * Real.sqrt d * Real.sqrt N
            = (Real.sqrt N * Real.sqrt N) * Real.sqrt d := by ring
          _ = N * Real.sqrt d := by rw [Real.mul_self_sqrt hN_nonneg]

/-! ### Decision lists and alternation depth -/

/-- A single query entry `(query, trigger, output)` in a decision list: if `query x = trigger`,
output `output` and terminate. -/
structure DecisionListEntry (α : Type*) where
  /-- The query function. -/
  query : α → Bool
  /-- The trigger bit on which the entry fires. -/
  trigger : Bool
  /-- The output bit emitted when the entry fires. -/
  output : Bool

/-- A decision list over input type `α`, consisting of a sequence of entries and a default bit. -/
structure DecisionList (α : Type*) where
  /-- Ordered list of decision list entries. -/
  entries : List (DecisionListEntry α)
  /-- Default output bit when no entry fires. -/
  default : Bool

namespace DecisionList

/-- Evaluate a list of entries with a fallback output bit `d` on input `x`. -/
def evalList {α : Type*} : List (DecisionListEntry α) → Bool → α → Bool
  | [], d, _ => d
  | e :: es, d, x => if e.query x = e.trigger then e.output else evalList es d x

/-- Evaluate a decision list on input `x`. -/
def eval {α : Type*} (L : DecisionList α) (x : α) : Bool :=
  evalList L.entries L.default x

/-- Size (number of query entries) of a decision list. -/
def size {α : Type*} (L : DecisionList α) : ℕ :=
  L.entries.length

/-- All query functions in `L` belong to the predicate class `S`. -/
def UsesClass {α : Type*} (L : DecisionList α) (S : (α → Bool) → Prop) : Prop :=
  ∀ e ∈ L.entries, S e.query

/-- A decision list `L` computes the Boolean function `f`. -/
def Computes {α : Type*} (L : DecisionList α) (f : α → Bool) : Prop :=
  ∀ x, L.eval x = f x

/-- All queries in `L` trigger on `true`. -/
def AllTriggersTrue {α : Type*} (L : DecisionList α) : Prop :=
  ∀ e ∈ L.entries, e.trigger = true

/-- Number of adjacent bit changes in a list of Booleans. -/
def countAlternations : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | b₁ :: b₂ :: bs => (if b₁ ≠ b₂ then 1 else 0) + countAlternations (b₂ :: bs)

/-- Sequence of entry outputs followed by `default`. -/
def outputs {α : Type*} (L : DecisionList α) : List Bool :=
  L.entries.map (·.output) ++ [L.default]

/-- Alternation depth of a decision list: number of output alternations along `L.outputs`. -/
def altDepth {α : Type*} (L : DecisionList α) : ℕ :=
  countAlternations L.outputs

/-- Leading output bit of a decision list (`default` if empty). -/
def firstOutput {α : Type*} (L : DecisionList α) : Bool :=
  match L.entries with
  | [] => L.default
  | e :: _ => e.output

theorem evalList_append {α : Type*} (es₁ es₂ : List (DecisionListEntry α)) (d : Bool) (x : α) :
    evalList (es₁ ++ es₂) d x = evalList es₁ (evalList es₂ d x) x := by
  induction es₁ with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, evalList]
    split_ifs <;> simp [ih]

theorem evalList_eq_default_of_not_firesAny {α : Type*} {es : List (DecisionListEntry α)}
    {d : Bool} {x : α} (h : ∀ e ∈ es, e.query x ≠ e.trigger) :
    evalList es d x = d := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [evalList]
    have h1 : e.query x ≠ e.trigger := h e List.mem_cons_self
    simp only [h1, ↓reduceIte]
    exact ih (fun e' he' => h e' (List.mem_cons_of_mem e he'))

theorem evalList_eq_of_const_output {α : Type*} {es : List (DecisionListEntry α)} {b d : Bool}
    {x : α} (hout : ∀ e ∈ es, e.output = b) (hfire : ∃ e ∈ es, e.query x = e.trigger) :
    evalList es d x = b := by
  induction es with
  | nil => obtain ⟨_, h, _⟩ := hfire; cases h
  | cons e es ih =>
    simp only [evalList]
    by_cases h1 : e.query x = e.trigger
    · simp [h1, hout e List.mem_cons_self]
    · simp only [h1, ↓reduceIte]
      obtain ⟨e', he', hf'⟩ := hfire
      rcases List.mem_cons.mp he' with rfl | he'
      · exact absurd hf' h1
      · exact ih (fun e'' he'' => hout e'' (List.mem_cons_of_mem e he'')) ⟨e', he', hf'⟩

theorem evalList_eq_default_of_all_output_eq {α : Type*} {es : List (DecisionListEntry α)}
    {d : Bool} (hout : ∀ e ∈ es, e.output = d) (x : α) :
    evalList es d x = d := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [evalList]
    by_cases h : e.query x = e.trigger
    · simp [h, hout e List.mem_cons_self]
    · simp [h, ih (fun e' he' => hout e' (List.mem_cons_of_mem e he'))]

theorem countAlternations_append_cons (l₁ : List Bool) (b : Bool) (l₂ : List Bool) :
    countAlternations (l₁ ++ b :: l₂) =
      countAlternations (l₁ ++ [b]) + countAlternations (b :: l₂) := by
  induction l₁ with
  | nil => simp [countAlternations]
  | cons a t ih =>
    cases t with
    | nil => simp [countAlternations]
    | cons c cs =>
      simp only [List.cons_append, countAlternations] at ih ⊢
      omega

theorem countAlternations_replicate_cons (n : ℕ) (b c : Bool) (l : List Bool) :
    countAlternations (List.replicate (n + 1) b ++ c :: l) =
      (if b ≠ c then 1 else 0) + countAlternations (c :: l) := by
  induction n with
  | zero => simp [countAlternations]
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, countAlternations, ne_eq, not_true_eq_false,
      ↓reduceIte, zero_add] at ih ⊢
    exact ih

theorem countAlternations_replicate (n : ℕ) (b : Bool) :
    countAlternations (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.replicate_succ, countAlternations, ne_eq, not_true_eq_false, ↓reduceIte,
        zero_add] at ih ⊢
      exact ih

theorem countAlternations_le_length_sub_one (l : List Bool) :
    countAlternations l ≤ l.length - 1 := by
  induction l with
  | nil => simp [countAlternations]
  | cons a t ih =>
    cases t with
    | nil => simp [countAlternations]
    | cons b bs =>
      simp only [countAlternations, List.length_cons] at ih ⊢
      split_ifs <;> omega

theorem altDepth_le_size {α : Type*} (L : DecisionList α) : L.altDepth ≤ L.size := by
  have h := countAlternations_le_length_sub_one L.outputs
  simpa [altDepth, outputs, size] using h

/-- Drop trailing entries whose output equals `d`. -/
def trimTrailing {α : Type*} (d : Bool) (es : List (DecisionListEntry α)) :
    List (DecisionListEntry α) :=
  (es.reverse.dropWhile (fun e => decide (e.output = d))).reverse

/-- Normalized decision list with trailing default-output entries removed. -/
def trim {α : Type*} (L : DecisionList α) : DecisionList α :=
  ⟨trimTrailing L.default L.entries, L.default⟩

private theorem mem_takeWhile_of_mem {α : Type*} (p : α → Bool) {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.takeWhile_cons] at hx
    cases hpa : p a with
    | false => simp [hpa] at hx
    | true =>
      simp only [hpa, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx

theorem trimTrailing_split {α : Type*} (d : Bool) (es : List (DecisionListEntry α)) :
    ∃ suf, trimTrailing d es ++ suf = es ∧ ∀ e ∈ suf, e.output = d := by
  refine ⟨(es.reverse.takeWhile (fun e => decide (e.output = d))).reverse, ?_, ?_⟩
  · unfold trimTrailing
    rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro e he
    rw [List.mem_reverse] at he
    have := mem_takeWhile_of_mem (fun e : DecisionListEntry α => decide (e.output = d)) he
    simpa using this

theorem trim_eval {α : Type*} (L : DecisionList α) (x : α) :
    L.trim.eval x = L.eval x := by
  obtain ⟨suf, hsplit, hsuf⟩ := trimTrailing_split L.default L.entries
  unfold eval trim
  conv_rhs => rw [← hsplit, evalList_append]
  rw [evalList_eq_default_of_all_output_eq hsuf]

theorem trim_size_le {α : Type*} (L : DecisionList α) : L.trim.size ≤ L.size := by
  obtain ⟨suf, hsplit, _⟩ := trimTrailing_split L.default L.entries
  have : L.trim.size + suf.length = L.size := by
    simpa [trim, size] using congrArg List.length hsplit
  omega

theorem trim_altDepth {α : Type*} (L : DecisionList α) : L.trim.altDepth = L.altDepth := by
  obtain ⟨suf, hsplit, hsuf⟩ := trimTrailing_split L.default L.entries
  have hmap : suf.map (·.output) = List.replicate suf.length L.default := by
    apply List.eq_replicate_iff.mpr
    refine ⟨List.length_map .., ?_⟩
    intro b hb
    rw [List.mem_map] at hb
    obtain ⟨e, he, rfl⟩ := hb
    exact hsuf e he
  unfold altDepth outputs trim
  dsimp only
  conv_rhs => rw [← hsplit, List.map_append, List.append_assoc, hmap]
  cases h : (trimTrailing L.default L.entries).map (·.output) with
  | nil =>
    simp only [List.nil_append]
    have hrep : List.replicate suf.length L.default ++ [L.default] =
        List.replicate (suf.length + 1) L.default := by
      rw [List.replicate_succ']
    rw [hrep, countAlternations_replicate, countAlternations]
  | cons a t =>
    have hrep : List.replicate suf.length L.default ++ [L.default] =
        L.default :: List.replicate suf.length L.default := by
      rw [← List.replicate_succ', List.replicate_succ]
    have h2 : countAlternations (L.default :: List.replicate suf.length L.default) = 0 := by
      rw [← List.replicate_succ, countAlternations_replicate]
    rw [hrep]
    conv_rhs => rw [countAlternations_append_cons, h2, add_zero]

theorem trim_last_output_ne_default {α : Type*} (L : DecisionList α)
    (hne : L.trim.entries ≠ []) :
    (L.trim.entries.getLast hne).output ≠ L.trim.default := by
  set rw_list := L.entries.reverse.dropWhile (fun e => decide (e.output = L.default)) with hrw
  have htr : L.trim.entries = rw_list.reverse := rfl
  have hrwne : rw_list ≠ [] := by
    intro h
    apply hne
    rw [htr, h]
    rfl
  cases h : rw_list with
  | nil => exact absurd h hrwne
  | cons e es =>
    have hhead : decide (e.output = L.default) = false := by
      have hne' : L.entries.reverse.dropWhile
          (fun e => decide (e.output = L.default)) ≠ [] := by
        rw [← hrw]; exact hrwne
      have hhd := List.head_dropWhile_not (p := fun e : DecisionListEntry α =>
        decide (e.output = L.default)) (l := L.entries.reverse) hne'
      simp only [← hrw, h, List.head_cons] at hhd
      exact hhd
    have hlast : L.trim.entries.getLast hne = e := by
      have h1 : L.trim.entries = (e :: es).reverse := by rw [htr, h]
      simp [h1]
    rw [hlast]
    change e.output ≠ L.default
    simpa using hhead

/-- Group consecutive entries with identical output bits into maximal contiguous layers. -/
def groupLayers {α : Type*} : List (DecisionListEntry α) →
    List (Bool × List (DecisionListEntry α))
  | [] => []
  | e :: es =>
    match groupLayers es with
    | [] => [(e.output, [e])]
    | (b, l) :: rest =>
      if e.output = b then (b, e :: l) :: rest
      else (e.output, [e]) :: (b, l) :: rest

theorem groupLayers_flatten {α : Type*} (es : List (DecisionListEntry α)) :
    ((groupLayers es).map Prod.snd).flatten = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [groupLayers]
    cases hg : groupLayers es with
    | nil =>
      rw [hg] at ih
      simp only [List.map_nil, List.flatten_nil] at ih
      simp [← ih]
    | cons p rest =>
      rcases p with ⟨b, l⟩
      rw [hg] at ih
      dsimp only
      split_ifs <;> simpa [List.map_cons, List.flatten_cons] using ih

theorem groupLayers_mem_nonempty {α : Type*} (es : List (DecisionListEntry α))
    {b : Bool} {l : List (DecisionListEntry α)} (h : (b, l) ∈ groupLayers es) :
    l ≠ [] ∧ ∀ e ∈ l, e.output = b := by
  induction es generalizing b l with
  | nil => simp [groupLayers] at h
  | cons e es ih =>
    simp only [groupLayers] at h
    cases hg : groupLayers es with
    | nil =>
      rw [hg] at h
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp⟩
    | cons p rest =>
      rcases p with ⟨b', l'⟩
      rw [hg] at h
      dsimp only at h
      split_ifs at h with heq
      · rcases List.mem_cons.mp h with h1 | h2
        · simp only [Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          have hall := (ih (b := b) (l := l') (by rw [hg]; exact List.mem_cons_self)).2
          refine ⟨by simp, fun e' he' => ?_⟩
          rcases List.mem_cons.mp he' with rfl | he'
          · exact heq
          · exact hall e' he'
        · exact ih (by rw [hg]; exact List.mem_cons_of_mem _ h2)
      · rcases List.mem_cons.mp h with h1 | h2
        · simp only [Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          exact ⟨by simp, by simp⟩
        · exact ih (by rw [hg]; exact h2)

theorem groupLayers_sum_length {α : Type*} (es : List (DecisionListEntry α)) :
    ((groupLayers es).map (fun p => p.2.length)).sum = es.length := by
  have h := congrArg List.length (groupLayers_flatten es)
  rw [List.length_flatten, List.map_map] at h
  exact h

theorem groupLayers_length_eq_countAlternations {α : Type*}
    (es : List (DecisionListEntry α)) (d : Bool)
    (hlast : ∀ hne : es ≠ [], (es.getLast hne).output ≠ d) :
    (groupLayers es).length = countAlternations (es.map (·.output) ++ [d]) := by
  induction es with
  | nil => simp [groupLayers, countAlternations]
  | cons e es ih =>
    cases es with
    | nil =>
      have hne : e.output ≠ d := hlast (by simp)
      simp [groupLayers, countAlternations, hne]
    | cons e₂ es' =>
      have hlast' : ∀ hne : (e₂ :: es') ≠ [], ((e₂ :: es').getLast hne).output ≠ d :=
        fun _ => hlast (by simp)
      have ih' := ih hlast'
      cases hg : groupLayers (e₂ :: es') with
      | nil =>
        have hf := groupLayers_flatten (e₂ :: es')
        rw [hg] at hf
        simp at hf
      | cons p rest =>
        rcases p with ⟨b', l'⟩
        have hb' : b' = e₂.output := by
          have hf := groupLayers_flatten (e₂ :: es')
          rw [hg] at hf
          simp only [List.map_cons, List.flatten_cons] at hf
          have hmem := groupLayers_mem_nonempty (e₂ :: es') (b := b') (l := l')
            (by rw [hg]; exact List.mem_cons_self)
          cases hl : l' with
          | nil => exact absurd hl hmem.1
          | cons x xs =>
            rw [hl, List.cons_append] at hf
            have hx : x = e₂ := (List.cons.inj hf).1
            rw [← hx]
            exact (hmem.2 x (by rw [hl]; exact List.mem_cons_self)).symm
        rw [hg] at ih'
        have hstep : groupLayers (e :: e₂ :: es') =
            if e.output = b' then (b', e :: l') :: rest
            else (e.output, [e]) :: (b', l') :: rest := by
          change (match groupLayers (e₂ :: es') with
            | [] => [(e.output, [e])]
            | (b, l) :: rest =>
              if e.output = b then (b, e :: l) :: rest else (e.output, [e]) :: (b, l) :: rest) = _
          rw [hg]
        rw [hstep]
        simp only [List.map_cons, List.cons_append, countAlternations] at ih' ⊢
        by_cases h1 : e.output = b'
        · simp only [h1, hb', ↓reduceIte, ne_eq, not_true_eq_false, zero_add, List.length_cons]
          simpa using ih'
        · have h2 : e.output ≠ e₂.output := fun heq => h1 (heq.trans hb'.symm)
          simp only [h1, ↓reduceIte, h2, ne_eq, not_false_eq_true, List.length_cons]
          simp only [List.length_cons] at ih'
          omega

/-- The alternating layers of a trimmed decision list. -/
def layers {α : Type*} (L : DecisionList α) :
    List (Bool × List (DecisionListEntry α)) :=
  groupLayers L.trim.entries

theorem layers_length {α : Type*} (L : DecisionList α) :
    L.layers.length = L.altDepth := by
  rw [← trim_altDepth, layers, altDepth, outputs]
  exact groupLayers_length_eq_countAlternations L.trim.entries L.trim.default
    (fun hne => trim_last_output_ne_default L hne)

end DecisionList

end CslibFrontier.Computability
