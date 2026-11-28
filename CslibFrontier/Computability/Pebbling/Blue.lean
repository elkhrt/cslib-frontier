module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.Basic
public import CslibFrontier.Computability.Pebbling.Reversible
public import CslibFrontier.Computability.Pebbling.BinaryTree
public import CslibFrontier.Computability.Pebbling.Path
public import CslibFrontier.Computability.Pebbling.ReversiblePath
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Vector
import Mathlib.Logic.Relation

/-!
# Red–Blue and Blue Pebble Games

This module formalizes the two-player Red–Blue pebble game and the blue pebbling cost on directed
graphs, proving the equivalence between Red–Blue pebbling price and persistent reversible pebbling
price on finite acyclic digraphs, the blue pebbling recurrence, the ordering
`Black(G) ≤ Blue(G) ≤ RB(G) = Rev(G)`, and exact evaluations on directed paths and complete binary
trees.

## Main definitions

* `Cslib.Pebbling.RBWins`: Pebbler wins the Red–Blue game from `(B, R)` in at most `k` additional
  rounds.
* `Cslib.Pebbling.rbPriceFrom`, `Cslib.Pebbling.rbPrice`: the Red–Blue pebbling price relative to
  pre-colored blue vertices `B` and from the empty set.
* `Cslib.Pebbling.BlueWins`: Pebbler wins the blue pebble game from `(B, R)` with at most `b`
  additional blue pebbles.
* `Cslib.Pebbling.bluePriceFrom`, `Cslib.Pebbling.bluePrice`: the blue pebbling cost relative to
  pre-colored blue vertices `B` and from the empty set.

## Main results

* `Cslib.Pebbling.rbPrice_eq_persistentReversiblePebblingPrice`: on finite acyclic digraphs,
  `rbPrice G z = persistentReversiblePebblingPrice G z`.
* `Cslib.Pebbling.bluePriceFrom_le_max_step` and
  `Cslib.Pebbling.exists_bluePriceFrom_insert_lt`: the blue pebbling recurrence bounds.
* `Cslib.Pebbling.blackPebblingPrice_le_bluePrice`: `blackPebblingPrice G z ≤ bluePrice G z`.
* `Cslib.Pebbling.bluePrice_le_rbPrice` and
  `Cslib.Pebbling.bluePrice_le_persistentReversiblePebblingPrice`:
  `bluePrice G z ≤ rbPrice G z` and `bluePrice G z ≤ persistentReversiblePebblingPrice G z`.
* `Cslib.Pebbling.bluePrice_completeBinaryTree_root`: complete binary trees satisfy
  `bluePrice = blackPebblingPrice = h + 2`.
* `Cslib.Pebbling.bluePrice_pathDigraph_succ`: directed paths satisfy `bluePrice = 2`.
-/

public section

namespace Cslib.Pebbling

section Games

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `RBWins G k B R` holds when Pebbler has a strategy in the Red–Blue game on `G` starting from
blue set `B` and red set `R` to reach a red vertex whose predecessors all lie in `B` using at most
`k` additional rounds. -/
inductive RBWins : ℕ → Finset V → Finset V → Prop where
  | win {k : ℕ} {B R : Finset V} {r : V} (hr : r ∈ R) (hpred : ∀ u, G.Adj u r → u ∈ B) :
      RBWins k B R
  | step {k : ℕ} {B R : Finset V} (v : V) (hvB : v ∉ B) (hvR : v ∉ R)
      (hblue : RBWins k (insert v B) R) (hred : RBWins k B (insert v R)) :
      RBWins (k + 1) B R

/-- The Red–Blue price of `(G, B, t)`: `1` plus the least number of additional rounds needed to win
from blue set `B` and red singleton `{t}` (and `0` if no finite number of rounds suffices). -/
noncomputable def rbPriceFrom (B : Finset V) (t : V) : ℕ :=
  sInf {r | ∃ k, r = k + 1 ∧ RBWins G k B {t}}

/-- The Red–Blue price `RB(G, z)` of a digraph `G` with sink `z`: the minimum total number of
rounds (including the initial round placing a red pebble on `z`). -/
@[expose] noncomputable def rbPrice (z : V) : ℕ :=
  rbPriceFrom G ∅ z

/-- `BlueWins G b B R` holds when Pebbler has a strategy in the Red–Blue game on `G` starting from
blue set `B` and red set `R` to reach a red vertex whose predecessors all lie in `B` while Colorer
assigns at most `b` additional blue pebbles. Blue responses spend one unit of budget `b`, while red
responses spend zero budget. -/
inductive BlueWins : ℕ → Finset V → Finset V → Prop where
  | win {b : ℕ} {B R : Finset V} {r : V} (hr : r ∈ R) (hpred : ∀ u, G.Adj u r → u ∈ B) :
      BlueWins b B R
  | step {b : ℕ} {B R : Finset V} (v : V) (hvB : v ∉ B) (hvR : v ∉ R)
      (hblue : BlueWins b (insert v B) R)
      (hred : BlueWins (b + 1) B (insert v R)) :
      BlueWins (b + 1) B R

/-- The blue pebbling cost `Blue(G_{B,t})` of `t` given pre-colored blue vertices `B`: `1` plus the
minimum number of additional blue pebbles Colorer can force, with `Blue(G_{B,t}) = 1` when `t ∈ B`
or all predecessors of `t` lie in `B`. -/
noncomputable def bluePriceFrom (B : Finset V) (t : V) : ℕ :=
  if t ∈ B then 1 else sInf {c | ∃ b, c = b + 1 ∧ BlueWins G b B {t}}

/-- The blue pebbling cost `Blue(G, z)` of a digraph `G` with sink `z`. -/
@[expose] noncomputable def bluePrice (z : V) : ℕ :=
  bluePriceFrom G ∅ z

end Games

section RBAPI

variable {V : Type*} {G : Digraph V}

/-- A well-founded relation has an irreflexive transitive closure. -/
private theorem not_transGen_self (hG : WellFounded G.Adj) (v : V) :
    ¬ Relation.TransGen G.Adj v v := by
  induction v using hG.induction with
  | _ v ih =>
    intro h
    cases h with
    | single hvv => exact ih v hvv (Relation.TransGen.single hvv)
    | tail huv hbv => exact ih _ hbv (Relation.TransGen.head hbv huv)

variable [DecidableEq V]

/-- `RBWins` is monotone in the round budget. -/
theorem RBWins.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {B R : Finset V} (h : RBWins G k₁ B R) :
    RBWins G k₂ B R := by
  induction h generalizing k₂ with
  | win hr hpred => exact .win hr hpred
  | step v hvB hvR _ _ ihB ihR =>
    obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
    exact .step v hvB hvR (ihB (by omega)) (ihR (by omega))

/-- `RBWins` is monotone in both the blue set `B` and the red set `R`. -/
theorem RBWins.mono_sets {k : ℕ} {B₁ B₂ R₁ R₂ : Finset V} (hB : B₁ ⊆ B₂) (hR : R₁ ⊆ R₂)
    (h : RBWins G k B₁ R₁) : RBWins G k B₂ R₂ := by
  induction h generalizing B₂ R₂ with
  | win hr hpred => exact .win (hR hr) (fun u hu => hB (hpred u hu))
  | step v _ _ _ _ ihB ihR =>
    by_cases hvB : v ∈ B₂
    · exact (ihB (Finset.insert_subset_iff.2 ⟨hvB, hB⟩) hR).mono (Nat.le_succ _)
    · by_cases hvR : v ∈ R₂
      · exact (ihR hB (Finset.insert_subset_iff.2 ⟨hvR, hR⟩)).mono (Nat.le_succ _)
      · exact .step v hvB hvR
          (ihB (Finset.insert_subset_insert v hB) hR)
          (ihR hB (Finset.insert_subset_insert v hR))

/-- Querying any vertex `v` (even if already in `B` or `R`) yields an `RBWins` step. -/
theorem RBWins.step_any {k : ℕ} {B R : Finset V} (v : V)
    (hblue : RBWins G k (insert v B) R) (hred : RBWins G k B (insert v R)) :
    RBWins G (k + 1) B R := by
  by_cases hvB : v ∈ B
  · rw [Finset.insert_eq_of_mem hvB] at hblue
    exact hblue.mono (Nat.le_succ _)
  · by_cases hvR : v ∈ R
    · rw [Finset.insert_eq_of_mem hvR] at hred
      exact hred.mono (Nat.le_succ _)
    · exact .step v hvB hvR hblue hred

/-- Pebbler wins `RBWins G k B R` if and only if Pebbler can win against some single red vertex
`r ∈ R`. -/
theorem rbWins_iff_exists_singleton {k : ℕ} {B R : Finset V} :
    RBWins G k B R ↔ ∃ r ∈ R, RBWins G k B {r} := by
  constructor
  · intro h
    induction h with
    | win hr hpred => exact ⟨_, hr, .win (Finset.mem_singleton_self _) hpred⟩
    | step v _ _ _ _ ihB ihR =>
      obtain ⟨r₁, hr₁, hB₁⟩ := ihB
      obtain ⟨r₂, hr₂, hR₂⟩ := ihR
      rcases Finset.mem_insert.1 hr₂ with hr₂v | hr₂'
      · subst hr₂v
        refine ⟨r₁, hr₁, .step_any r₂ hB₁ ?_⟩
        exact hR₂.mono_sets subset_rfl
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      · exact ⟨r₂, hr₂', hR₂.mono (Nat.le_succ _)⟩
  · rintro ⟨r, hr, h⟩
    exact h.mono_sets subset_rfl (Finset.singleton_subset_iff.2 hr)

/-- On a finite acyclic digraph, every vertex is winnable in `RBWins` in finitely many rounds. -/
theorem rbWins_of_wellFounded [Finite V] (hG : WellFounded G.Adj) (B : Finset V) (t : V) :
    ∃ k, RBWins G k B {t} := by
  classical
  have := Fintype.ofFinite V
  induction t using hG.induction generalizing B with
  | _ t ih =>
    have hfin : ∀ (Q : Finset V), (∀ u ∈ Q, G.Adj u t) →
        ∀ (B' : Finset V), (∀ u, G.Adj u t → u ∈ B' ∪ Q) → ∃ k, RBWins G k B' {t} := by
      intro Q
      induction Q using Finset.induction_on with
      | empty =>
        intro _ B' hcov
        exact ⟨0, .win (Finset.mem_singleton_self t) (fun u hu => by simpa using hcov u hu)⟩
      | @insert a Q _ ihQ =>
        intro hQ B' hcov
        obtain ⟨ka, hka⟩ := ih a (hQ a (Finset.mem_insert_self a Q)) B'
        obtain ⟨kQ, hkQ⟩ := ihQ (fun u hu => hQ u (Finset.mem_insert_of_mem hu)) (insert a B')
          (fun u hu => by
            have := hcov u hu
            simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
            tauto)
        exact ⟨max ka kQ + 1, .step_any a (hkQ.mono (le_max_right _ _))
          ((hka.mono_sets subset_rfl
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))).mono (le_max_left _ _))⟩
    exact hfin (Finset.univ.filter (G.Adj · t)) (fun _ hu => (Finset.mem_filter.1 hu).2) B
      (fun u hu => Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩))

/-- `rbPriceFrom G B t` is bounded by `k + 1` whenever `RBWins G k B {t}`. -/
theorem rbPriceFrom_le {k : ℕ} {B : Finset V} {t : V} (h : RBWins G k B {t}) :
    rbPriceFrom G B t ≤ k + 1 :=
  Nat.sInf_le ⟨k, rfl, h⟩

/-- If `RBWins G k B {t}` for some `k`, then `rbPriceFrom G B t ≥ 1` and
`RBWins G (rbPriceFrom G B t - 1) B {t}`. -/
theorem rbWins_rbPriceFrom_sub_one {k : ℕ} {B : Finset V} {t : V} (h : RBWins G k B {t}) :
    1 ≤ rbPriceFrom G B t ∧ RBWins G (rbPriceFrom G B t - 1) B {t} := by
  have hmem : rbPriceFrom G B t ∈ {r | ∃ k, r = k + 1 ∧ RBWins G k B {t}} :=
    Nat.sInf_mem (s := {r | ∃ k, r = k + 1 ∧ RBWins G k B {t}}) ⟨k + 1, k, rfl, h⟩
  obtain ⟨k₀, hk₀, hwin⟩ := hmem
  rw [hk₀]
  exact ⟨Nat.succ_pos _, hwin⟩

/-- Removing vertices outside the strict ancestors of `t` from `B` does not harm `RBWins G k B {t}`.
-/
private theorem RBWins.filter_strictAncestors {k : ℕ} {B : Finset V} {t : V}
    [DecidablePred (fun u => Relation.TransGen G.Adj u t)]
    (h : RBWins G k B {t}) :
    RBWins G k (B.filter (fun u => Relation.TransGen G.Adj u t)) {t} := by
  classical
  have hrec : ∀ {k : ℕ} {B : Finset V} {t : V}, RBWins G k B {t} →
      RBWins G k (B.filter (fun u => Relation.TransGen G.Adj u t)) {t} := by
    intro k
    induction k with
    | zero =>
      intro B t h
      cases h with
      | win hr hpred =>
        obtain rfl : _ = t := Finset.mem_singleton.1 hr
        exact .win (Finset.mem_singleton_self _) fun u hu =>
          Finset.mem_filter.2 ⟨hpred u hu, Relation.TransGen.single hu⟩
    | succ k ih =>
      intro B t h
      cases h with
      | win hr hpred =>
        obtain rfl : _ = t := Finset.mem_singleton.1 hr
        exact .win (Finset.mem_singleton_self _) fun u hu =>
          Finset.mem_filter.2 ⟨hpred u hu, Relation.TransGen.single hu⟩
      | step v _ _ hblue hred =>
        by_cases hv : Relation.TransGen G.Adj v t
        · have hB' : RBWins G k (insert v (B.filter (Relation.TransGen G.Adj · t))) {t} := by
            have := ih hblue
            simpa [Finset.filter_insert, hv] using this
          have hR' : RBWins G k (B.filter (Relation.TransGen G.Adj · t)) (insert v {t}) := by
            obtain ⟨r, hr, hwin⟩ := rbWins_iff_exists_singleton.1 hred
            rcases Finset.mem_insert.1 hr with hrv | hr'
            · rw [hrv] at hwin
              have hsub : B.filter (Relation.TransGen G.Adj · v) ⊆
                  B.filter (Relation.TransGen G.Adj · t) := by
                intro u hu
                rw [Finset.mem_filter] at hu ⊢
                exact ⟨hu.1, hu.2.trans hv⟩
              exact (ih hwin).mono_sets hsub
                (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
            · rw [Finset.mem_singleton.1 hr'] at hwin
              exact (ih hwin).mono_sets subset_rfl
                (Finset.singleton_subset_iff.2
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          exact .step_any v hB' hR'
        · have := ih hblue
          have hB' : RBWins G k (B.filter (Relation.TransGen G.Adj · t)) {t} := by
            simpa [Finset.filter_insert, hv] using this
          exact hB'.mono (Nat.le_succ _)
  convert hrec h

/-- Restricting `B` to a predecessor-closed subset containing `t` preserves `RBWins G k B {t}`. -/
theorem RBWins.of_subset_predClosed {S : Set V}
    (hS : ∀ x y, G.Adj x y → y ∈ S → x ∈ S) {k : ℕ} {B B' : Finset V} {t : V} (ht : t ∈ S)
    (hBB' : ∀ x ∈ B, x ∈ S → x ∈ B') (h : RBWins G k B {t}) :
    RBWins G k B' {t} := by
  classical
  have h1 := h.filter_strictAncestors
  refine h1.mono_sets (fun x hx => ?_) subset_rfl
  rw [Finset.mem_filter] at hx
  refine hBB' x hx.1 ?_
  have hmem : ∀ a b, Relation.TransGen G.Adj a b → b ∈ S → a ∈ S := by
    intro a b hab
    induction hab with
    | single h => exact hS _ _ h
    | tail _ hbc ih => intro hc; exact ih (hS _ _ hbc hc)
  exact hmem x t hx.2 ht

/-- If `rbPriceFrom G B t > 1`, there exists `v ∉ B ∪ {t}` (a strict ancestor of `t`) such that
both `rbPriceFrom G (insert v B) t < rbPriceFrom G B t` and
`rbPriceFrom G B v < rbPriceFrom G B t`. -/
theorem exists_rbPriceFrom_split [Finite V] (hG : WellFounded G.Adj) (B : Finset V) (t : V)
    (hgt : 1 < rbPriceFrom G B t) :
    ∃ v, v ∉ B ∧ v ≠ t ∧ Relation.TransGen G.Adj v t ∧
      rbPriceFrom G (insert v B) t < rbPriceFrom G B t ∧
      rbPriceFrom G B v < rbPriceFrom G B t := by
  classical
  obtain ⟨h1, hwin⟩ := rbWins_rbPriceFrom_sub_one (rbWins_of_wellFounded hG B t).choose_spec
  obtain ⟨k', hk'⟩ : ∃ k', rbPriceFrom G B t - 1 = k' + 1 := ⟨rbPriceFrom G B t - 2, by omega⟩
  have hwin' : RBWins G (k' + 1) (B.filter (Relation.TransGen G.Adj · t)) {t} := by
    rw [← hk']
    exact hwin.filter_strictAncestors
  cases hwin' with
  | win hr hpred =>
    have hle : rbPriceFrom G B t ≤ 1 := rbPriceFrom_le (.win hr
      fun u hu => (Finset.mem_filter.1 (hpred u hu)).1)
    omega
  | step v hvB' hvt hblue hred =>
    have hvt' : v ≠ t := fun h => hvt (Finset.mem_singleton.2 h)
    have hanc : Relation.TransGen G.Adj v t := by
      by_contra hna
      have hdrop := hblue.filter_strictAncestors
      have hdrop' : RBWins G k' ((B.filter (Relation.TransGen G.Adj · t)).filter
          (Relation.TransGen G.Adj · t)) {t} := by
        simpa [Finset.filter_insert, hna] using hdrop
      have hle := rbPriceFrom_le (hdrop'.mono_sets
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) subset_rfl)
      omega
    have hvB : v ∉ B := fun hv => hvB' (Finset.mem_filter.2 ⟨hv, hanc⟩)
    obtain ⟨r, hr, hwinr⟩ := rbWins_iff_exists_singleton.1 hred
    rcases Finset.mem_insert.1 hr with hrv | hr'
    · rw [hrv] at hwinr
      refine ⟨v, hvB, hvt', hanc, ?_, ?_⟩
      · have hle := rbPriceFrom_le
          (hblue.mono_sets (Finset.insert_subset_insert v (Finset.filter_subset _ _)) subset_rfl)
        omega
      · have hle := rbPriceFrom_le (hwinr.mono_sets (Finset.filter_subset _ _) subset_rfl)
        omega
    · rw [Finset.mem_singleton.1 hr'] at hwinr
      have hle := rbPriceFrom_le (hwinr.mono_sets (Finset.filter_subset _ _) subset_rfl)
      omega

end RBAPI

section ReversibleEquivalence

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-- `DecreasingRBList G k B l` states that `l = [w₁, …, wₘ]` satisfies the decreasing Red–Blue
budget condition `RBWins G (k - i) (B ∪ {w₁, …, wᵢ₋₁}) {wᵢ}` for each `i`. -/
private def DecreasingRBList (G : Digraph V) : ℕ → Finset V → List V → Prop
  | _, _, [] => True
  | 0, _, _ :: _ => False
  | k + 1, B, w :: ws => RBWins G k B {w} ∧ DecreasingRBList G k (insert w B) ws

private theorem decreasingRBList_nil (k : ℕ) (B : Finset V) : DecreasingRBList G k B [] := by
  cases k <;> trivial

private theorem DecreasingRBList.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {B : Finset V} {l : List V}
    (h : DecreasingRBList G k₁ B l) : DecreasingRBList G k₂ B l := by
  induction l generalizing k₁ k₂ B with
  | nil => exact decreasingRBList_nil k₂ B
  | cons w ws ih =>
    cases k₁ with
    | zero => exact h.elim
    | succ k₁ =>
      obtain ⟨k₂', rfl⟩ : ∃ k₂', k₂ = k₂' + 1 := ⟨k₂ - 1, by omega⟩
      exact ⟨h.1.mono (by omega), ih (by omega) h.2⟩

private theorem DecreasingRBList.rbWins_of_pred_subset {k : ℕ} {B : Finset V} {l : List V} {z : V}
    (hl : DecreasingRBList G k B l) (hpred : ∀ u, G.Adj u z → u ∈ B ∨ u ∈ l) :
    RBWins G k B {z} := by
  induction l generalizing k B with
  | nil =>
    exact .win (Finset.mem_singleton_self z) fun u hu => by simpa using hpred u hu
  | cons w ws ih =>
    cases k with
    | zero => exact hl.elim
    | succ k =>
      have hz : RBWins G k (insert w B) {z} := ih hl.2 fun u hu => by
        rcases hpred u hu with hB | hmem
        · exact Or.inl (Finset.mem_insert_of_mem hB)
        · rcases List.mem_cons.1 hmem with rfl | hws
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr hws
      exact .step_any w hz (hl.1.mono_sets subset_rfl
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))

private theorem DecreasingRBList.filter_predClosed {S : Set V}
    [DecidablePred (· ∈ S)] (hS : ∀ x y, G.Adj x y → y ∈ S → x ∈ S)
    {k : ℕ} {B B' : Finset V} {l : List V} (hBB' : ∀ x ∈ B, x ∈ S → x ∈ B')
    (hl : DecreasingRBList G k B l) : DecreasingRBList G k B' (l.filter (· ∈ S)) := by
  induction l generalizing k B B' with
  | nil => exact decreasingRBList_nil k B'
  | cons w ws ih =>
    cases k with
    | zero => exact hl.elim
    | succ k =>
      simp only [List.filter_cons]
      by_cases hw : w ∈ S
      · simp only [decide_eq_true hw, ↓reduceIte]
        refine ⟨hl.1.of_subset_predClosed hS hw hBB', ?_⟩
        refine ih (fun x hx hxS => ?_) hl.2
        rcases Finset.mem_insert.1 hx with rfl | hxB
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hBB' x hxB hxS)
      · simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte]
        have hws : DecreasingRBList G k B' (ws.filter (· ∈ S)) := by
          refine ih (fun x hx hxS => ?_) hl.2
          rcases Finset.mem_insert.1 hx with rfl | hxB
          · exact absurd hxS hw
          · exact hBB' x hxB hxS
        exact hws.mono (Nat.le_succ _)

private theorem DecreasingRBList.of_insert_of_pred (hG : WellFounded G.Adj) {v : V} {k : ℕ}
    {B : Finset V} {l : List V} (hl : DecreasingRBList G k (insert v B) l)
    (hpred : ∀ u, G.Adj u v → u ∈ B ∨ u ∈ l) :
    DecreasingRBList G (k + 1) B l := by
  classical
  induction l generalizing k B with
  | nil => exact decreasingRBList_nil (k + 1) B
  | cons w ws ih =>
    cases k with
    | zero => exact hl.elim
    | succ k =>
      have hwB : RBWins G (k + 1) B {w} := by
        by_cases hanc : Relation.TransGen G.Adj w v
        · have hvnot : ¬ Relation.TransGen G.Adj v w := fun hvw =>
            not_transGen_self hG v (hvw.trans hanc)
          have h1 := hl.1.filter_strictAncestors
          have h1' : RBWins G k (B.filter (Relation.TransGen G.Adj · w)) {w} := by
            simpa [Finset.filter_insert, hvnot] using h1
          exact (h1'.mono_sets (Finset.filter_subset _ _) subset_rfl).mono (Nat.le_succ _)
        · let S : Set V := {u | Relation.TransGen G.Adj u v}
          have hS : ∀ x y, G.Adj x y → y ∈ S → x ∈ S := fun _ _ hxy hy => .head hxy hy
          have hvS : v ∉ S := not_transGen_self hG v
          have hwS : w ∉ S := hanc
          have hflt : DecreasingRBList G k B (ws.filter (· ∈ S)) := by
            refine hl.2.filter_predClosed hS (fun x hx hxS => ?_)
            rcases Finset.mem_insert.1 hx with rfl | hx'
            · exact absurd hxS hwS
            · rcases Finset.mem_insert.1 hx' with rfl | hxB
              · exact absurd hxS hvS
              · exact hxB
          have hvwin : RBWins G k B {v} := hflt.rbWins_of_pred_subset fun u hu => by
            have huS : u ∈ S := Relation.TransGen.single hu
            rcases hpred u hu with huB | humem
            · exact Or.inl huB
            · rcases List.mem_cons.1 humem with rfl | huws
              · exact absurd huS hwS
              · exact Or.inr (List.mem_filter.2 ⟨huws, decide_eq_true huS⟩)
          exact .step_any v hl.1 (hvwin.mono_sets subset_rfl
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
      refine ⟨hwB, ?_⟩
      have hws' : DecreasingRBList G k (insert v (insert w B)) ws := by
        simpa [Finset.insert_comm] using hl.2
      exact ih hws' fun u hu => by
        rcases hpred u hu with huB | humem
        · exact Or.inl (Finset.mem_insert_of_mem huB)
        · rcases List.mem_cons.1 humem with rfl | huws
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr huws

private theorem DecreasingRBList.append_singleton {k : ℕ} {B : Finset V} {l : List V} {v : V}
    (hl : DecreasingRBList G k B l) (hlen : l.length < k)
    (hpred : ∀ u, G.Adj u v → u ∈ B ∨ u ∈ l) :
    DecreasingRBList G k B (l ++ [v]) := by
  induction l generalizing k B with
  | nil =>
    cases k with
    | zero => omega
    | succ k =>
      exact ⟨.win (Finset.mem_singleton_self v) (fun u hu => by simpa using hpred u hu),
        decreasingRBList_nil k (insert v B)⟩
  | cons w ws ih =>
    cases k with
    | zero => exact hl.elim
    | succ k =>
      simp only [List.length_cons] at hlen
      refine ⟨hl.1, ih hl.2 (by omega) fun u hu => ?_⟩
      rcases hpred u hu with huB | humem
      · exact Or.inl (Finset.mem_insert_of_mem huB)
      · rcases List.mem_cons.1 humem with rfl | huws
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr huws

private theorem DecreasingRBList.remove_mem (hG : WellFounded G.Adj) {k : ℕ} {B : Finset V}
    {l₁ l₂ : List V} {v : V} (hl : DecreasingRBList G k B (l₁ ++ v :: l₂))
    (hpred : ∀ u, G.Adj u v → u ∈ B ∨ u ∈ l₁ ∨ u ∈ l₂) :
    DecreasingRBList G k B (l₁ ++ l₂) := by
  induction l₁ generalizing k B with
  | nil =>
    cases k with
    | zero => exact hl.elim
    | succ k =>
      exact hl.2.of_insert_of_pred hG fun u hu => by
        rcases hpred u hu with hB | h1 | h2
        · exact Or.inl hB
        · cases h1
        · exact Or.inr h2
  | cons w ws ih =>
    cases k with
    | zero => exact hl.elim
    | succ k =>
      refine ⟨hl.1, ih hl.2 fun u hu => ?_⟩
      rcases hpred u hu with hB | h1 | h2
      · exact Or.inl (Finset.mem_insert_of_mem hB)
      · rcases List.mem_cons.1 h1 with rfl | hws
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr (Or.inl hws)
      · exact Or.inr (Or.inr h2)

/-- The `RBRank` invariant on configurations `C`: there is a duplicate-free listing of `C`
satisfying `DecreasingRBList G k ∅`. -/
private def RBRank (G : Digraph V) (k : ℕ) (C : Finset V) : Prop :=
  ∃ l : List V, l.Nodup ∧ (∀ x, x ∈ l ↔ x ∈ C) ∧ DecreasingRBList G k ∅ l

private theorem rbRank_revStep (hG : WellFounded G.Adj) {k : ℕ} {C D : Finset V} {m : Move V}
    (hstep : RevStep G C m D) (hD : D.card ≤ k) (hC : RBRank G k C) :
    RBRank G k D := by
  obtain ⟨l, hnodup, hmem, hl⟩ := hC
  cases hstep with
  | @place v hv hpred =>
    have hcard : l.length = C.card := by
      rw [← List.toFinset_card_of_nodup hnodup]
      congr 1; ext x; simp [hmem]
    have hlt : l.length < k := by
      rw [Finset.card_insert_of_notMem hv] at hD; omega
    refine ⟨l ++ [v], ?_, ?_, hl.append_singleton hlt fun u hu => Or.inr ((hmem u).2 (hpred u hu))⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton v, fun x hx y hy hxy => ?_⟩
      rw [List.mem_singleton.1 hy] at hxy
      exact hv ((hmem v).1 (hxy ▸ hx))
    · intro x
      simp [hmem, or_comm]
  | @remove v hv hpred =>
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((hmem v).2 hv)
    have hnodup' : (l₁ ++ l₂).Nodup := hnodup.sublist (by simp)
    have hmem' : ∀ x, x ∈ l₁ ++ l₂ ↔ x ∈ C.erase v := by
      intro x
      rw [Finset.mem_erase, ← hmem x, List.mem_append, List.mem_append, List.mem_cons]
      have hv1 : v ∉ l₁ := fun h => by
        have := (List.nodup_append.1 hnodup).2.2 v h v List.mem_cons_self
        exact this rfl
      have hv2 : v ∉ l₂ := (List.nodup_cons.1 (List.nodup_append.1 hnodup).2.1).1
      constructor
      · rintro (h | h)
        · exact ⟨fun hx => hv1 (hx ▸ h), Or.inl h⟩
        · exact ⟨fun hx => hv2 (hx ▸ h), Or.inr (Or.inr h)⟩
      · rintro ⟨hne, h1 | rfl | h2⟩
        · exact Or.inl h1
        · exact absurd rfl hne
        · exact Or.inr h2
    refine ⟨l₁ ++ l₂, hnodup', hmem', hl.remove_mem hG fun u hu => ?_⟩
    have huv : u ≠ v := fun h => not_transGen_self hG v (Relation.TransGen.single (h ▸ hu))
    have humem : u ∈ l₁ ++ l₂ := (hmem' u).2 (Finset.mem_erase.2 ⟨huv, hpred u hu⟩)
    rcases List.mem_append.1 humem with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)

/-- Lower bound direction: any persistent reversible pebbling of `z` with `s`
pebbles gives a Red–Blue winning strategy in `s` total rounds (`s - 1` additional rounds). -/
theorem rbWins_of_persistentReversiblePebblable (hG : WellFounded G.Adj) {s : ℕ} {z : V}
    (h : PersistentReversiblePebblable G s z) :
    1 ≤ s ∧ RBWins G (s - 1) ∅ {z} := by
  obtain ⟨ms, hms⟩ := h
  have hrank : RBRank G s {z} := by
    have hrec : ∀ {C D : Finset V} {ms : List (Move V)},
        (reversiblePebbleGame G s).MTr C ms D → RBRank G s C → RBRank G s D := by
      intro C D ms hm
      induction hm with
      | refl => exact id
      | stepL hstep _ ih => intro hC; exact ih (rbRank_revStep hG hstep.1 hstep.2 hC)
    exact hrec hms ⟨[], List.nodup_nil, by simp, decreasingRBList_nil s ∅⟩
  obtain ⟨l, hnodup, hmem, hl⟩ := hrank
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have : l.toFinset = {z} := by ext x; simp [hmem]
    rw [this, Finset.card_singleton]
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp at hlen
  · have haz : a = z := Finset.mem_singleton.1 ((hmem a).1 List.mem_cons_self)
    subst haz
    cases s with
    | zero => exact hl.elim
    | succ s => exact ⟨Nat.succ_pos _, hl.1⟩
  · simp at hlen

/-- Vertex touched by a move. -/
private def moveVertex : Move V → V
  | .place v => v
  | .remove v => v

/-- Adding a fixed pebble set `F` (disjoint from every vertex touched by a run) to a reversible run
increases the budget by at most `F.card`. -/
private theorem reversiblePebbleGame_mTr_union_of_disjoint {s : ℕ} {C D F : Finset V}
    {ms : List (Move V)} (h : (reversiblePebbleGame G s).MTr C ms D)
    (hdisj : ∀ m ∈ ms, moveVertex m ∉ F) :
    (reversiblePebbleGame G (s + F.card)).MTr (C ∪ F) ms (D ∪ F) := by
  induction h with
  | refl => exact .refl
  | @stepL C₁ m C₂ ms C₃ hstep hrest ih =>
    have hmF : moveVertex m ∉ F := hdisj m List.mem_cons_self
    have hcard : (C₂ ∪ F).card ≤ s + F.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right hstep.2 _)
    have hstep' : RevStep G (C₁ ∪ F) m (C₂ ∪ F) := by
      cases hstep.1 with
      | @place v hv hp =>
        have hvF : v ∉ F := hmF
        rw [Finset.insert_union]
        exact .place (fun hmem => (Finset.mem_union.1 hmem).elim hv hvF)
          (fun u hu => Finset.mem_union_left _ (hp u hu))
      | @remove v hv hp =>
        have hvF : v ∉ F := hmF
        have herase : C₁.erase v ∪ F = (C₁ ∪ F).erase v := by
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvF]
        rw [herase]
        exact .remove (Finset.mem_union_left _ hv)
          (fun u hu => Finset.mem_union_left _ (hp u hu))
    exact .stepL ⟨hstep', hcard⟩
      (ih fun m' hm' => hdisj m' (List.mem_cons_of_mem _ hm'))

/-- A reversible run in `G` with `B` treated as free (i.e., `B` is permanently held without
counting toward the budget `s`). -/
private def RevPebblableFrom (G : Digraph V) (s : ℕ) (B : Finset V) (z : V) : Prop :=
  ∃ ms : List (Move V),
    (∀ m ∈ ms, moveVertex m ∉ B) ∧
    (reversiblePebbleGame G (s + B.card)).MTr B ms (insert z B)

/-- Filter a `RevPebblableFrom` run to `B ∪ {u | u = z ∨ TransGen G.Adj u z}`. -/
private theorem RevPebblableFrom.filter_ancestors {s : ℕ} {B : Finset V} {z : V}
    (h : RevPebblableFrom G s B z) :
    ∃ ms : List (Move V),
      (∀ m ∈ ms, moveVertex m ∉ B ∧
        (moveVertex m = z ∨ Relation.TransGen G.Adj (moveVertex m) z)) ∧
      (reversiblePebbleGame G (s + B.card)).MTr B ms (insert z B) := by
  classical
  obtain ⟨ms, hmsB, htr⟩ := h
  let q : V → Prop := fun v => v = z ∨ Relation.TransGen G.Adj v z
  have hq : ∀ u v, G.Adj u v → q v → q u := by
    intro u v huv hv
    rcases hv with rfl | hvt
    · exact Or.inr (Relation.TransGen.single huv)
    · exact Or.inr (Relation.TransGen.head huv hvt)
  have hrec : ∀ {C D : Finset V} {ms : List (Move V)},
      (reversiblePebbleGame G (s + B.card)).MTr C ms D →
      (∀ m ∈ ms, moveVertex m ∉ B) →
      B ⊆ C →
      ∃ ms',
        (∀ m ∈ ms', moveVertex m ∉ B ∧ q (moveVertex m)) ∧
        (reversiblePebbleGame G (s + B.card)).MTr (B ∪ C.filter q) ms' (B ∪ D.filter q) := by
    intro C D ms hm
    induction hm with
    | refl => intro _ _; exact ⟨[], by simp, .refl⟩
    | @stepL C₁ m C₂ ms C₃ hstep hrest ih =>
      intro hdisj hBC₁
      have hmB : moveVertex m ∉ B := hdisj m List.mem_cons_self
      have hBC₂ : B ⊆ C₂ := by
        cases hstep.1 with
        | place _ _ => exact hBC₁.trans (Finset.subset_insert _ _)
        | @remove v _ _ =>
          have hvB : v ∉ B := hmB
          exact fun x hx => Finset.mem_erase.2 ⟨fun hxv => hvB (hxv ▸ hx), hBC₁ hx⟩
      obtain ⟨ms', hms', htr'⟩ := ih (fun m' hm' => hdisj m' (List.mem_cons_of_mem _ hm')) hBC₂
      have hcard : (B ∪ C₂.filter q).card ≤ s + B.card :=
        (Finset.card_le_card (Finset.union_subset hBC₂ (Finset.filter_subset _ _))).trans hstep.2
      cases hstep.1 with
      | @place v hv hpred =>
        have hvB : v ∉ B := hmB
        by_cases hqv : q v
        · have heq : B ∪ (insert v C₁).filter q = insert v (B ∪ C₁.filter q) := by
            simp [Finset.filter_insert, hqv, Finset.union_insert]
          have hvnot : v ∉ B ∪ C₁.filter q := fun hmem =>
            (Finset.mem_union.1 hmem).elim hvB (fun h => hv (Finset.mem_filter.1 h).1)
          have hstep' : RevStep G (B ∪ C₁.filter q) (.place v) (B ∪ (insert v C₁).filter q) := by
            rw [heq]
            refine .place hvnot fun u hu => ?_
            exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpred u hu, hq u v hu hqv⟩)
          refine ⟨.place v :: ms', ?_, .stepL ⟨hstep', hcard⟩ htr'⟩
          intro m' hm'
          rcases List.mem_cons.1 hm' with rfl | hm''
          · exact ⟨hvB, hqv⟩
          · exact hms' m' hm''
        · have heq : B ∪ (insert v C₁).filter q = B ∪ C₁.filter q := by
            simp [Finset.filter_insert, hqv]
          exact ⟨ms', hms', heq ▸ htr'⟩
      | @remove v hv hpred =>
        have hvB : v ∉ B := hmB
        by_cases hqv : q v
        · have heq : B ∪ (C₁.erase v).filter q = (B ∪ C₁.filter q).erase v := by
            rw [Finset.filter_erase, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hvB]
          have hvmem : v ∈ B ∪ C₁.filter q :=
            Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, hqv⟩)
          have hstep' : RevStep G (B ∪ C₁.filter q) (.remove v) (B ∪ (C₁.erase v).filter q) := by
            rw [heq]
            refine .remove hvmem fun u hu => ?_
            exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hpred u hu, hq u v hu hqv⟩)
          refine ⟨.remove v :: ms', ?_, .stepL ⟨hstep', hcard⟩ htr'⟩
          intro m' hm'
          rcases List.mem_cons.1 hm' with rfl | hm''
          · exact ⟨hvB, hqv⟩
          · exact hms' m' hm''
        · have heq : B ∪ (C₁.erase v).filter q = B ∪ C₁.filter q := by
            rw [Finset.filter_erase,
              Finset.erase_eq_of_notMem (fun h => hqv (Finset.mem_filter.1 h).2)]
          exact ⟨ms', hms', heq ▸ htr'⟩
  obtain ⟨ms', hms', htr'⟩ := hrec htr hmsB subset_rfl
  have hB1 : B ∪ B.filter q = B := Finset.union_eq_left.2 (Finset.filter_subset _ _)
  have hB2 : B ∪ (insert z B).filter q = insert z B := by
    have hqz : q z := Or.inl rfl
    simp [Finset.filter_insert, hqz, Finset.union_insert]
  rw [hB1, hB2] at htr'
  exact ⟨ms', hms', htr'⟩

/-- Upper bound direction (generalized with pre-pebbled `B`): if `RBWins G k B {z}`
and `z ∉ B`, then `z` is persistently reversibly pebblable from `B` with `k + 1` extra pebbles. -/
private theorem revPebblableFrom_of_rbWins (hG : WellFounded G.Adj) {k : ℕ} {B : Finset V} {z : V}
    (hzB : z ∉ B) (h : RBWins G k B {z}) :
    RevPebblableFrom G (k + 1) B z := by
  classical
  have hirrefl : ∀ v, ¬ G.Adj v v := fun v hvv =>
    not_transGen_self hG v (Relation.TransGen.single hvv)
  induction k generalizing B z with
  | zero =>
    cases h with
    | win hr hpred =>
      have hr' : _ = z := Finset.mem_singleton.1 hr
      rw [hr'] at hpred
      refine ⟨[.place z], by simpa [moveVertex] using hzB, ?_⟩
      exact .single _ ⟨.place hzB hpred, by rw [Finset.card_insert_of_notMem hzB]; omega⟩
  | succ k ih =>
    cases h with
    | win hr hpred =>
      have hr' : _ = z := Finset.mem_singleton.1 hr
      rw [hr'] at hpred
      refine ⟨[.place z], by simpa [moveVertex] using hzB, ?_⟩
      exact .single _ ⟨.place hzB hpred, by rw [Finset.card_insert_of_notMem hzB]; omega⟩
    | step v hvB hvz hblue hred =>
      have hvnez : v ≠ z := fun h => hvz (Finset.mem_singleton.2 h)
      obtain ⟨r, hr, hwin⟩ := rbWins_iff_exists_singleton.1 hred
      rcases Finset.mem_insert.1 hr with hrv | hr'
      · rw [hrv] at hwin
        by_cases hzv : Relation.TransGen G.Adj z v
        · have hvnot : ¬ Relation.TransGen G.Adj v z := fun hvz' =>
            not_transGen_self hG z (hzv.trans hvz')
          have hblue' := hblue.filter_strictAncestors
          have hblue'' : RBWins G k (B.filter (Relation.TransGen G.Adj · z)) {z} := by
            simpa [Finset.filter_insert, hvnot] using hblue'
          obtain ⟨ms, hmsB, htr⟩ := ih hzB (hblue''.mono_sets (Finset.filter_subset _ _) subset_rfl)
          exact ⟨ms, hmsB, reversiblePebbleGame_mTr_mono (by omega) htr⟩
        · obtain ⟨ms₁, hms₁, htr₁⟩ := (ih hvB hwin).filter_ancestors
          obtain ⟨ms₂, hms₂, htr₂⟩ :=
            ih (fun h => (Finset.mem_insert.1 h).elim hvnez.symm hzB) hblue
          have hcardB : (insert v B).card = B.card + 1 := Finset.card_insert_of_notMem hvB
          have h1 : (reversiblePebbleGame G (k + 2 + B.card)).MTr B ms₁ (insert v B) :=
            reversiblePebbleGame_mTr_mono (by omega) htr₁
          have h2 : (reversiblePebbleGame G (k + 2 + B.card)).MTr
              (insert v B) ms₂ (insert z (insert v B)) := by
            rw [hcardB] at htr₂
            exact reversiblePebbleGame_mTr_mono (by omega) htr₂
          have hms₁_z : ∀ m ∈ ms₁, moveVertex m ∉ ({z} : Finset V) := by
            intro m hm hmz
            have hzEq : moveVertex m = z := Finset.mem_singleton.1 hmz
            have hanc := (hms₁ m hm).2
            rw [hzEq] at hanc
            exact hanc.elim hvnez.symm hzv
          have h3_fwd := reversiblePebbleGame_mTr_union_of_disjoint (F := {z}) htr₁ hms₁_z
          rw [Finset.card_singleton, Finset.union_singleton, Finset.union_singleton,
            Finset.insert_comm] at h3_fwd
          have h3_rev := reversiblePebbleGame_mTr_reverse hirrefl h3_fwd
            (by rw [Finset.card_insert_of_notMem hzB]; omega)
          have h3 : (reversiblePebbleGame G (k + 2 + B.card)).MTr
              (insert z (insert v B)) (ms₁.reverse.map Move.swap) (insert z B) := by
            rw [Finset.insert_comm] at h3_rev
            exact reversiblePebbleGame_mTr_mono (by omega) h3_rev
          refine ⟨ms₁ ++ ms₂ ++ ms₁.reverse.map Move.swap, ?_,
            Cslib.LTS.MTr.comp _ (Cslib.LTS.MTr.comp _ h1 h2) h3⟩
          intro m hm
          simp only [List.mem_append, List.mem_map, List.mem_reverse] at hm
          rcases hm with (hm | hm) | ⟨m', hm', rfl⟩
          · exact (hms₁ m hm).1
          · exact fun h => hms₂ m hm (Finset.mem_insert_of_mem h)
          · have hmv : moveVertex m'.swap = moveVertex m' := by cases m' <;> rfl
            rw [hmv]
            exact (hms₁ m' hm').1
      · rw [Finset.mem_singleton.1 hr'] at hwin
        obtain ⟨ms, hmsB, htr⟩ := ih hzB hwin
        exact ⟨ms, hmsB, reversiblePebbleGame_mTr_mono (by omega) htr⟩

/-- Upper bound direction: if Pebbler wins the Red–Blue game on `(G, z)` in `k`
additional rounds, then `z` is persistently reversibly pebblable with `k + 1` pebbles. -/
theorem persistentReversiblePebblable_of_rbWins (hG : WellFounded G.Adj) {k : ℕ} {z : V}
    (h : RBWins G k ∅ {z}) : PersistentReversiblePebblable G (k + 1) z := by
  obtain ⟨ms, -, htr⟩ := revPebblableFrom_of_rbWins hG (Finset.notMem_empty z) h
  simpa using ⟨ms, htr⟩

/-- Equivalence of Red–Blue and persistent reversible pebbling prices on finite acyclic
digraphs:
persistent reversible pebbling price `RB(G, z) = Rev(G, z)`. -/
theorem rbPrice_eq_persistentReversiblePebblingPrice [Finite V] (hG : WellFounded G.Adj) (z : V) :
    rbPrice G z = persistentReversiblePebblingPrice G z := by
  obtain ⟨k₀, hk₀⟩ := rbWins_of_wellFounded hG ∅ z
  have hrev₀ : PersistentReversiblePebblable G (k₀ + 1) z :=
    persistentReversiblePebblable_of_rbWins hG hk₀
  apply le_antisymm
  · obtain ⟨hpos, hwin⟩ := rbWins_of_persistentReversiblePebblable hG
      (persistentReversiblePebblable_persistentReversiblePebblingPrice hrev₀)
    have hle := rbPriceFrom_le hwin
    unfold rbPrice
    omega
  · obtain ⟨hpos, hwin⟩ := rbWins_rbPriceFrom_sub_one hk₀
    have hrev := persistentReversiblePebblable_of_rbWins hG hwin
    have hle := persistentReversiblePebblingPrice_le hrev
    unfold rbPrice
    omega

end ReversibleEquivalence

section BlueAPI

variable {V : Type*} [DecidableEq V] {G : Digraph V}

/-- `BlueWins` is monotone in the blue pebble budget. -/
theorem BlueWins.mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) {B R : Finset V}
    (h : BlueWins G b₁ B R) : BlueWins G b₂ B R := by
  induction h generalizing b₂ with
  | win hr hpred => exact .win hr hpred
  | step v hvB hvR _ _ ihB ihR =>
    obtain ⟨b₂', rfl⟩ : ∃ b₂', b₂ = b₂' + 1 := ⟨b₂ - 1, by omega⟩
    exact .step v hvB hvR (ihB (by omega)) (ihR (by omega))

/-- `BlueWins` is monotone in both the blue set `B` and the red set `R`. -/
theorem BlueWins.mono_sets {b : ℕ} {B₁ B₂ R₁ R₂ : Finset V} (hB : B₁ ⊆ B₂) (hR : R₁ ⊆ R₂)
    (h : BlueWins G b B₁ R₁) : BlueWins G b B₂ R₂ := by
  induction h generalizing B₂ R₂ with
  | win hr hpred => exact .win (hR hr) (fun u hu => hB (hpred u hu))
  | step v _ _ _ _ ihB ihR =>
    by_cases hvB : v ∈ B₂
    · exact (ihB (Finset.insert_subset_iff.2 ⟨hvB, hB⟩) hR).mono (Nat.le_succ _)
    · by_cases hvR : v ∈ R₂
      · exact ihR hB (Finset.insert_subset_iff.2 ⟨hvR, hR⟩)
      · exact .step v hvB hvR
          (ihB (Finset.insert_subset_insert v hB) hR)
          (ihR hB (Finset.insert_subset_insert v hR))

/-- Querying any vertex `v` yields a `BlueWins` step. -/
theorem BlueWins.step_any {b : ℕ} {B R : Finset V} (v : V)
    (hblue : BlueWins G b (insert v B) R) (hred : BlueWins G (b + 1) B (insert v R)) :
    BlueWins G (b + 1) B R := by
  by_cases hvB : v ∈ B
  · rw [Finset.insert_eq_of_mem hvB] at hblue
    exact hblue.mono (Nat.le_succ _)
  · by_cases hvR : v ∈ R
    · rw [Finset.insert_eq_of_mem hvR] at hred
      exact hred
    · exact .step v hvB hvR hblue hred

/-- Every Red–Blue winning strategy in `k` rounds is a blue-game winning strategy with at most `k`
blue pebbles. -/
theorem RBWins.blueWins {k : ℕ} {B R : Finset V} (h : RBWins G k B R) :
    BlueWins G k B R := by
  induction h with
  | win hr hpred => exact .win hr hpred
  | step v hvB hvR _ _ ihB ihR =>
    exact .step v hvB hvR ihB (ihR.mono (Nat.le_succ _))

/-- Pebbler wins `BlueWins G b B R` if and only if Pebbler can win against some single red vertex
`r ∈ R`. -/
theorem blueWins_iff_exists_singleton {b : ℕ} {B R : Finset V} :
    BlueWins G b B R ↔ ∃ r ∈ R, BlueWins G b B {r} := by
  constructor
  · intro h
    induction h with
    | win hr hpred => exact ⟨_, hr, .win (Finset.mem_singleton_self _) hpred⟩
    | step v _ _ _ _ ihB ihR =>
      obtain ⟨r₁, hr₁, hB₁⟩ := ihB
      obtain ⟨r₂, hr₂, hR₂⟩ := ihR
      rcases Finset.mem_insert.1 hr₂ with hr₂v | hr₂'
      · subst hr₂v
        refine ⟨r₁, hr₁, .step_any r₂ hB₁ ?_⟩
        exact hR₂.mono_sets subset_rfl
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
      · exact ⟨r₂, hr₂', hR₂⟩
  · rintro ⟨r, hr, h⟩
    exact h.mono_sets subset_rfl (Finset.singleton_subset_iff.2 hr)

/-- Removing vertices outside the strict ancestors of `t` from `B` does not harm
`BlueWins G b B {t}`. -/
private theorem BlueWins.filter_strictAncestors {b : ℕ} {B : Finset V}
    {t : V} [DecidablePred (fun u => Relation.TransGen G.Adj u t)]
    (h : BlueWins G b B {t}) :
    BlueWins G b (B.filter (fun u => Relation.TransGen G.Adj u t)) {t} := by
  classical
  have hmain : ∀ {b : ℕ} {B R : Finset V}, BlueWins G b B R →
      ∃ r ∈ R, BlueWins G b (B.filter (fun u => Relation.TransGen G.Adj u r)) {r} := by
    intro b B R h
    induction h with
    | win hr hpred =>
      exact ⟨_, hr, .win (Finset.mem_singleton_self _) fun u hu =>
        Finset.mem_filter.2 ⟨hpred u hu, Relation.TransGen.single hu⟩⟩
    | @step b' B R v _ _ _ _ ihB ihR =>
      obtain ⟨r₁, hr₁, hB₁⟩ := ihB
      obtain ⟨r₂, hr₂, hR₂⟩ := ihR
      rcases Finset.mem_insert.1 hr₂ with hr₂v | hr₂'
      · rw [hr₂v] at hR₂
        by_cases hvr : Relation.TransGen G.Adj v r₁
        · have hB₁' : BlueWins G b' (insert v (B.filter (Relation.TransGen G.Adj · r₁))) {r₁} := by
            simpa [Finset.filter_insert, hvr] using hB₁
          have hsub : B.filter (Relation.TransGen G.Adj · v) ⊆
              B.filter (Relation.TransGen G.Adj · r₁) := by
            intro u hu
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, hu.2.trans hvr⟩
          exact ⟨r₁, hr₁, .step_any v hB₁' (hR₂.mono_sets hsub
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))⟩
        · have hB₁' : BlueWins G b' (B.filter (Relation.TransGen G.Adj · r₁)) {r₁} := by
            simpa [Finset.filter_insert, hvr] using hB₁
          exact ⟨r₁, hr₁, hB₁'.mono (Nat.le_succ _)⟩
      · exact ⟨r₂, hr₂', hR₂⟩
  obtain ⟨r, hr, hwin⟩ := hmain h
  have hrt : r = t := Finset.mem_singleton.1 hr
  subst hrt
  convert hwin

/-- Structural splitting of any `BlueWins` derivation: some `r ∈ R` either wins immediately, wins
with strictly smaller blue budget, or has a strict ancestor `v ∉ B` witnessing a split step. -/
private theorem BlueWins.exists_split (hG : WellFounded G.Adj) {b : ℕ} {B R : Finset V}
    (h : BlueWins G b B R) :
    ∃ r ∈ R, (∀ u, G.Adj u r → u ∈ B) ∨
      (∃ b', b = b' + 1 ∧ BlueWins G b' B {r}) ∨
      (∃ (b' : ℕ) (v : V), b = b' + 1 ∧ v ∉ B ∧ v ≠ r ∧ Relation.TransGen G.Adj v r ∧
        BlueWins G b' (insert v B) {r} ∧ BlueWins G b B {v}) := by
  classical
  induction h with
  | win hr hpred => exact ⟨_, hr, Or.inl hpred⟩
  | @step b' B R v hvB hvR hblue hred ihB ihR =>
    obtain ⟨r₂, hr₂, hw₂⟩ := ihR
    rcases Finset.mem_insert.1 hr₂ with hr₂v | hr₂'
    · rw [hr₂v] at hw₂
      have hvwin : BlueWins G (b' + 1) B {v} := by
        rcases hw₂ with hpred | ⟨b'', hb'', hsm⟩ | ⟨b'', w, hb'', _, _, _, hbl, hwv⟩
        · exact .win (Finset.mem_singleton_self v) hpred
        · exact hsm.mono (by omega)
        · have hbb : b' = b'' := by omega
          subst hbb
          exact .step_any w hbl (hwv.mono_sets subset_rfl
            (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
      obtain ⟨r₁, hr₁, hB₁⟩ := blueWins_iff_exists_singleton.1 hblue
      by_cases hanc : Relation.TransGen G.Adj v r₁
      · have hne : v ≠ r₁ := fun heq => not_transGen_self hG v (heq ▸ hanc)
        exact ⟨r₁, hr₁, Or.inr (Or.inr ⟨b', v, rfl, hvB, hne, hanc, hB₁, hvwin⟩)⟩
      · have hdrop := hB₁.filter_strictAncestors
        have hdrop' : BlueWins G b' (B.filter (Relation.TransGen G.Adj · r₁)) {r₁} := by
          simpa [Finset.filter_insert, hanc] using hdrop
        exact ⟨r₁, hr₁,
          Or.inr (Or.inl ⟨b', rfl, hdrop'.mono_sets (Finset.filter_subset _ _) subset_rfl⟩)⟩
    · exact ⟨r₂, hr₂', hw₂⟩

/-- Any set `B'` containing all strict ancestors of `t` that lie in `B` preserves
`BlueWins G b B {t}`. -/
theorem BlueWins.of_subset_strictAncestors {b : ℕ} {B B' : Finset V} {t : V}
    (h : BlueWins G b B {t}) (hsub : ∀ u ∈ B, Relation.TransGen G.Adj u t → u ∈ B') :
    BlueWins G b B' {t} := by
  classical
  exact h.filter_strictAncestors.mono_sets (fun u hu => by
    obtain ⟨huB, htr⟩ := Finset.mem_filter.1 hu
    exact hsub u huB htr) subset_rfl

/-- `bluePriceFrom G B t` is bounded by `b + 1` whenever `BlueWins G b B {t}`. -/
theorem bluePriceFrom_le {b : ℕ} {B : Finset V} {t : V} (h : BlueWins G b B {t}) :
    bluePriceFrom G B t ≤ b + 1 := by
  unfold bluePriceFrom
  split_ifs
  · omega
  · exact Nat.sInf_le ⟨b, rfl, h⟩

/-- On a well-founded finite digraph, `BlueWins G b B {t}` always holds for some `b`. -/
theorem exists_blueWins [Finite V] (hG : WellFounded G.Adj) (B : Finset V) (t : V) :
    ∃ b, BlueWins G b B {t} :=
  let ⟨k, hk⟩ := rbWins_of_wellFounded hG B t
  ⟨k, hk.blueWins⟩

/-- If `t ∉ B` and `BlueWins G b B {t}` for some `b`, then `bluePriceFrom G B t ≥ 1` and
`BlueWins G (bluePriceFrom G B t - 1) B {t}`. -/
theorem blueWins_bluePriceFrom_sub_one {b : ℕ} {B : Finset V} {t : V} (htB : t ∉ B)
    (h : BlueWins G b B {t}) :
    1 ≤ bluePriceFrom G B t ∧ BlueWins G (bluePriceFrom G B t - 1) B {t} := by
  unfold bluePriceFrom
  simp only [htB, ↓reduceIte]
  have hmem := Nat.sInf_mem (s := {c | ∃ b, c = b + 1 ∧ BlueWins G b B {t}}) ⟨b + 1, b, rfl, h⟩
  obtain ⟨b₀, hb₀, hwin⟩ := hmem
  rw [hb₀]
  exact ⟨Nat.succ_pos _, hwin⟩

/-- `bluePriceFrom G B t` is at least `1` on any finite acyclic digraph. -/
theorem one_le_bluePriceFrom [Finite V] (hG : WellFounded G.Adj) (B : Finset V) (t : V) :
    1 ≤ bluePriceFrom G B t := by
  by_cases htB : t ∈ B
  · simp [bluePriceFrom, htB]
  · exact (blueWins_bluePriceFrom_sub_one htB (exists_blueWins hG B t).choose_spec).1

/-- `bluePriceFrom G B t = 1` whenever all predecessors of `t` lie in `B`. -/
theorem bluePriceFrom_eq_one_of_pred_subset {B : Finset V} {t : V}
    (hpred : ∀ u, G.Adj u t → u ∈ B) : bluePriceFrom G B t = 1 := by
  have hwin : BlueWins G 0 B {t} := .win (Finset.mem_singleton_self t) hpred
  by_cases htB : t ∈ B
  · simp [bluePriceFrom, htB]
  · exact le_antisymm (bluePriceFrom_le hwin) (blueWins_bluePriceFrom_sub_one htB hwin).1

/-- `bluePriceFrom G B t` is antitonic in `B`. -/
theorem bluePriceFrom_anti [Finite V] (hG : WellFounded G.Adj) {B₁ B₂ : Finset V} (hB : B₁ ⊆ B₂)
    (t : V) : bluePriceFrom G B₂ t ≤ bluePriceFrom G B₁ t := by
  by_cases htB₂ : t ∈ B₂
  · simp only [bluePriceFrom, htB₂, ↓reduceIte]
    exact one_le_bluePriceFrom hG B₁ t
  · have htB₁ : t ∉ B₁ := fun h => htB₂ (hB h)
    obtain ⟨h1, hwin⟩ := blueWins_bluePriceFrom_sub_one htB₁
      (exists_blueWins hG B₁ t).choose_spec
    have hle := bluePriceFrom_le (hwin.mono_sets hB subset_rfl)
    omega

/-- Blue pebbling recurrence (upper bound): for every `v ∉ B ∪ {t}`,
`Blue(G_{B,t}) ≤ max (Blue(G_{B,v})) (Blue(G_{B ∪ {v}, t}) + 1)`. -/
theorem bluePriceFrom_le_max_step [Finite V] (hG : WellFounded G.Adj) (B : Finset V) (t v : V)
    (hvB : v ∉ B) (hvt : v ≠ t) :
    bluePriceFrom G B t ≤ max (bluePriceFrom G B v) (bluePriceFrom G (insert v B) t + 1) := by
  by_cases htB : t ∈ B
  · simp only [bluePriceFrom, htB, ↓reduceIte]
    exact le_trans (one_le_bluePriceFrom hG B v) (le_max_left _ _)
  · have htBv : t ∉ insert v B := fun h => (Finset.mem_insert.1 h).elim hvt.symm htB
    obtain ⟨h1v, hwinv⟩ := blueWins_bluePriceFrom_sub_one hvB
      (exists_blueWins hG B v).choose_spec
    obtain ⟨h1t, hwint⟩ := blueWins_bluePriceFrom_sub_one htBv
      (exists_blueWins hG (insert v B) t).choose_spec
    set b := max (bluePriceFrom G B v - 1) (bluePriceFrom G (insert v B) t)
    have hstep : BlueWins G b B {t} := by
      have hb1 : 1 ≤ b := le_trans h1t (le_max_right _ _)
      obtain ⟨b', hb'⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [hb']
      exact .step_any v
        (hwint.mono (by omega))
        ((hwinv.mono_sets subset_rfl
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))).mono (by omega))
    exact (bluePriceFrom_le hstep).trans (by omega)

/-- Blue pebbling recurrence (lower bound witness): if `Blue(G_{B,t}) > 1`, there exists a strict
ancestor `v ∉ B ∪ {t}` of `t` such that `Blue(G_{B ∪ {v}, t}) < Blue(G_{B,t})` and
`Blue(G_{B,v}) ≤ Blue(G_{B,t})`. -/
theorem exists_bluePriceFrom_insert_lt [Finite V] (hG : WellFounded G.Adj) (B : Finset V) (t : V)
    (hgt : 1 < bluePriceFrom G B t) :
    ∃ v, v ∉ B ∧ v ≠ t ∧ Relation.TransGen G.Adj v t ∧
      bluePriceFrom G (insert v B) t < bluePriceFrom G B t ∧
      bluePriceFrom G B v ≤ bluePriceFrom G B t := by
  have htB : t ∉ B := by
    intro h; simp [bluePriceFrom, h] at hgt
  obtain ⟨h1, hwin⟩ := blueWins_bluePriceFrom_sub_one htB
    (exists_blueWins hG B t).choose_spec
  obtain ⟨r, hr, hsplit⟩ := hwin.exists_split hG
  have hrt : r = t := Finset.mem_singleton.1 hr
  rw [hrt] at hsplit
  rcases hsplit with hpred | ⟨b', hb', hsm⟩ | ⟨b', v, hb', hvB, hvt, hanc, hbl, hvv⟩
  · have := bluePriceFrom_eq_one_of_pred_subset (G := G) (B := B) (t := t) hpred
    omega
  · have := bluePriceFrom_le hsm
    omega
  · refine ⟨v, hvB, hvt, hanc, ?_, ?_⟩
    · have := bluePriceFrom_le hbl
      omega
    · have := bluePriceFrom_le hvv
      omega

/-- `Blue(G, z) ≤ RB(G, z)` on any finite acyclic digraph. -/
theorem bluePrice_le_rbPrice [Finite V] (hG : WellFounded G.Adj) (z : V) :
    bluePrice G z ≤ rbPrice G z := by
  obtain ⟨h1, hwin⟩ := rbWins_rbPriceFrom_sub_one (rbWins_of_wellFounded hG ∅ z).choose_spec
  have hle := bluePriceFrom_le hwin.blueWins
  unfold bluePrice rbPrice
  omega

/-- `Blue(G, z) ≤ Rev(G, z)` on any finite acyclic digraph. -/
theorem bluePrice_le_persistentReversiblePebblingPrice [Finite V] (hG : WellFounded G.Adj)
    (z : V) : bluePrice G z ≤ persistentReversiblePebblingPrice G z := by
  rw [← rbPrice_eq_persistentReversiblePebblingPrice hG z]
  exact bluePrice_le_rbPrice hG z

end BlueAPI

section BlackLeBlue

variable {V : Type*} [DecidableEq V]

/-- The digraph obtained from `G` by deleting all outgoing edges from `B` (so vertices in `B` act
as already-pebbled assumptions). -/
private def delOut (G : Digraph V) (B : Finset V) : Digraph V where
  Adj u v := G.Adj u v ∧ u ∉ B

private theorem blackPebblable_delOut_comp {G : Digraph V} {B : Finset V} {v t : V} {s₁ s₂ : ℕ}
    (hv : BlackPebblable (delOut G B) s₁ v)
    (ht : BlackPebblable (delOut G (insert v B)) s₂ t) :
    BlackPebblable (delOut G B) (max s₁ (s₂ + 1)) t := by
  obtain ⟨ms₁, h₁⟩ := blackPebblable_iff_exists_mTr_singleton.1 hv
  obtain ⟨ms₂, C, h₂, htC⟩ := ht
  have hlift : ∀ {D₁ D₂ : Finset V} {ms : List (Move V)},
      (blackPebbleGame (delOut G (insert v B)) s₂).MTr D₁ ms D₂ →
      ∃ ms', (blackPebbleGame (delOut G B) (s₂ + 1)).MTr (insert v D₁) ms' (insert v D₂) := by
    intro D₁ D₂ ms hm
    induction hm with
    | refl => exact ⟨[], .refl⟩
    | @stepL C₁ m C₂ ms C₃ hstep _ ih =>
      obtain ⟨ms', hms'⟩ := ih
      have hcard : (insert v C₂).card ≤ s₂ + 1 :=
        (Finset.card_insert_le v C₂).trans (Nat.add_le_add_right hstep.2 1)
      cases hstep.1 with
      | @place x hpred =>
        have hpred' : ∀ u, (delOut G B).Adj u x → u ∈ insert v C₁ := by
          intro u ⟨hux, huB⟩
          by_cases huv : u = v
          · exact huv ▸ Finset.mem_insert_self v C₁
          · exact Finset.mem_insert_of_mem
              (hpred u ⟨hux, fun h => (Finset.mem_insert.1 h).elim huv huB⟩)
        rw [Finset.insert_comm v x C₁] at hms' hcard
        exact ⟨.place x :: ms', .stepL ⟨.place hpred', hcard⟩ hms'⟩
      | @remove x =>
        by_cases hxv : x = v
        · subst hxv
          have heq : insert x (C₁.erase x) = insert x C₁ := by
            ext y; simp [Finset.mem_insert]
          exact ⟨ms', heq ▸ hms'⟩
        · have heq : insert v (C₁.erase x) = (insert v C₁).erase x := by
            ext y
            by_cases hyx : y = x
            · simp [hyx, hxv]
            · simp [Finset.mem_insert, Finset.mem_erase, hyx]
          exact ⟨.remove x :: ms', .stepL ⟨heq ▸ .remove, hcard⟩ hms'⟩
  obtain ⟨ms₂', h₂'⟩ := hlift h₂
  have hemp : insert v (∅ : Finset V) = {v} := rfl
  rw [hemp] at h₂'
  refine ⟨ms₁ ++ ms₂', insert v C, Cslib.LTS.MTr.comp _
    (blackPebbleGame_mTr_mono (le_max_left _ _) h₁)
    (blackPebbleGame_mTr_mono (le_max_right _ _) h₂'), Finset.mem_insert_of_mem htC⟩

/-- Auxiliary generalized `Black(G - B, t) ≤ Blue(G_{B,t})` by induction on `(|V| - |B|, t)`. -/
private theorem blackPebblable_delOut_bluePriceFrom [Fintype V] {G : Digraph V}
    (hG : WellFounded G.Adj) (n : ℕ) :
    ∀ (B : Finset V), Fintype.card V - B.card ≤ n →
      ∀ (t : V), t ∉ B → BlackPebblable (delOut G B) (bluePriceFrom G B t) t := by
  induction n with
  | zero =>
    intro B hB t htB
    have hcard : B.card < Fintype.card V := by
      have : insert t B ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem htB, Finset.card_univ] at this
      omega
    omega
  | succ n ih =>
    intro B hB t htB
    induction t using (hG.transGen).induction with
    | _ t iht =>
      by_cases h1 : bluePriceFrom G B t = 1
      · rw [h1]
        obtain ⟨-, hwin⟩ := blueWins_bluePriceFrom_sub_one htB
          (exists_blueWins hG B t).choose_spec
        rw [h1, Nat.sub_self] at hwin
        cases hwin with
        | win hr hpred =>
          have hrt : _ = t := Finset.mem_singleton.1 hr
          rw [hrt] at hpred
          refine ⟨[.place t], {t}, .single _ ⟨.place ?_, by simp⟩, Finset.mem_singleton_self t⟩
          intro u ⟨hut, huB⟩
          exact absurd (hpred u hut) huB
      · have hpos := one_le_bluePriceFrom hG B t
        have hgt : 1 < bluePriceFrom G B t := by omega
        obtain ⟨v, hvB, hvt, hanc, hlt, hle⟩ := exists_bluePriceFrom_insert_lt hG B t hgt
        have hvpeb : BlackPebblable (delOut G B) (bluePriceFrom G B v) v := iht v hanc hvB
        have hB' : Fintype.card V - (insert v B).card ≤ n := by
          rw [Finset.card_insert_of_notMem hvB]
          have : (insert v B).card ≤ Fintype.card V := Finset.card_le_univ _
          rw [Finset.card_insert_of_notMem hvB] at this
          omega
        have htBv : t ∉ insert v B := fun h => (Finset.mem_insert.1 h).elim hvt.symm htB
        have htpeb : BlackPebblable (delOut G (insert v B)) (bluePriceFrom G (insert v B) t) t :=
          ih (insert v B) hB' t htBv
        exact (blackPebblable_delOut_comp hvpeb htpeb).mono (by omega)

/-- **Lemma `black<blue`**: for any finite acyclic digraph `G` and vertex `z`,
`Black(G, z) ≤ Blue(G, z)`. -/
theorem blackPebblingPrice_le_bluePrice [Finite V] {G : Digraph V} (hG : WellFounded G.Adj)
    (z : V) : blackPebblingPrice G z ≤ bluePrice G z := by
  have := Fintype.ofFinite V
  have hdel : delOut G ∅ = G := by
    ext u v; simp [delOut]
  have hpeb := blackPebblable_delOut_bluePriceFrom hG (Fintype.card V) ∅ (by simp) z
    (Finset.notMem_empty z)
  rw [hdel] at hpeb
  exact blackPebblingPrice_le hpeb

end BlackLeBlue

section TreesAndPaths

/-- On the directed path `0 → 1 → ⋯`, Pebbler wins the blue pebble game on vertex `n` using at
most `1` blue pebble (`Blue(P_n) ≤ 2`), by querying `n - 1, n - 2, …, 0` in reverse order. -/
theorem blueWins_pathDigraph_one (n : ℕ) : BlueWins pathDigraph 1 ∅ {n} := by
  induction n with
  | zero =>
    exact .win (Finset.mem_singleton_self 0) (fun _ hu => absurd hu pathDigraph_source)
  | succ n ih =>
    refine .step_any n ?_ ?_
    · refine .win (Finset.mem_singleton_self (n + 1)) fun u hu => ?_
      rw [pathDigraph_adj] at hu
      exact Finset.mem_insert.2 (Or.inl (by omega))
    · exact ih.mono_sets subset_rfl
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self n {n + 1}))

/-- The blue pebbling cost of any vertex `n` on `pathDigraph` is at most `2`. -/
theorem bluePrice_pathDigraph_le_two (n : ℕ) : bluePrice pathDigraph n ≤ 2 :=
  bluePriceFrom_le (blueWins_pathDigraph_one n)

/-- For `n ≥ 1`, the blue pebbling cost of `n` on `pathDigraph` equals `2`. -/
theorem bluePrice_pathDigraph_succ (n : ℕ) : bluePrice pathDigraph (n + 1) = 2 := by
  apply le_antisymm (bluePrice_pathDigraph_le_two (n + 1))
  obtain ⟨h1, hwin⟩ := blueWins_bluePriceFrom_sub_one (Finset.notMem_empty (n + 1))
    (blueWins_pathDigraph_one (n + 1))
  by_contra hlt
  have h0 : bluePrice pathDigraph (n + 1) - 1 = 0 := by unfold bluePrice at *; omega
  unfold bluePrice at h0
  rw [h0] at hwin
  cases hwin with
  | win hr hpred =>
    have hreq : _ = n + 1 := Finset.mem_singleton.1 hr
    rw [hreq] at hpred
    exact Finset.notMem_empty n (hpred n (by rw [pathDigraph_adj]))

/-- Every vertex `v` of `completeBinaryTree h` is winnable in `BlueWins` with at most
`h - v.path.length + 1` blue pebbles when `v.path.length < h`, and `0` when it is a leaf. -/
theorem blueWins_completeBinaryTree (h : ℕ) :
    ∀ (v : BinaryTreeVertex h),
      BlueWins (completeBinaryTree h) (if v.path.length < h then h - v.path.length + 1 else 0)
        ∅ {v} := by
  intro v
  induction hd : h - v.path.length generalizing v with
  | zero =>
    have hnot : ¬ v.path.length < h := by omega
    simp only [hnot, ↓reduceIte]
    refine .win (Finset.mem_singleton_self v) fun u hu => ?_
    rw [completeBinaryTree_adj] at hu
    rcases hu with ⟨b, hb⟩
    have := u.length_le
    simp only [hb, List.length_append, List.length_singleton] at this
    omega
  | succ d ih =>
    have hlt : v.path.length < h := by omega
    simp only [hlt, ↓reduceIte]
    let u₀ : BinaryTreeVertex h := ⟨v.path ++ [false], by simp; omega⟩
    let u₁ : BinaryTreeVertex h := ⟨v.path ++ [true], by simp; omega⟩
    have h0 : h - u₀.path.length = d := by simp [u₀]; omega
    have h1 : h - u₁.path.length = d := by simp [u₁]; omega
    have ih₀ : BlueWins (completeBinaryTree h) (d + 1) ∅ {u₀} := by
      have := ih u₀ h0
      refine this.mono ?_
      split_ifs <;> omega
    have ih₁ : BlueWins (completeBinaryTree h) (d + 1) ∅ {u₁} := by
      have := ih u₁ h1
      refine this.mono ?_
      split_ifs <;> omega
    refine .step_any u₀ ?_
      ((ih₀.mono (Nat.le_succ _)).mono_sets subset_rfl
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
    refine .step_any u₁ ?_
      (ih₁.mono_sets (Finset.empty_subset _)
        (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)))
    refine .win (Finset.mem_singleton_self v) fun u hu => ?_
    rw [completeBinaryTree_adj] at hu
    rcases hu with ⟨b, hb⟩
    cases b
    · have : u = u₀ := BinaryTreeVertex.ext hb
      subst this; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have : u = u₁ := BinaryTreeVertex.ext hb
      subst this; exact Finset.mem_insert_self _ _

/-- `BinaryTreeVertex h` is finite. -/
private theorem finite_binaryTreeVertex (h : ℕ) : Finite (BinaryTreeVertex h) := by
  let f : BinaryTreeVertex h → List.Vector Bool (h + 1) × Fin (h + 1) := fun v =>
    (⟨v.path ++ List.replicate (h + 1 - v.path.length) false, by
      have := v.length_le; simp; omega⟩,
      ⟨v.path.length, Nat.lt_succ_of_le v.length_le⟩)
  refine Finite.of_injective f fun u v huv => ?_
  have hlen : u.path.length = v.path.length := congrArg (fun p => p.2.val) huv
  have hlist : u.path ++ List.replicate (h + 1 - u.path.length) false =
      v.path ++ List.replicate (h + 1 - v.path.length) false :=
    congrArg (fun p => p.1.val) huv
  apply BinaryTreeVertex.ext
  exact (List.append_inj hlist hlen).1

/-- On the complete binary tree of height `h ≥ 1`, the blue pebbling cost of the root equals its
black pebbling price `h + 2`. -/
theorem bluePrice_completeBinaryTree_root {h : ℕ} (hh : h ≠ 0) :
    bluePrice (completeBinaryTree h) (BinaryTreeVertex.root h) =
      blackPebblingPrice (completeBinaryTree h) (BinaryTreeVertex.root h) := by
  have : Finite (BinaryTreeVertex h) := finite_binaryTreeVertex h
  have hwf : WellFounded (completeBinaryTree h).Adj := by
    refine (InvImage.wf (fun v : BinaryTreeVertex h => h - v.path.length) wellFounded_lt).mono ?_
    intro u v huv
    rw [completeBinaryTree_adj] at huv
    rcases huv with ⟨b, hb⟩
    have := u.length_le
    have : u.path.length = v.path.length + 1 := by simp [hb]
    change h - u.path.length < h - v.path.length
    omega
  apply le_antisymm
  · rw [blackPebblingPrice_completeBinaryTree_root hh]
    have hwin := blueWins_completeBinaryTree h (BinaryTreeVertex.root h)
    have hlen : (BinaryTreeVertex.root h).path.length = 0 := rfl
    have hpos : 0 < h := Nat.pos_of_ne_zero hh
    simp only [hlen, hpos, ↓reduceIte, Nat.sub_zero] at hwin
    exact bluePriceFrom_le hwin
  · exact blackPebblingPrice_le_bluePrice hwf (BinaryTreeVertex.root h)

end TreesAndPaths

end Cslib.Pebbling
