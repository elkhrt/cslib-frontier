module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Fintype.List
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Bounds.Basic

/-!
# Dissimilarity of Strings and the Dwork–Stockmeyer Index

For a formal language `L : Set (List Γ)` and a length bound `n : ℕ`, two words `w` and `w'` of
length at most `n` are `n`-dissimilar (`CslibFrontier.Computability.Dissimilar L n w w'`) if there
exists a distinguishing suffix `v` with `(w ++ v).length ≤ n`, `(w' ++ v).length ≤ n`, and
`w ++ v ∈ L ↔ w' ++ v ∉ L`. The dissimilarity index
`CslibFrontier.Computability.dissimilarityIndex L n` (`D_L(n)`) is the maximum cardinality of a set
of
pairwise `n`-dissimilar words.

## Main definitions

* `CslibFrontier.Computability.Dissimilar`: the `n`-dissimilarity relation for a language `L`.
* `CslibFrontier.Computability.dissimilarityIndex`: the Dwork–Stockmeyer index `D_L(n)`.

## Main results

* `CslibFrontier.Computability.dissimilar_symm`: `n`-dissimilarity is symmetric.
* `CslibFrontier.Computability.dissimilar_irrefl`: `n`-dissimilarity is irreflexive.
* `CslibFrontier.Computability.dissimilar_mono`: `n`-dissimilarity is monotone in `n`.
* `CslibFrontier.Computability.le_dissimilarityIndex_of_pairwise`: any finite set of pairwise
  `n`-dissimilar words of length at most `n` has cardinality at most `D_L(n)`.
* `CslibFrontier.Computability.dissimilarityIndex_mono`: `D_L(n)` is monotone in `n`.
* `CslibFrontier.Computability.dissimilarityIndex_pos`: `1 ≤ D_L(n)` whenever `Γ` is nonempty or
  always (witnessed by the empty word).
-/

public section

namespace CslibFrontier.Computability

variable {Γ : Type*}

/-- Two words `w` and `w'` are `n`-dissimilar for a language `L` (written `w ≁_{L,n} w'`) if
both have length at most `n` and there exists a distinguishing suffix `v` such that `w ++ v` and
`w' ++ v` both have length at most `n` and differ in membership in `L`. -/
def Dissimilar (L : Set (List Γ)) (n : ℕ) (w w' : List Γ) : Prop :=
  w.length ≤ n ∧ w'.length ≤ n ∧
    ∃ v : List Γ, (w ++ v).length ≤ n ∧ (w' ++ v).length ≤ n ∧
      (w ++ v ∈ L ↔ w' ++ v ∉ L)

lemma dissimilar_iff {L : Set (List Γ)} {n : ℕ} {w w' : List Γ} :
    Dissimilar L n w w' ↔
      w.length ≤ n ∧ w'.length ≤ n ∧
        ∃ v : List Γ, (w ++ v).length ≤ n ∧ (w' ++ v).length ≤ n ∧
          (w ++ v ∈ L ↔ w' ++ v ∉ L) :=
  Iff.rfl

/-- `n`-dissimilarity is symmetric. -/
theorem dissimilar_symm {L : Set (List Γ)} {n : ℕ} {w w' : List Γ}
    (h : Dissimilar L n w w') : Dissimilar L n w' w := by
  obtain ⟨hw, hw', v, hwv, hw'v, hiff⟩ := h
  exact ⟨hw', hw, v, hw'v, hwv, by tauto⟩

/-- `n`-dissimilarity is irreflexive. -/
theorem dissimilar_irrefl (L : Set (List Γ)) (n : ℕ) (w : List Γ) :
    ¬ Dissimilar L n w w := by
  rintro ⟨-, -, v, -, -, hiff⟩
  tauto

/-- Distinctness follows from `n`-dissimilarity. -/
theorem ne_of_dissimilar {L : Set (List Γ)} {n : ℕ} {w w' : List Γ}
    (h : Dissimilar L n w w') : w ≠ w' := by
  rintro rfl
  exact dissimilar_irrefl L n w h

/-- `n`-dissimilarity is monotone in the length bound `n`. -/
theorem dissimilar_mono {L : Set (List Γ)} {n m : ℕ} (hnm : n ≤ m) {w w' : List Γ}
    (h : Dissimilar L n w w') : Dissimilar L m w w' := by
  obtain ⟨hw, hw', v, hwv, hw'v, hiff⟩ := h
  exact ⟨hw.trans hnm, hw'.trans hnm, v, hwv.trans hnm, hw'v.trans hnm, hiff⟩

/-- A finite set `W` of words is an `n`-dissimilarity witness for `L` if all words in `W` have
length at most `n` and distinct words in `W` are pairwise `n`-dissimilar. -/
def IsDissimilarSet (L : Set (List Γ)) (n : ℕ) (W : Finset (List Γ)) : Prop :=
  (∀ w ∈ W, w.length ≤ n) ∧
    ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Dissimilar L n w w'

/-- Every `n`-dissimilarity witness set for `L` has bounded cardinality when `Γ` is finite. -/
theorem card_le_of_isDissimilarSet [Fintype Γ] {L : Set (List Γ)} {n : ℕ}
    {W : Finset (List Γ)} (hW : IsDissimilarSet L n W) :
    W.card ≤ Fintype.card (Σ k : Fin (n + 1), Fin k.val → Γ) := by
  classical
  let f : W → (Σ k : Fin (n + 1), Fin k.val → Γ) := fun x =>
    ⟨⟨x.1.length, Nat.lt_succ_of_le (hW.1 x.1 x.2)⟩, fun i => x.1[i.val]⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hget : ∀ {m₁ m₂ : ℕ} {hm₁ : m₁ < n + 1} {hm₂ : m₂ < n + 1}
        {g₁ : Fin m₁ → Γ} {g₂ : Fin m₂ → Γ},
        (⟨⟨m₁, hm₁⟩, g₁⟩ : Σ k : Fin (n + 1), Fin k.val → Γ) = ⟨⟨m₂, hm₂⟩, g₂⟩ →
        m₁ = m₂ ∧ ∀ i (hi₁ : i < m₁) (hi₂ : i < m₂), g₁ ⟨i, hi₁⟩ = g₂ ⟨i, hi₂⟩ := by
      intro m₁ m₂ hm₁ hm₂ g₁ g₂ heq
      cases heq
      exact ⟨rfl, fun _ _ _ => rfl⟩
    obtain ⟨hlen, hidx⟩ := hget hab
    exact Subtype.ext (List.ext_getElem hlen fun i ha hb => hidx i ha hb)
  simpa using Fintype.card_le_of_injective f hinj

/-- The Dwork–Stockmeyer dissimilarity index `D_L(n)`: the maximum cardinality of a finite set of
words of length at most `n` that are pairwise `n`-dissimilar with respect to `L`. -/
noncomputable def dissimilarityIndex [Fintype Γ] (L : Set (List Γ)) (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ W : Finset (List Γ), IsDissimilarSet L n W ∧ W.card = d}

/-- Any finite set of pairwise `n`-dissimilar words has cardinality at most `D_L(n)`. -/
theorem le_dissimilarityIndex_of_isDissimilarSet [Fintype Γ] {L : Set (List Γ)} {n : ℕ}
    {W : Finset (List Γ)} (hW : IsDissimilarSet L n W) :
    W.card ≤ dissimilarityIndex L n := by
  refine le_csSup ?_ ⟨W, hW, rfl⟩
  refine ⟨Fintype.card (Σ k : Fin (n + 1), Fin k.val → Γ), ?_⟩
  rintro d ⟨W', hW', rfl⟩
  exact card_le_of_isDissimilarSet hW'

/-- Convenience form of `le_dissimilarityIndex_of_isDissimilarSet` taking an explicit
pairwise-dissimilarity proof. -/
theorem le_dissimilarityIndex_of_pairwise [Fintype Γ] {L : Set (List Γ)} {n : ℕ}
    {W : Finset (List Γ)} (hlen : ∀ w ∈ W, w.length ≤ n)
    (hpair : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Dissimilar L n w w') :
    W.card ≤ dissimilarityIndex L n :=
  le_dissimilarityIndex_of_isDissimilarSet ⟨hlen, hpair⟩

/-- `D_L(n)` is always at least `1` (witnessed by the singleton `{[]}`). -/
theorem one_le_dissimilarityIndex [Fintype Γ] (L : Set (List Γ)) (n : ℕ) :
    1 ≤ dissimilarityIndex L n := by
  have h : IsDissimilarSet L n {[]} := by
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_singleton] at hw
      simp [hw]
    · intro w hw w' hw' hne
      simp only [Finset.mem_singleton] at hw hw'
      exact absurd (hw.trans hw'.symm) hne
  simpa using le_dissimilarityIndex_of_isDissimilarSet h

/-- `D_L(n)` is strictly positive for all `n`. -/
theorem dissimilarityIndex_pos [Fintype Γ] (L : Set (List Γ)) (n : ℕ) :
    0 < dissimilarityIndex L n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_dissimilarityIndex L n)

/-- `D_L(n)` is monotone in `n`. -/
theorem dissimilarityIndex_mono [Fintype Γ] (L : Set (List Γ)) :
    Monotone (dissimilarityIndex L) := by
  intro n m hnm
  have hne : ({d : ℕ | ∃ W : Finset (List Γ), IsDissimilarSet L n W ∧ W.card = d}).Nonempty :=
    ⟨1, {[]}, ⟨by simp, by intro w hw w' hw' hne; simp_all⟩, rfl⟩
  have hbdd : BddAbove {d : ℕ | ∃ W : Finset (List Γ), IsDissimilarSet L m W ∧ W.card = d} := by
    refine ⟨Fintype.card (Σ k : Fin (m + 1), Fin k.val → Γ), ?_⟩
    rintro d ⟨W, hW, rfl⟩
    exact card_le_of_isDissimilarSet hW
  refine csSup_le_csSup hbdd hne ?_
  rintro d ⟨W, hW, rfl⟩
  exact ⟨W, ⟨fun w hw => (hW.1 w hw).trans hnm,
    fun w hw w' hw' hne => dissimilar_mono hnm (hW.2 w hw w' hw' hne)⟩, rfl⟩

/-- Upper bound on `D_L(n)` by the number of words of length at most `n`. -/
theorem dissimilarityIndex_le_card [Fintype Γ] (L : Set (List Γ)) (n : ℕ) :
    dissimilarityIndex L n ≤ Fintype.card (Σ k : Fin (n + 1), Fin k.val → Γ) := by
  have hne : ({d : ℕ | ∃ W : Finset (List Γ), IsDissimilarSet L n W ∧ W.card = d}).Nonempty :=
    ⟨1, {[]}, ⟨by simp, by intro w hw w' hw' hne; simp_all⟩, rfl⟩
  refine csSup_le hne ?_
  rintro d ⟨W, hW, rfl⟩
  exact card_le_of_isDissimilarSet hW

/-- For the empty language, `D_∅(n) = 1`. -/
theorem dissimilarityIndex_empty [Fintype Γ] (n : ℕ) :
    dissimilarityIndex (∅ : Set (List Γ)) n = 1 := by
  apply le_antisymm _ (one_le_dissimilarityIndex ∅ n)
  have hne : ({d : ℕ | ∃ W : Finset (List Γ), IsDissimilarSet (∅ : Set (List Γ)) n W ∧
      W.card = d}).Nonempty :=
    ⟨1, {[]}, ⟨by simp, by intro w hw w' hw' hne; simp_all⟩, rfl⟩
  refine csSup_le hne ?_
  rintro d ⟨W, hW, rfl⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨w, hw, w', hw', hne'⟩ := Finset.one_lt_card.mp hgt
  obtain ⟨-, -, v, -, -, hiff⟩ := hW.2 w hw w' hw' hne'
  exact Set.notMem_empty _ (hiff.mpr (Set.notMem_empty _))

end CslibFrontier.Computability
