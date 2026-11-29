module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

/-!
# Boolean Hierarchy Combinators and the Mind-Change Function

Normal-form Boolean operators used to define finite Boolean hierarchies over complexity classes:
the alternating decision-list function `delta` (`Δ_q`), the `q`-bit parity function `parityVec`
(`⊕_q`), coordinatewise monotonicity on `{0, 1}^q`, and the mind-change function `mindChange`
counting the maximum number of output alternations along a strictly increasing Boolean chain.

Together with the monotone coordinate transformations `suffixOr`, `weightGe`, and `mcGe`, these
results establish exact algebraic reductions between `Δ_q`, `⊕_q`, and arbitrary Boolean
combinators `out : (Fin q → Bool) → Bool` via their mind-change decomposition.

## Main definitions

* `CslibFrontier.Foundations.BooleanAnalysis.delta`: the alternating decision-list operator `Δ_q`.
* `CslibFrontier.Foundations.BooleanAnalysis.parityVec`: the `q`-bit parity operator `⊕_q`.
* `CslibFrontier.Foundations.BooleanAnalysis.IsMonotoneBool`: coordinatewise monotonicity on
  `Fin q → Bool`.
* `CslibFrontier.Foundations.BooleanAnalysis.hammingWeight`: number of `true` coordinates.
* `CslibFrontier.Foundations.BooleanAnalysis.mindChange`: maximum number of output alternations
  along a strictly increasing chain ending at a given Boolean vector.

## Main results

* `CslibFrontier.Foundations.BooleanAnalysis.delta_eq_odd_maxIndex`: `Δ_q` equals the parity of
  the largest 1-based true coordinate index.
* `CslibFrontier.Foundations.BooleanAnalysis.delta_eq_parityVec_of_antitone`: `Δ_q` agrees with
  `⊕_q` on prefix-of-ones Boolean vectors.
* `CslibFrontier.Foundations.BooleanAnalysis.out_eq_xor_mindChange`: parity invariant
  `out v = xor (out 0) (decide (Odd (mindChange out v)))`.
* `CslibFrontier.Foundations.BooleanAnalysis.parityVec_suffixOr`: monotone reduction from `Δ_q`
  to `⊕_q`.
* `CslibFrontier.Foundations.BooleanAnalysis.delta_weightGe`: monotone reduction from `⊕_q` to
  `Δ_q`.
* `CslibFrontier.Foundations.BooleanAnalysis.xor_delta_mcGe`: decomposition of an arbitrary
  Boolean function `out` into `Δ_q` applied to `q` monotone mind-change threshold predicates.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

/-- The alternating decision-list Boolean function `Δ_q : (Fin q → Bool) → Bool`.
Inductively: `Δ_0 = false`, `Δ_{q+1}(z, b) = Δ_q(z) ∨ b` when `q + 1` is odd, and
`Δ_{q+1}(z, b) = Δ_q(z) ∧ ¬b` when `q + 1` is even. -/
@[expose] def delta : (q : ℕ) → (Fin q → Bool) → Bool
  | 0, _ => false
  | q + 1, z =>
    if Odd (q + 1) then
      delta q (Fin.init z) || z (Fin.last q)
    else
      delta q (Fin.init z) && !z (Fin.last q)

@[simp] theorem delta_zero (z : Fin 0 → Bool) : delta 0 z = false := by
  unfold delta; rfl

@[simp] theorem delta_one (z : Fin 1 → Bool) : delta 1 z = z 0 := by
  simp [delta]

/-- Appending `false` to the input of `Δ_{q+1}` leaves the value equal to `Δ_q`. -/
@[simp] theorem delta_snoc_false {q : ℕ} (z : Fin q → Bool) :
    delta (q + 1) (Fin.snoc z false) = delta q z := by
  rw [delta]
  simp only [Fin.init_snoc, Fin.snoc_last]
  split_ifs <;> simp

/-- Appending `true` to the input of `Δ_{q+1}` forces output `decide (Odd (q + 1))`. -/
@[simp] theorem delta_snoc_true {q : ℕ} (z : Fin q → Bool) :
    delta (q + 1) (Fin.snoc z true) = decide (Odd (q + 1)) := by
  rw [delta]
  simp only [Fin.init_snoc, Fin.snoc_last]
  split_ifs with h <;> simp [h]

/-- Prepending `true` to the input of `Δ_{q+1}` negates `Δ_q`. -/
@[simp] theorem delta_cons_true {q : ℕ} (z : Fin q → Bool) :
    delta (q + 1) (Fin.cons true z) = !delta q z := by
  induction q with
  | zero => simp [delta]
  | succ q ih =>
    have hinit : Fin.init (Fin.cons true z : Fin (q + 2) → Bool) =
        Fin.cons true (Fin.init z) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    have hlast : (Fin.cons true z : Fin (q + 2) → Bool) (Fin.last (q + 1)) = z (Fin.last q) := rfl
    conv_lhs => rw [delta]
    rw [hinit, hlast, ih (Fin.init z)]
    conv_rhs => rw [delta]
    by_cases h : Odd (q + 1)
    · have h2 : ¬Odd (q + 2) := by
        rw [Nat.odd_add_one]
        exact not_not.mpr h
      simp [h, h2, Bool.not_or]
    · have h2 : Odd (q + 2) := by
        rw [Nat.odd_add_one]
        exact h
      simp [h, h2, Bool.not_and]

/-- `Δ_q(z)` equals the parity of the greatest 1-based index `i` with `z i = true`
(or `0` if all coordinates are `false`). -/
theorem delta_eq_odd_maxIndex {q : ℕ} (z : Fin q → Bool) :
    delta q z =
      decide (Odd (Finset.sup (Finset.univ.filter fun i : Fin q => z i = true)
        (fun i => (i : ℕ) + 1))) := by
  induction q with
  | zero => simp [delta]
  | succ q ih =>
    have hlast_eq : z = Fin.snoc (Fin.init z) (z (Fin.last q)) := (Fin.snoc_init_self z).symm
    cases hz : z (Fin.last q)
    · have hsub : (Finset.univ.filter fun i : Fin (q + 1) => z i = true) =
          (Finset.univ.filter fun j : Fin q => Fin.init z j = true).map Fin.castSuccEmb := by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hz]
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right,
            Finset.mem_filter, Finset.mem_univ, true_and]
          rfl
      rw [hsub, Finset.sup_map]
      have hsup : (Finset.univ.filter fun j : Fin q => Fin.init z j = true).sup
            ((fun i : Fin (q + 1) => (i : ℕ) + 1) ∘ Fin.castSuccEmb) =
          (Finset.univ.filter fun j : Fin q => Fin.init z j = true).sup
            (fun j : Fin q => (j : ℕ) + 1) := rfl
      rw [hsup, ← ih (Fin.init z)]
      conv_lhs => rw [hlast_eq, hz, delta_snoc_false]
    · have hmem : Fin.last q ∈ Finset.univ.filter (fun i : Fin (q + 1) => z i = true) := by
        simp [hz]
      have hsup : (Finset.univ.filter fun i : Fin (q + 1) => z i = true).sup
            (fun i : Fin (q + 1) => (i : ℕ) + 1) = q + 1 := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup_le fun i _ => by omega
        · exact Finset.le_sup (f := fun i : Fin (q + 1) => (i : ℕ) + 1) hmem
      rw [hsup, hlast_eq, hz, delta_snoc_true]

/-- The parity function `⊕_q : (Fin q → Bool) → Bool`, returning `true` iff an odd number of
coordinates are `true`. -/
@[expose] def parityVec (q : ℕ) (z : Fin q → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin q => z i = true).card)

@[simp] theorem parityVec_zero (z : Fin 0 → Bool) : parityVec 0 z = false := by
  simp [parityVec]

/-- Inductive step for `parityVec`: appending a bit XORs it into the parity. -/
theorem parityVec_succ {q : ℕ} (z : Fin (q + 1) → Bool) :
    parityVec (q + 1) z = xor (parityVec q (Fin.init z)) (z (Fin.last q)) := by
  have hsplit : (Finset.univ.filter fun i : Fin (q + 1) => z i = true).card =
      (Finset.univ.filter fun j : Fin q => Fin.init z j = true).card +
        (if z (Fin.last q) = true then 1 else 0) := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rfl
  simp only [parityVec, hsplit]
  cases hz : z (Fin.last q)
  · simp
  · simp only [ite_true, Bool.xor_true, Nat.odd_add_one]
    by_cases ho : Odd (Finset.univ.filter fun j : Fin q => Fin.init z j = true).card
    · simp [ho]
    · simp [ho]

/-- On antitone (prefix-of-ones) Boolean vectors, `Δ_q` agrees with `⊕_q`. -/
theorem delta_eq_parityVec_of_antitone {q : ℕ} {z : Fin q → Bool}
    (hanti : ∀ i j : Fin q, i ≤ j → z j = true → z i = true) :
    delta q z = parityVec q z := by
  rw [delta_eq_odd_maxIndex, parityVec]
  congr 1
  set S := Finset.univ.filter fun i : Fin q => z i = true
  by_cases hS : S.Nonempty
  · have hcard : S.card = S.sup (fun i : Fin q => (i : ℕ) + 1) := by
      obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image S (fun i : Fin q => (i : ℕ)) hS
      have hsup_eq : S.sup (fun i : Fin q => (i : ℕ) + 1) = (m : ℕ) + 1 := by
        refine le_antisymm ?_ ?_
        · exact Finset.sup_le fun i hi => Nat.add_le_add_right (hmax i hi) 1
        · exact Finset.le_sup (f := fun i : Fin q => (i : ℕ) + 1) hmS
      have hS_eq : S = Finset.univ.filter fun i : Fin q => (i : ℕ) ≤ (m : ℕ) := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hi => hmax i (by simpa [S] using hi),
          fun hle => hanti i m hle (by simpa [S] using hmS)⟩
      rw [hsup_eq, hS_eq]
      have hbij : (Finset.univ.filter fun i : Fin q => (i : ℕ) ≤ (m : ℕ)).card =
          (Finset.range ((m : ℕ) + 1)).card := by
        refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range]
          omega
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      simpa using hbij
    rw [hcard]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Coordinatewise monotonicity on Boolean vectors `Fin q → Bool`. -/
@[expose] def IsMonotoneBool {q : ℕ} (g : (Fin q → Bool) → Bool) : Prop :=
  ∀ u v : Fin q → Bool, (∀ i, u i = true → v i = true) → g u = true → g v = true

/-- Hamming weight of a Boolean vector `v : Fin q → Bool`. -/
@[expose] def hammingWeight {q : ℕ} (v : Fin q → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin q => v i = true).card

/-- The Hamming weight of a `q`-bit vector is at most `q`. -/
theorem hammingWeight_le {q : ℕ} (v : Fin q → Bool) : hammingWeight v ≤ q := by
  simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin q => v i = true)

/-- A Boolean vector has Hamming weight `0` iff all its coordinates are `false`. -/
theorem hammingWeight_eq_zero_iff {q : ℕ} {v : Fin q → Bool} :
    hammingWeight v = 0 ↔ v = fun _ => false := by
  simp only [hammingWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true]
  exact ⟨fun h => funext h, fun h i => by simp [h]⟩

private theorem hammingWeight_lt_of_le_ne {q : ℕ} {u v : Fin q → Bool}
    (hle : ∀ i, u i = true → v i = true) (hne : u ≠ v) :
    hammingWeight u < hammingWeight v := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hle i hi
  · intro heq
    apply hne
    funext i
    have hmem : (u i = true) ↔ (v i = true) := by
      have := Finset.ext_iff.mp heq i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
    cases hu : u i <;> cases hv : v i <;> simp_all

/-- Strictly smaller Boolean vectors below `v` in the coordinatewise order. -/
def strictBelow {q : ℕ} (v : Fin q → Bool) : Finset (Fin q → Bool) :=
  Finset.univ.filter fun u => (∀ i, u i = true → v i = true) ∧ u ≠ v

/-- The mind-change number `mindChange out v`: maximum number of output alternations along a
strictly increasing chain in the Boolean hypercube from `0` to `v`. -/
def mindChange {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) : ℕ :=
  (strictBelow v).attach.sup fun u =>
    have hlt : hammingWeight u.1 < hammingWeight v := by
      have hu := (Finset.mem_filter.mp u.2).2
      exact hammingWeight_lt_of_le_ne hu.1 hu.2
    mindChange out u.1 + if out u.1 ≠ out v then 1 else 0
termination_by hammingWeight v

/-- The mind-change number at the all-`false` vector is `0`. -/
theorem mindChange_zero {q : ℕ} (out : (Fin q → Bool) → Bool) :
    mindChange out (fun _ => false) = 0 := by
  rw [mindChange]
  have hempty : strictBelow (fun _ : Fin q => false) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨hle, hne⟩ := (Finset.mem_filter.mp hu).2
    apply hne
    funext i
    cases hui : u i
    · rfl
    · exact absurd (hle i hui) Bool.false_ne_true
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun u _ => by
    exfalso; exact Finset.notMem_empty u.1 (hempty ▸ u.2))

/-- The mind-change number at `v` is bounded above by the Hamming weight of `v`. -/
theorem mindChange_le_weight {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    mindChange out v ≤ hammingWeight v := by
  induction hw : hammingWeight v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rw [mindChange]
    refine Finset.sup_le fun u _ => ?_
    obtain ⟨hle, hne⟩ := (Finset.mem_filter.mp u.2).2
    have hlt : hammingWeight u.1 < k := hw ▸ hammingWeight_lt_of_le_ne hle hne
    have ihu := ih (hammingWeight u.1) hlt u.1 rfl
    dsimp only
    split_ifs <;> omega

/-- The mind-change number of any `q`-ary Boolean function is at most `q`. -/
theorem mindChange_le {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    mindChange out v ≤ q :=
  (mindChange_le_weight out v).trans (hammingWeight_le v)

/-- `mindChange out` is monotone in the coordinatewise Boolean order. -/
theorem mindChange_mono {q : ℕ} (out : (Fin q → Bool) → Bool) {u v : Fin q → Bool}
    (hle : ∀ i, u i = true → v i = true) :
    mindChange out u ≤ mindChange out v := by
  by_cases heq : u = v
  · subst heq; exact le_rfl
  · have hmem : u ∈ strictBelow v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, heq⟩
    conv_rhs => rw [mindChange]
    have hsup := Finset.le_sup (s := (strictBelow v).attach)
      (f := fun w => mindChange out w.1 + if out w.1 ≠ out v then 1 else 0)
      (Finset.mem_attach _ ⟨u, hmem⟩)
    exact le_trans (Nat.le_add_right _ _) hsup

/-- Parity invariant of the mind-change function:
`out v = xor (out 0) (decide (Odd (mindChange out v)))`. -/
theorem out_eq_xor_mindChange {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    out v = xor (out fun _ => false) (decide (Odd (mindChange out v))) := by
  induction hw : hammingWeight v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    by_cases hv0 : v = fun _ => false
    · subst hv0
      simp [mindChange_zero]
    · have h0mem : (fun _ : Fin q => false) ∈ strictBelow v := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Ne.symm hv0⟩
        intro i hi
        cases hi
      have hne : (strictBelow v).attach.Nonempty := ⟨⟨_, h0mem⟩, Finset.mem_attach _ _⟩
      let f : {u // u ∈ strictBelow v} → ℕ :=
        fun u => mindChange out u.1 + if out u.1 ≠ out v then 1 else 0
      obtain ⟨u, _, hmax⟩ := Finset.exists_max_image (strictBelow v).attach f hne
      have hsup : mindChange out v = f u := by
        conv_lhs => rw [mindChange]
        exact le_antisymm (Finset.sup_le fun w hw => hmax w hw)
          (Finset.le_sup (f := f) (Finset.mem_attach _ u))
      obtain ⟨hle, hune⟩ := (Finset.mem_filter.mp u.2).2
      have hlt : hammingWeight u.1 < k := hw ▸ hammingWeight_lt_of_le_ne hle hune
      have ihu := ih (hammingWeight u.1) hlt u.1 rfl
      rw [hsup]
      dsimp only [f]
      by_cases hdiff : out u.1 ≠ out v
      · simp only [hdiff, ne_eq, not_false_eq_true, ite_true, Nat.odd_add_one]
        have hnot : out v = !out u.1 := by
          cases hu : out u.1 <;> cases hv : out v <;> simp_all
        rw [hnot, ihu]
        cases out (fun _ => false) <;>
          by_cases ho : Odd (mindChange out u.1) <;> simp [ho]
      · push Not at hdiff
        simp only [hdiff, ne_eq, not_true_eq_false, ite_false, add_zero]
        exact hdiff.symm.trans ihu

/-- Suffix-OR transformation `v ↦ ⋁_{j ≥ i} v_j`. -/
@[expose] def suffixOr {q : ℕ} (i : Fin q) (v : Fin q → Bool) : Bool :=
  decide (∃ j : Fin q, i ≤ j ∧ v j = true)

/-- Each coordinate of `suffixOr` is monotone. -/
theorem isMonotone_suffixOr {q : ℕ} (i : Fin q) : IsMonotoneBool (suffixOr i) := by
  intro u v hle hu
  simp only [suffixOr, decide_eq_true_eq] at hu ⊢
  obtain ⟨j, hij, huj⟩ := hu
  exact ⟨j, hij, hle j huj⟩

/-- Composing `⊕_q` with `suffixOr` reproduces `Δ_q`. -/
theorem parityVec_suffixOr {q : ℕ} (v : Fin q → Bool) :
    parityVec q (fun i => suffixOr i v) = delta q v := by
  rw [← delta_eq_parityVec_of_antitone]
  · rw [delta_eq_odd_maxIndex, delta_eq_odd_maxIndex]
    congr 1
    have hsup : (Finset.univ.filter fun i : Fin q => suffixOr i v = true).sup
          (fun i => (i : ℕ) + 1) =
        (Finset.univ.filter fun i : Fin q => v i = true).sup (fun i => (i : ℕ) + 1) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, suffixOr, decide_eq_true_eq] at hi
        obtain ⟨j, hij, hvj⟩ := hi
        have hle : (i : ℕ) + 1 ≤ (j : ℕ) + 1 := Nat.add_le_add_right hij 1
        exact hle.trans (Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩))
      · refine Finset.sup_le fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.le_sup (f := fun k : Fin q => (k : ℕ) + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp only [suffixOr, decide_eq_true_eq]; exact ⟨i, le_rfl, hi⟩⟩)
    rw [hsup]
  · intro i j hij hj
    simp only [suffixOr, decide_eq_true_eq] at hj ⊢
    obtain ⟨k, hjk, hvk⟩ := hj
    exact ⟨k, hij.trans hjk, hvk⟩

/-- Hamming-weight threshold transformation `v ↦ (|v| ≥ i + 1)`. -/
@[expose] def weightGe {q : ℕ} (i : Fin q) (v : Fin q → Bool) : Bool :=
  decide ((i : ℕ) + 1 ≤ hammingWeight v)

/-- Each coordinate of `weightGe` is monotone. -/
theorem isMonotone_weightGe {q : ℕ} (i : Fin q) : IsMonotoneBool (weightGe i) := by
  intro u v hle hu
  simp only [weightGe, decide_eq_true_eq] at hu ⊢
  have hw : hammingWeight u ≤ hammingWeight v := by
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hle j hj
  omega

/-- Composing `Δ_q` with `weightGe` reproduces `⊕_q`. -/
theorem delta_weightGe {q : ℕ} (v : Fin q → Bool) :
    delta q (fun i => weightGe i v) = parityVec q v := by
  rw [delta_eq_parityVec_of_antitone]
  · simp only [parityVec]
    congr 2
    have hcard : (Finset.univ.filter fun i : Fin q => weightGe i v = true).card =
        hammingWeight v := by
      have hw : hammingWeight v ≤ q := hammingWeight_le v
      have hbij : (Finset.univ.filter fun i : Fin q => weightGe i v = true).card =
          (Finset.range (hammingWeight v)).card := by
        refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightGe,
            decide_eq_true_eq] at hi
          simp only [Finset.mem_range]; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, weightGe, decide_eq_true_eq]
          omega
      simpa using hbij
    exact hcard
  · intro i j hij hj
    simp only [weightGe, decide_eq_true_eq] at hj ⊢
    omega

/-- Mind-change threshold predicate `v ↦ (mindChange out v ≥ i + 1)`. -/
def mcGe {q : ℕ} (out : (Fin q → Bool) → Bool) (i : Fin q) (v : Fin q → Bool) : Bool :=
  decide ((i : ℕ) + 1 ≤ mindChange out v)

/-- Each coordinate of `mcGe` is monotone. -/
theorem isMonotone_mcGe {q : ℕ} (out : (Fin q → Bool) → Bool) (i : Fin q) :
    IsMonotoneBool (mcGe out i) := by
  intro u v hle hu
  simp only [mcGe, decide_eq_true_eq] at hu ⊢
  exact hu.trans (mindChange_mono out hle)

/-- Mind-change decomposition: every `q`-ary Boolean function `out` factors through `Δ_q`
applied to the `q` monotone threshold predicates `mcGe out i`, up to a constant XOR bit
`out 0`. -/
theorem xor_delta_mcGe {q : ℕ} (out : (Fin q → Bool) → Bool) (v : Fin q → Bool) :
    xor (out fun _ => false) (delta q (fun i => mcGe out i v)) = out v := by
  rw [delta_eq_parityVec_of_antitone]
  · have hcard : (Finset.univ.filter fun i : Fin q => mcGe out i v = true).card =
        mindChange out v := by
      have hle : mindChange out v ≤ q := mindChange_le out v
      have hbij : (Finset.univ.filter fun i : Fin q => mcGe out i v = true).card =
          (Finset.range (mindChange out v)).card := by
        refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mcGe, decide_eq_true_eq] at hi
          simp only [Finset.mem_range]; omega
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mcGe, decide_eq_true_eq]
          omega
      simpa using hbij
    simp only [parityVec, hcard]
    exact (out_eq_xor_mindChange out v).symm
  · intro i j hij hj
    simp only [mcGe, decide_eq_true_eq] at hj ⊢
    omega

end CslibFrontier.Foundations.BooleanAnalysis
