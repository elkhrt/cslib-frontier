module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith

/-!
# Biased Polynomial Threshold Gates, Layered Circuits, and Decision Forests

This module defines `k`-biased polynomial threshold functions (BPTFs), layered constant-depth
biased polynomial threshold circuits, Algebraic Normal Form (ANF) over `ZMod 2`, and hybrid
decision-forest / circuit objects built on `Cslib.DecisionTree` and `Cslib.Logic.PL.Term`.

An OR-type `k`-biased polynomial threshold gate is an arbitrary Boolean function on inputs of
Hamming weight at most `k` and identically `true` on inputs of Hamming weight greater than `k`;
equivalently, it agrees with a degree-`≤ k` polynomial over `ZMod 2` on Hamming weight `≤ k`
and outputs `1` above weight `k`. Dually, an AND-type `k`-biased polynomial threshold gate
outputs `false` whenever the Hamming weight is strictly below `m - k`. Setting `k = 0` recovers
unbounded fan-in OR and AND gates (`AC⁰`).

## Main definitions

* `hammingWeight`: Hamming weight of a Boolean string on a finite index type.
* `anfCoeff`, `anfEval`: Algebraic Normal Form (Möbius inversion over `ZMod 2`) of Boolean
  functions.
* `IsBPTFOr`, `IsBPTFAnd`, `IsBPTF`: OR-type, AND-type, and general `k`-biased polynomial
  threshold predicates.
* `BPTFGate`, `BPTCLayer`, `LayeredBPTC`: layered `k`-biased polynomial threshold circuits with
  bias lifting (`LayeredBPTC.liftBias`), wire absorption (`LayeredBPTC.precompWire`), and
  sequential composition (`LayeredBPTC.comp`).
* `BPTFAndCircuit`: depth-2 circuits with a top OR-type `k`-biased gate over width-`w`
  conjunction terms.
* `DecisionForest`, `ForestLine`, `BPTCWithDT`, `DTBPTCWithDT`: decision forests and layered
  biased threshold circuits with bounded-depth decision-tree inputs and global decision-tree
  conditioning.

## Main results

* `anf_eval_eq`, `anf_unique`: existence and uniqueness of Algebraic Normal Form over `ZMod 2`.
* `isBPTFOr_iff_exists_poly`: exact degree-`≤ k` polynomial characterization of OR-type
  `k`-biased threshold gates.
* `isBPTFOr_neg_dual`, `isBPTFOr_or`, `isBPTFAnd_and`, `isBPTF_mono`: De Morgan duality,
  containment of unbounded fan-in OR/AND gates, and monotonicity in the bias parameter `k`.
* `LayeredBPTC.liftBias_eval`, `LayeredBPTC.liftBias_size`, `LayeredBPTC.comp_eval`,
  `LayeredBPTC.comp_size`: semantic and size laws for bias lifting and circuit composition.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.BiasedPTF

open Cslib Cslib.Logic.PL Finset

/-! ### Hamming Weight -/

/-- The Hamming weight (number of `true` coordinates) of a Boolean string. -/
@[expose] def hammingWeight {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

theorem hammingWeight_le_card {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hammingWeight x ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

theorem hammingWeight_eq_sum {ι : Type*} [Fintype ι] (x : ι → Bool) :
    hammingWeight x = ∑ i, if x i then 1 else 0 := by
  simp [hammingWeight]

theorem hammingWeight_false {ι : Type*} [Fintype ι] :
    hammingWeight (fun _ : ι ↦ false) = 0 := by
  simp [hammingWeight]

theorem hammingWeight_true {ι : Type*} [Fintype ι] :
    hammingWeight (fun _ : ι ↦ true) = Fintype.card ι := by
  simp [hammingWeight]

/-! ### Algebraic Normal Form over `ZMod 2` -/

/-- Indicator conversion of a `Bool` to `ZMod 2`. -/
@[expose] def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := rfl

@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := rfl

theorem boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

theorem boolToZMod2_not (a : Bool) :
    boolToZMod2 (!a) = 1 + boolToZMod2 a := by
  cases a <;> decide

theorem boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h
  cases a <;> cases b <;> simp_all [boolToZMod2]

/-- The indicator bitstring of a finite subset `T ⊆ ι`. -/
@[expose] def subsetIndicator {ι : Type*} [DecidableEq ι] (T : Finset ι) : ι → Bool :=
  fun i ↦ decide (i ∈ T)

/-- The multilinear monomial `∏_{i ∈ S} x_i` evaluated over `ZMod 2`. -/
@[expose] def anfMonomial {ι : Type*} (S : Finset ι) (x : ι → Bool) : ZMod 2 :=
  ∏ i ∈ S, boolToZMod2 (x i)

theorem anfMonomial_subsetIndicator {ι : Type*} [DecidableEq ι] (S T : Finset ι) :
    anfMonomial S (subsetIndicator T) = if S ⊆ T then 1 else 0 := by
  by_cases h : S ⊆ T
  · simp only [h, ↓reduceIte]
    exact Finset.prod_eq_one fun i hi ↦ by simp [subsetIndicator, h hi]
  · simp only [h, ↓reduceIte]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiS, hiT⟩ := h
    exact Finset.prod_eq_zero hiS (by simp [subsetIndicator, hiT])

/-- The Algebraic Normal Form (Möbius inversion over `ZMod 2`) coefficient of monomial `S`. -/
@[expose] def anfCoeff {ι : Type*} [DecidableEq ι] (f : (ι → Bool) → Bool) (S : Finset ι) :
    ZMod 2 :=
  ∑ T ∈ S.powerset, boolToZMod2 (f (subsetIndicator T))

/-- Evaluation of a multilinear polynomial over `ZMod 2` given by its monomial coefficients. -/
@[expose] def anfEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Finset ι → ZMod 2) (x : ι → Bool) : ZMod 2 :=
  ∑ S : Finset ι, c S * anfMonomial S x

private theorem sum_powerset_Icc_zmod2 {ι : Type*} [DecidableEq ι] {T U : Finset ι}
    (hTU : T ⊆ U) :
    (∑ S ∈ U.powerset with T ⊆ S, (1 : ZMod 2)) = if T = U then 1 else 0 := by
  by_cases hEq : T = U
  · subst hEq
    have hfilt : (T.powerset.filter fun S ↦ T ⊆ S) = {T} := by
      ext S
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
        fun h ↦ by subst h; exact ⟨Subset.rfl, Subset.rfl⟩⟩
    simp [hfilt]
  · simp only [hEq, ↓reduceIte]
    have hne : (U \ T).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun h ↦ hEq (Finset.Subset.antisymm hTU h))
    have hbij : (U.powerset.filter fun S ↦ T ⊆ S).card = 2 ^ (U \ T).card := by
      have hcard : (U.powerset.filter fun S ↦ T ⊆ S).card = (U \ T).powerset.card := by
        refine Finset.card_bij (fun S _ ↦ S \ T) ?_ ?_ ?_
        · intro S hS
          simp only [mem_filter, mem_powerset] at hS ⊢
          exact Finset.sdiff_subset_sdiff hS.1 Subset.rfl
        · intro S₁ hS₁ S₂ hS₂ hEq'
          simp only [mem_filter, mem_powerset] at hS₁ hS₂
          rw [← Finset.sdiff_union_of_subset hS₁.2, ← Finset.sdiff_union_of_subset hS₂.2, hEq']
        · intro R hR
          simp only [mem_powerset] at hR
          refine ⟨R ∪ T, ?_, ?_⟩
          · simp only [mem_filter, mem_powerset]
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hTU,
              Finset.subset_union_right⟩
          · ext a
            simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨ha | ha, hna⟩
              · exact ha
              · exact absurd ha hna
            · intro ha
              have ha' := hR ha
              rw [mem_sdiff] at ha'
              exact ⟨Or.inl ha, ha'.2⟩
      rw [hcard, Finset.card_powerset]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hbij]
    have hpos : 0 < (U \ T).card := Finset.card_pos.mpr hne
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, pow_succ]
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h2, mul_zero]

/-- Every Boolean function agrees with the evaluation of its Algebraic Normal Form. -/
theorem anf_eval_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    anfEval (anfCoeff f) x = boolToZMod2 (f x) := by
  let U : Finset ι := Finset.univ.filter fun i ↦ x i = true
  have hxU : x = subsetIndicator U := by
    ext i
    simp [U, subsetIndicator]
  rw [hxU]
  unfold anfEval anfCoeff
  simp_rw [anfMonomial_subsetIndicator, mul_ite, mul_one, mul_zero]
  have hsub : (Finset.univ.filter fun S : Finset ι ↦ S ⊆ U) = U.powerset := by
    ext S; simp
  rw [show (∑ S : Finset ι, if S ⊆ U then ∑ T ∈ S.powerset, boolToZMod2 (f (subsetIndicator T))
      else 0) =
      ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, boolToZMod2 (f (subsetIndicator T)) by
    rw [← hsub, Finset.sum_filter]]
  calc
    ∑ S ∈ U.powerset, ∑ T ∈ S.powerset, boolToZMod2 (f (subsetIndicator T))
        = ∑ S ∈ U.powerset, ∑ T ∈ U.powerset,
            if T ⊆ S then boolToZMod2 (f (subsetIndicator T)) else 0 := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          rw [← Finset.sum_filter]
          congr 1
          ext T
          simp only [mem_filter, mem_powerset] at hS ⊢
          exact ⟨fun hT ↦ ⟨hT.trans hS, hT⟩, fun h ↦ h.2⟩
    _ = ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
            if T ⊆ S then boolToZMod2 (f (subsetIndicator T)) else 0 := Finset.sum_comm
    _ = ∑ T ∈ U.powerset,
            (∑ S ∈ U.powerset with T ⊆ S, (1 : ZMod 2)) *
              boolToZMod2 (f (subsetIndicator T)) := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ T ∈ U.powerset,
            (if T = U then (1 : ZMod 2) else 0) * boolToZMod2 (f (subsetIndicator T)) := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [sum_powerset_Icc_zmod2 (Finset.mem_powerset.mp hT)]
    _ = boolToZMod2 (f (subsetIndicator U)) := by
          simp

/-- Uniqueness of Algebraic Normal Form over `ZMod 2`. -/
theorem anf_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c₁ c₂ : Finset ι → ZMod 2} (h : ∀ x, anfEval c₁ x = anfEval c₂ x) : c₁ = c₂ := by
  ext S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    have hS := h (subsetIndicator S)
    unfold anfEval at hS
    simp_rw [anfMonomial_subsetIndicator, mul_ite, mul_one, mul_zero] at hS
    have hsplit : ∀ c : Finset ι → ZMod 2,
        (∑ T : Finset ι, if T ⊆ S then c T else 0) =
          c S + ∑ T ∈ S.powerset.erase S, c T := by
      intro c
      have h1 : (∑ T : Finset ι, if T ⊆ S then c T else 0) = ∑ T ∈ S.powerset, c T := by
        rw [← Finset.sum_filter]
        congr 1; ext T; simp
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_powerset_self S)]
    rw [hsplit c₁, hsplit c₂] at hS
    have hrest : ∑ T ∈ S.powerset.erase S, c₁ T = ∑ T ∈ S.powerset.erase S, c₂ T := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [mem_erase, mem_powerset] at hT
      have hlt : T.card < k :=
        hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT.2, hT.1⟩)
      exact ih T.card hlt T rfl
    rw [hrest] at hS
    exact add_right_cancel hS

theorem anfCoeff_xor {ι : Type*} [DecidableEq ι] (f g : (ι → Bool) → Bool) (S : Finset ι) :
    anfCoeff (fun x ↦ f x ^^ g x) S = anfCoeff f S + anfCoeff g S := by
  simp [anfCoeff, boolToZMod2_xor, Finset.sum_add_distrib]

theorem anfCoeff_const {ι : Type*} [DecidableEq ι] (b : Bool) (S : Finset ι) :
    anfCoeff (fun _ ↦ b) S = if S = ∅ then boolToZMod2 b else 0 := by
  unfold anfCoeff
  by_cases hS : S = ∅
  · subst hS; simp
  · simp only [hS, ↓reduceIte, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk, pow_succ]
    have h2 : (2 : ZMod 2) = 0 := by decide
    push_cast
    rw [h2, mul_zero, zero_mul]

/-! ### Biased Polynomial Threshold Gates and Layered Circuits -/

/-- An OR-type `k`-biased polynomial threshold function: arbitrary on Hamming weight `≤ k`,
identically `true` on Hamming weight `> k`. -/
@[expose] def IsBPTFOr (k : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x, k < hammingWeight x → f x = true

/-- An AND-type `k`-biased polynomial threshold function: arbitrary on Hamming weight `≥ m - k`,
identically `false` when `hammingWeight x + k < m`. -/
@[expose] def IsBPTFAnd (k : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  ∀ x, hammingWeight x + k < m → f x = false

/-- A `k`-biased polynomial threshold function (either OR-type or AND-type). -/
@[expose] def IsBPTF (k : ℕ) {m : ℕ} (f : (Fin m → Bool) → Bool) : Prop :=
  IsBPTFOr k f ∨ IsBPTFAnd k f

/-- Characterization of OR-type `k`-biased PTFs via degree-`≤ k` polynomials over `ZMod 2`. -/
theorem isBPTFOr_iff_exists_poly {k m : ℕ} {f : (Fin m → Bool) → Bool} :
    IsBPTFOr k f ↔
      ∃ c : Finset (Fin m) → ZMod 2,
        (∀ S, k < S.card → c S = 0) ∧
        ∀ x, boolToZMod2 (f x) = if hammingWeight x ≤ k then anfEval c x else 1 := by
  constructor
  · intro hf
    refine ⟨fun S ↦ if S.card ≤ k then anfCoeff f S else 0, ?_, ?_⟩
    · intro S hS
      dsimp only
      simp [not_le.mpr hS]
    · intro x
      by_cases hx : hammingWeight x ≤ k
      · simp only [hx, ↓reduceIte]
        rw [← anf_eval_eq f x]
        unfold anfEval
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        dsimp only
        by_cases hS : S.card ≤ k
        · simp [hS]
        · simp only [hS, ↓reduceIte, zero_mul]
          have hzero : anfMonomial S x = 0 := by
            have hlt : hammingWeight x < S.card := lt_of_le_of_lt hx (not_le.mp hS)
            have hnot : ¬ S ⊆ Finset.univ.filter fun i ↦ x i = true := fun hsub ↦
              not_le.mpr hlt (Finset.card_le_card hsub)
            rw [Finset.not_subset] at hnot
            obtain ⟨i, hiS, hiF⟩ := hnot
            have hxf : x i = false := by
              simp only [mem_filter, mem_univ, true_and] at hiF
              exact Bool.eq_false_iff.mpr hiF
            exact Finset.prod_eq_zero hiS (by simp [hxf])
          rw [hzero, mul_zero]
      · simp only [hx, ↓reduceIte]
        rw [hf x (not_le.mp hx), boolToZMod2_true]
  · rintro ⟨c, -, hfeq⟩ x hx
    have h1 := hfeq x
    simp only [not_le.mpr hx, ↓reduceIte] at h1
    exact boolToZMod2_injective h1

/-- De Morgan duality between AND-type and OR-type `k`-biased PTFs. -/
theorem isBPTFOr_neg_dual {k m : ℕ} {f : (Fin m → Bool) → Bool} (hf : IsBPTFAnd k f) :
    IsBPTFOr k (fun x ↦ !f (fun i ↦ !(x i))) := by
  intro x hx
  have hcomp : hammingWeight (fun i ↦ !(x i)) + hammingWeight x = m := by
    have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i ↦ x i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have heq : (Finset.univ.filter fun i : Fin m ↦ !x i = true) =
        (Finset.univ.filter fun i : Fin m ↦ ¬x i = true) := by
      ext i; cases x i <;> simp
    simpa [hammingWeight, heq, add_comm] using hcard
  have hlt : hammingWeight (fun i ↦ !(x i)) + k < m := by omega
  simp [hf _ hlt]

/-- Unbounded fan-in OR is a `k`-biased OR-type PTF for every `k`. -/
theorem isBPTFOr_or {k m : ℕ} :
    IsBPTFOr k (fun x : Fin m → Bool ↦ decide (∃ i, x i = true)) := by
  intro x hx
  have hpos : 0 < hammingWeight x := lt_of_le_of_lt (Nat.zero_le k) hx
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter, mem_univ, true_and] at hi
  simp only [decide_eq_true_eq]
  exact ⟨i, hi⟩

/-- Unbounded fan-in AND is a `k`-biased AND-type PTF for every `k`. -/
theorem isBPTFAnd_and {k m : ℕ} :
    IsBPTFAnd k (fun x : Fin m → Bool ↦ decide (∀ i, x i = true)) := by
  intro x hx
  have hlt : hammingWeight x < m := by omega
  have hne : (Finset.univ.filter fun i ↦ x i = true) ≠ Finset.univ := by
    intro heq
    have hcard := congrArg Finset.card heq
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    change hammingWeight x = m at hcard
    omega
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin m)),
      i ∉ Finset.univ.filter (fun i ↦ x i = true) := by
    by_contra hall
    push Not at hall
    exact hne (Finset.Subset.antisymm (Finset.filter_subset _ _) (fun i hi ↦ hall i hi))
  simp only [mem_filter, mem_univ, true_and] at hi
  simp only [decide_eq_false_iff_not, not_forall]
  exact ⟨i, hi⟩

theorem isBPTFOr_mono {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂) {f : (Fin m → Bool) → Bool}
    (hf : IsBPTFOr k₁ f) : IsBPTFOr k₂ f :=
  fun x hx ↦ hf x (lt_of_le_of_lt hk hx)

theorem isBPTFAnd_mono {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂) {f : (Fin m → Bool) → Bool}
    (hf : IsBPTFAnd k₁ f) : IsBPTFAnd k₂ f :=
  fun x hx ↦ hf x (lt_of_le_of_lt (Nat.add_le_add_left hk _) hx)

theorem isBPTF_mono {k₁ k₂ m : ℕ} (hk : k₁ ≤ k₂) {f : (Fin m → Bool) → Bool}
    (hf : IsBPTF k₁ f) : IsBPTF k₂ f :=
  hf.elim (fun h ↦ Or.inl (isBPTFOr_mono hk h)) (fun h ↦ Or.inr (isBPTFAnd_mono hk h))

/-- A `k`-biased PTF gate with explicit fan-in and wiring from `mIn` inputs. -/
structure BPTFGate (k mIn : ℕ) where
  /-- Fan-in of this gate. -/
  fanIn : ℕ
  /-- Wiring of the gate's inputs from the previous layer. -/
  wire : Fin fanIn → Fin mIn
  /-- Whether each input wire is negated before entering the gate. -/
  negInput : Fin fanIn → Bool
  /-- The underlying `k`-biased polynomial threshold function. -/
  func : (Fin fanIn → Bool) → Bool
  /-- Proof that `func` is a `k`-biased PTF. -/
  isBPTF : IsBPTF k func

/-- Evaluate a `BPTFGate` on a previous-layer bit vector. -/
@[expose] def BPTFGate.eval {k mIn : ℕ} (g : BPTFGate k mIn) (v : Fin mIn → Bool) : Bool :=
  g.func (fun i ↦ g.negInput i ^^ v (g.wire i))

/-- Lift a `k₁`-biased PTF gate to a `k₂`-biased PTF gate (`k₁ ≤ k₂`). -/
@[expose] def BPTFGate.liftBias {k₁ k₂ mIn : ℕ} (hk : k₁ ≤ k₂) (g : BPTFGate k₁ mIn) :
    BPTFGate k₂ mIn where
  fanIn := g.fanIn
  wire := g.wire
  negInput := g.negInput
  func := g.func
  isBPTF := isBPTF_mono hk g.isBPTF

/-- Absorb a depth-0 wiring + negation layer into the inputs of a single `BPTFGate`. -/
@[expose] def BPTFGate.precompWire {k mIn mMid : ℕ} (select : Fin mMid → Fin mIn)
    (neg : Fin mMid → Bool) (g : BPTFGate k mMid) : BPTFGate k mIn where
  fanIn := g.fanIn
  wire := fun i ↦ select (g.wire i)
  negInput := fun i ↦ g.negInput i ^^ neg (g.wire i)
  func := g.func
  isBPTF := g.isBPTF

theorem BPTFGate.precompWire_eval {k mIn mMid : ℕ} (select : Fin mMid → Fin mIn)
    (neg : Fin mMid → Bool) (g : BPTFGate k mMid) (x : Fin mIn → Bool) :
    (g.precompWire select neg).eval x = g.eval (fun j ↦ neg j ^^ x (select j)) := by
  simp only [BPTFGate.eval, BPTFGate.precompWire]
  congr 1; funext i
  cases g.negInput i <;> cases neg (g.wire i) <;> cases x (select (g.wire i)) <;> rfl

/-- A layer of `mOut` parallel `k`-biased PTF gates fed by `mIn` wires. -/
abbrev BPTCLayer (k mIn mOut : ℕ) := Fin mOut → BPTFGate k mIn

/-- Evaluate a layer of `k`-biased PTF gates. -/
@[expose] def BPTCLayer.eval {k mIn mOut : ℕ} (L : BPTCLayer k mIn mOut)
    (v : Fin mIn → Bool) : Fin mOut → Bool :=
  fun j ↦ (L j).eval v

/-- A layered depth-`d` `k`-biased polynomial threshold circuit. -/
inductive LayeredBPTC (k : ℕ) : (d : ℕ) → (mIn mOut : ℕ) → Type where
  /-- Depth-0 wiring: selects outputs directly from the `mIn` bottom inputs. -/
  | wire {mIn mOut : ℕ} (select : Fin mOut → Fin mIn) (neg : Fin mOut → Bool) :
      LayeredBPTC k 0 mIn mOut
  /-- Prepend a bottom layer of `s₁` `k`-biased PTF gates before a depth-`d` circuit. -/
  | layer {d mIn s₁ mOut : ℕ} (first : BPTCLayer k mIn s₁) (rest : LayeredBPTC k d s₁ mOut) :
      LayeredBPTC k (d + 1) mIn mOut

/-- Evaluate a `LayeredBPTC` on an input vector. -/
@[expose] def LayeredBPTC.eval {k d mIn mOut : ℕ} :
    LayeredBPTC k d mIn mOut → (Fin mIn → Bool) → (Fin mOut → Bool)
  | .wire select neg, x => fun j ↦ neg j ^^ x (select j)
  | .layer first rest, x => rest.eval (first.eval x)

/-- Total number of `k`-biased PTF gates in a `LayeredBPTC`. -/
@[expose] def LayeredBPTC.size {k d mIn mOut : ℕ} : LayeredBPTC k d mIn mOut → ℕ
  | .wire _ _ => 0
  | .layer (s₁ := s₁) _ rest => s₁ + rest.size

/-- List of layer gate counts from bottom to top. -/
@[expose] def LayeredBPTC.layerSizes {k d mIn mOut : ℕ} : LayeredBPTC k d mIn mOut → List ℕ
  | .wire _ _ => []
  | .layer (s₁ := s₁) _ rest => s₁ :: rest.layerSizes

/-- Lift a layered `k₁`-biased circuit to a `k₂`-biased circuit (`k₁ ≤ k₂`). -/
@[expose] def LayeredBPTC.liftBias {k₁ k₂ d mIn mOut : ℕ} (hk : k₁ ≤ k₂) :
    LayeredBPTC k₁ d mIn mOut → LayeredBPTC k₂ d mIn mOut
  | .wire select neg => .wire select neg
  | .layer first rest => .layer (fun j ↦ (first j).liftBias hk) (rest.liftBias hk)

theorem LayeredBPTC.liftBias_eval {k₁ k₂ d mIn mOut : ℕ} (hk : k₁ ≤ k₂)
    (C : LayeredBPTC k₁ d mIn mOut) (x : Fin mIn → Bool) :
    (C.liftBias hk).eval x = C.eval x := by
  induction C with
  | wire select neg => rfl
  | layer first rest ih =>
    change (rest.liftBias hk).eval (fun j ↦ ((first j).liftBias hk).eval x) = _
    have hlayer : (fun j ↦ ((first j).liftBias hk).eval x) = first.eval x := rfl
    rw [hlayer, ih]; rfl

theorem LayeredBPTC.liftBias_size {k₁ k₂ d mIn mOut : ℕ} (hk : k₁ ≤ k₂)
    (C : LayeredBPTC k₁ d mIn mOut) :
    (C.liftBias hk).size = C.size := by
  induction C with
  | wire _ _ => rfl
  | layer _ _ ih => simp [LayeredBPTC.liftBias, LayeredBPTC.size, ih]

/-- Absorb a depth-0 wiring + negation layer into the bottom of a `LayeredBPTC`. -/
@[expose] def LayeredBPTC.precompWire {k d mIn mMid mOut : ℕ} (select : Fin mMid → Fin mIn)
    (neg : Fin mMid → Bool) : LayeredBPTC k d mMid mOut → LayeredBPTC k d mIn mOut
  | .wire sel₂ neg₂ =>
      .wire (fun j ↦ select (sel₂ j)) (fun j ↦ neg₂ j ^^ neg (sel₂ j))
  | .layer first rest =>
      .layer (fun j ↦ (first j).precompWire select neg) rest

theorem LayeredBPTC.precompWire_eval {k d mIn mMid mOut : ℕ} (select : Fin mMid → Fin mIn)
    (neg : Fin mMid → Bool) (C : LayeredBPTC k d mMid mOut) (x : Fin mIn → Bool) :
    (C.precompWire select neg).eval x = C.eval (fun j ↦ neg j ^^ x (select j)) := by
  cases C with
  | wire sel₂ neg₂ =>
    funext j
    simp only [LayeredBPTC.precompWire, LayeredBPTC.eval]
    cases neg₂ j <;> cases neg (sel₂ j) <;> cases x (select (sel₂ j)) <;> rfl
  | layer first rest =>
    simp only [LayeredBPTC.precompWire, LayeredBPTC.eval]
    congr 1; funext j
    exact BPTFGate.precompWire_eval select neg (first j) x

theorem LayeredBPTC.precompWire_size {k d mIn mMid mOut : ℕ} (select : Fin mMid → Fin mIn)
    (neg : Fin mMid → Bool) (C : LayeredBPTC k d mMid mOut) :
    (C.precompWire select neg).size = C.size := by
  cases C <;> rfl

/-- Sequential composition of layered `k`-biased polynomial threshold circuits. -/
@[expose] def LayeredBPTC.comp {k d₁ d₂ mIn mMid mOut : ℕ} :
    LayeredBPTC k d₁ mIn mMid → LayeredBPTC k d₂ mMid mOut → LayeredBPTC k (d₂ + d₁) mIn mOut
  | .wire select neg, C₂ => C₂.precompWire select neg
  | .layer first rest, C₂ => .layer first (rest.comp C₂)

theorem LayeredBPTC.comp_eval {k d₁ d₂ mIn mMid mOut : ℕ}
    (C₁ : LayeredBPTC k d₁ mIn mMid) (C₂ : LayeredBPTC k d₂ mMid mOut) (x : Fin mIn → Bool) :
    (C₁.comp C₂).eval x = C₂.eval (C₁.eval x) := by
  induction C₁ with
  | wire select neg => exact LayeredBPTC.precompWire_eval select neg C₂ x
  | layer first rest ih =>
    simp only [LayeredBPTC.comp, LayeredBPTC.eval]
    exact ih C₂ (first.eval x)

theorem LayeredBPTC.comp_size {k d₁ d₂ mIn mMid mOut : ℕ}
    (C₁ : LayeredBPTC k d₁ mIn mMid) (C₂ : LayeredBPTC k d₂ mMid mOut) :
    (C₁.comp C₂).size = C₁.size + C₂.size := by
  induction C₁ with
  | wire select neg => simp [LayeredBPTC.comp, LayeredBPTC.size, LayeredBPTC.precompWire_size]
  | layer first rest ih =>
    simp only [LayeredBPTC.comp, LayeredBPTC.size, ih]; omega

/-! ### Depth-2 Biased Thresholds and Decision Forests -/

/-- A depth-2 circuit with a top OR-type `k`-biased PTF gate over width-`≤ w` conjunctions. -/
structure BPTFAndCircuit (k w n : ℕ) where
  /-- Number of bottom conjunction terms. -/
  numTerms : ℕ
  /-- Bottom conjunction terms of literals on `Fin n`. -/
  terms : Fin numTerms → Term (Fin n)
  /-- Every term has width at most `w`. -/
  width_le : ∀ j, (terms j).length ≤ w
  /-- Every term has distinct variables. -/
  nodup_vars : ∀ j, ((terms j).map Prod.fst).Nodup
  /-- Top OR-type `k`-biased PTF gate. -/
  topGate : (Fin numTerms → Bool) → Bool
  /-- The top gate is an OR-type `k`-biased PTF. -/
  topIsBPTFOr : IsBPTFOr k topGate

/-- Evaluate a `BPTFAndCircuit` on a Boolean input. -/
@[expose] def BPTFAndCircuit.eval {k w n : ℕ} (F : BPTFAndCircuit k w n)
    (x : Fin n → Bool) : Bool :=
  F.topGate (fun j ↦ Term.eval x (F.terms j))

/-- Predicate asserting that every leaf of a `Cslib.DecisionTree` satisfies `P`. -/
@[expose] def treeAllLeaves {ι β : Type*} (P : β → Prop) : DecisionTree ι β → Prop
  | .leaf b => P b
  | .node _ t₀ t₁ => treeAllLeaves P t₀ ∧ treeAllLeaves P t₁

theorem treeAllLeaves_eval {ι β : Type*} {P : β → Prop} {t : DecisionTree ι β}
    (ht : treeAllLeaves P t) (x : ι → Bool) : P (t.eval x) := by
  induction t with
  | leaf b => exact ht
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval]
    cases x i
    · exact ih₀ ht.1
    · exact ih₁ ht.2

/-- A `(t, m, w)`-decision forest: a global decision tree of depth `≤ t` whose leaves carry
`m`-tuples of local decision trees of depth `≤ w`. -/
structure DecisionForest (n m w t : ℕ) where
  /-- Global decision tree whose leaves are `m`-tuples of local decision trees. -/
  tree : DecisionTree (Fin n) (Fin m → DecisionTree (Fin n) Bool)
  /-- Global decision tree depth is at most `t`. -/
  globalDepth_le : tree.depth ≤ t
  /-- Every local decision tree at every leaf has depth at most `w`. -/
  localDepth_le : treeAllLeaves (fun leaf ↦ ∀ j, (leaf j).depth ≤ w) tree

/-- Evaluate a `DecisionForest` on an input string. -/
@[expose] def DecisionForest.eval {n m w t : ℕ} (DF : DecisionForest n m w t)
    (x : Fin n → Bool) : Fin m → Bool :=
  fun j ↦ (DF.tree.eval x j).eval x

/-- A forest line: `m` local decision trees of depth at most `q` computing an `m`-bit output. -/
structure ForestLine (n m q : ℕ) where
  /-- One local decision tree per output coordinate. -/
  trees : Fin m → DecisionTree (Fin n) Bool
  /-- Each tree has depth at most `q`. -/
  depth_le : ∀ j, (trees j).depth ≤ q

/-- Evaluate a `ForestLine` to its `m`-bit output vector. -/
@[expose] def ForestLine.eval {n m q : ℕ} (FL : ForestLine n m q)
    (x : Fin n → Bool) : Fin m → Bool :=
  fun j ↦ (FL.trees j).eval x

/-- The XOR parity of all `m` output bits of a `ForestLine`. -/
@[expose] def ForestLine.evalParity {n m q : ℕ} (FL : ForestLine n m q)
    (x : Fin n → Bool) : Bool :=
  decide ((∑ j : Fin m, boolToZMod2 ((FL.trees j).eval x)) = 1)

/-- A layered depth-`d` `k`-biased PTF circuit fed by decision trees of depth at most `w`. -/
structure BPTCWithDT (k d w n m : ℕ) where
  /-- Number of bottom decision trees feeding the circuit. -/
  numInputs : ℕ
  /-- Bottom decision trees of depth at most `w`. -/
  bottomTrees : Fin numInputs → DecisionTree (Fin n) Bool
  /-- Depth bound on the bottom decision trees. -/
  bottomDepth_le : ∀ i, (bottomTrees i).depth ≤ w
  /-- Top layered `k`-biased PTF circuit. -/
  circuit : LayeredBPTC k d numInputs m

/-- Evaluate a `BPTCWithDT` on an input string. -/
@[expose] def BPTCWithDT.eval {k d w n m : ℕ} (C : BPTCWithDT k d w n m)
    (x : Fin n → Bool) : Fin m → Bool :=
  C.circuit.eval (fun i ↦ (C.bottomTrees i).eval x)

/-- A global depth-`≤ t` decision tree whose leaves carry `BPTCWithDT` circuits with uniform
layer sizes. -/
structure DTBPTCWithDT (k d w t n m : ℕ) (sizes : List ℕ) where
  /-- Global decision tree whose leaves are `BPTCWithDT` circuits. -/
  tree : DecisionTree (Fin n) (BPTCWithDT k d w n m)
  /-- Global tree depth is at most `t`. -/
  globalDepth_le : tree.depth ≤ t
  /-- Every leaf circuit has the prescribed layer sizes. -/
  leafSizes_eq : treeAllLeaves (fun C ↦ C.circuit.layerSizes = sizes) tree

/-- Evaluate a `DTBPTCWithDT` on an input string. -/
@[expose] def DTBPTCWithDT.eval {k d w t n m : ℕ} {sizes : List ℕ}
    (F : DTBPTCWithDT k d w t n m sizes) (x : Fin n → Bool) : Fin m → Bool :=
  (F.tree.eval x).eval x

end CslibFrontier.Computability.Circuit.Boolean.BiasedPTF
