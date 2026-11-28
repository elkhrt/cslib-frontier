/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.FunctionTime
public import CslibFrontier.Computability.Complexity.Classes.Measure.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.UP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Time
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Disjoint Complexity Pairs, Separability, Genericity, and Pair Measure

Basic theory of disjoint complexity-class pairs (`disjNP`, `disjEXP`), separability and
almost-separability notions on `Cslib.Complexity.PromiseProblem`, ternary sequence encodings of
disjoint pairs, time-bounded genericity, and quasipolynomial-time pair martingales for resource-
bounded measure in `disjEXP`.

## Main definitions

* `CslibFrontier.Complexity.DisjointPairs.Separates`, `AlmostSeparates`, `IsAlmostSeparable`,
  `IsInseparable`: separability, finite-exception separability, and inseparability for disjoint
  pairs of binary languages.
* `CslibFrontier.Complexity.DisjointPairs.disjNP`, `disjEXP`: classes of disjoint `NP` and `EXP`
  pairs.
* `CslibFrontier.Complexity.DisjointPairs.Trit`, `encTrit`, `encTrits`, `pairSymbol`, `pairPrefix`:
  canonical fixed-width ternary encoding of disjoint pairs as infinite sequences over `{-1, 0, 1}`.
* `CslibFrontier.Complexity.DisjointPairs.IsTimeCondition`, `IsDenseAlong`, `Meets`,
  `IsTimeGeneric`: resource-bounded genericity for disjoint pairs.
* `CslibFrontier.Complexity.DisjointPairs.IsPairMartingale`, `pairSuccessSet`,
  `IsTimePairMartingale`, `IsExactP2PairMartingale`, `HasPairP2MeasureZero`,
  `HasPairMeasureZeroInDisjEXP`: weighted `(1/4, 3/8, 3/8)` pair martingales and quasipolynomial
  resource-bounded measure on `disjEXP`.

## Main results

* `CslibFrontier.Complexity.DisjointPairs.P_ne_NP_of_exists_P_inseparable`: existence of a
  `P`-inseparable pair in `disjNP` implies `P ≠ NP`.
* `CslibFrontier.Complexity.DisjointPairs.exists_P_inseparable_disjNP_of_P_ne_UP`: if `P ≠ UP`,
  then `disjNP` contains a `P`-inseparable pair (Grollmann–Selman).
* `CslibFrontier.Complexity.DisjointPairs.mem_pairSuccessSet_iff_limsup`: characterization of pair
  martingale success via `limsup = ⊤` in `EReal`.
-/

public section

namespace CslibFrontier.Complexity.DisjointPairs

open Cslib.Complexity Cslib.Complexity.Measure Turing Turing.MultiTapeTM Filter

/-! ### Separability, Almost Separability, `disjNP`, and `disjEXP` -/

/-- A language `S` separates the pair `(A, B)` if `A ⊆ S` and `S` is disjoint from `B`. -/
def Separates (S A B : Set (List Bool)) : Prop :=
  A ⊆ S ∧ Disjoint S B

/-- A language `S` almost separates `(A, B)` if there exists a finite set `D` such that `S`
separates `(A \ D, B \ D)`. -/
def AlmostSeparates (S A B : Set (List Bool)) : Prop :=
  ∃ D : Set (List Bool), D.Finite ∧ Separates S (A \ D) (B \ D)

/-- A pair `(A, B)` is `C`-almost separable if some `S ∈ C` almost separates `(A, B)`. -/
def IsAlmostSeparable (C : Set (Set (List Bool))) (A B : Set (List Bool)) : Prop :=
  ∃ S ∈ C, AlmostSeparates S A B

/-- A disjoint pair `Q` is `C`-inseparable if no language in `C` separates `(Q.yes, Q.no)`,
equivalently `Q ∉ promiseClass C`. -/
def IsInseparable (C : Set (Set (List Bool))) (Q : PromiseProblem (List Bool)) : Prop :=
  Q ∉ promiseClass C

theorem separates_iff {S A B : Set (List Bool)} :
    Separates S A B ↔ A ⊆ S ∧ Disjoint S B := Iff.rfl

theorem almostSeparates_iff {S A B : Set (List Bool)} :
    AlmostSeparates S A B ↔ ∃ D : Set (List Bool), D.Finite ∧ Separates S (A \ D) (B \ D) :=
  Iff.rfl

theorem isAlmostSeparable_iff {C : Set (Set (List Bool))} {A B : Set (List Bool)} :
    IsAlmostSeparable C A B ↔ ∃ S ∈ C, AlmostSeparates S A B := Iff.rfl

theorem isInseparable_iff {C : Set (Set (List Bool))} {Q : PromiseProblem (List Bool)} :
    IsInseparable C Q ↔ ∀ S ∈ C, ¬ Separates S Q.yes Q.no := by
  simp [IsInseparable, mem_promiseClass, Separates]

/-- The class `disjNP` of disjoint pairs of `NP` languages. -/
def disjNP : Set (PromiseProblem (List Bool)) :=
  {Q | Q.yes ∈ NP encBits ∧ Q.no ∈ NP encBits}

/-- The class `disjEXP` of disjoint pairs of `EXP` languages. -/
def disjEXP : Set (PromiseProblem (List Bool)) :=
  {Q | Q.yes ∈ EXP encBits ∧ Q.no ∈ EXP encBits}

theorem mem_disjNP_iff {Q : PromiseProblem (List Bool)} :
    Q ∈ disjNP ↔ Q.yes ∈ NP encBits ∧ Q.no ∈ NP encBits := Iff.rfl

theorem mem_disjEXP_iff {Q : PromiseProblem (List Bool)} :
    Q ∈ disjEXP ↔ Q.yes ∈ EXP encBits ∧ Q.no ∈ EXP encBits := Iff.rfl

theorem disjNP_subset_disjEXP : disjNP ⊆ disjEXP :=
  fun _ ⟨hA, hB⟩ => ⟨NP_subset_EXP hA, NP_subset_EXP hB⟩

theorem disjNP_inter_disjEXP_eq : disjNP ∩ disjEXP = disjNP :=
  Set.inter_eq_left.mpr disjNP_subset_disjEXP

/-- Existence of a `P`-inseparable disjoint `NP` pair implies `P ≠ NP`. -/
theorem P_ne_NP_of_exists_P_inseparable
    (h : ∃ Q ∈ disjNP, IsInseparable (P encBits) Q) : P encBits ≠ NP encBits := by
  rintro hEq
  obtain ⟨Q, hQNP, hQinsep⟩ := h
  rw [mem_disjNP_iff] at hQNP
  have hP : Q.yes ∈ P encBits := hEq ▸ hQNP.1
  exact isInseparable_iff.mp hQinsep Q.yes hP (separates_iff.mpr ⟨Set.Subset.rfl, Q.disjoint⟩)

private theorem poly_eval_mono_nat (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- **Grollmann–Selman theorem**: if `P ≠ UP`, then `disjNP` contains a `P`-inseparable pair. -/
theorem exists_P_inseparable_disjNP_of_P_ne_UP (h : P encBits ≠ UP encBits) :
    ∃ Q ∈ disjNP, IsInseparable (P encBits) Q := by
  have hex : ∃ U ∈ UP encBits, U ∉ P encBits := by
    by_contra hno
    push Not at hno
    exact h (Set.Subset.antisymm P_subset_UP hno)
  obtain ⟨U, hUUP, hUnotP⟩ := hex
  obtain ⟨p, V, hV, huniq, hUiff⟩ := mem_UP.mp hUUP
  simp only [encBits_apply] at huniq hUiff
  let A : Set (List Bool) :=
    {z | ∃ x y w : List Bool, z = encPair encBits encBits (x, y) ∧
      w.length = p.eval x.length ∧ V (x, w) = true ∧ y ++ [false] <+: w}
  let B : Set (List Bool) :=
    {z | ∃ x y w : List Bool, z = encPair encBits encBits (x, y) ∧
      w.length = p.eval x.length ∧ V (x, w) = true ∧ y ++ [true] <+: w}
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro z ⟨x₁, y₁, w₁, rfl, hlen₁, hV₁, hpref₁⟩ ⟨x₂, y₂, w₂, heq, hlen₂, hV₂, hpref₂⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((encPair encBits encBits).injective heq)
    have hw_eq : w₁ = w₂ := by
      by_contra hne
      let f₁ : Fin (p.eval x₁.length) → Bool := fun i => w₁[i.1]'(by omega)
      let f₂ : Fin (p.eval x₁.length) → Bool := fun i => w₂[i.1]'(by omega)
      have hf₁ : List.ofFn f₁ = w₁ := by
        apply List.ext_getElem (by simp [hlen₁])
        intro i hi1 hi2; simp [f₁]
      have hf₂ : List.ofFn f₂ = w₂ := by
        apply List.ext_getElem (by simp [hlen₂])
        intro i hi1 hi2; simp [f₂]
      have hne' : f₁ ≠ f₂ := fun h => hne (by rw [← hf₁, ← hf₂, h])
      have hsub : ({f₁, f₂} : Finset (Fin (p.eval x₁.length) → Bool)) ⊆
          Finset.univ.filter fun u => V (x₁, List.ofFn u) = true := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> simp [hf₁, hf₂, hV₁, hV₂]
      have h2 : 2 ≤ acceptCount V x₁ (p.eval x₁.length) := by
        rw [acceptCount, ← Finset.card_pair hne']
        exact Finset.card_le_card hsub
      have := huniq x₁
      omega
    subst hw_eq
    obtain ⟨t₁, ht₁⟩ := hpref₁
    obtain ⟨t₂, ht₂⟩ := hpref₂
    have hcat : y₁ ++ (false :: t₁) = y₁ ++ (true :: t₂) := by
      simpa [List.append_assoc] using ht₁.trans ht₂.symm
    have := List.append_cancel_left hcat
    simp at this
  have hp_pt : ComputableInPolyTime (fun n : ℕ => p.eval n) encUnary encUnary :=
    ComputableInPolyTime.unary_eval p
  have hmem_NP_side : ∀ b : Bool,
      {z | ∃ x y w : List Bool, z = encPair encBits encBits (x, y) ∧
        w.length = p.eval x.length ∧ V (x, w) = true ∧ y ++ [b] <+: w} ∈ NP encBits := by
    intro b
    let chk : List Bool × List Bool → Bool := fun q =>
      let xy := (Decoder.pair Decoder.bits Decoder.bits).decode q.1
      decide (encPair encBits encBits xy = q.1) &&
        decide (q.2.length = p.eval xy.1.length) &&
        V (xy.1, q.2) &&
        decide (xy.2.length + 1 ≤ q.2.length) &&
        decide (q.2.take (xy.2.length + 1) = xy.2 ++ [b])
    have hchk_pt : ComputableInPolyTime chk (encPair encBits encBits) encBool := by
      unfold chk
      have hz : ComputableInPolyTime (fun q : List Bool × List Bool => q.1)
          (encPair encBits encBits) encBits := .fst _ _
      have hw : ComputableInPolyTime (fun q : List Bool × List Bool => q.2)
          (encPair encBits encBits) encBits := .snd _ _
      have hxy : ComputableInPolyTime
          (fun q : List Bool × List Bool => (Decoder.pair Decoder.bits Decoder.bits).decode q.1)
          (encPair encBits encBits) (encPair encBits encBits) :=
        (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hz
      have hx : ComputableInPolyTime
          (fun q : List Bool × List Bool => ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).1)
          (encPair encBits encBits) encBits := hxy.fst'
      have hy : ComputableInPolyTime
          (fun q : List Bool × List Bool => ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).2)
          (encPair encBits encBits) encBits := hxy.snd'
      have hylen1 : ComputableInPolyTime
          (fun q : List Bool × List Bool =>
            ((Decoder.pair Decoder.bits Decoder.bits).decode q.1).2.length + 1)
          (encPair encBits encBits) encUnary :=
        ComputableInPolyTime.unary_add' (ComputableInPolyTime.length_bits.comp hy) (.const 1)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.encoding_comp hxy) hz)
              (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hw)
                (hp_pt.comp (ComputableInPolyTime.length_bits.comp hx))))
            (hV.comp (hx.prod hw)))
          (ComputableInPolyTime.unary_le.comp
            (hylen1.prod (ComputableInPolyTime.length_bits.comp hw))))
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.bitsTakeWithInput hw hylen1)
          (ComputableInPolyTime.bitsAppend hy (.const [b])))
    refine mem_NP_of_check (p := p) Decoder.bits hchk_pt ?_ ?_
    · intro z w hchk
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨⟨hpair, hlen⟩, hVw⟩, hle⟩, htake⟩ := hchk
      refine ⟨((Decoder.pair Decoder.bits Decoder.bits).decode z).1,
        ((Decoder.pair Decoder.bits Decoder.bits).decode z).2, w, hpair.symm, hlen, hVw, ?_⟩
      refine ⟨w.drop (((Decoder.pair Decoder.bits Decoder.bits).decode z).2.length + 1), ?_⟩
      rw [← htake, List.take_append_drop]
    · rintro z ⟨x, y, w, rfl, hlen, hVw, ⟨t, ht⟩⟩
      refine ⟨w, ?_, ?_⟩
      · have hdec :
            (Decoder.pair Decoder.bits Decoder.bits).decode (encPair encBits encBits (x, y)) =
              (x, y) := (Decoder.pair Decoder.bits Decoder.bits).decode_enc (x, y)
        simp only [chk, hdec, Bool.and_eq_true, decide_eq_true_eq, true_and]
        refine ⟨⟨⟨hlen, hVw⟩, ?_⟩, ?_⟩
        · rw [← ht]; simp
        · rw [← ht, List.take_left' (by simp)]
      · have hxle : x.length ≤ (encPair encBits encBits (x, y)).length := by
          simp only [length_encPair, encBits_apply]; omega
        simpa [hlen] using poly_eval_mono_nat p hxle
  refine ⟨⟨A, B, hdisj⟩, mem_disjNP_iff.mpr ⟨hmem_NP_side false, hmem_NP_side true⟩, ?_⟩
  rw [isInseparable_iff]
  rintro S hS hsep
  rw [separates_iff] at hsep
  obtain ⟨decS, hdecS, hSiff⟩ := hS
  let step : List Bool → List Bool → List Bool := fun x pref =>
    pref ++ [!decS (encPair encBits encBits (x, pref))]
  have hstep_pt : ComputableInPolyTime (fun q : List Bool × List Bool => step q.1 q.2)
      (encPair encBits encBits) encBits := by
    unfold step
    exact ComputableInPolyTime.bitsAppend (.snd _ _)
      (ComputableInPolyTime.bitsCons
        (ComputableInPolyTime.bool_not.comp
          (hdecS.comp (ComputableInPolyTime.encoding_comp .id')))
        (.const []))
  have hstep_len (x pref : List Bool) (n : ℕ) : ((step x)^[n] pref).length = pref.length + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h1 : (step x ((step x)^[n] pref)).length = ((step x)^[n] pref).length + 1 := by
        simp [step]
      omega
  have hfindW : ComputableInPolyTime (fun x : List Bool => (step x)^[p.eval x.length] [])
      encBits encBits :=
    ComputableInPolyTime.iterateWith (par := id) (count := fun x : List Bool => p.eval x.length)
      (init := fun _ => []) (step := step) .id'
      (hp_pt.comp ComputableInPolyTime.length_bits) (.const []) hstep_pt
      (bound := fun x : List Bool => p.eval x.length)
      (by simpa only [Function.comp_def, encUnary_apply, List.length_replicate] using
        (hp_pt.comp ComputableInPolyTime.length_bits).polyBounded_length)
      (fun x i hi => by simp [hstep_len, hi])
  have hU_P : U ∈ P encBits := by
    refine ⟨fun x => V (x, (step x)^[p.eval x.length] []),
      hV.comp (ComputableInPolyTime.id'.prod hfindW), fun x => ?_⟩
    rw [hUiff x]
    constructor
    · intro hcnt1
      have hexW : ∃ w : List Bool, w.length = p.eval x.length ∧ V (x, w) = true :=
        acceptCount_pos_iff.mp (by omega)
      obtain ⟨w, hlen, hVw⟩ := hexW
      have hpref : ∀ i ≤ p.eval x.length, (step x)^[i] [] = w.take i := by
        intro i hi
        induction i with
        | zero => simp
        | succ i ih =>
          rw [Function.iterate_succ_apply', ih (by omega),
            List.take_succ_eq_append_getElem (by omega)]
          simp only [step]
          congr 2
          have hpi : w.take i ++ [w[i]'(by omega)] <+: w := by
            refine ⟨w.drop (i + 1), ?_⟩
            rw [← List.take_succ_eq_append_getElem (by omega), List.take_append_drop]
          cases hbit : w[i]'(by omega)
          · have hmemA : encPair encBits encBits (x, w.take i) ∈ A :=
              ⟨x, w.take i, w, rfl, hlen, hVw, hbit ▸ hpi⟩
            have hmemS : encPair encBits encBits (x, w.take i) ∈ S := hsep.1 hmemA
            rw [(hSiff _).mp hmemS]; rfl
          · have hmemB : encPair encBits encBits (x, w.take i) ∈ B :=
              ⟨x, w.take i, w, rfl, hlen, hVw, hbit ▸ hpi⟩
            have hnotS : encPair encBits encBits (x, w.take i) ∉ S :=
              Set.disjoint_right.mp hsep.2 hmemB
            have hdecF : decS (encPair encBits encBits (x, w.take i)) = false :=
              Bool.eq_false_iff.mpr fun ht => hnotS ((hSiff _).mpr ht)
            rw [hdecF]; rfl
      dsimp only
      have heq := hpref (p.eval x.length) le_rfl
      rw [heq, ← hlen, List.take_length]
      exact hVw
    · intro hVx
      have hge1 : 0 < acceptCount V x (p.eval x.length) :=
        acceptCount_pos_iff.mpr ⟨(step x)^[p.eval x.length] [], by simp [hstep_len], hVx⟩
      have hle1 := huniq x
      omega
  exact hUnotP hU_P

/-! ### Ternary Coding of Disjoint Pairs -/

/-- The three-symbol alphabet `{-1, 0, 1}` coding disjoint pairs of binary languages. -/
inductive Trit : Type
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

instance : Fintype Trit where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

/-- Fixed 2-bit encoding of `Trit`: `-1 ↦ 00`, `0 ↦ 01`, `1 ↦ 10`. -/
@[expose]
def encodeTrit : Trit → List Bool
  | .neg => [false, false]
  | .zero => [false, true]
  | .pos => [true, false]

theorem encodeTrit_injective : Function.Injective encodeTrit := by
  intro a b h
  cases a <;> cases b <;> simp_all [encodeTrit]

/-- Fixed-width 2-bit embedding of `Trit` into binary strings. -/
@[expose]
def encTrit : Trit ↪ List Bool :=
  ⟨encodeTrit, encodeTrit_injective⟩

/-- Fixed-width concatenation encoding of `List Trit` into `List Bool` of length `2 * w.length`. -/
@[expose]
def encodeTrits (w : List Trit) : List Bool :=
  w.flatMap encodeTrit

theorem length_encodeTrits (w : List Trit) : (encodeTrits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [encodeTrits, encodeTrit] at ih ⊢ <;> omega

theorem encodeTrits_append (u v : List Trit) :
    encodeTrits (u ++ v) = encodeTrits u ++ encodeTrits v := by
  simp [encodeTrits, List.flatMap_append]

theorem encodeTrits_injective : Function.Injective encodeTrits := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v => cases b <;> simp [encodeTrits, encodeTrit] at hv
  | cons a u ih =>
    intro v hv
    cases v with
    | nil => cases a <;> simp [encodeTrits, encodeTrit] at hv
    | cons b v =>
      cases a <;> cases b <;>
        simp only [encodeTrits, encodeTrit, List.flatMap_cons, List.cons_append, List.nil_append,
          List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and] at hv
      · exact congrArg (Trit.neg :: ·) (ih hv)
      · exact congrArg (Trit.zero :: ·) (ih hv)
      · exact congrArg (Trit.pos :: ·) (ih hv)

/-- Canonical fixed-width binary encoding `encTrits : List Trit ↪ List Bool`. -/
@[expose]
def encTrits : List Trit ↪ List Bool :=
  ⟨encodeTrits, encodeTrits_injective⟩

@[simp]
theorem encTrits_nil : encTrits [] = [] := rfl

theorem encTrits_cons (a : Trit) (w : List Trit) :
    encTrits (a :: w) = encodeTrit a ++ encTrits w := rfl

theorem encTrits_append (u v : List Trit) :
    encTrits (u ++ v) = encTrits u ++ encTrits v :=
  encodeTrits_append u v

@[simp]
theorem length_encTrits (w : List Trit) : (encTrits w).length = 2 * w.length :=
  length_encodeTrits w

/-- The `j`-th symbol of the characteristic ternary sequence of a disjoint pair `Q`. -/
noncomputable def pairSymbol (Q : PromiseProblem (List Bool)) (j : ℕ) : Trit := by
  classical
  exact if stdWord j ∈ Q.yes then .pos else if stdWord j ∈ Q.no then .neg else .zero

theorem pairSymbol_eq_pos_iff {Q : PromiseProblem (List Bool)} {j : ℕ} :
    pairSymbol Q j = .pos ↔ stdWord j ∈ Q.yes := by
  classical
  simp only [pairSymbol]
  split_ifs <;> simp_all

theorem pairSymbol_eq_neg_iff {Q : PromiseProblem (List Bool)} {j : ℕ} :
    pairSymbol Q j = .neg ↔ stdWord j ∈ Q.no := by
  classical
  simp only [pairSymbol]
  split_ifs with h1 h2
  · exact ⟨by simp, fun hno => absurd hno (Set.disjoint_left.mp Q.disjoint h1)⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨by simp, fun hno => absurd hno h2⟩

theorem pairSymbol_eq_zero_iff {Q : PromiseProblem (List Bool)} {j : ℕ} :
    pairSymbol Q j = .zero ↔ stdWord j ∉ Q.yes ∧ stdWord j ∉ Q.no := by
  classical
  by_cases h1 : stdWord j ∈ Q.yes <;> by_cases h2 : stdWord j ∈ Q.no <;>
    simp [pairSymbol, h1, h2]

/-- The length-`n` prefix of the ternary sequence coding a disjoint pair `Q`. -/
noncomputable def pairPrefix (Q : PromiseProblem (List Bool)) (n : ℕ) : List Trit :=
  (List.range n).map (pairSymbol Q)

@[simp]
theorem length_pairPrefix (Q : PromiseProblem (List Bool)) (n : ℕ) :
    (pairPrefix Q n).length = n := by
  simp [pairPrefix]

theorem pairPrefix_succ (Q : PromiseProblem (List Bool)) (n : ℕ) :
    pairPrefix Q (n + 1) = pairPrefix Q n ++ [pairSymbol Q n] := by
  simp [pairPrefix, List.range_succ]

theorem getElem_pairPrefix (Q : PromiseProblem (List Bool)) {n j : ℕ}
    (hj : j < (pairPrefix Q n).length) :
    (pairPrefix Q n)[j] = pairSymbol Q j := by
  simp [pairPrefix]

/-! ### Time-Bounded Genericity and Pair Martingales -/

/-- A `t(n)`-condition is a ternary language `C ∈ DTIME(t(n))`. -/
def IsTimeCondition (t : ℕ → ℕ) (C : Set (List Trit)) : Prop :=
  C ∈ DTIME encTrits t

/-- A condition `C` is dense along a disjoint pair `Q` if infinitely many prefixes of `Q` have a
one-symbol extension in `C`. -/
def IsDenseAlong (C : Set (List Trit)) (Q : PromiseProblem (List Bool)) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ i : Trit, pairPrefix Q n ++ [i] ∈ C

/-- A disjoint pair `Q` meets a condition `C` if some prefix of `Q` lies in `C`. -/
def Meets (Q : PromiseProblem (List Bool)) (C : Set (List Trit)) : Prop :=
  ∃ n : ℕ, pairPrefix Q n ∈ C

/-- A disjoint pair `Q` is `t(n)`-generic if it meets every `t(n)`-condition dense along `Q`. -/
def IsTimeGeneric (t : ℕ → ℕ) (Q : PromiseProblem (List Bool)) : Prop :=
  ∀ C : Set (List Trit), IsTimeCondition t C → IsDenseAlong C Q → Meets Q C

theorem IsTimeGeneric.anti {t₁ t₂ : ℕ → ℕ} {Q : PromiseProblem (List Bool)}
    (h : ∀ n, t₁ n ≤ t₂ n) (hQ : IsTimeGeneric t₂ Q) : IsTimeGeneric t₁ Q :=
  fun C hC hdense => hQ C (DTIME_mono h hC) hdense

/-- The quasipolynomial time bound `n ↦ 2 ^ (⌊log₂ (n + 1)⌋ ^ k)`. -/
@[expose]
def quasiPoly (k n : ℕ) : ℕ :=
  2 ^ (Nat.log 2 (n + 1)) ^ k

/-- A pair martingale on `{-1, 0, 1}*` with transition weights `(1/4, 3/8, 3/8)`. -/
structure IsPairMartingale (d : List Trit → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ d w
  average : ∀ w, d w =
    (1 / 4 : ℝ) * d (w ++ [.zero]) + (3 / 8 : ℝ) * d (w ++ [.pos]) +
      (3 / 8 : ℝ) * d (w ++ [.neg])

/-- The success set of a pair martingale `d`: disjoint pairs on whose prefixes `d` is unbounded. -/
def pairSuccessSet (d : List Trit → ℝ) : Set (PromiseProblem (List Bool)) :=
  {Q | ∀ C : ℝ, ∃ n : ℕ, C < d (pairPrefix Q n)}

theorem mem_pairSuccessSet_iff {d : List Trit → ℝ} {Q : PromiseProblem (List Bool)} :
    Q ∈ pairSuccessSet d ↔ ∀ C : ℝ, ∃ n : ℕ, C < d (pairPrefix Q n) := Iff.rfl

theorem notMem_pairSuccessSet_iff {d : List Trit → ℝ} {Q : PromiseProblem (List Bool)} :
    Q ∉ pairSuccessSet d ↔ ∃ C : ℝ, ∀ n : ℕ, d (pairPrefix Q n) ≤ C := by
  simp [mem_pairSuccessSet_iff]

/-- Success of a pair martingale is equivalent to `limsup_{n → ∞} d(pairPrefix Q n) = ∞` in
`EReal`. -/
theorem mem_pairSuccessSet_iff_limsup {d : List Trit → ℝ} {Q : PromiseProblem (List Bool)} :
    Q ∈ pairSuccessSet d ↔ limsup (fun n => (d (pairPrefix Q n) : EReal)) atTop = ⊤ := by
  rw [← top_le_iff, le_limsup_iff]
  refine ⟨fun h y hy => frequently_atTop.2 fun N => ?_, fun h C => ?_⟩
  · obtain ⟨m, hm⟩ := h (|y.toReal| + ∑ n ∈ Finset.range N, |d (pairPrefix Q n)|)
    have hsum : 0 ≤ ∑ n ∈ Finset.range N, |d (pairPrefix Q n)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨m, by_contra fun hmN => ?_, ?_⟩
    · have := Finset.single_le_sum (f := fun n => |d (pairPrefix Q n)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_of_not_le hmN))
      linarith [le_abs_self (d (pairPrefix Q m)), abs_nonneg y.toReal]
    · calc
        y ≤ (y.toReal : EReal) := EReal.le_coe_toReal hy.ne
        _ < d (pairPrefix Q m) := EReal.coe_lt_coe_iff.mpr
          (lt_of_le_of_lt (by linarith [le_abs_self y.toReal]) hm)
  · obtain ⟨n, hn⟩ := (h C (EReal.coe_lt_top C)).exists
    exact ⟨n, EReal.coe_lt_coe_iff.mp hn⟩

theorem pairSuccessSet_mono {d d' : List Trit → ℝ} (h : ∀ w, d w ≤ d' w) :
    pairSuccessSet d ⊆ pairSuccessSet d' :=
  fun _ hQ C => (hQ C).imp fun _ hn => hn.trans_le (h _)

/-- An exact `t(n)`-computable pair martingale. -/
structure IsTimePairMartingale (t : ℕ → ℕ) (d : List Trit → ℝ) : Prop where
  isPairMartingale : IsPairMartingale d
  exists_rat : ∃ q : List Trit → ℚ, q ∈ FTIME encTrits encRat t ∧ ∀ w, d w = (q w : ℝ)

/-- An exact `p₂`-computable pair martingale. -/
def IsExactP2PairMartingale (d : List Trit → ℝ) : Prop :=
  ∃ k : ℕ, IsTimePairMartingale (quasiPoly k) d

/-- A class of disjoint pairs has `p₂`-measure `0`. -/
def HasPairP2MeasureZero (X : Set (PromiseProblem (List Bool))) : Prop :=
  ∃ d, IsExactP2PairMartingale d ∧ X ⊆ pairSuccessSet d

/-- A class of disjoint pairs has `p₂`-measure `1`. -/
def HasPairP2MeasureOne (X : Set (PromiseProblem (List Bool))) : Prop :=
  HasPairP2MeasureZero Xᶜ

/-- A class of disjoint pairs has measure `0` in `disjEXP`. -/
def HasPairMeasureZeroInDisjEXP (X : Set (PromiseProblem (List Bool))) : Prop :=
  HasPairP2MeasureZero (X ∩ disjEXP)

/-- A class of disjoint pairs has measure `1` in `disjEXP`. -/
def HasPairMeasureOneInDisjEXP (X : Set (PromiseProblem (List Bool))) : Prop :=
  HasPairMeasureZeroInDisjEXP Xᶜ

theorem HasPairP2MeasureZero.mono {X Y : Set (PromiseProblem (List Bool))}
    (hY : HasPairP2MeasureZero Y) (hXY : X ⊆ Y) : HasPairP2MeasureZero X :=
  let ⟨d, hd, hYd⟩ := hY
  ⟨d, hd, hXY.trans hYd⟩

theorem HasPairMeasureZeroInDisjEXP.mono {X Y : Set (PromiseProblem (List Bool))}
    (hY : HasPairMeasureZeroInDisjEXP Y) (hXY : X ⊆ Y) : HasPairMeasureZeroInDisjEXP X :=
  HasPairP2MeasureZero.mono hY (Set.inter_subset_inter_left _ hXY)

end CslibFrontier.Complexity.DisjointPairs
