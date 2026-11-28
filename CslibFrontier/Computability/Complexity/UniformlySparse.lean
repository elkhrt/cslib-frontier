/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Complexity.ObliviousSymmetric
public import CslibFrontier.Computability.Complexity.Classes.Sparse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Time-Bounded Sparsity, Uniformly-Sparse Extensions, and Oblivious Nondeterminism

This module defines time-bounded sparsity (`SparseTime`), uniformly-sparse languages
(`UniformlySparse`, `UniformlySparseTime`), and uniformly-sparse extensions
(`HasUniformlySparseExtension`, `HasUniformlySparseExtensionTime`), establishes the linear input-
length bound for uniformly-sparse languages, and proves `NP ∩ SPARSE ⊆ ONP` together with the
`coNP` to `coONP` collapse under uniformly-sparse extensions, all under standard Lean axioms.

## Main definitions

* `CslibFrontier.Complexity.SparseTime`: languages with `O(t(n))` words of each length `n`.
* `CslibFrontier.Complexity.UniformlySparseTime`, `CslibFrontier.Complexity.UniformlySparse`:
  languages that are both sparse and deterministically decidable within the matching time bound.
* `CslibFrontier.Complexity.HasUniformlySparseExtensionTime`,
  `CslibFrontier.Complexity.HasUniformlySparseExtension`: existence of a uniformly-sparse superset.

## Main results

* `CslibFrontier.Complexity.mem_SPARSE_iff_exists_sparseTime_pow`: `SPARSE = ⋃ k, SparseTime[n^k]`.
* `CslibFrontier.Complexity.hasUniformlySparseExtensionTime_two_pow`: every language has the trivial
  `2^n`-uniformly-sparse extension `Set.univ`.
* `CslibFrontier.Complexity.exists_length_le_of_mem_DTIME_of_sparse`: every word in a `t`-uniformly-
  sparse language has length `O(t(|x|))`.
* `CslibFrontier.Complexity.NP_inter_SPARSE_subset_ONP`: every sparse language in `NP` lies in
  `ONP`.
* `CslibFrontier.Complexity.coONP_of_coNP_of_uniformlySparseExtension`: if `L ∈ coNP` has a
  uniformly- sparse extension, then `L ∈ coONP`.
-/

namespace CslibFrontier.Complexity

open Cslib Cslib.Complexity Filter Turing Turing.MultiTapeTM

public section

/-! ### Sparsity and uniformly-sparse extensions -/

/-- **Time-bounded sparsity**: languages containing at most `O(t(n))` words of each length `n`. -/
def SparseTime (t : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ C : ℕ, ∀ n : ℕ, {w : List Bool | w ∈ L ∧ w.length = n}.ncard ≤ C * t n + C}

/-- Unfolding membership in `SparseTime t`. -/
theorem mem_SparseTime_iff {t : ℕ → ℕ} {L : Language Bool} :
    L ∈ SparseTime t ↔
      ∃ C : ℕ, ∀ n : ℕ, {w : List Bool | w ∈ L ∧ w.length = n}.ncard ≤ C * t n + C :=
  Iff.rfl

/-- **`t`-uniformly-sparse languages**: `DTIME[t] ∩ SparseTime[t]`. -/
def UniformlySparseTime (t : ℕ → ℕ) : Set (Language Bool) :=
  (Cslib.Complexity.DTIME encBits t : Set (Language Bool)) ∩ SparseTime t

/-- Unfolding membership in `UniformlySparseTime t`. -/
theorem mem_UniformlySparseTime_iff {t : ℕ → ℕ} {L : Language Bool} :
    L ∈ UniformlySparseTime t ↔ L ∈ Cslib.Complexity.DTIME encBits t ∧ L ∈ SparseTime t :=
  Iff.rfl

/-- **Polynomial uniformly-sparse languages**: `P ∩ SPARSE`. -/
def UniformlySparse : Set (Language Bool) :=
  (Cslib.Complexity.P encBits : Set (Language Bool)) ∩
    (Cslib.Complexity.SPARSE encBits : Set (Language Bool))

/-- Unfolding membership in `UniformlySparse`. -/
theorem mem_UniformlySparse_iff {L : Language Bool} :
    L ∈ UniformlySparse ↔ L ∈ Cslib.Complexity.P encBits ∧ L ∈ Cslib.Complexity.SPARSE encBits :=
  Iff.rfl

/-- A language `L` has a **`t`-uniformly-sparse extension** if `L ≤ L'` (i.e. `∀ w ∈ L, w ∈ L'`)
for some `L' ∈ UniformlySparseTime t`. -/
@[expose] def HasUniformlySparseExtensionTime (t : ℕ → ℕ) (L : Language Bool) : Prop :=
  ∃ L' : Language Bool, L ≤ L' ∧ L' ∈ UniformlySparseTime t

/-- A language `L` has a **uniformly-sparse extension** if `L ≤ L'` for some
`L' ∈ P ∩ SPARSE`. -/
@[expose] def HasUniformlySparseExtension (L : Language Bool) : Prop :=
  ∃ L' : Language Bool, L ≤ L' ∧ L' ∈ UniformlySparse

/-- `SparseTime` absorbs constant factors and additive constants. -/
theorem SparseTime_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : SparseTime t₁ ⊆ SparseTime t₂ := by
  rintro L ⟨C₁, hC₁⟩
  refine ⟨C₁ * C + C₁, fun n => ?_⟩
  have h1 := hC₁ n
  have h2 := h n
  nlinarith

/-- Pointwise monotonicity of `SparseTime`. -/
@[gcongr] theorem SparseTime_mono_le {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ t₂) :
    SparseTime t₁ ⊆ SparseTime t₂ :=
  SparseTime_mono_of_le_mul_add (C := 1) fun n => by have hn : t₁ n ≤ t₂ n := h n; omega

/-- `UniformlySparseTime` absorbs constant factors and additive constants. -/
theorem UniformlySparseTime_mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    (h : ∀ n, t₁ n ≤ C * t₂ n + C) : UniformlySparseTime t₁ ⊆ UniformlySparseTime t₂ :=
  fun _ ⟨hD, hS⟩ => ⟨DTIME_mono_of_le_mul_add h hD, SparseTime_mono_of_le_mul_add h hS⟩

/-- Pointwise monotonicity of `UniformlySparseTime`. -/
@[gcongr] theorem UniformlySparseTime_mono_le {t₁ t₂ : ℕ → ℕ} (h : t₁ ≤ t₂) :
    UniformlySparseTime t₁ ⊆ UniformlySparseTime t₂ :=
  UniformlySparseTime_mono_of_le_mul_add (C := 1) fun n => by have hn : t₁ n ≤ t₂ n := h n; omega

/-- The empty language `⊥` is `t`-sparse for every bound `t`. -/
@[simp] theorem bot_mem_SparseTime (t : ℕ → ℕ) : (⊥ : Language Bool) ∈ SparseTime t :=
  ⟨0, fun n => by
    have h : {w : List Bool | w ∈ (⊥ : Language Bool) ∧ w.length = n} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hw => hw.1
    simp [h]⟩

/-- `HasUniformlySparseExtensionTime` is monotone up to affine rescaling of the bound. -/
theorem HasUniformlySparseExtensionTime.mono_of_le_mul_add {t₁ t₂ : ℕ → ℕ} {C : ℕ}
    {L : Language Bool} (h : ∀ n, t₁ n ≤ C * t₂ n + C)
    (hL : HasUniformlySparseExtensionTime t₁ L) : HasUniformlySparseExtensionTime t₂ L :=
  let ⟨L', hsub, hU⟩ := hL
  ⟨L', hsub, UniformlySparseTime_mono_of_le_mul_add h hU⟩

private lemma finite_slice_set (L : Language Bool) (n : ℕ) :
    {w : List Bool | w ∈ L ∧ w.length = n}.Finite :=
  (BitString.wordsOfLength n).finite_toSet.subset fun _ hw =>
    BitString.mem_wordsOfLength.mpr hw.2

private lemma encard_biUnion_range_le {α : Type*} (S : ℕ → Set α) (N : ℕ) :
    (⋃ m ∈ Finset.range N, S m).encard ≤ ∑ m ∈ Finset.range N, (S m).encard := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
    have hun : (⋃ m ∈ insert N (Finset.range N), S m) =
        S N ∪ (⋃ m ∈ Finset.range N, S m) := by
      ext x; simp
    rw [hun]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

/-- `SPARSE encBits` equals the union of `SparseTime (· ^ k)` over `k : ℕ`. -/
theorem mem_SPARSE_iff_exists_sparseTime_pow {L : Language Bool} :
    L ∈ Cslib.Complexity.SPARSE encBits ↔ ∃ k : ℕ, L ∈ SparseTime (fun n => n ^ k) := by
  constructor
  · intro hS
    obtain ⟨c, d, hcd⟩ := exists_card_le_of_mem_SPARSE hS
    refine ⟨d, c * 2 ^ d + c, fun n => ?_⟩
    have hfin := finite_slice_set L n
    have hcard := hcd n hfin.toFinset fun w hw => by
      have hmem := hfin.mem_toFinset.mp hw
      exact ⟨hmem.1, by simp [hmem.2]⟩
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset] at hcard
    refine hcard.trans ?_
    dsimp only
    rcases n with _ | m
    · simp only [zero_add, one_pow, mul_one]
      exact (Nat.le_add_left c _).trans (Nat.le_add_left _ _)
    · have hle : m + 1 + 1 ≤ 2 * (m + 1) := by omega
      have hpow : (m + 1 + 1) ^ d ≤ 2 ^ d * (m + 1) ^ d := by
        calc (m + 1 + 1) ^ d ≤ (2 * (m + 1)) ^ d := Nat.pow_le_pow_left hle d
          _ = 2 ^ d * (m + 1) ^ d := mul_pow 2 (m + 1) d
      calc c * (m + 1 + 1) ^ d ≤ c * (2 ^ d * (m + 1) ^ d) := Nat.mul_le_mul_left c hpow
        _ = c * 2 ^ d * (m + 1) ^ d := by ring
        _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · rintro ⟨k, C, hC⟩
    refine ⟨fun n => (n + 1) * (C * n ^ k + C), by fun_prop, fun n => ?_⟩
    have hsub : {w : List Bool | w ∈ L ∧ (encBits w).length ≤ n} ⊆
        ⋃ m ∈ Finset.range (n + 1), {w : List Bool | w ∈ L ∧ w.length = m} := by
      rintro w ⟨hw, hlen⟩
      simp only [encBits_apply] at hlen
      exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨hw, rfl⟩
    calc {w : List Bool | w ∈ L ∧ (encBits w).length ≤ n}.encard
        ≤ (⋃ m ∈ Finset.range (n + 1), {w : List Bool | w ∈ L ∧ w.length = m}).encard :=
          Set.encard_le_encard hsub
      _ ≤ ∑ m ∈ Finset.range (n + 1), {w : List Bool | w ∈ L ∧ w.length = m}.encard :=
          encard_biUnion_range_le _ _
      _ ≤ ∑ _ ∈ Finset.range (n + 1), ((C * n ^ k + C : ℕ) : ℕ∞) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [← (finite_slice_set L m).cast_ncard_eq]
          refine Nat.cast_le.mpr ((hC m).trans ?_)
          dsimp only
          have hpow : m ^ k ≤ n ^ k := Nat.pow_le_pow_left hmn k
          have := Nat.mul_le_mul_left C hpow
          omega
      _ = (((n + 1) * (C * n ^ k + C) : ℕ) : ℕ∞) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_cast

/-- A language has a polynomial uniformly-sparse extension iff it has a `(· ^ k)`-uniformly-sparse
extension for some `k : ℕ`. -/
theorem hasUniformlySparseExtension_iff_exists_poly {L : Language Bool} :
    HasUniformlySparseExtension L ↔
      ∃ k : ℕ, HasUniformlySparseExtensionTime (fun n => n ^ k) L := by
  constructor
  · rintro ⟨L', hsub, hP, hS⟩
    obtain ⟨k₁, hk₁⟩ := mem_P_iff_exists_mem_DTIME.mp hP
    obtain ⟨k₂, hk₂⟩ := mem_SPARSE_iff_exists_sparseTime_pow.mp hS
    let k := max k₁ k₂
    refine ⟨k, L', hsub, ?_, ?_⟩
    · refine DTIME_mono_of_le_mul_add (C := 1) (fun n => ?_) hk₁
      rcases n with _ | m
      · rcases k₁ with _ | k₁ <;> simp
      · have := Nat.pow_le_pow_right (by omega : 0 < m + 1) (le_max_left k₁ k₂)
        dsimp [k]; omega
    · refine SparseTime_mono_of_le_mul_add (C := 1) (fun n => ?_) hk₂
      rcases n with _ | m
      · rcases k₂ with _ | k₂ <;> simp
      · have := Nat.pow_le_pow_right (by omega : 0 < m + 1) (le_max_right k₁ k₂)
        dsimp [k]; omega
  · rintro ⟨k, L', hsub, hD, hS⟩
    exact ⟨L', hsub, mem_P_iff_exists_mem_DTIME.mpr ⟨k, hD⟩,
      mem_SPARSE_iff_exists_sparseTime_pow.mpr ⟨k, hS⟩⟩

/-- Every language admits the trivial `2 ^ n`-uniformly-sparse extension `Set.univ`. -/
theorem hasUniformlySparseExtensionTime_two_pow (L : Language Bool) :
    HasUniformlySparseExtensionTime (fun n => 2 ^ n) L := by
  refine ⟨(Set.univ : Set (List Bool)), fun _ _ => trivial, ?_, ?_⟩
  · have hdt : {a : List Bool | true = true} ∈ Cslib.Complexity.DTIME encBits (fun n => 2 ^ n) :=
      setOf_mem_DTIME_of_computableInO
        (f := fun _ : List Bool => true) (ComputableInO.constZero true)
        (fun x => by
          change x.length ≤ 2 ^ x.length
          exact Nat.lt_two_pow_self.le)
    have heq : (Set.univ : Set (List Bool)) = {a : List Bool | true = true} := by ext _; simp
    rwa [heq]
  · refine ⟨1, fun n => ?_⟩
    dsimp only
    have hsub : {w : List Bool | w ∈ (Set.univ : Set (List Bool)) ∧ w.length = n} ⊆
        (BitString.wordsOfLength n : Set (List Bool)) := fun _ hw =>
      BitString.mem_wordsOfLength.mpr hw.2
    have hle := Set.ncard_le_ncard hsub (BitString.wordsOfLength n).finite_toSet
    rw [Set.ncard_coe_finset, BitString.card_wordsOfLength] at hle
    omega

/-! ### Input-length bound for uniformly-sparse languages -/

private lemma runFrom_prefix_agree {k : ℕ} {State : Type*}
    (tm : MultiTapeTM k Bool State) {x x' : List Bool} (hlen : x.length = x'.length)
    {T : ℕ} (hpref : ∀ i < T, x[i]? = x'[i]?) :
    ∀ u ≤ T,
      let c := tm.runFrom (tm.initCfg x) u
      let c' := tm.runFrom (tm.initCfg x') u
      c.state = c'.state ∧ c.inputPos.val = c'.inputPos.val ∧
        c.workTapes = c'.workTapes ∧ c.workTapePos = c'.workTapePos ∧ c.output = c'.output := by
  intro u
  induction u with
  | zero =>
    intro _
    simp [MultiTapeTM.runFrom, MultiTapeNTM.initCfg]
  | succ u ih =>
    intro hu
    obtain ⟨hst, hip, hwt, hwp, hout⟩ := ih (by omega)
    set c := tm.runFrom (tm.initCfg x) u
    set c' := tm.runFrom (tm.initCfg x') u
    have hstepX : tm.runFrom (tm.initCfg x) (u + 1) = tm.step c := by
      simp [MultiTapeTM.runFrom, Function.iterate_succ_apply', c]
    have hstepX' : tm.runFrom (tm.initCfg x') (u + 1) = tm.step c' := by
      simp [MultiTapeTM.runFrom, Function.iterate_succ_apply', c']
    dsimp only
    rw [hstepX, hstepX']
    have hc_pos : c.inputPos.val ≤ u + 1 := by
      have hle := tm.inputPos_runFrom_le (tm.initCfg x) u
      change c.inputPos.val ≤ (tm.initCfg x).inputPos.val + u at hle
      have hinit : (tm.initCfg x).inputPos.val = 1 := by
        simp [MultiTapeNTM.initCfg]
      omega
    cases hqs : c.state with
    | none =>
      have hqs' : c'.state = none := hst.symm.trans hqs
      rw [tm.step_of_halt hqs, tm.step_of_halt hqs']
      exact ⟨hst, hip, hwt, hwp, hout⟩
    | some q =>
      have hqs' : c'.state = some q := hst.symm.trans hqs
      have hsym : c.inputSymbol = c'.inputSymbol := by
        by_cases h0 : c.inputPos.val = 0
        · rw [inputSymbol_eq_none_of_boundary (Or.inl h0),
            inputSymbol_eq_none_of_boundary (Or.inl (hip.symm.trans h0))]
        · by_cases h1 : c.inputPos.val = x.length + 1
          · rw [inputSymbol_eq_none_of_boundary (Or.inr h1),
              inputSymbol_eq_none_of_boundary (Or.inr (by omega))]
          · have hlt : c.inputPos.val - 1 < x.length := by have := c.inputPos.isLt; omega
            have hlt' : c.inputPos.val - 1 < x'.length := by omega
            have hp := hpref (c.inputPos.val - 1) (by omega)
            rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hlt'] at hp
            rw [inputSymbolInner (c.inputPos.val - 1) (by omega) hlt,
              inputSymbolInner (c.inputPos.val - 1) (by omega) hlt', Option.some.inj hp]
      have hws : c.workTapeSymbols = c'.workTapeSymbols :=
        funext fun i => show c.workTapes i (c.workTapePos i) = c'.workTapes i (c'.workTapePos i) by
          rw [hwt, hwp]
      rw [tm.step_of_state hqs, tm.step_of_state hqs', hsym, hws]
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · have hv1 := val_moveInputPos_eq c.inputPos
          (tm.tr q c'.inputSymbol c'.workTapeSymbols).inputTape
        have hv2 := val_moveInputPos_eq c'.inputPos
          (tm.tr q c'.inputSymbol c'.workTapeSymbols).inputTape
        simp only [Action.apply_inputPos]
        omega
      · funext i; simp only [Action.apply_workTapes, hwt, hwp]
      · funext i; simp only [Action.apply_workTapePos, hwp]
      · simp only [Action.apply_output, hout]

/-- **Every word in a `t`-uniformly-sparse language has length `O(t(|x|))`**: if a deterministic
machine decides `L'` in `c₁ * t n + c₂` steps and `|L' ∩ {0, 1}^n| ≤ C_s * t n + C_s`, then any
word `x ∈ L'` has length at most `(c₁ + c₂ + C_s) * t |x| + (c₁ + c₂ + C_s)`. -/
theorem exists_length_le_of_mem_DTIME_of_sparse {t : ℕ → ℕ} {L' : Language Bool}
    (hL' : L' ∈ UniformlySparseTime t) :
    ∃ C : ℕ, ∀ x : List Bool, x ∈ L' → x.length ≤ C * t x.length + C := by
  obtain ⟨⟨c₁, c₂, s, ⟨k, State, hfin, tm, htm⟩⟩, ⟨Cs, hCs⟩⟩ := hL'
  refine ⟨c₁ + c₂ + Cs, fun x hx => ?_⟩
  set n := x.length
  set T := c₁ * t n + c₂
  by_cases hn : n ≤ T
  · have : c₁ * t n + c₂ ≤ (c₁ + c₂ + Cs) * t n + (c₁ + c₂ + Cs) := by nlinarith
    omega
  · push Not at hn
    let f : (Fin (n - T) → Bool) → List Bool := fun v => x.take T ++ List.ofFn v
    have hflen : ∀ v, (f v).length = n := fun v => by
      simp only [f, List.length_append, List.length_take, List.length_ofFn]
      omega
    have hf_inj : Function.Injective f := by
      intro v₁ v₂ hv
      exact List.ofFn_injective (List.append_cancel_left hv)
    have hf_mem : ∀ v, f v ∈ L' := fun v => by
      have hpref : ∀ i < T, x[i]? = (f v)[i]? := fun i hi => by
        have hlt2 : i < (x.take T).length := by simp [List.length_take]; omega
        simp only [f, List.getElem?_append_left hlt2, List.getElem?_take_of_lt hi]
      have hagree := runFrom_prefix_agree tm (x := x) (x' := f v) (hflen v).symm hpref T le_rfl
      have hrunX := (htm x).runFrom_of_le (J := T) (by simp [T, n])
      have hrunV := (htm (f v)).runFrom_of_le (J := T) (by simp [T, hflen v])
      have hindX : indicator (L' : Set (List Bool)) x = true := by
        unfold indicator
        split_ifs with h
        · rfl
        · exact absurd hx h
      have hX_out : (tm.runFrom (tm.initCfg x) T).output = [true] := by
        have h := hrunX.2
        change (tm.runFrom (tm.initCfg x) T).output = [indicator (L' : Set (List Bool)) x] at h
        rw [h, hindX]
      have hV_out : (tm.runFrom (tm.initCfg (f v)) T).output =
          [indicator (L' : Set (List Bool)) (f v)] := hrunV.2
      have hindV : indicator (L' : Set (List Bool)) (f v) = true := by
        have hEq : [indicator (L' : Set (List Bool)) (f v)] = [true] := by
          rw [← hV_out, ← hagree.2.2.2.2, hX_out]
        exact List.cons.inj hEq |>.1
      have hmem : f v ∈ (L' : Set (List Bool)) := by
        simp only [indicator, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] at hindV
        exact hindV
      exact hmem
    have hsub : Set.range f ⊆ {w : List Bool | w ∈ L' ∧ w.length = n} := by
      rintro _ ⟨v, rfl⟩
      exact ⟨hf_mem v, hflen v⟩
    have hcard_le := Set.ncard_le_ncard hsub (finite_slice_set L' n)
    have hrange : (Set.range f).ncard = 2 ^ (n - T) := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hpow : n - T < 2 ^ (n - T) := Nat.lt_two_pow_self
    have hsp := hCs n
    have hle : n - T ≤ Cs * t n + Cs := by omega
    have hfinal : T + Cs * t n + Cs ≤ (c₁ + c₂ + Cs) * t n + (c₁ + c₂ + Cs) := by
      dsimp only [T]; nlinarith
    omega

/-! ### `NP ∩ SPARSE ⊆ ONP` and `coNP` with uniformly-sparse extension in `coONP` -/

private theorem exists_poly_bound_list (c d : ℕ) (q : Polynomial ℕ) :
    ∃ P : Polynomial ℕ, ∀ n : ℕ,
      2 * (c * (n + 1) ^ d * (2 * (2 * n + 1 + q.eval n) + 1)) + 1 ≤ P.eval n := by
  let Q : Polynomial ℕ :=
    Polynomial.C (2 * c) * (Polynomial.X + 1) ^ d *
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * q + Polynomial.C 3) + Polynomial.C 1
  refine ⟨Q, fun n => ?_⟩
  simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  ring_nf
  omega

private theorem computableInPolyTime_inO_linear {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β}
    (hf : ComputableInO f encA encB (fun a => (encA a).length) (fun a => (encA a).length)) :
    ComputableInPolyTime f encA encB := by
  obtain ⟨c, ⟨k, S, hfin, tm, htm⟩, -⟩ := Internal.NormalForm.inO hf
  have hd : ComputableInDegree f encA encB 1 1 :=
    ComputableInDegree.of_bounds
      ⟨c, fun a => by simp only [pow_one]; omega⟩
      ⟨c, fun a => by simp only [pow_one]; omega⟩
      ⟨k, S, hfin, tm, fun a => (htm a).computesInTimeAndSpace⟩
  exact hd.computableInPolyTime

private theorem computableInPolyTime_polyEval_len (q : Polynomial ℕ) :
    ComputableInPolyTime (fun x : List Bool => q.eval x.length) encBits encNat := by
  have hq : ComputableInPolyTime (fun n : ℕ => q.eval n) encNat encNat := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      convert computableInDegree_add.computableInPolyTime.comp (ih₁.prod ih₂) using 1
      funext n; simp [Polynomial.eval_add]
    | monomial e a =>
      have hpow : ∀ m : ℕ, ComputableInPolyTime (fun n : ℕ => n ^ m) encNat encNat := by
        intro m
        induction m with
        | zero => simpa using ComputableInPolyTime.const (encIn := encNat) (encOut := encNat) 1
        | succ m ihm =>
          have hid : ComputableInPolyTime (fun n : ℕ => n) encNat encNat :=
            (ComputableInDegree.of_eq (f := fun n : ℕ => n) (encIn := encNat) (encMid := encNat)
              fun _ => rfl).computableInPolyTime
          convert computableInDegree_mul.computableInPolyTime.comp (ihm.prod hid) using 1
          funext n; simp [pow_succ]
      convert computableInDegree_mul.computableInPolyTime.comp
        ((ComputableInPolyTime.const a).prod (hpow e)) using 1
      funext n; simp [Polynomial.eval_monomial]
  exact hq.comp (computableInPolyTime_inO_linear ComputableInO.lengthNat)

private theorem computableInPolyTime_eqNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encNat encNat) encBool :=
  computableInPolyTime_inO_linear ((computableInO_eq_linear encNat).mono 4
    (fun p => by simp only [length_encPair]; omega)
    (fun p => by simp only [length_encPair]; omega))

/-- **`NP ∩ SPARSE ⊆ ONP`**: every sparse language in `NP` admits a polynomial-time oblivious
verifier. -/
theorem NP_inter_SPARSE_subset_ONP {L : Language Bool}
    (hNP : L ∈ Cslib.Complexity.NP encBits) (hS : L ∈ Cslib.Complexity.SPARSE encBits) :
    L ∈ ONP := by
  classical
  obtain ⟨q, V, hV, hspec⟩ := hNP
  obtain ⟨c, d, hcd⟩ := exists_card_le_of_mem_SPARSE hS
  obtain ⟨P, hP⟩ := exists_poly_bound_list c d q
  let testEntry : List Bool × List Bool → Bool := fun pe =>
    let x := pe.1
    let e := pe.2
    let u := extractFirstFramed e
    let w := dropFirstFramed e
    decide (u = x) && decide (w.length = q.eval x.length) && V (x, w)
  have htest_poly : ComputableInPolyTime testEntry (encPair encBits encBits) encBool := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have he := ComputableInPolyTime.snd encBits encBits
    have hu := (computableInPolyTime_inO_linear computableInO_extractFirstFramed).comp he
    have hw := (computableInPolyTime_inO_linear computableInO_dropFirstFramed).comp he
    have heqU := (ComputableInDegree.eqWords.computableInPolyTime).comp (hu.prod hx)
    have hlenW := (computableInPolyTime_inO_linear ComputableInO.lengthNat).comp hw
    have hqx := (computableInPolyTime_polyEval_len q).comp hx
    have heqLen := computableInPolyTime_eqNat.comp (hlenW.prod hqx)
    have hVxw := hV.comp (hx.prod hw)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (heqU.prod heqLen)).prod hVxw)
  let V_obl : List Bool × List Bool → Bool := fun p =>
    (parseFramedList (extractFirstFramed p.2)).any fun e => testEntry (p.1, e)
  have hV_obl : ComputableInPolyTime V_obl (encPair encBits encBits) encBool := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hW := ComputableInPolyTime.snd encBits encBits
    have hlist : ComputableInPolyTime
        (fun p : List Bool × List Bool => parseFramedList (extractFirstFramed p.2))
        (encPair encBits encBits) (encList encBits) :=
      (computableInPolyTime_inO_linear computableInO_parseFramedList).comp
        ((computableInPolyTime_inO_linear computableInO_extractFirstFramed).comp hW)
    exact ComputableInPolyTime.anyWith htest_poly hx hlist
  refine mem_ONP_iff.mpr ⟨P, V_obl, hV_obl, fun n => ?_, fun x hx w _ => ?_⟩
  · have hfin := finite_slice_set L n
    let xs := hfin.toFinset.toList
    have hxs_card : xs.length ≤ c * (n + 1) ^ d := by
      have hc := hcd n hfin.toFinset fun u hu => by
        have hm := hfin.mem_toFinset.mp hu
        exact ⟨hm.1, by simp [hm.2]⟩
      simpa [xs, Finset.length_toList] using hc
    let yWit : List Bool → List Bool := fun u =>
      if h : u ∈ L then ((hspec u).mp h).choose else []
    have hyWit : ∀ u (h : u ∈ L), (yWit u).length = q.eval u.length ∧ V (u, yWit u) = true := by
      intro u hu
      have hsp := ((hspec u).mp hu).choose_spec
      simp only [yWit, hu, ↓reduceDIte]
      exact ⟨by simpa [encBits_apply] using hsp.1, hsp.2⟩
    let table : List (List Bool) := xs.map fun u => encPair encBits encBits (u, yWit u)
    let raw := frame (encList encBits table)
    have hraw_le : raw.length ≤ P.eval n := by
      have htl : (encList encBits table).length ≤
          table.length * (2 * (2 * n + 1 + q.eval n) + 1) := by
        have hgo : ∀ (l : List (List Bool)) (M : ℕ), (∀ e ∈ l, e.length ≤ M) →
            (encList encBits l).length ≤ l.length * (2 * M + 1) := by
          intro l M hM
          induction l with
          | nil => simp [encList_nil]
          | cons a l ih =>
            rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
            have ha := hM a (List.mem_cons_self ..)
            have hl := ih fun e he => hM e (List.mem_cons_of_mem _ he)
            have : (l.length + 1) * (2 * M + 1) = l.length * (2 * M + 1) + (2 * M + 1) := by ring
            omega
        refine hgo table (2 * n + 1 + q.eval n) fun e he => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
        have hu' : u ∈ L ∧ u.length = n := by simpa [xs, hfin.mem_toFinset] using hu
        simp only [length_encPair, encBits_apply, (hyWit u hu'.1).1, hu'.2]
        omega
      have hlenT : table.length ≤ c * (n + 1) ^ d := by simpa [table] using hxs_card
      have hmul : table.length * (2 * (2 * n + 1 + q.eval n) + 1) ≤
          c * (n + 1) ^ d * (2 * (2 * n + 1 + q.eval n) + 1) :=
        Nat.mul_le_mul_right _ hlenT
      rw [show raw.length = 2 * (encList encBits table).length + 1 from length_frame _]
      exact (by omega : 2 * (encList encBits table).length + 1 ≤
        2 * (c * (n + 1) ^ d * (2 * (2 * n + 1 + q.eval n) + 1)) + 1).trans (hP n)
    let Wstar := raw ++ List.replicate (P.eval n - raw.length) false
    refine ⟨Wstar, by simp [Wstar]; omega, fun x hx hxL => ?_⟩
    have hparse : parseFramedList (extractFirstFramed Wstar) = table := by
      simp only [Wstar, raw, extractFirstFramed_frame_append, parseFramedList_encList]
    simp only [V_obl, hparse, List.any_eq_true]
    have hx_xs : x ∈ xs := by simp [xs, hfin.mem_toFinset, hxL, hx]
    refine ⟨encPair encBits encBits (x, yWit x), List.mem_map.mpr ⟨x, hx_xs, rfl⟩, ?_⟩
    have hw := hyWit x hxL
    simp only [testEntry, encPair_apply, encBits_apply, extractFirstFramed_frame_append,
      dropFirstFramed_frame_append, decide_true, hw.1, hw.2, Bool.and_self]
  · simp only [V_obl, Bool.eq_false_iff, ne_eq, List.any_eq_true, not_exists, not_and]
    intro e _ hte
    simp only [testEntry, Bool.and_eq_true, decide_eq_true_eq] at hte
    exact hx ((hspec x).mpr ⟨dropFirstFramed e, hte.1.2, hte.2⟩)

/-- **`coNP` with a uniformly-sparse extension collapses to `coONP`**: if `L ∈ coNP` and `L ≤ L'`
for some `L' ∈ P ∩ SPARSE`, then `L ∈ coONP`. -/
theorem coONP_of_coNP_of_uniformlySparseExtension {L : Language Bool}
    (hcoNP : L ∈ Cslib.Complexity.coNP encBits) (hext : HasUniformlySparseExtension L) :
    L ∈ coONP := by
  classical
  obtain ⟨L', hsub, hP_L', hS_L'⟩ := hext
  obtain ⟨q, V, hV, hspec⟩ := hcoNP
  obtain ⟨c, d, hcd⟩ := exists_card_le_of_mem_SPARSE hS_L'
  obtain ⟨P, hP⟩ := exists_poly_bound_list c d q
  obtain ⟨fL', hfL'_poly, hfL'_iff⟩ := mem_P.mp hP_L'
  let testEntry : List Bool × List Bool → Bool := fun pe =>
    let x := pe.1
    let e := pe.2
    let u := extractFirstFramed e
    let w := dropFirstFramed e
    decide (u = x) && decide (w.length = q.eval x.length) && V (x, w)
  have htest_poly : ComputableInPolyTime testEntry (encPair encBits encBits) encBool := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have he := ComputableInPolyTime.snd encBits encBits
    have hu := (computableInPolyTime_inO_linear computableInO_extractFirstFramed).comp he
    have hw := (computableInPolyTime_inO_linear computableInO_dropFirstFramed).comp he
    have heqU := (ComputableInDegree.eqWords.computableInPolyTime).comp (hu.prod hx)
    have hlenW := (computableInPolyTime_inO_linear ComputableInO.lengthNat).comp hw
    have hqx := (computableInPolyTime_polyEval_len q).comp hx
    have heqLen := computableInPolyTime_eqNat.comp (hlenW.prod hqx)
    have hVxw := hV.comp (hx.prod hw)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (heqU.prod heqLen)).prod hVxw)
  let V_obl : List Bool × List Bool → Bool := fun p =>
    !fL' p.1 || (parseFramedList (extractFirstFramed p.2)).any fun e => testEntry (p.1, e)
  have hV_obl : ComputableInPolyTime V_obl (encPair encBits encBits) encBool := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hW := ComputableInPolyTime.snd encBits encBits
    have hnotF := ComputableInPolyTime.bool_not.comp (hfL'_poly.comp hx)
    have hlist : ComputableInPolyTime
        (fun p : List Bool × List Bool => parseFramedList (extractFirstFramed p.2))
        (encPair encBits encBits) (encList encBits) :=
      (computableInPolyTime_inO_linear computableInO_parseFramedList).comp
        ((computableInPolyTime_inO_linear computableInO_extractFirstFramed).comp hW)
    exact ComputableInPolyTime.bool_or.comp
      (hnotF.prod (ComputableInPolyTime.anyWith htest_poly hx hlist))
  refine mem_coONP_iff.mpr (mem_ONP_iff.mpr ⟨P, V_obl, hV_obl, fun n => ?_, fun x hx w _ => ?_⟩)
  · have hfin := finite_slice_set (L' ⊓ Lᶜ) n
    let xs := hfin.toFinset.toList
    have hxs_card : xs.length ≤ c * (n + 1) ^ d := by
      have hc := hcd n hfin.toFinset fun u hu => by
        have hm := hfin.mem_toFinset.mp hu
        exact ⟨hm.1.1, by simp [hm.2]⟩
      simpa [xs, Finset.length_toList] using hc
    let yWit : List Bool → List Bool := fun u =>
      if h : u ∈ Lᶜ then ((hspec u).mp h).choose else []
    have hyWit : ∀ u (h : u ∈ Lᶜ), (yWit u).length = q.eval u.length ∧ V (u, yWit u) = true := by
      intro u hu
      have hsp := ((hspec u).mp hu).choose_spec
      simp only [yWit, hu, ↓reduceDIte]
      exact ⟨by simpa [encBits_apply] using hsp.1, hsp.2⟩
    let table : List (List Bool) := xs.map fun u => encPair encBits encBits (u, yWit u)
    let raw := frame (encList encBits table)
    have hraw_le : raw.length ≤ P.eval n := by
      have htl : (encList encBits table).length ≤
          table.length * (2 * (2 * n + 1 + q.eval n) + 1) := by
        have hgo : ∀ (l : List (List Bool)) (M : ℕ), (∀ e ∈ l, e.length ≤ M) →
            (encList encBits l).length ≤ l.length * (2 * M + 1) := by
          intro l M hM
          induction l with
          | nil => simp [encList_nil]
          | cons a l ih =>
            rw [encList_cons, List.length_append, length_frame, List.length_cons, encBits_apply]
            have ha := hM a (List.mem_cons_self ..)
            have hl := ih fun e he => hM e (List.mem_cons_of_mem _ he)
            have : (l.length + 1) * (2 * M + 1) = l.length * (2 * M + 1) + (2 * M + 1) := by ring
            omega
        refine hgo table (2 * n + 1 + q.eval n) fun e he => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
        have hu' : (u ∈ L' ∧ u ∈ Lᶜ) ∧ u.length = n := by
          simpa [xs, hfin.mem_toFinset] using hu
        simp only [length_encPair, encBits_apply, (hyWit u hu'.1.2).1, hu'.2]
        omega
      have hlenT : table.length ≤ c * (n + 1) ^ d := by simpa [table] using hxs_card
      have hmul : table.length * (2 * (2 * n + 1 + q.eval n) + 1) ≤
          c * (n + 1) ^ d * (2 * (2 * n + 1 + q.eval n) + 1) :=
        Nat.mul_le_mul_right _ hlenT
      rw [show raw.length = 2 * (encList encBits table).length + 1 from length_frame _]
      exact (by omega : 2 * (encList encBits table).length + 1 ≤
        2 * (c * (n + 1) ^ d * (2 * (2 * n + 1 + q.eval n) + 1)) + 1).trans (hP n)
    let Wstar := raw ++ List.replicate (P.eval n - raw.length) false
    refine ⟨Wstar, by simp [Wstar]; omega, fun x hx hxLc => ?_⟩
    by_cases hxL' : x ∈ L'
    · have hparse : parseFramedList (extractFirstFramed Wstar) = table := by
        simp only [Wstar, raw, extractFirstFramed_frame_append, parseFramedList_encList]
      simp only [V_obl, hparse, Bool.or_eq_true, List.any_eq_true]
      right
      have hx_xs : x ∈ xs := by simp [xs, hxL', hxLc, hx]
      refine ⟨encPair encBits encBits (x, yWit x), List.mem_map.mpr ⟨x, hx_xs, rfl⟩, ?_⟩
      have hw := hyWit x hxLc
      simp only [testEntry, encPair_apply, encBits_apply, extractFirstFramed_frame_append,
        dropFirstFramed_frame_append, decide_true, hw.1, hw.2, Bool.and_self]
    · have hFfalse : fL' x = false := Bool.eq_false_iff.mpr fun ht => hxL' ((hfL'_iff x).mpr ht)
      simp [V_obl, hFfalse]
  · have hxL : x ∈ L := by by_contra h; exact hx h
    have hxL' : x ∈ L' := hsub hxL
    have hFtrue : fL' x = true := (hfL'_iff x).mp hxL'
    simp only [V_obl, hFtrue, Bool.not_true, Bool.false_or, Bool.eq_false_iff, ne_eq,
      List.any_eq_true, not_exists, not_and]
    intro e _ hte
    simp only [testEntry, Bool.and_eq_true, decide_eq_true_eq] at hte
    exact hx ((hspec x).mpr ⟨dropFirstFramed e, hte.1.2, hte.2⟩)

end

end CslibFrontier.Complexity
