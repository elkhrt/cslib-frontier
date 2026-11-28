/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import CslibFrontier.Computability.Complexity.HistreeComputable
public import CslibFrontier.Computability.Complexity.RangeAvoidance
public import CslibFrontier.Computability.Complexity.StretchUnroll
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Complexity.LinearWordOps

/-!
# Unconditional Single-Valued `FS₂P` and `FL₂P` Algorithms for Range Avoidance

This module combines the length-doubling history-tree comparator (`HistreeComputable`) with
`m`-fold stretch amplification and backwards unrolling (`StretchUnroll`) to prove, unconditionally
under standard Lean axioms:

1. The `O((m + 1) * (T + 1))` single-valued `FS₂P` Range Avoidance algorithm for uniform
   length-doubling generators `F n : {0, 1}^{m n} → {0, 1}^{2 * m n}` (`m n ≥ 1`).
2. The unified `O((m + 1)^2 * (T + 1))` total-order (`IsTotalOrderOnLen`) and single-valued `FS₂P`
   Range Avoidance algorithm for arbitrary uniform expanding generators
   `G n : {0, 1}^{m n} → {0, 1}^{m n + 1}` (covering both `m n = 0` and `m n ≥ 1`, and valid on
   every witness length `L ≥ unrollWitLen (m n)`).
3. The polynomial-time many-one reduction from expanding Boolean circuit Range Avoidance to
   linear-ordering minimization (`FL₂P` / `L₂P`).
4. Explicit `m = 0` base cases and a sharpness counterexample when expansion fails (`k = m`).

## Main results

* `CslibFrontier.Complexity.isSingleValuedFS2P_of_totalOrder`: any fixed-length total order with a
  global minimum induces a canonical single-valued `FS₂P` verifier outputting its prefix.
* `CslibFrontier.Complexity.avoid_double_singleValued_fs2p_of_computableInO`: `O((m + 1) * (T + 1))`
  single-valued `FS₂P` algorithm for uniform length-doubling generators (`m → 2m`, `m ≥ 1`).
* `CslibFrontier.Complexity.avoid_order_and_fs2p_of_computableInO`: unified `O((m + 1)^2 * (T + 1))`
  total-order and single-valued `FS₂P` algorithm for arbitrary uniform expanding generators
  (`m → m + 1`).
* `CslibFrontier.Complexity.avoid_singleValued_fs2p_of_computableInO`: `O((m + 1)^2 * (T + 1))`
  single-valued `FS₂P` Range Avoidance algorithm for uniform `m → m + 1` generators.
* `CslibFrontier.Complexity.avoid_fl2p_of_polyTime_circuits`: polynomial-time reduction from uniform
  expanding De Morgan circuit Range Avoidance to linear-ordering minimization (`FL₂P`).
* `CslibFrontier.Complexity.avoid_singleValued_fs2p_zero`,
  `CslibFrontier.Complexity.avoid_fl2p_zero`,
  `CslibFrontier.Complexity.not_avoid_singleValued_fs2p_id`: `m = 0` base cases and non-expanding
  sharpness.

-/

namespace CslibFrontier.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM

public section

/-! ### Total order to single-valued `FS₂P` bridge -/

/-- Any fixed-length total order `R (x, ·, ·)` on `{0, 1}^L` with global minimum `minW` induces a
single-valued `FS₂P` verifier outputting `minW.take k` with both prover and refuter witnesses
equal to `minW`. -/
theorem isSingleValuedFS2P_of_totalOrder {L k : ℕ}
    {R : List Bool × List Bool × List Bool → Bool} {x minW : List Bool}
    (hord : IsTotalOrderOnLen L (fun u v => R (x, u, v)))
    (hmin_len : minW.length = L)
    (hmin : ∀ u : List Bool, u.length = L → R (x, minW, u) = true) :
    IsSingleValuedFS2P L
      (fun q => if R q then some (q.2.1.take k) else none) x (minW.take k) := by
  refine ⟨⟨minW, hmin_len, fun w₂ hw₂ => ?_⟩, ⟨minW, hmin_len, fun w₁ hw₁ => ?_⟩⟩
  · simp [hmin w₂ hw₂]
  · by_cases hR : R (x, w₁, minW) = true
    · left
      have heq : w₁ = minW := hord.2.1 w₁ minW hw₁ hmin_len hR (hmin w₁ hw₁)
      subst heq; simp [hR]
    · right
      simp [Bool.eq_false_iff.mpr hR]

/-! ### Length-doubling `O((m + 1) * (T + 1))` single-valued `FS₂P` Range Avoidance -/

/-- **Unconditional `O((m + 1) * (T + 1))` single-valued `FS₂P` Range Avoidance algorithm for
uniform length-doubling generators (`m → 2m`, `m ≥ 1`)**, proved under standard Lean axioms. -/
theorem avoid_double_singleValued_fs2p_of_computableInO
    {m T : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    (hm_pos : ∀ n, 1 ≤ m n)
    (hF_len : ∀ n (x : List Bool), x.length = m n → (F n x).length = 2 * m n)
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hF : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ∃ (ℓ : ℕ → ℕ) (cℓ : ℕ) (V : List Bool × List Bool × List Bool → Option (List Bool)),
      (∀ n, ℓ n ≤ cℓ * ((m n + 1) * (T n + 1)) + cℓ) ∧
      ComputableInO V encTripleBits (encOption encBits)
        (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1)
        (fun q => (m q.1.length + 1) * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1) ∧
      ∀ n, ∃ y : List Bool,
        AvoidsMap (m n) (2 * m n) (F n) y ∧
        IsSingleValuedFS2P (ℓ n) V (List.replicate n true) y := by
  obtain ⟨_, V, hℓ, _, hV, hspec⟩ :=
    avoid_double_order_and_fs2p_of_computableInO hm_pos hF_len hm_le hm_comp hF
  exact ⟨fun n => histreeWitLen (m n), 18, V, hℓ, hV,
    fun n => ⟨_, (hspec n).1, (hspec n).2.1⟩⟩

/-! ### Private helpers for the unified `m → m + 1` total-order and `FS₂P` theorem -/

private lemma compareHistree_trans_lt_eq_aa {m : ℕ} {F : List Bool → List Bool}
    {π₁ π₂ π₃ : HistreeWit} (h1 : π₁.Valid m) (h2 : π₂.Valid m) (h3 : π₃.Valid m) :
    (compareHistree m F π₁ π₂ = .lt → compareHistree m F π₂ π₃ = .lt →
      compareHistree m F π₁ π₃ = .lt) ∧
    (compareHistree m F π₁ π₂ = .lt → compareHistree m F π₂ π₃ = .eq →
      compareHistree m F π₁ π₃ = .lt) ∧
    (compareHistree m F π₁ π₂ = .eq → compareHistree m F π₂ π₃ = .lt →
      compareHistree m F π₁ π₃ = .lt) ∧
    (compareHistree m F π₁ π₂ = .eq → compareHistree m F π₂ π₃ = .eq →
      compareHistree m F π₁ π₃ = .eq) := by
  refine ⟨fun h12 h23 => (compareHistree_eq_lt_iff h1 h3).mpr
      (histreeSpecLT_trans ((compareHistree_eq_lt_iff h1 h2).mp h12)
        ((compareHistree_eq_lt_iff h2 h3).mp h23)),
    fun h12 h23 => ?_, fun h12 h23 => ?_, fun h12 h23 => ?_⟩
  · apply (compareHistree_eq_lt_iff h1 h3).mpr
    rcases (compareHistree_eq_lt_iff h1 h2).mp h12 with ⟨w, hw, hpre, hlt⟩
    have heq := (compareHistree_eq_eq_iff h2 h3).mp h23
    exact ⟨w, hw, fun v hv hvl => (hpre v hv hvl).trans (heq v hv), heq w hw ▸ hlt⟩
  · apply (compareHistree_eq_lt_iff h1 h3).mpr
    rcases (compareHistree_eq_lt_iff h2 h3).mp h23 with ⟨w, hw, hpre, hlt⟩
    have heq := (compareHistree_eq_eq_iff h1 h2).mp h12
    exact ⟨w, hw, fun v hv hvl => (heq v hv).trans (hpre v hv hvl), heq w hw ▸ hlt⟩
  · apply (compareHistree_eq_eq_iff h1 h3).mpr
    intro w hw
    exact ((compareHistree_eq_eq_iff h1 h2).mp h12 w hw).trans
      ((compareHistree_eq_eq_iff h2 h3).mp h23 w hw)

private lemma avoidsMap_zero_neg_bit {G : List Bool → List Bool}
    (hG : ∀ x, x.length = 0 → (G x).length = 1) :
    AvoidsMap 0 1 G [!(G []).headD false] := by
  refine ⟨rfl, fun x hx hEq => ?_⟩
  have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx
  subst hxnil
  have hlen1 : (G []).length = 1 := hG [] rfl
  rcases hGeq : G [] with _ | ⟨b, rest⟩
  · simp [hGeq] at hlen1
  · have hrest : rest = [] := by simpa [hGeq] using hlen1
    subst hrest
    rw [hGeq] at hEq
    simp at hEq

private lemma isTotalOrder_zero_bit (b : Bool) {L : ℕ} (hL : 1 ≤ L) :
    let R0 : List Bool → List Bool → Bool := fun u v =>
      let ku := decide (u.headD false = b)
      let kv := decide (v.headD false = b)
      if ku != kv then ku else lexLE u v
    IsTotalOrderOnLen L R0 ∧
    let minW := b :: List.replicate (L - 1) false
    minW.length = L ∧
    (∀ u : List Bool, u.length = L → R0 minW u = true) ∧
    minW.take 1 = [b] := by
  intro R0
  refine ⟨⟨fun u _ => by simp [R0], fun u v _ _ huv hvu => ?_, fun u v w _ _ _ huv hvw => ?_,
    fun u v _ _ => ?_⟩, ?_, fun u hu => ?_, rfl⟩
  · dsimp only [R0] at huv hvu
    cases hku : decide (u.headD false = b) <;> cases hkv : decide (v.headD false = b) <;>
      simp only [hku, hkv, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.bne_true,
        Bool.not_false, Bool.bne_false] at huv hvu
    all_goals exact lexLE_antisymm huv hvu
  · dsimp only [R0] at huv hvw ⊢
    cases hku : decide (u.headD false = b) <;> cases hkv : decide (v.headD false = b) <;>
      cases hkw : decide (w.headD false = b) <;>
      simp only [hku, hkv, hkw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.bne_true,
        Bool.not_false, Bool.bne_false] at huv hvw ⊢
    all_goals exact lexLE_trans huv hvw
  · dsimp only [R0]
    cases hku : decide (u.headD false = b) <;> cases hkv : decide (v.headD false = b) <;>
      simp [lexLE_total]
  · simp; omega
  · dsimp only [R0]
    have hmin_hd : (b :: List.replicate (L - 1) false).headD false = b := rfl
    rw [hmin_hd, decide_eq_true rfl]
    cases hku : decide (u.headD false = b)
    · rfl
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have huhd : u.headD false = b := decide_eq_true_eq.mp hku
      rcases u with _ | ⟨bu, u'⟩
      · simp at hu; omega
      · simp only [List.headD_cons] at huhd
        subst huhd
        have hu'len : u'.length = L - 1 := by simp at hu; omega
        exact lexLE_of_msbNat_le (by simp [hu'len]) (by simp [hu'len])

/-! ### Unified `O((m + 1)^2 * (T + 1))` total-order and `FS₂P` Range Avoidance (`m → m + 1`) -/

/-- **Unified `O((m + 1)^2 * (T + 1))` total-order and single-valued `FS₂P` Range Avoidance theorem
for arbitrary uniform expanding generators (`m → m + 1`)**, proved unconditionally under standard
Lean axioms.

Handles both `m n = 0` and `1 ≤ m n` uniformly, and yields a single binary comparator `R` that
defines a total order on `{0, 1}^L` for **every** `L ≥ unrollWitLen (m n)` whose global minimum
has an avoiding `(m n + 1)`-bit prefix, together with a single-valued `FS₂P` verifier `V` at
witness length `unrollWitLen (m n)`. -/
theorem avoid_order_and_fs2p_of_computableInO
    {m T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hm_len : ∀ n (x : List Bool), x.length = m n → (G n x).length = m n + 1)
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ∃ (R : List Bool × List Bool × List Bool → Bool)
      (V : List Bool × List Bool × List Bool → Option (List Bool)),
      (∀ n, unrollWitLen (m n) ≤ 28 * ((m n + 1) * (T n + 1)) + 28) ∧
      ComputableInO R encTripleBits encBool
        (fun q => (m q.1.length + 1) ^ 2 * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1)
        (fun q => (m q.1.length + 1) ^ 2 * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1) ∧
      ComputableInO V encTripleBits (encOption encBits)
        (fun q => (m q.1.length + 1) ^ 2 * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1)
        (fun q => (m q.1.length + 1) ^ 2 * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1) ∧
      (∀ n L : ℕ, unrollWitLen (m n) ≤ L →
        IsTotalOrderOnLen L (fun u v => R (List.replicate n true, u, v)) ∧
        ∃ minW : List Bool, minW.length = L ∧
          (∀ u : List Bool, u.length = L → R (List.replicate n true, minW, u) = true) ∧
          AvoidsMap (m n) (m n + 1) (G n) (minW.take (m n + 1))) ∧
      (∀ n, ∃ y : List Bool,
        AvoidsMap (m n) (m n + 1) (G n) y ∧
        IsSingleValuedFS2P (unrollWitLen (m n)) V (List.replicate n true) y) := by
  let F : ℕ → List Bool → List Bool := ampDoubleClamped m G
  let R0 : ℕ → List Bool → List Bool → Bool := fun n u v =>
    let b := !(G n []).headD false
    let ku := decide (u.headD false = b)
    let kv := decide (v.headD false = b)
    if ku != kv then ku else lexLE u v
  let Rpos : ℕ → List Bool → List Bool → Bool := fun n u v =>
    match decodeUnrollWit m G n u, decodeUnrollWit m G n v with
    | some (π₁, k₁), some (π₂, k₂) =>
      match compareHistreeClamped m F n π₁ π₂ with
      | .lt => true
      | .gt => false
      | .eq =>
        if k₂ < k₁ then true
        else if k₁ < k₂ then false
        else lexLE u v
    | some _, none => true
    | none, some _ => false
    | none, none => lexLE u v
  let R : List Bool × List Bool × List Bool → Bool := fun q =>
    if m q.1.length = 0 then R0 q.1.length q.2.1 q.2.2
    else Rpos q.1.length q.2.1 q.2.2
  let V : List Bool × List Bool × List Bool → Option (List Bool) := fun q =>
    if R q then some (q.2.1.take (m q.1.length + 1)) else none
  -- Computability of `R` in `O((m + 1)^2 * (T + 1) + |x| + |w₁| + |w₂| + 1)`.
  let B : List Bool × List Bool × List Bool → ℕ := fun q =>
    (m q.1.length + 1) ^ 2 * (T q.1.length + 1) + q.1.length + q.2.1.length + q.2.2.length + 1
  have hlenU : ComputableInO (fun l : List Bool => l.length) encBits encUnary
      List.length List.length :=
    ComputableInO.of_bounds ComputableInTimeAndSpace.length_bits 8
      (fun _ => by omega) (fun _ => Nat.zero_le _)
      (fun l => by simp [encUnary_apply]; omega)
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hww := ComputableInO.snd encBits (encPair encBits encBits)
  have hw1 := (ComputableInO.fst encBits encBits).comp hww
  have hw2 := (ComputableInO.snd encBits encBits).comp hww
  have hn := hlenU.comp hx
  have hmb := hm_comp.comp hn
  have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
    refine (ComputableInO.natToUnary.comp hm_comp).mono 4 (fun n => ?_) (fun n => ?_) <;>
      · have := hm_le n; have := length_encNat_le_self (m n); omega
  have hmu := hm_u.comp hn
  have hbase_q : ∀ q : List Bool × List Bool × List Bool,
      q.1.length + m q.1.length ≤ T q.1.length ∧
      T q.1.length + 1 ≤ (m q.1.length + 1) * (T q.1.length + 1) ∧
      (m q.1.length + 1) * (T q.1.length + 1) ≤ (m q.1.length + 1) ^ 2 * (T q.1.length + 1) ∧
      (encNat (m q.1.length)).length ≤ T q.1.length := fun q => by
    have h1 := hm_le q.1.length
    have h2 : T q.1.length + 1 ≤ (m q.1.length + 1) * (T q.1.length + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (m q.1.length + 1) * (T q.1.length + 1) ≤
        (m q.1.length + 1) ^ 2 * (T q.1.length + 1) := by
      have hsq : m q.1.length + 1 ≤ (m q.1.length + 1) ^ 2 := by
        rw [sq]; exact Nat.le_mul_self _
      exact Nat.mul_le_mul_right _ hsq
    have h4 : (encNat (m q.1.length)).length ≤ T q.1.length :=
      (length_encNat_le_self _).trans (by omega)
    exact ⟨h1, h2, h3, h4⟩
  -- `m = 0` branch computability
  have hm0 := (computableInO_eq_linear encNat).comp
    (hmb.prod (ComputableInO.constZero (encIn := encTripleBits) (encMid := encNat) 0))
  have hm0_m := hm0.mono (T' := B) (S' := B) 32 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    have h0 : (encNat 0).length = 0 := rfl
    rcases hbase_q q with ⟨h1, h2, h3, h4⟩; dsimp only [B]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    have h0 : (encNat 0).length = 0 := rfl
    rcases hbase_q q with ⟨h1, h2, h3, h4⟩; dsimp only [B]; omega)
  have hR0_m : ComputableInO (fun q : List Bool × List Bool × List Bool =>
      R0 q.1.length q.2.1 q.2.2) encTripleBits encBool B B := by
    have hnil := ComputableInO.constZero (encIn := encTripleBits) (encMid :=
      encBits) ([] : List Bool)
    have hG0 := hG.comp (hn.prod hnil)
    have hb := ComputableInO.not' ((computableInO_bitsHeadD false).comp hG0)
    have hu0 := (computableInO_bitsHeadD false).comp hw1
    have hv0 := (computableInO_bitsHeadD false).comp hw2
    have heqB : ComputableInO (fun p : Bool × Bool => decide (p.1 = p.2))
        (encPair encBool encBool) encBool (fun _ => 1) (fun _ => 1) :=
      ((ComputableInDegree.of_finite (encIn := encPair encBool encBool) (encMid := encBool)
        fun p => decide (p.1 = p.2)).inO_one).mono 16 (fun p => by
          simp only [length_encPair, encBool_apply, List.length_singleton]; omega) (fun p => by
          simp only [length_encPair, encBool_apply, List.length_singleton]; omega)
    have hneB : ComputableInO (fun p : Bool × Bool => p.1 != p.2)
        (encPair encBool encBool) encBool (fun _ => 1) (fun _ => 1) :=
      ((ComputableInDegree.of_finite (encIn := encPair encBool encBool) (encMid := encBool)
        fun p => p.1 != p.2).inO_one).mono 16 (fun p => by
          simp only [length_encPair, encBool_apply, List.length_singleton]; omega) (fun p => by
          simp only [length_encPair, encBool_apply, List.length_singleton]; omega)
    have hku := heqB.comp (hu0.prod hb)
    have hkv := heqB.comp (hv0.prod hb)
    have hlex := computableInO_lexLE.comp (hw1.prod hw2)
    have hraw := (hneB.comp (hku.prod hkv)).ite hku hlex
    obtain ⟨CG, hCG⟩ := hG.length_le
    refine (hraw.of_enc_eq fun _ => rfl).mono (128 * CG + 256) (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply, List.length_nil]
        rcases hbase_q q with ⟨h1, h2, h3, _⟩
        have hG0l : (G q.1.length []).length ≤ CG * (2 * B q) := by
          have h := hCG (q.1.length, []); simp only [encBits_apply, List.length_nil] at h
          exact h.trans (Nat.mul_le_mul_left CG (by dsimp only [B]; omega))
        have hRhs : (128 * CG + 256) * (B q + 1) =
            64 * (CG * (2 * B q)) + 128 * CG + 256 * B q + 256 := by ring
        rw [hRhs]
        dsimp only [B] at hG0l ⊢
        split_ifs <;> omega
  -- `1 ≤ m` branch computability via `ampDoubleClamped`, `decodeUnrollWit`, `compareHistreeClamped`
  let T' : ℕ → ℕ := fun n => (m n + 1) * (T n + 1)
  have hm_le' : ∀ n, n + m n ≤ T' n := fun n => by
    have h1 := hm_le n
    have h2 : T n + 1 ≤ (m n + 1) * (T n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [T']; omega
  have hm_comp' : ComputableInO m encUnary encNat (fun n => T' n + 1) (fun n => T' n + 1) :=
    hm_comp.mono 2 (fun n => by
      have : T n + 1 ≤ T' n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _); omega)
      (fun n => by
      have : T n + 1 ≤ T' n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _); omega)
  have hF_comp : ComputableInO (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T' p.1 + p.2.length + 1) (fun p => T' p.1 + p.2.length + 1) :=
    (computableInO_ampDoubleClamped hm_le hm_comp hG).mono 2 (fun _ => by dsimp [T']; omega)
      (fun p => by
        have : T p.1 + 1 ≤ T' p.1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        omega)
  have hcmp := computableInO_compareHistreeClamped hm_le' hm_comp' hF_comp
  have hdec := computableInO_decodeUnrollWit hm_le hm_comp hG
  have hd1 := hdec.comp (hn.prod hw1)
  have hd2 := hdec.comp (hn.prod hw2)
  let dummyPair : HistreeWit × ℕ := (⟨[], [], [], []⟩, 0)
  have hopt_bound : ∀ (n : ℕ) (w : List Bool),
      (encOption (encPair encHistreeWit encUnary) (decodeUnrollWit m G n w)).length ≤
        36 * ((m n + 1) * (T n + 1)) + 36 ∧
      (encHistreeWit ((decodeUnrollWit m G n w).getD dummyPair).1).length ≤
        16 * ((m n + 1) * (T n + 1)) + 16 ∧
      ((decodeUnrollWit m G n w).getD dummyPair).2 ≤ m n := fun n w => by
    have hmT := hm_le n
    cases hEq : decodeUnrollWit m G n w with
    | none =>
      simp only [encOption_none, Option.getD_none, dummyPair, length_encHistreeWit, List.length_nil,
        encList_nil]
      exact ⟨by omega, by omega, Nat.zero_le _⟩
    | some val =>
      rcases val with ⟨π, k⟩
      rcases decodeUnrollWit_spec hEq with ⟨hv, hk, _, _⟩
      have hl := length_encHistreeWit_le hv
      have hsq : (m n + 1) * (m n + 1) ≤ (m n + 1) * (T n + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hπ_le : (encHistreeWit π).length ≤ 16 * ((m n + 1) * (T n + 1)) + 16 := by nlinarith
      refine ⟨?_, by simpa using hπ_le, by simpa using hk.le⟩
      simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
        List.length_replicate]
      have hkm : k ≤ (m n + 1) * (T n + 1) :=
        hk.le.trans ((by omega : m n ≤ T n + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      omega
  have hp1_pair := (hd1.optionGetD dummyPair).mono (T' := B) (S' := B) 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho1 := (hopt_bound q.1.length q.2.1).1
    dsimp only [B]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho1 := (hopt_bound q.1.length q.2.1).1
    dsimp only [B]; omega)
  have hp2_pair := (hd2.optionGetD dummyPair).mono (T' := B) (S' := B) 256 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho2 := (hopt_bound q.1.length q.2.2).1
    dsimp only [B]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho2 := (hopt_bound q.1.length q.2.2).1
    dsimp only [B]; omega)
  have hπ1 := (ComputableInO.fst encHistreeWit encUnary).comp hp1_pair
  have hk1 := (ComputableInO.snd encHistreeWit encUnary).comp hp1_pair
  have hπ2 := (ComputableInO.fst encHistreeWit encUnary).comp hp2_pair
  have hk2 := (ComputableInO.snd encHistreeWit encUnary).comp hp2_pair
  have hcmp_q := (hcmp.comp (hn.prod (hπ1.prod hπ2))).mono (T' := B) (S' := B) 512 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩
    rcases hopt_bound q.1.length q.2.1 with ⟨_, hπ1l, hk1l⟩
    rcases hopt_bound q.1.length q.2.2 with ⟨_, hπ2l, hk2l⟩
    have hT'mul : (m q.1.length + 1) * (T' q.1.length + 1) ≤
        2 * ((m q.1.length + 1) ^ 2 * (T q.1.length + 1)) := by
      have hring : (m q.1.length + 1) * ((m q.1.length + 1) * (T q.1.length + 1) + 1) =
          (m q.1.length + 1) ^ 2 * (T q.1.length + 1) + (m q.1.length + 1) := by ring
      have hmle : m q.1.length + 1 ≤ (m q.1.length + 1) ^ 2 * (T q.1.length + 1) := by nlinarith
      dsimp only [T']; omega
    dsimp only [B]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
      List.length_replicate]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩
    rcases hopt_bound q.1.length q.2.1 with ⟨_, hπ1l, hk1l⟩
    rcases hopt_bound q.1.length q.2.2 with ⟨_, hπ2l, hk2l⟩
    dsimp only [T', B]; omega)
  have hcmp_bits := hcmp_q.of_enc_eq
    (g := fun q => encOrdering (compareHistreeClamped m F q.1.length
      ((decodeUnrollWit m G q.1.length q.2.1).getD dummyPair).1
      ((decodeUnrollWit m G q.1.length q.2.2).getD dummyPair).1))
    (encC := encBits) fun _ => rfl
  have hisLt := (computableInO_eqWords_linear.comp
    (hcmp_bits.prod (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBits)
      [false, false]))).mono (T' := B) (S' := B) 32 (fun q => by
    simp only [length_encPair, encBits_apply, length_encOrdering,
      List.length_cons, List.length_nil]
    rcases hbase_q q with ⟨_, _, _, _⟩; dsimp only [B]; omega) (fun q => by
    simp only [length_encOrdering, List.length_cons, List.length_nil]
    rcases hbase_q q with ⟨_, _, _, _⟩; dsimp only [B]; omega)
  have hisGt := (computableInO_eqWords_linear.comp
    (hcmp_bits.prod (ComputableInO.constZero (encIn := encTripleBits) (encMid := encBits)
      [true, false]))).mono (T' := B) (S' := B) 32 (fun q => by
    simp only [length_encPair, encBits_apply, length_encOrdering,
      List.length_cons, List.length_nil]
    rcases hbase_q q with ⟨_, _, _, _⟩; dsimp only [B]; omega) (fun q => by
    simp only [length_encOrdering, List.length_cons, List.length_nil]
    rcases hbase_q q with ⟨_, _, _, _⟩; dsimp only [B]; omega)
  have hk2_lt_k1 := (ComputableInO.not' (computableInO_natLe_linear.comp
    ((ComputableInO.unaryToNat.comp hk1).prod (ComputableInO.unaryToNat.comp hk2)))).mono
    (T' := B) (S' := B) 128 (fun q => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
      rcases hbase_q q with ⟨h1, h2, h3, _⟩
      rcases hopt_bound q.1.length q.2.1 with ⟨_, hπ1l, hk1l⟩
      rcases hopt_bound q.1.length q.2.2 with ⟨_, hπ2l, hk2l⟩
      have := (length_encNat_le_self _).trans hk1l
      have := (length_encNat_le_self _).trans hk2l
      dsimp only [B]; omega) (fun q => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
      rcases hbase_q q with ⟨h1, h2, h3, _⟩
      rcases hopt_bound q.1.length q.2.1 with ⟨_, hπ1l, hk1l⟩
      rcases hopt_bound q.1.length q.2.2 with ⟨_, hπ2l, hk2l⟩
      have := (length_encNat_le_self _).trans hk1l
      have := (length_encNat_le_self _).trans hk2l
      dsimp only [B]; omega)
  have hk1_lt_k2 := (ComputableInO.not' (computableInO_natLe_linear.comp
    ((ComputableInO.unaryToNat.comp hk2).prod (ComputableInO.unaryToNat.comp hk1)))).mono
    (T' := B) (S' := B) 128 (fun q => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
      rcases hbase_q q with ⟨h1, h2, h3, _⟩
      rcases hopt_bound q.1.length q.2.1 with ⟨_, hπ1l, hk1l⟩
      rcases hopt_bound q.1.length q.2.2 with ⟨_, hπ2l, hk2l⟩
      have := (length_encNat_le_self _).trans hk1l
      have := (length_encNat_le_self _).trans hk2l
      dsimp only [B]; omega) (fun q => by
      simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate]
      rcases hbase_q q with ⟨h1, h2, h3, _⟩
      rcases hopt_bound q.1.length q.2.1 with ⟨_, hπ1l, hk1l⟩
      rcases hopt_bound q.1.length q.2.2 with ⟨_, hπ2l, hk2l⟩
      have := (length_encNat_le_self _).trans hk1l
      have := (length_encNat_le_self _).trans hk2l
      dsimp only [B]; omega)
  have hlex_m := (computableInO_lexLE.comp (hw1.prod hw2)).mono (T' := B) (S' := B) 32 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    dsimp only [B]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    dsimp only [B]; omega)
  have hd1_some := hd1.optionIsSome.mono (T' := B) (S' := B) 128 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho1 := (hopt_bound q.1.length q.2.1).1
    dsimp only [B]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho1 := (hopt_bound q.1.length q.2.1).1
    dsimp only [B]; omega)
  have hd2_some := hd2.optionIsSome.mono (T' := B) (S' := B) 128 (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho2 := (hopt_bound q.1.length q.2.2).1
    dsimp only [B]; omega) (fun q => by
    simp only [Function.comp_apply, length_encPair, encBits_apply]
    rcases hbase_q q with ⟨h1, h2, h3, _⟩; have ho2 := (hopt_bound q.1.length q.2.2).1
    dsimp only [B]; omega)
  have htrue := ComputableInO.constZero (encIn := encTripleBits) (encMid := encBool) true
  have hfalse := ComputableInO.constZero (encIn := encTripleBits) (encMid := encBool) false
  have htie_m := (hk2_lt_k1.ite htrue (hk1_lt_k2.ite hfalse hlex_m)).mono (T' := B) (S' := B) 16
    (fun q => by simp only [length_encPair, encBits_apply]; dsimp only [B]; split_ifs <;> omega)
    (fun q => by dsimp only [B]; split_ifs <;> omega)
  have hboth_m := (hisLt.ite htrue (hisGt.ite hfalse htie_m)).mono (T' := B) (S' := B) 16
    (fun q => by simp only [length_encPair, encBits_apply]; dsimp only [B]; split_ifs <;> omega)
    (fun q => by dsimp only [B]; split_ifs <;> omega)
  have hRpos_raw := hd1_some.ite (hd2_some.ite hboth_m htrue) (hd2_some.ite hfalse hlex_m)
  have hRpos_eq : ∀ q : List Bool × List Bool × List Bool,
      Rpos q.1.length q.2.1 q.2.2 =
      (if (decodeUnrollWit m G q.1.length q.2.1).isSome = true then
        if (decodeUnrollWit m G q.1.length q.2.2).isSome = true then
          if decide (encOrdering (compareHistreeClamped m F q.1.length
              ((decodeUnrollWit m G q.1.length q.2.1).getD dummyPair).1
              ((decodeUnrollWit m G q.1.length q.2.2).getD dummyPair).1) = [false, false]) = true
          then true
          else if decide (encOrdering (compareHistreeClamped m F q.1.length
              ((decodeUnrollWit m G q.1.length q.2.1).getD dummyPair).1
              ((decodeUnrollWit m G q.1.length q.2.2).getD dummyPair).1) = [true, false]) = true
          then false
          else if (!decide (((decodeUnrollWit m G q.1.length q.2.1).getD dummyPair).2 ≤
              ((decodeUnrollWit m G q.1.length q.2.2).getD dummyPair).2)) = true then true
          else if (!decide (((decodeUnrollWit m G q.1.length q.2.2).getD dummyPair).2 ≤
              ((decodeUnrollWit m G q.1.length q.2.1).getD dummyPair).2)) = true then false
          else lexLE q.2.1 q.2.2
        else true
      else if (decodeUnrollWit m G q.1.length q.2.2).isSome = true then false
      else lexLE q.2.1 q.2.2) := by
    intro q
    dsimp only [Rpos]
    cases h1 : decodeUnrollWit m G q.1.length q.2.1 with
    | none =>
      cases h2 : decodeUnrollWit m G q.1.length q.2.2 <;>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
    | some v1 =>
      rcases v1 with ⟨π₁, k₁⟩
      cases h2 : decodeUnrollWit m G q.1.length q.2.2 with
      | none =>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte]
      | some v2 =>
        rcases v2 with ⟨π₂, k₂⟩
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
        have hord_Rp : ∀ (o : Ordering) (a b : ℕ) (lex : Bool),
            (match o with
              | .lt => true
              | .gt => false
              | .eq => if b < a then true else if a < b then false else lex) =
            (if decide (encOrdering o = [false, false]) = true then true
              else if decide (encOrdering o = [true, false]) = true then false
              else if (!decide (a ≤ b)) = true then true
              else if (!decide (b ≤ a)) = true then false
              else lex) := fun o a b lex => by
          cases o
          · rfl
          · change (if b < a then true else if a < b then false else lex) =
              if (!decide (a ≤ b)) = true then true
              else if (!decide (b ≤ a)) = true then false else lex
            by_cases hlt1 : b < a
            · simp [hlt1, not_le.mpr hlt1]
            · have hle1 : a ≤ b := not_lt.mp hlt1
              by_cases hlt2 : a < b
              · simp [hlt1, hle1, hlt2, not_le.mpr hlt2]
              · have hle2 : b ≤ a := not_lt.mp hlt2
                simp [hlt1, hle1, hlt2, hle2]
          · rfl
        exact hord_Rp _ k₁ k₂ _
  have hRpos_m := (hRpos_raw.of_enc_eq fun q => congrArg encBool (hRpos_eq q)).mono
    (T' := B) (S' := B) 16
    (fun q => by simp only [length_encPair, encBits_apply]; dsimp only [B]; split_ifs <;> omega)
    (fun q => by dsimp only [B]; split_ifs <;> omega)
  have hR_comp : ComputableInO R encTripleBits encBool B B := by
    refine ((hm0_m.ite hR0_m hRpos_m).of_enc_eq fun q => by
      congr 1; dsimp only [Function.comp_apply, R]; simp only [decide_eq_true_eq]).mono 16
      (fun q => by dsimp only [B]; split_ifs <;> omega)
      (fun q => by dsimp only [B]; split_ifs <;> omega)
  have hV_comp : ComputableInO V encTripleBits (encOption encBits) B B := by
    have htake := computableInO_takeBits.comp (hw1.prod (ComputableInO.unarySucc'.comp hmu))
    have hsome := ComputableInO.some'.comp_linear htake
    have hnone := ComputableInO.constZero (encIn := encTripleBits) (encMid := encOption encBits)
      (none : Option (List Bool))
    refine ((hR_comp.ite hsome hnone).of_enc_eq fun _ => rfl).mono 64
      (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply, encUnary_apply,
          List.length_replicate]
        rcases hbase_q q with ⟨h1, h2, h3, _⟩
        dsimp only [B]
        split_ifs <;> omega
  -- Correctness of `R` on every `n` and every `L ≥ unrollWitLen (m n)`.
  have hR_spec : ∀ n L : ℕ, unrollWitLen (m n) ≤ L →
      IsTotalOrderOnLen L (fun u v => R (List.replicate n true, u, v)) ∧
      ∃ minW : List Bool, minW.length = L ∧
        (∀ u : List Bool, u.length = L → R (List.replicate n true, minW, u) = true) ∧
        AvoidsMap (m n) (m n + 1) (G n) (minW.take (m n + 1)) := by
    intro n L hL
    by_cases hm0n : m n = 0
    · have hL1 : 1 ≤ L := by have := unrollWitLen_pos (m n); omega
      have hReq : ∀ u v, R (List.replicate n true, u, v) = R0 n u v := fun u v => by
        simp [R, hm0n]
      simp only [hReq]
      rcases isTotalOrder_zero_bit (!(G n []).headD false) hL1 with
        ⟨hord, hmin_len, hmin_le, hmin_take⟩
      refine ⟨hord, (!(G n []).headD false) :: List.replicate (L - 1) false, hmin_len, hmin_le, ?_⟩
      rw [hm0n, Nat.zero_add, hmin_take]
      exact avoidsMap_zero_neg_bit (by simpa [hm0n] using hm_len n)
    · have hmp : 1 ≤ m n := Nat.pos_of_ne_zero hm0n
      have hReq : ∀ u v, R (List.replicate n true, u, v) = Rpos n u v := fun u v => by
        simp [R, hm0n]
      simp only [hReq]
      have hFn : ∀ x, x.length = m n → (F n x).length = 2 * m n := fun x hx => by
        dsimp only [F]
        rw [ampDoubleClamped_eq (hm_len n) hx]
        exact length_ampDouble (hm_len n) hx
      have hord : IsTotalOrderOnLen L (Rpos n) := by
        refine ⟨fun u _ => ?_, fun u v _ _ huv hvu => ?_, fun u v w _ _ _ huv hvw => ?_,
          fun u v _ _ => ?_⟩
        · dsimp only [Rpos]
          cases h1 : decodeUnrollWit m G n u with
          | none => simp
          | some val =>
            rcases val with ⟨π, k⟩
            have hv := (decodeUnrollWit_spec h1).1
            dsimp only
            rw [compareHistreeClamped_eq hFn hv hv,
              (compareHistree_eq_eq_iff hv hv).mpr fun _ _ => rfl]
            simp
        · dsimp only [Rpos] at huv hvu
          cases h1 : decodeUnrollWit m G n u with
          | none =>
            cases h2 : decodeUnrollWit m G n v with
            | none => rw [h1, h2] at huv hvu; exact lexLE_antisymm huv hvu
            | some _ => rw [h1, h2] at huv; exact Bool.noConfusion huv
          | some v1 =>
            rcases v1 with ⟨π₁, k₁⟩
            cases h2 : decodeUnrollWit m G n v with
            | none => rw [h1, h2] at hvu; exact Bool.noConfusion hvu
            | some v2 =>
              rcases v2 with ⟨π₂, k₂⟩
              have hv1 := (decodeUnrollWit_spec h1).1
              have hv2 := (decodeUnrollWit_spec h2).1
              rw [h1, h2] at huv hvu; dsimp only at huv hvu
              rw [compareHistreeClamped_eq hFn hv1 hv2] at huv
              rw [compareHistreeClamped_eq hFn hv2 hv1, compareHistree_swap hv1 hv2] at hvu
              cases hc : compareHistree (m n) (F n) π₁ π₂ <;> rw [hc] at huv hvu
              · exact Bool.noConfusion hvu
              · by_cases hlt1 : k₂ < k₁
                · have hlt2 : ¬ (k₁ < k₂) := by omega
                  simp [hlt1, hlt2] at hvu
                · by_cases hlt2 : k₁ < k₂
                  · simp [hlt1, hlt2] at huv
                  · simp only [hlt1, hlt2, ↓reduceIte] at huv hvu
                    exact lexLE_antisymm huv hvu
              · exact Bool.noConfusion huv
        · dsimp only [Rpos] at huv hvw ⊢
          cases h1 : decodeUnrollWit m G n u with
          | none =>
            cases h2 : decodeUnrollWit m G n v with
            | none =>
              cases h3 : decodeUnrollWit m G n w with
              | none =>
                rw [h1, h2] at huv; rw [h2, h3] at hvw; exact lexLE_trans huv hvw
              | some _ => rw [h2, h3] at hvw; exact Bool.noConfusion hvw
            | some _ => rw [h1, h2] at huv; exact Bool.noConfusion huv
          | some v1 =>
            rcases v1 with ⟨π₁, k₁⟩
            cases h3 : decodeUnrollWit m G n w with
            | none => rfl
            | some v3 =>
              rcases v3 with ⟨π₃, k₃⟩
              cases h2 : decodeUnrollWit m G n v with
              | none => rw [h2, h3] at hvw; exact Bool.noConfusion hvw
              | some v2 =>
                rcases v2 with ⟨π₂, k₂⟩
                have hv1 := (decodeUnrollWit_spec h1).1
                have hv2 := (decodeUnrollWit_spec h2).1
                have hv3 := (decodeUnrollWit_spec h3).1
                rw [h1, h2] at huv; rw [h2, h3] at hvw; dsimp only at huv hvw ⊢
                rw [compareHistreeClamped_eq hFn hv1 hv2] at huv
                rw [compareHistreeClamped_eq hFn hv2 hv3] at hvw
                rw [compareHistreeClamped_eq hFn hv1 hv3]
                have htr := compareHistree_trans_lt_eq_aa (m := m n) (F := F n) hv1 hv2 hv3
                cases h12 : compareHistree (m n) (F n) π₁ π₂ <;> rw [h12] at huv
                · cases h23 : compareHistree (m n) (F n) π₂ π₃ <;> rw [h23] at hvw
                  · rw [htr.1 h12 h23]
                  · rw [htr.2.1 h12 h23]
                  · exact Bool.noConfusion hvw
                · cases h23 : compareHistree (m n) (F n) π₂ π₃ <;> rw [h23] at hvw
                  · rw [htr.2.2.1 h12 h23]
                  · rw [htr.2.2.2 h12 h23]
                    have hk12 : k₂ ≤ k₁ := by
                      by_contra hlt; have : k₁ < k₂ := by omega
                      have : ¬ (k₂ < k₁) := by omega
                      simp_all
                    have hk23 : k₃ ≤ k₂ := by
                      by_contra hlt; have : k₂ < k₃ := by omega
                      have : ¬ (k₃ < k₂) := by omega
                      simp_all
                    by_cases hlt13 : k₃ < k₁
                    · simp [hlt13]
                    · have heq1 : k₁ = k₂ := by omega
                      have heq2 : k₂ = k₃ := by omega
                      subst heq1; subst heq2
                      simp only [lt_self_iff_false, ↓reduceIte] at huv hvw ⊢
                      exact lexLE_trans huv hvw
                  · exact Bool.noConfusion hvw
                · exact Bool.noConfusion huv
        · dsimp only [Rpos]
          cases h1 : decodeUnrollWit m G n u with
          | none =>
            cases h2 : decodeUnrollWit m G n v with
            | none => exact lexLE_total u v
            | some _ => exact Or.inr rfl
          | some v1 =>
            rcases v1 with ⟨π₁, k₁⟩
            cases h2 : decodeUnrollWit m G n v with
            | none => exact Or.inl rfl
            | some v2 =>
              rcases v2 with ⟨π₂, k₂⟩
              have hv1 := (decodeUnrollWit_spec h1).1
              have hv2 := (decodeUnrollWit_spec h2).1
              dsimp only
              rw [compareHistreeClamped_eq hFn hv1 hv2, compareHistreeClamped_eq hFn hv2 hv1,
                compareHistree_swap hv1 hv2]
              cases compareHistree (m n) (F n) π₁ π₂
              · exact Or.inl rfl
              · by_cases hlt1 : k₂ < k₁
                · exact Or.inl (by simp [hlt1])
                · by_cases hlt2 : k₁ < k₂
                  · exact Or.inr (by simp [hlt2])
                  · simp only [hlt1, hlt2, ↓reduceIte]; exact lexLE_total u v
              · exact Or.inr rfl
      -- Construct global minimum `minW` of `Rpos n` on `{0, 1}^L`.
      set πStar := canonWit (m n) (F n)
      have hc_val : πStar.Valid (m n) := canonWit_valid hmp hFn
      have hc_avF : AvoidsMap (m n) (2 * m n) (F n) (πStar.leftChild ++ πStar.rightChild) :=
        canonWit_avoids hmp hFn
      have hc_avAmp : AvoidsMap (m n) (2 * m n) (ampDouble (m n) (G n))
          (πStar.leftChild ++ πStar.rightChild) := by
        refine ⟨hc_avF.1, fun x hx hEq => hc_avF.2 x hx ?_⟩
        dsimp only [F]; rw [ampDoubleClamped_eq (hm_len n) hx, hEq]
      let getK : (Fin L → Bool) → ℕ := fun f =>
        match decodeUnrollWit m G n (List.ofFn f) with
        | some (_, k) => k
        | none => 0
      classical
      let S : Finset (Fin L → Bool) :=
        Finset.univ.filter fun f =>
          ∃ π k, decodeUnrollWit m G n (List.ofFn f) = some (π, k) ∧
            compareHistree (m n) (F n) π πStar = .eq
      have hSne : S.Nonempty := by
        let z0 := πStar.leftChild ++ [πStar.rightChild.headD false]
        have hz0 : z0.length = m n + 1 := by simp [z0, hc_val.2.2.2.1]
        have hok0 : checkUnrollChain m G n πStar.leftChild πStar.rightChild z0
            (List.replicate 0 true) [] = true := by
          rw [List.replicate_zero, checkUnrollChain_nil hc_val.2.2.2.1 hc_val.2.2.2.2]
          exact decide_eq_true rfl
        set w0 := encodeUnrollWit z0 πStar [] L
        have hnil_lt : ([] : List (List Bool)).length < m n := by simp; omega
        have hw0_len : w0.length = L :=
          (encodeUnrollWit_length_and_take hz0 hc_val hnil_lt (fun _ h => nomatch h) hL).1
        have hw0_dec : decodeUnrollWit m G n w0 = some (πStar, 0) :=
          decodeUnrollWit_encodeUnrollWit hz0 hc_val hnil_lt (fun _ h => nomatch h) hok0 hL
        let f0 : Fin L → Bool := fun i => w0[i.val]'(by omega)
        have hf0_eq : List.ofFn f0 = w0 :=
          List.ext_getElem (by simp [hw0_len]) fun i _ _ => by simp [f0]
        exact ⟨f0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, πStar, 0,
          by rw [hf0_eq]; exact hw0_dec,
          (compareHistree_eq_eq_iff hc_val hc_val).mpr fun _ _ => rfl⟩⟩
      obtain ⟨fMax, hfMax, hmax_k⟩ := Finset.exists_max_image S getK hSne
      set kMax := getK fMax
      let Smax : Finset (Fin L → Bool) := S.filter fun f => getK f = kMax
      have hSmax_ne : Smax.Nonempty := ⟨fMax, Finset.mem_filter.mpr ⟨hfMax, rfl⟩⟩
      obtain ⟨fMin, hfMin, hmin_msb⟩ :=
        Finset.exists_min_image Smax (fun f => msbNat (List.ofFn f)) hSmax_ne
      set minW := List.ofFn fMin
      have hfMin_S : fMin ∈ S := (Finset.mem_filter.mp hfMin).1
      have hfMin_k : getK fMin = kMax := (Finset.mem_filter.mp hfMin).2
      obtain ⟨πMin, kMin, hπMin_dec, hπMin_eq⟩ := (Finset.mem_filter.mp hfMin_S).2
      have hkMin_eq : kMin = kMax := by
        have : getK fMin = kMin := by dsimp only [getK]; rw [hπMin_dec]
        omega
      subst hkMin_eq
      rcases decodeUnrollWit_spec hπMin_dec with
        ⟨hπMin_val, hkMax_lt, _, chainMin, hchainMin_len, hchainMin_ok⟩
      have hπMin_ch := (compareHistree_canonWit_ne_gt hmp hFn hπMin_val).2
        (by rw [hπMin_eq]; decide)
      -- Avoidance of `minW.take (m n + 1)` by maximality of `kMax`.
      have hav : AvoidsMap (m n) (m n + 1) (G n) (minW.take (m n + 1)) := by
        rw [hπMin_ch.1, hπMin_ch.2] at hchainMin_ok
        refine avoids_of_max_unrollChain (chain := chainMin) hc_val.2.2.2.1 hc_val.2.2.2.2 hc_avAmp
          (by omega) (by rwa [hchainMin_len]) fun z' chain' hclen' hok' => ?_
        rcases checkUnrollChain_lengths hc_val.2.2.2.1 hclen' hok' with ⟨hz', hcel'⟩
        set w' := encodeUnrollWit z' πStar chain' L
        have hw'_len : w'.length = L :=
          (encodeUnrollWit_length_and_take hz' hc_val hclen' hcel' hL).1
        have hw'_dec : decodeUnrollWit m G n w' = some (πStar, chain'.length) :=
          decodeUnrollWit_encodeUnrollWit hz' hc_val hclen' hcel' hok' hL
        let f' : Fin L → Bool := fun i => w'[i.val]'(by omega)
        have hf'_eq : List.ofFn f' = w' :=
          List.ext_getElem (by simp [hw'_len]) fun i _ _ => by simp [f']
        have hf'_mem : f' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, πStar, chain'.length,
          by rw [hf'_eq]; exact hw'_dec,
          (compareHistree_eq_eq_iff hc_val hc_val).mpr fun _ _ => rfl⟩
        have hle := hmax_k f' hf'_mem
        have hget' : getK f' = chain'.length := by
          dsimp only [getK]; rw [hf'_eq, hw'_dec]
        omega
      -- Global minimality of `minW` under `Rpos n` on `{0, 1}^L`.
      refine ⟨hord, minW, by simp [minW], fun u hu => ?_, hav⟩
      dsimp only [Rpos]; rw [hπMin_dec]
      cases hu_dec : decodeUnrollWit m G n u with
      | none => rfl
      | some vu =>
        rcases vu with ⟨πu, ku⟩
        have hvu := (decodeUnrollWit_spec hu_dec).1
        dsimp only
        rw [compareHistreeClamped_eq hFn hπMin_val hvu]
        have htr := compareHistree_trans_lt_eq_aa (m := m n) (F := F n) hπMin_val hc_val hvu
        have hne_gt := (compareHistree_canonWit_ne_gt hmp hFn hvu).1
        cases hc_u : compareHistree (m n) (F n) πStar πu with
        | lt => rw [htr.2.2.1 hπMin_eq hc_u]
        | gt => exact absurd hc_u hne_gt
        | eq =>
          rw [htr.2.2.2 hπMin_eq hc_u]
          let fu : Fin L → Bool := fun i => u[i.val]'(by omega)
          have hfu_eq : List.ofFn fu = u :=
            List.ext_getElem (by simp [hu]) fun i _ _ => by simp [fu]
          have hfu_S : fu ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, πu, ku,
            by rw [hfu_eq]; exact hu_dec,
            by rw [compareHistree_swap hc_val hvu, hc_u]; rfl⟩
          have hgetu : getK fu = ku := by dsimp only [getK]; rw [hfu_eq, hu_dec]
          have hku_le : ku ≤ kMax := by have := hmax_k fu hfu_S; omega
          by_cases hlt : ku < kMax
          · simp [hlt]
          · have hkeq : ku = kMax := by omega
            have hfu_max : fu ∈ Smax := Finset.mem_filter.mpr ⟨hfu_S, by omega⟩
            have hle_msb : msbNat minW ≤ msbNat u := by
              simpa [minW, hfu_eq] using hmin_msb fu hfu_max
            simp [hkeq, lexLE_of_msbNat_le (by simp [minW, hu]) hle_msb]
  refine ⟨R, V, fun n => ?_, hR_comp, hV_comp, hR_spec, fun n => ?_⟩
  · have hmT := hm_le n
    have h1 := unrollWitLen_le_mul_sq (m n)
    nlinarith
  · rcases hR_spec n (unrollWitLen (m n)) le_rfl with
      ⟨hord, minW, hmin_len, hmin_le, hav⟩
    refine ⟨minW.take (m n + 1), hav, ?_⟩
    have hV_eq : ∀ w₁ w₂, V (List.replicate n true, w₁, w₂) =
        if R (List.replicate n true, w₁, w₂) then some (w₁.take (m n + 1)) else none :=
          fun _ _ => by
      dsimp only [V]; rw [List.length_replicate]
    rcases isSingleValuedFS2P_of_totalOrder (k := m n + 1) hord hmin_len hmin_le with
      ⟨⟨y₁, hy₁, hY⟩, ⟨y₂, hy₂, hZ⟩⟩
    exact ⟨⟨y₁, hy₁, fun w₂ hw₂ => by rw [hV_eq]; exact hY w₂ hw₂⟩,
      ⟨y₂, hy₂, fun w₁ hw₁ => by rw [hV_eq]; exact hZ w₁ hw₁⟩⟩

/-- **Unconditional `O((m + 1)^2 * (T + 1))` single-valued `FS₂P` Range Avoidance algorithm for
arbitrary uniform expanding generators (`m → m + 1`)**, proved under standard Lean axioms. -/
theorem avoid_singleValued_fs2p_of_computableInO
    {m T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hm_len : ∀ n (x : List Bool), x.length = m n → (G n x).length = m n + 1)
    (hm_le : ∀ n, n + m n ≤ T n)
    (hm_comp : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1))
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ∃ (ℓ : ℕ → ℕ) (cℓ : ℕ) (V : List Bool × List Bool × List Bool → Option (List Bool)),
      (∀ n, ℓ n ≤ cℓ * ((m n + 1) * (T n + 1)) + cℓ) ∧
      ComputableInO V encTripleBits (encOption encBits)
        (fun q => (m q.1.length + 1) ^ 2 * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1)
        (fun q => (m q.1.length + 1) ^ 2 * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1) ∧
      ∀ n, ∃ y : List Bool,
        AvoidsMap (m n) (m n + 1) (G n) y ∧
        IsSingleValuedFS2P (ℓ n) V (List.replicate n true) y := by
  obtain ⟨_, V, hℓ, _, hV, _, hfs2p⟩ :=
    avoid_order_and_fs2p_of_computableInO hm_len hm_le hm_comp hG
  exact ⟨fun n => unrollWitLen (m n), 28, V, hℓ, hV, hfs2p⟩

/-! ### Unconditional polynomial-time reduction from circuit Range Avoidance to `FL₂P` -/

/-- **Unconditional polynomial-time reduction from circuit Range Avoidance to linear-ordering
minimization (`FL₂P`)**, proved under standard Lean axioms.

For any polynomial-time uniform family of expanding De Morgan circuits
`C n : {0, 1}^{m n} → {0, 1}^{m n + 1}` with polynomially bounded, polynomial-time computable
input length `m n`, there exist a polynomial `p`, a polynomial-time binary predicate `R`, and a
canonical family of range-avoiding outputs `f n : Fin (m n + 1) → Bool` such that for every `n`,
`m n + 1 ≤ p.eval n`, `R (1^n, ·, ·)` defines a total order on `{0, 1}^{p.eval n}`, and its
minimum element has `List.ofFn (f n)` as its leading `(m n + 1)`-bit prefix. -/
theorem avoid_fl2p_of_polyTime_circuits
    {m : ℕ → ℕ} (C : ∀ n, Circuit Boolean.signature (m n) (m n + 1))
    (hm_poly : PolynomiallyBounded m)
    (hm_comp : ComputableInPolyTime m encUnary encNat)
    (hC_poly : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool × List Bool → Bool)
      (f : ∀ n, Fin (m n + 1) → Bool),
      (∀ n, m n + 1 ≤ p.eval n) ∧
      ComputableInPolyTime R encTripleBits encBool ∧
      ∀ n, Avoids (C n) (f n) ∧
        IsTotalOrderOnLen (p.eval n) (fun u v => R (List.replicate n true, u, v)) ∧
        ∃ minW : List Bool, minW.length = p.eval n ∧
          (∀ u : List Bool, u.length = p.eval n →
            R (List.replicate n true, minW, u) = true) ∧
          minW.take (m n + 1) = List.ofFn (f n) := by
  -- 1. Extract polynomial time/space bounds for `m` and circuit evaluation `evalCircuitOutputs`.
  obtain ⟨cm, dm, hmp⟩ := polynomiallyBounded_iff_le.mp hm_poly
  obtain ⟨tm, sm, htm_p, hsm_p, htm_run⟩ := hm_comp
  obtain ⟨ctm, dtm, htm_le⟩ := polynomiallyBounded_iff_le.mp htm_p
  obtain ⟨csm, dsm, hsm_le⟩ := polynomiallyBounded_iff_le.mp hsm_p
  have heval_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
      (encPair encUnary encBits) encBits :=
    Cslib.Complexity.computableInPolyTime_evalCircuitOutputs
      (hC_poly.comp (ComputableInPolyTime.fst encUnary encBits))
      (ComputableInPolyTime.snd encUnary encBits)
  obtain ⟨te, se, hte_p, hse_p, hte_run⟩ := heval_poly
  obtain ⟨cte, dte, hte_le⟩ := polynomiallyBounded_iff_le.mp hte_p
  obtain ⟨cse, dse, hse_le⟩ := polynomiallyBounded_iff_le.mp hse_p
  -- 2. Define a single polynomial `T n` dominating `n + m n`, `tm n`, `sm n`, and clamped
  -- evaluation.
  let cIn : ℕ := cm + 4
  let dIn : ℕ := max dm 1
  let dT : ℕ := max (max dtm dsm) (max (dIn * max dte dse) dIn)
  let cT : ℕ := (cm + ctm + csm + 2) + (cte + cse + 1) * (cIn + 1) ^ max dte dse
  let T : ℕ → ℕ := fun n => cT * (n + 1) ^ dT
  have hm_pow : ∀ n, m n ≤ cm * (n + 1) ^ dIn := fun n =>
    (hmp n).trans (Nat.mul_le_mul_left cm (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
  have hcl_enc : ∀ n (x : List Bool),
      (encPair encUnary encBits (n, x.take (m n))).length + 1 ≤ cIn * (n + 1) ^ dIn := fun n x => by
    simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate]
    have ht : (x.take (m n)).length ≤ m n := List.length_take_le _ _
    have hm1 := hm_pow n
    have hn1 : n + 1 ≤ (n + 1) ^ dIn :=
      Nat.le_self_pow (by dsimp [dIn]; omega) (n + 1)
    have h1 : 1 ≤ (n + 1) ^ dIn := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [cIn]; nlinarith
  have hm_le : ∀ n, n + m n ≤ T n := fun n => by
    have h1 := hm_pow n
    have h2 : (n + 1) ^ dIn ≤ (n + 1) ^ dT :=
      Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_right _ _).trans (le_max_right _ _))
    have h3 : n + 1 ≤ (n + 1) ^ dIn := Nat.le_self_pow (by dsimp [dIn]; omega) (n + 1)
    have hc : cm + 1 ≤ cT := by dsimp only [cT]; omega
    calc n + m n ≤ (n + 1) ^ dIn + cm * (n + 1) ^ dIn := by omega
      _ = (cm + 1) * (n + 1) ^ dIn := by ring
      _ ≤ cT * (n + 1) ^ dT := Nat.mul_le_mul hc h2
  have hm_compO : ComputableInO m encUnary encNat (fun n => T n + 1) (fun n => T n + 1) := by
    refine ComputableInO.of_bounds htm_run 2 (fun n => ?_) (fun n => ?_) (fun n => ?_)
    · have h1 := htm_le n
      simp only [encUnary_apply, List.length_replicate]
      have h2 : (n + 1) ^ dtm ≤ (n + 1) ^ dT :=
        Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_left _ _).trans (le_max_left _ _))
      have hc : ctm ≤ cT := by dsimp only [cT]; omega
      exact h1.trans ((Nat.mul_le_mul hc h2).trans (by dsimp only [T]; omega))
    · have h1 := hsm_le n
      simp only [encUnary_apply, List.length_replicate]
      have h2 : (n + 1) ^ dsm ≤ (n + 1) ^ dT :=
        Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_right _ _).trans (le_max_left _ _))
      have hc : csm ≤ cT := by dsimp only [cT]; omega
      exact h1.trans ((Nat.mul_le_mul hc h2).trans (by dsimp only [T]; omega))
    · have h1 := htm_run.length_le n
      simp only [encUnary_apply, List.length_replicate] at h1
      have h2 : (n + 1) ^ dtm ≤ (n + 1) ^ dT :=
        Nat.pow_le_pow_right (Nat.succ_pos n) ((le_max_left _ _).trans (le_max_left _ _))
      have hc : ctm ≤ cT := by dsimp only [cT]; omega
      exact h1.trans ((htm_le n).trans ((Nat.mul_le_mul hc h2).trans (by dsimp only [T]; omega)))
  -- 3. Define clamped generator `G n x := evalCircuitOutputs (C n).code (x.take (m n))` in `O(T n +
  -- |x| + 1)`.
  let G : ℕ → List Bool → List Bool := fun n x =>
    Cslib.Complexity.evalCircuitOutputs (C n).code (x.take (m n))
  have hm_len : ∀ n (x : List Bool), x.length = m n → (G n x).length = m n + 1 := fun n x hx => by
    dsimp only [G]
    rw [List.take_of_length_le hx.le]
    let xf : Fin (m n) → Bool := fun i => x[i.val]'(by omega)
    have hof : List.ofFn xf = x := List.ext_getElem (by simp [hx]) fun i _ _ => by simp [xf]
    rw [← hof, Cslib.Complexity.evalCircuitOutputs_code, List.length_ofFn]
  have hevalO : ComputableInO
      (fun p : ℕ × List Bool => Cslib.Complexity.evalCircuitOutputs (C p.1).code p.2)
      (encPair encUnary encBits) encBits
      (fun p => (cte + cse + 1) * ((encPair encUnary encBits p).length + 1) ^ max dte dse)
      (fun p => (cte + cse + 1) * ((encPair encUnary encBits p).length + 1) ^ max dte dse) := by
    refine ComputableInO.of_bounds hte_run 2 (fun p => ?_) (fun p => ?_) (fun p => ?_)
    · have h1 := hte_le (encPair encUnary encBits p).length
      have h2 : ((encPair encUnary encBits p).length + 1) ^ dte ≤
          ((encPair encUnary encBits p).length + 1) ^ max dte dse :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have h3 := Nat.mul_le_mul (by omega : cte ≤ cte + cse + 1) h2
      exact h1.trans (h3.trans (by omega))
    · have h1 := hse_le (encPair encUnary encBits p).length
      have h2 : ((encPair encUnary encBits p).length + 1) ^ dse ≤
          ((encPair encUnary encBits p).length + 1) ^ max dte dse :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      have h3 := Nat.mul_le_mul (by omega : cse ≤ cte + cse + 1) h2
      exact h1.trans (h3.trans (by omega))
    · have h1 := (hte_run.length_le p).trans (hte_le (encPair encUnary encBits p).length)
      have h2 : ((encPair encUnary encBits p).length + 1) ^ dte ≤
          ((encPair encUnary encBits p).length + 1) ^ max dte dse :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have h3 := Nat.mul_le_mul (by omega : cte ≤ cte + cse + 1) h2
      exact h1.trans (h3.trans (by omega))
  have hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1) := by
    have hm_u : ComputableInO m encUnary encUnary (fun n => T n + 1) (fun n => T n + 1) := by
      refine (ComputableInO.natToUnary.comp hm_compO).mono 4 (fun n => ?_) (fun n => ?_) <;>
        · have := hm_le n; have := length_encNat_le_self (m n); omega
    have hn := ComputableInO.fst encUnary encBits
    have hx := ComputableInO.snd encUnary encBits
    have hcl := hn.prod (computableInO_takeBits.comp (hx.prod (hm_u.comp hn)))
    refine ((hevalO.comp hcl).of_enc_eq fun _ => rfl).mono 64 (fun p => ?_) (fun p => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encUnary_apply, encBits_apply,
          List.length_replicate]
        have hm1 := hm_le p.1
        have hcl1 := hcl_enc p.1 p.2
        simp only [length_encPair, encUnary_apply, encBits_apply, List.length_replicate] at hcl1
        have hpow_le : (cte + cse + 1) *
            (2 * p.1 + 1 + (p.2.take (m p.1)).length + 1) ^ max dte dse ≤ T p.1 := by
          have h1 : (2 * p.1 + 1 + (p.2.take (m p.1)).length + 1) ^ max dte dse ≤
              (cIn * (p.1 + 1) ^ dIn) ^ max dte dse := Nat.pow_le_pow_left hcl1 _
          rw [mul_pow, ← pow_mul] at h1
          have h2 : cIn ^ max dte dse ≤ (cIn + 1) ^ max dte dse :=
            Nat.pow_le_pow_left (Nat.le_succ _) _
          have h3 : (p.1 + 1) ^ (dIn * max dte dse) ≤ (p.1 + 1) ^ dT :=
            Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left _ _).trans (le_max_right _ _))
          have h4 := Nat.mul_le_mul h2 h3
          have h5 := Nat.mul_le_mul_left (cte + cse + 1) (h1.trans h4)
          rw [← mul_assoc] at h5
          have h6 : (cte + cse + 1) * (cIn + 1) ^ max dte dse ≤ cT := by dsimp only [cT]; omega
          exact h5.trans (Nat.mul_le_mul_right _ h6)
        have ht_le : (p.2.take (m p.1)).length ≤ p.2.length := List.length_take_le' _ _
        omega
  -- 4. Apply the unified `m → m + 1` total-order theorem and lift `R` to `ComputableInPolyTime`.
  obtain ⟨R, _, _, hR_comp, _, hR_spec, _⟩ :=
    avoid_order_and_fs2p_of_computableInO hm_len hm_le hm_compO hG
  have hpoly_unroll : PolyBounded id (fun n => unrollWitLen (m n)) := by
    refine PolyBounded.of_forall_le (4 * cm ^ 2 + 12 * cm + 12) (2 * dm) fun n => ?_
    have h1 := hmp n
    have hsq : (m n) ^ 2 ≤ cm ^ 2 * (n + 1) ^ (2 * dm) := by
      calc (m n) ^ 2 ≤ (cm * (n + 1) ^ dm) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = cm ^ 2 * (n + 1) ^ (2 * dm) := by rw [mul_pow, ← pow_mul, mul_comm dm 2]
    have hlin : m n ≤ cm * (n + 1) ^ (2 * dm) :=
      h1.trans (Nat.mul_le_mul_left cm (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
    have h1p : 1 ≤ (n + 1) ^ (2 * dm) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have huw := unrollWitLen_le_quad (m n)
    dsimp only [id_eq]
    nlinarith
  obtain ⟨p, hp⟩ := hpoly_unroll.exists_polynomial
  have hR_poly : ComputableInPolyTime R encTripleBits encBool := by
    have hB_pb : PolyBounded (fun q : List Bool × List Bool × List Bool => (encTripleBits q).length)
        (fun q => (m q.1.length + 1) ^ 2 * (T q.1.length + 1) +
          q.1.length + q.2.1.length + q.2.2.length + 1) := by
      refine PolyBounded.of_forall_le ((cm + 1) ^ 2 * (cT + 1) + 4) (2 * dm + dT + 1) fun q => ?_
      have hlen : q.1.length + q.2.1.length + q.2.2.length ≤ (encTripleBits q).length := by
        change _ ≤ (encPair encBits (encPair encBits encBits) q).length
        simp only [length_encPair, encBits_apply]; omega
      set N := (encTripleBits q).length
      have hq1 : q.1.length + 1 ≤ N + 1 := by omega
      have hmq : m q.1.length + 1 ≤ (cm + 1) * (N + 1) ^ dm := by
        have h1 := hmp q.1.length
        have h2 : (q.1.length + 1) ^ dm ≤ (N + 1) ^ dm := Nat.pow_le_pow_left hq1 dm
        have h3 : 1 ≤ (N + 1) ^ dm := Nat.one_le_pow _ _ (Nat.succ_pos N)
        nlinarith
      have hmq2 : (m q.1.length + 1) ^ 2 ≤ (cm + 1) ^ 2 * (N + 1) ^ (2 * dm) := by
        calc (m q.1.length + 1) ^ 2 ≤ ((cm + 1) * (N + 1) ^ dm) ^ 2 := Nat.pow_le_pow_left hmq 2
          _ = (cm + 1) ^ 2 * (N + 1) ^ (2 * dm) := by rw [mul_pow, ← pow_mul, mul_comm dm 2]
      have hTq : T q.1.length + 1 ≤ (cT + 1) * (N + 1) ^ dT := by
        have h2 : (q.1.length + 1) ^ dT ≤ (N + 1) ^ dT := Nat.pow_le_pow_left hq1 dT
        have h3 : 1 ≤ (N + 1) ^ dT := Nat.one_le_pow _ _ (Nat.succ_pos N)
        dsimp only [T]; nlinarith
      have hprod : (m q.1.length + 1) ^ 2 * (T q.1.length + 1) ≤
          (cm + 1) ^ 2 * (cT + 1) * (N + 1) ^ (2 * dm + dT + 1) := by
        have h1 := Nat.mul_le_mul hmq2 hTq
        have hpow : (N + 1) ^ (2 * dm) * (N + 1) ^ dT ≤ (N + 1) ^ (2 * dm + dT + 1) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos N) (by omega)
        calc (m q.1.length + 1) ^ 2 * (T q.1.length + 1)
            ≤ ((cm + 1) ^ 2 * (N + 1) ^ (2 * dm)) * ((cT + 1) * (N + 1) ^ dT) := h1
          _ = (cm + 1) ^ 2 * (cT + 1) * ((N + 1) ^ (2 * dm) * (N + 1) ^ dT) := by ring
          _ ≤ (cm + 1) ^ 2 * (cT + 1) * (N + 1) ^ (2 * dm + dT + 1) :=
              Nat.mul_le_mul_left _ hpow
      have hN1 : N + 1 ≤ (N + 1) ^ (2 * dm + dT + 1) :=
        Nat.le_self_pow (by omega) (N + 1)
      nlinarith
    exact hR_comp.computableInPolyTime hB_pb hB_pb
  -- 5. Extract canonical avoiding `f n` from `minW n` at length `p.eval n ≥ unrollWitLen (m n)`.
  have hmin_exists : ∀ n, ∃ minW : List Bool,
      minW.length = p.eval n ∧
      (∀ u : List Bool, u.length = p.eval n → R (List.replicate n true, minW, u) = true) ∧
      AvoidsMap (m n) (m n + 1) (G n) (minW.take (m n + 1)) := fun n =>
    (hR_spec n (p.eval n) (hp n)).2
  choose minW hminW_len hminW_le hminW_av using hmin_exists
  let f : ∀ n, Fin (m n + 1) → Bool := fun n i => (minW n).getD i.val false
  refine ⟨p, R, f, fun n => ?_, hR_poly, fun n => ?_⟩
  · have h1 := hp n; have h2 := add_one_le_unrollWitLen (m n); dsimp only [id_eq] at h1; omega
  · have htake_eq : (minW n).take (m n + 1) = List.ofFn (f n) := by
      have hlen_t : ((minW n).take (m n + 1)).length = m n + 1 := (hminW_av n).1
      refine List.ext_getElem (by simp [hlen_t]) fun i hi1 hi2 => ?_
      rw [List.getElem_ofFn]
      have hlt : i < (minW n).length := by
        have h1 := hp n; have h2 := add_one_le_unrollWitLen (m n)
        dsimp only [id_eq] at h1; rw [hminW_len n]; omega
      simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hav : Avoids (C n) (f n) := by
      intro x hx
      apply (hminW_av n).2 (List.ofFn x) (by simp)
      dsimp only [G]
      rw [List.take_of_length_le (by simp), Cslib.Complexity.evalCircuitOutputs_code, hx, htake_eq]
    exact ⟨hav, (hR_spec n (p.eval n) (hp n)).1, minW n, hminW_len n, hminW_le n, htake_eq⟩

/-! ### Base cases (`m = 0`) and sharpness of expansion -/

/-- **Base case `m = 0` of `avoid_singleValued_fs2p_of_computableInO`** proved under standard Lean
axioms: negating the sole output bit of `G n []` directly yields a `0`-witness single-valued `FS₂P`
verifier. -/
theorem avoid_singleValued_fs2p_zero
    {T : ℕ → ℕ} {G : ℕ → List Bool → List Bool}
    (hm_len : ∀ n (x : List Bool), x.length = 0 → (G n x).length = 1)
    (hG : ComputableInO (fun p : ℕ × List Bool => G p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => T p.1 + p.2.length + 1) (fun p => T p.1 + p.2.length + 1)) :
    ∃ (ℓ : ℕ → ℕ) (cℓ : ℕ) (V : List Bool × List Bool × List Bool → Option (List Bool)),
      (∀ n, ℓ n ≤ cℓ * (T n + 1) + cℓ) ∧
      ComputableInO V encTripleBits (encOption encBits)
        (fun q => (T q.1.length + 1) + q.1.length + q.2.1.length + q.2.2.length + 1)
        (fun q => (T q.1.length + 1) + q.1.length + q.2.1.length + q.2.2.length + 1) ∧
      ∀ n, ∃ y : List Bool,
        AvoidsMap 0 1 (G n) y ∧
        IsSingleValuedFS2P (ℓ n) V (List.replicate n true) y := by
  let V : List Bool × List Bool × List Bool → Option (List Bool) :=
    fun q => some [!(G q.1.length []).headD false]
  have hlenU : ComputableInO (fun l : List Bool => l.length) encBits encUnary
      List.length List.length :=
    ComputableInO.of_bounds ComputableInTimeAndSpace.length_bits 8
      (fun _ => by omega) (fun _ => Nat.zero_le _)
      (fun l => by simp [encUnary_apply]; omega)
  have hx := ComputableInO.fst encBits (encPair encBits encBits)
  have hn := hlenU.comp hx
  have hnil := ComputableInO.constZero (encIn := encTripleBits) (encMid := encBits) ([] : List Bool)
  have hG0 := hG.comp (hn.prod hnil)
  have hhd := (ComputableInO.headD' (enc := encBool) false).comp_linear
    (ComputableInDegree.bitsToList.inO_one.comp_linear hG0)
  have hbit := ComputableInO.not' hhd
  have hsingleton : ComputableInO (fun b : Bool => [b]) encBool encBits
      (fun b => (encBool b).length) (fun b => (encBool b).length) :=
    (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBits) fun b => [b]).inO_one
  have hV_raw := ComputableInO.some'.comp_linear (hsingleton.comp_linear hbit)
  have hV : ComputableInO V encTripleBits (encOption encBits)
      (fun q => (T q.1.length + 1) + q.1.length + q.2.1.length + q.2.2.length + 1)
      (fun q => (T q.1.length + 1) + q.1.length + q.2.1.length + q.2.2.length + 1) := by
    refine hV_raw.mono 16 (fun q => ?_) (fun q => ?_) <;>
      · simp only [Function.comp_apply, length_encPair, encBits_apply, List.length_nil]
        omega
  refine ⟨fun _ => 0, 0, V, fun _ => Nat.zero_le _, hV, fun n => ?_⟩
  exact ⟨[!(G n []).headD false], avoidsMap_zero_neg_bit (hm_len n),
    ⟨[], rfl, fun _ _ => by simp [V]⟩, ⟨[], rfl, fun _ _ => Or.inl (by simp [V])⟩⟩

/-- **Base case `m = 0` of `avoid_fl2p_of_polyTime_circuits`** proved under standard Lean axioms:
every `0`-input, `1`-output polynomial-time circuit family admits a polynomial-time total order on
`{0, 1}^1` whose unique minimum is the sole range-avoiding bit. -/
theorem avoid_fl2p_zero (C : ℕ → Circuit Boolean.signature 0 1)
    (hC_poly : ComputableInPolyTime (fun n => (C n).code) encUnary Boolean.encCode) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool × List Bool → Bool)
      (f : ℕ → Fin 1 → Bool),
      (∀ n, 1 ≤ p.eval n) ∧
      ComputableInPolyTime R encTripleBits encBool ∧
      ∀ n, Avoids (C n) (f n) ∧
        IsTotalOrderOnLen (p.eval n) (fun u v => R (List.replicate n true, u, v)) ∧
        ∃ minW : List Bool, minW.length = p.eval n ∧
          (∀ u : List Bool, u.length = p.eval n →
            R (List.replicate n true, minW, u) = true) ∧
          minW.take 1 = List.ofFn (f n) :=
  avoid_fl2p_of_polyTime_circuits C (PolynomiallyBounded.const 0)
    (ComputableInPolyTime.const 0) hC_poly

/-- **Sharpness of expansion**: when `k = m`, the identity generator `G n x = x` admits no
range-avoiding string, so no single-valued `FS₂P` verifier can solve non-expanding range
avoidance. -/
theorem not_avoid_singleValued_fs2p_id (m : ℕ → ℕ) :
    ¬ ∃ (ℓ : ℕ → ℕ) (V : List Bool × List Bool × List Bool → Option (List Bool)),
      ∀ n, ∃ y : List Bool,
        AvoidsMap (m n) (m n) (fun x => x) y ∧
        IsSingleValuedFS2P (ℓ n) V (List.replicate n true) y := by
  rintro ⟨_, _, h⟩
  obtain ⟨y, ⟨hy_len, hy_av⟩, _⟩ := h 0
  exact hy_av y hy_len rfl

end

end CslibFrontier.Complexity
