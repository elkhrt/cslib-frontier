module

public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.List.TFAE
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public-Coin Unbounded-Error Communication Complexity

This module defines public-coin unbounded-error two-party communication complexity for Boolean
functions (`pubUppComplexity`) and establishes two structural characterizations:

1. **Universal upper bound**: for every Boolean function `f : X → Y → Bool` with finite `X`,
   `pubUppComplexity f ≤ 2`.
2. **Characterization of 1-bit complexity**: for every Boolean function `f : X → Y → Bool` on
   finite domains `X, Y`, the following four properties are equivalent:
   - `pubUppComplexity f ≤ 1`;
   - there exist `r ∈ [0, 1]`, `p : X → [0, 1]`, `q : Y → [0, 1]` such that
     `|r * p x + (1 - r) * q y - f(x, y)| < 1 / 2` for all `x, y`;
   - the rows and columns of `f` can be permuted so that every row and every column is
     monotonically nondecreasing (`false` before `true`);
   - `f` contains no `2 × 2` identity submatrix.

## Main definitions

* `CslibFrontier.Computability.Communication.pubAcceptProb`: acceptance probability of a
  public-coin Boolean protocol.
* `CslibFrontier.Computability.Communication.PubSolvesUnbounded`: unbounded-error correctness
  (`> 1/2` on `true`, `< 1/2` on `false`).
* `CslibFrontier.Computability.Communication.pubUppComplexity`: least depth of a public-coin
  unbounded-error protocol.

## Main results

* `CslibFrontier.Computability.Communication.pubUppComplexity_le_two`: `pubUppComplexity f ≤ 2`.
* `CslibFrontier.Computability.Communication.pubUppComplexity_le_one_tfae`: 4-way equivalence
  characterizing `pubUppComplexity f ≤ 1`.
-/

public section

namespace CslibFrontier.Computability.Communication

open Cslib Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

variable {X Y : Type*}

/-- Probability that a public-coin Boolean protocol `μ` outputs `true` on input `(x, y)`. -/
@[expose] noncomputable def pubAcceptProb (μ : PublicCoin X Y Bool) (x : X) (y : Y) : ℝ :=
  (μ.toOuterMeasure {P | P.run x y = true}).toReal

theorem pubAcceptProb_nonneg (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    0 ≤ pubAcceptProb μ x y :=
  ENNReal.toReal_nonneg

theorem pubAcceptProb_le_one (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    pubAcceptProb μ x y ≤ 1 :=
  PMF.toOuterMeasure_toReal_le_one μ _

private theorem pubAcceptProb_eq_map_true (μ : PublicCoin X Y Bool) (x : X) (y : Y) :
    pubAcceptProb μ x y = ((μ.map fun P => P.run x y) true).toReal := by
  classical
  rw [pubAcceptProb, PMF.toOuterMeasure_apply, PMF.map_apply]
  congr 1
  refine tsum_congr fun P => ?_
  by_cases hP : P.run x y = true <;> simp [Set.indicator, hP]

private theorem pubAcceptProb_map_eq_sum {ι : Type*} [Fintype ι] (d : PMF ι)
    (g : ι → Protocol X Y Bool) (x : X) (y : Y) :
    pubAcceptProb (d.map g) x y =
      ∑ i : ι, if (g i).run x y = true then (d i).toReal else 0 := by
  classical
  rw [pubAcceptProb, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]

/-- A public-coin protocol `μ` solves `f` with unbounded error when it accepts `1`-inputs with
probability strictly greater than `1 / 2` and `0`-inputs with probability strictly less than
`1 / 2`. -/
@[expose] def PubSolvesUnbounded (μ : PublicCoin X Y Bool) (f : X → Y → Bool) : Prop :=
  ∀ x y, if f x y = true then 1 / 2 < pubAcceptProb μ x y else pubAcceptProb μ x y < 1 / 2

/-- Public-coin unbounded-error communication complexity of a Boolean function `f`. -/
noncomputable def pubUppComplexity (f : X → Y → Bool) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoin X Y Bool // PubSolvesUnbounded μ f}, μ.1.depth

/-- Upper-bound introduction rule for `pubUppComplexity`. -/
theorem pubUppComplexity_le_depth {μ : PublicCoin X Y Bool} {f : X → Y → Bool}
    (h : PubSolvesUnbounded μ f) : pubUppComplexity f ≤ μ.depth :=
  ENat.iInf_subtype_le h

/-- `pubUppComplexity f ≤ k` iff some public-coin unbounded-error protocol has depth `≤ k`. -/
theorem pubUppComplexity_le_iff {f : X → Y → Bool} {k : ℕ} :
    pubUppComplexity f ≤ k ↔
      ∃ μ : PublicCoin X Y Bool, PubSolvesUnbounded μ f ∧ μ.depth ≤ k :=
  ENat.iInf_subtype_le_natCast_iff

/-- Every Boolean function `f : X → Y → Bool` on finite `X` has public-coin unbounded-error
communication complexity at most `2`. -/
theorem pubUppComplexity_le_two [Finite X] (f : X → Y → Bool) :
    pubUppComplexity f ≤ 2 := by
  classical
  have := Fintype.ofFinite X
  by_cases hX : Nonempty X
  · have : Nonempty X := hX
    let proto : X × Bool → Protocol X Y Bool := fun xb =>
      Protocol.alice (fun x => decide (x = xb.1))
        (Protocol.output xb.2)
        (Protocol.bob (fun y => f xb.1 y) (Protocol.output false) (Protocol.output true))
    let μ : PublicCoin X Y Bool := (PMF.uniformOfFintype (X × Bool)).map proto
    have hdepth : μ.depth ≤ (2 : ℕ) :=
      PMF.maxCost_map_le_of_le Protocol.depth proto _ fun xb _ => by simp [proto]
    have hcard_pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have hsolves : PubSolvesUnbounded μ f := by
      intro x y
      have hprob : pubAcceptProb μ x y =
          (1 / 2 : ℝ) + (if f x y = true then 1 else -1) / (2 * (Fintype.card X : ℝ)) := by
        rw [pubAcceptProb_map_eq_sum, Fintype.sum_prod_type]
        have hunif (x' : X) (b : Bool) :
            ((PMF.uniformOfFintype (X × Bool)) (x', b)).toReal =
              1 / (2 * (Fintype.card X : ℝ)) := by
          simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
            Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul,
            ENNReal.toReal_natCast, ENNReal.toReal_ofNat, one_div]
          ring
        have hterm (x' : X) :
            ∑ b : Bool, (if (proto (x', b)).run x y = true then
              ((PMF.uniformOfFintype (X × Bool)) (x', b)).toReal else 0) =
              if x = x' then
                (if f x y = true then 2 / (2 * (Fintype.card X : ℝ)) else 0)
              else 1 / (2 * (Fintype.card X : ℝ)) := by
          rw [Fintype.sum_bool]
          by_cases hxx' : x = x'
          · subst hxx'
            cases hf : f x y
            · simp [proto, hf]
            · simp only [proto, Protocol.run_alice, decide_true, Bool.cond_true, Protocol.run_bob,
                hf, Protocol.run_output, ↓reduceIte, hunif]
              ring
          · simp only [proto, Protocol.run_alice, hxx', decide_false, Bool.cond_false,
              Protocol.run_output, ↓reduceIte, Bool.false_eq_true, add_zero, hunif]
        simp_rw [hterm]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
        have herase : ∑ x' ∈ Finset.univ.erase x,
            (if x = x' then
              (if f x y = true then 2 / (2 * (Fintype.card X : ℝ)) else 0)
            else 1 / (2 * (Fintype.card X : ℝ))) =
            ((Fintype.card X : ℝ) - 1) / (2 * (Fintype.card X : ℝ)) := by
          have hcongr : ∀ x' ∈ Finset.univ.erase x,
              (if x = x' then
                (if f x y = true then 2 / (2 * (Fintype.card X : ℝ)) else 0)
              else 1 / (2 * (Fintype.card X : ℝ))) = 1 / (2 * (Fintype.card X : ℝ)) :=
            fun x' hx' => by simp [(Finset.mem_erase.mp hx').1.symm]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
            Nat.cast_sub (Fintype.card_pos (α := X)), Nat.cast_one]
          ring
        rw [herase]
        cases hf : f x y <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          field_simp [hcard_pos.ne'] <;> ring
      rw [hprob]
      have hpos : (0 : ℝ) < 1 / (2 * (Fintype.card X : ℝ)) := by positivity
      cases hf : f x y <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        [linarith [show (-1 : ℝ) / (2 * (Fintype.card X : ℝ)) = -(1 / (2 * (Fintype.card X : ℝ)))
          by ring]; linarith]
    exact (pubUppComplexity_le_depth hsolves).trans hdepth
  · have hempty : IsEmpty X := not_nonempty_iff.mp hX
    have hsolves : PubSolvesUnbounded (PMF.pure (Protocol.output false)) f :=
      fun x => hempty.elim x
    exact (pubUppComplexity_le_depth hsolves).trans (by simp)

private def isAliceProto : Protocol X Y Bool → Bool
  | .bob _ _ _ => false
  | _ => true

private theorem run_eq_of_isAliceProto {p : Protocol X Y Bool} (hp : p.depth ≤ 1)
    (hA : isAliceProto p = true) (x : X) (y₁ y₂ : Y) :
    p.run x y₁ = p.run x y₂ := by
  cases p with
  | output z => rfl
  | alice send p₀ p₁ =>
    simp only [Protocol.depth_alice] at hp
    have h0 : p₀.depth = 0 := by omega
    have h1 : p₁.depth = 0 := by omega
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ => simp [Protocol.run_alice]
      | alice _ _ _ => simp at h1
      | bob _ _ _ => simp at h1
    | alice _ _ _ => simp at h0
    | bob _ _ _ => simp at h0
  | bob _ _ _ => simp [isAliceProto] at hA

private theorem run_eq_of_isBobProto {p : Protocol X Y Bool} (hp : p.depth ≤ 1)
    (hB : isAliceProto p = false) (x₁ x₂ : X) (y : Y) :
    p.run x₁ y = p.run x₂ y := by
  cases p with
  | output _ => simp [isAliceProto] at hB
  | alice _ _ _ => simp [isAliceProto] at hB
  | bob send p₀ p₁ =>
    simp only [Protocol.depth_bob] at hp
    have h0 : p₀.depth = 0 := by omega
    have h1 : p₁.depth = 0 := by omega
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ => simp [Protocol.run_bob]
      | alice _ _ _ => simp at h1
      | bob _ _ _ => simp at h1
    | alice _ _ _ => simp at h0
    | bob _ _ _ => simp at h0

private theorem exists_alice_pub_eq [Finite X] (p : X → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) :
    ∃ μ : PublicCoin X Y Bool, μ.depth ≤ (1 : ℕ) ∧ ∀ x y, pubAcceptProb μ x y = p x := by
  classical
  have := Fintype.ofFinite X
  set m := Fintype.card X
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hEmpty : IsEmpty X := Fintype.card_eq_zero_iff.mp hm0
    exact ⟨PMF.pure (Protocol.output false), by simp, fun x => hEmpty.elim x⟩
  · let e0 : Fin m ≃ X := (Fintype.equivFin X).symm
    let σ : Equiv.Perm (Fin m) := Tuple.sort (p ∘ e0)
    let e : Fin m ≃ X := σ.trans e0
    have hmono : Monotone (fun i : Fin m => p (e i)) := fun i j hij =>
      Tuple.monotone_sort (p ∘ e0) hij
    let t : Fin (m + 2) → ℝ := fun k =>
      if h0 : k.val = 0 then 0
      else if hm : k.val ≤ m then p (e ⟨k.val - 1, by omega⟩)
      else 1
    have ht_mono : ∀ j : Fin (m + 1), t j.castSucc ≤ t j.succ := by
      intro j
      dsimp only [t]
      by_cases hj0 : j.val = 0
      · have hj1 : 0 + 1 ≤ m := by omega
        simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, hj1]
        exact hp0 _
      · by_cases hjm : j.val < m
        · have hj1 : j.val + 1 ≤ m := by omega
          have hjl : j.val ≤ m := by omega
          simp only [Fin.val_castSucc, hj0, ↓reduceDIte, hjl, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hj1]
          exact hmono (Fin.le_def.mpr (by dsimp; omega))
        · have hjeq : j.val = m := by omega
          have hj1 : ¬j.val + 1 ≤ m := by omega
          have hjl : j.val ≤ m := by omega
          simp only [Fin.val_castSucc, hj0, ↓reduceDIte, hjl, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hj1]
          exact hp1 _
    let w : Fin (m + 1) → ℝ := fun j => t j.succ - t j.castSucc
    have hw_nn (j : Fin (m + 1)) : 0 ≤ w j := sub_nonneg.mpr (ht_mono j)
    have htele (k : ℕ) (hk : k ≤ m + 1) :
        ∑ j : Fin (m + 1) with j.val < k, w j = t ⟨k, by omega⟩ := by
      induction k with
      | zero => simp [t]
      | succ k ih =>
        have hset : (Finset.univ.filter fun j : Fin (m + 1) => j.val < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin (m + 1) => j.val < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hset, Finset.sum_insert (by simp), ih (by omega)]
        dsimp only [w]
        have h1 : (⟨k, by omega⟩ : Fin (m + 1)).castSucc = ⟨k, by omega⟩ := rfl
        have h2 : (⟨k, by omega⟩ : Fin (m + 1)).succ = ⟨k + 1, by omega⟩ := rfl
        rw [h1, h2]
        ring
    have hw_sum : ∑ j : Fin (m + 1), w j = 1 := by
      have h := htele (m + 1) le_rfl
      have hfilt : (Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact j.isLt
      rw [hfilt] at h
      rw [h]
      dsimp only [t]
      have hgt : ¬m + 1 ≤ m := by omega
      simp [hgt]
    let D : PMF (Fin (m + 1)) := PMF.ofFintype (fun j => ENNReal.ofReal (w j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw_nn j, hw_sum, ENNReal.ofReal_one])
    let prot : Fin (m + 1) → Protocol X Y Bool := fun j =>
      Protocol.alice (fun x => decide (j.val ≤ (e.symm x).val))
        (Protocol.output false) (Protocol.output true)
    refine ⟨D.map prot, PMF.maxCost_map_le_of_le Protocol.depth prot D fun j _ => by simp [prot],
      fun x y => ?_⟩
    rw [pubAcceptProb_map_eq_sum]
    set i := e.symm x
    have hsum_eq : ∑ j : Fin (m + 1),
        (if (prot j).run x y = true then (D j).toReal else 0) =
        ∑ j : Fin (m + 1) with j.val < i.val + 1, w j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hD : (D j).toReal = w j := by
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn j)]
      have hrun : (prot j).run x y = true ↔ j.val < i.val + 1 := by
        simp only [prot, Protocol.run_alice, Protocol.run_output, i]
        by_cases hle : j.val ≤ (e.symm x).val
        · simp [hle]
        · simp [hle]
      by_cases hlt : j.val < i.val + 1
      · simp [hrun.mpr hlt, hlt, hD]
      · simp [mt hrun.mp hlt, hlt]
    rw [hsum_eq, htele (i.val + 1) (by omega)]
    dsimp only [t]
    have hne : i.val + 1 ≠ 0 := by omega
    have hle : i.val + 1 ≤ m := by omega
    simp only [hne, ↓reduceDIte, hle, Nat.add_sub_cancel, Fin.eta, i, Equiv.apply_symm_apply]

private theorem exists_bob_pub_eq [Finite Y] (q : Y → ℝ) (hq0 : ∀ y, 0 ≤ q y)
    (hq1 : ∀ y, q y ≤ 1) :
    ∃ μ : PublicCoin X Y Bool, μ.depth ≤ (1 : ℕ) ∧ ∀ x y, pubAcceptProb μ x y = q y := by
  classical
  have := Fintype.ofFinite Y
  set m := Fintype.card Y
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hEmpty : IsEmpty Y := Fintype.card_eq_zero_iff.mp hm0
    exact ⟨PMF.pure (Protocol.output false), by simp, fun _ y => hEmpty.elim y⟩
  · let e0 : Fin m ≃ Y := (Fintype.equivFin Y).symm
    let σ : Equiv.Perm (Fin m) := Tuple.sort (q ∘ e0)
    let e : Fin m ≃ Y := σ.trans e0
    have hmono : Monotone (fun i : Fin m => q (e i)) := fun i j hij =>
      Tuple.monotone_sort (q ∘ e0) hij
    let t : Fin (m + 2) → ℝ := fun k =>
      if h0 : k.val = 0 then 0
      else if hm : k.val ≤ m then q (e ⟨k.val - 1, by omega⟩)
      else 1
    have ht_mono : ∀ j : Fin (m + 1), t j.castSucc ≤ t j.succ := by
      intro j
      dsimp only [t]
      by_cases hj0 : j.val = 0
      · have hj1 : 0 + 1 ≤ m := by omega
        simp only [Fin.val_castSucc, hj0, ↓reduceDIte, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, hj1]
        exact hq0 _
      · by_cases hjm : j.val < m
        · have hj1 : j.val + 1 ≤ m := by omega
          have hjl : j.val ≤ m := by omega
          simp only [Fin.val_castSucc, hj0, ↓reduceDIte, hjl, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hj1]
          exact hmono (Fin.le_def.mpr (by dsimp; omega))
        · have hjeq : j.val = m := by omega
          have hj1 : ¬j.val + 1 ≤ m := by omega
          have hjl : j.val ≤ m := by omega
          simp only [Fin.val_castSucc, hj0, ↓reduceDIte, hjl, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, hj1]
          exact hq1 _
    let w : Fin (m + 1) → ℝ := fun j => t j.succ - t j.castSucc
    have hw_nn (j : Fin (m + 1)) : 0 ≤ w j := sub_nonneg.mpr (ht_mono j)
    have htele (k : ℕ) (hk : k ≤ m + 1) :
        ∑ j : Fin (m + 1) with j.val < k, w j = t ⟨k, by omega⟩ := by
      induction k with
      | zero => simp [t]
      | succ k ih =>
        have hset : (Finset.univ.filter fun j : Fin (m + 1) => j.val < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin (m + 1) => j.val < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        rw [hset, Finset.sum_insert (by simp), ih (by omega)]
        dsimp only [w]
        have h1 : (⟨k, by omega⟩ : Fin (m + 1)).castSucc = ⟨k, by omega⟩ := rfl
        have h2 : (⟨k, by omega⟩ : Fin (m + 1)).succ = ⟨k + 1, by omega⟩ := rfl
        rw [h1, h2]
        ring
    have hw_sum : ∑ j : Fin (m + 1), w j = 1 := by
      have h := htele (m + 1) le_rfl
      have hfilt : (Finset.univ.filter fun j : Fin (m + 1) => j.val < m + 1) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact j.isLt
      rw [hfilt] at h
      rw [h]
      dsimp only [t]
      have hgt : ¬m + 1 ≤ m := by omega
      simp [hgt]
    let D : PMF (Fin (m + 1)) := PMF.ofFintype (fun j => ENNReal.ofReal (w j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hw_nn j, hw_sum, ENNReal.ofReal_one])
    let prot : Fin (m + 1) → Protocol X Y Bool := fun j =>
      Protocol.bob (fun y => decide (j.val ≤ (e.symm y).val))
        (Protocol.output false) (Protocol.output true)
    refine ⟨D.map prot, PMF.maxCost_map_le_of_le Protocol.depth prot D fun j _ => by simp [prot],
      fun x y => ?_⟩
    rw [pubAcceptProb_map_eq_sum]
    set i := e.symm y
    have hsum_eq : ∑ j : Fin (m + 1),
        (if (prot j).run x y = true then (D j).toReal else 0) =
        ∑ j : Fin (m + 1) with j.val < i.val + 1, w j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hD : (D j).toReal = w j := by
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn j)]
      have hrun : (prot j).run x y = true ↔ j.val < i.val + 1 := by
        simp only [prot, Protocol.run_bob, Protocol.run_output, i]
        by_cases hle : j.val ≤ (e.symm y).val
        · simp [hle]
        · simp [hle]
      by_cases hlt : j.val < i.val + 1
      · simp [hrun.mpr hlt, hlt, hD]
      · simp [mt hrun.mp hlt, hlt]
    rw [hsum_eq, htele (i.val + 1) (by omega)]
    dsimp only [t]
    have hne : i.val + 1 ≠ 0 := by omega
    have hle : i.val + 1 ≤ m := by omega
    simp only [hne, ↓reduceDIte, hle, Nat.add_sub_cancel, Fin.eta, i, Equiv.apply_symm_apply]

/-- Four-way equivalence characterizing when a Boolean function on finite domains has public-coin
unbounded-error communication complexity at most `1`. -/
theorem pubUppComplexity_le_one_tfae [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    [pubUppComplexity f ≤ 1,
     ∃ (r : ℝ) (p : X → ℝ) (q : Y → ℝ),
       0 ≤ r ∧ r ≤ 1 ∧ (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ 1) ∧
       ∀ x y, |r * p x + (1 - r) * q y - (if f x y = true then (1 : ℝ) else 0)| < 1 / 2,
     ∃ (σ : X ≃ Fin (Fintype.card X)) (τ : Y ≃ Fin (Fintype.card Y)),
       (∀ x y₁ y₂, τ y₁ ≤ τ y₂ → f x y₁ = true → f x y₂ = true) ∧
       (∀ x₁ x₂ y, σ x₁ ≤ σ x₂ → f x₁ y = true → f x₂ y = true),
     ¬∃ (x x' : X) (y y' : Y),
       f x y = true ∧ f x' y' = true ∧ f x y' = false ∧ f x' y = false].TFAE := by
  classical
  have h12 : pubUppComplexity f ≤ 1 →
      ∃ (r : ℝ) (p : X → ℝ) (q : Y → ℝ),
        0 ≤ r ∧ r ≤ 1 ∧ (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ 1) ∧
        ∀ x y, |r * p x + (1 - r) * q y - (if f x y = true then (1 : ℝ) else 0)| < 1 / 2 := by
    intro hle
    by_cases hXY : Nonempty X ∧ Nonempty Y
    · obtain ⟨⟨x₀⟩, ⟨y₀⟩⟩ := hXY
      obtain ⟨μ, hμ, hd⟩ := pubUppComplexity_le_iff.mp hle
      set r : ℝ := (μ.toOuterMeasure {P | isAliceProto P = true}).toReal with hrdef
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
      have hr1 : r ≤ 1 := PMF.toOuterMeasure_toReal_le_one μ _
      have h1mr : 1 - r = (μ.toOuterMeasure {P | isAliceProto P = false}).toReal := by
        have hcomp := PMF.toOuterMeasure_toReal_add_compl μ
          {P : Protocol X Y Bool | isAliceProto P = true}
        have heq : {P : Protocol X Y Bool | isAliceProto P = true}ᶜ =
            {P | isAliceProto P = false} := by ext P; cases isAliceProto P <;> simp
        rw [heq] at hcomp
        linarith
      let aMass (x : X) : ℝ :=
        (μ.toOuterMeasure {P | isAliceProto P = true ∧ P.run x y₀ = true}).toReal
      let bMass (y : Y) : ℝ :=
        (μ.toOuterMeasure {P | isAliceProto P = false ∧ P.run x₀ y = true}).toReal
      have ha_le (x : X) : aMass x ≤ r :=
        ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono fun _ h => h.1)
      have hb_le (y : Y) : bMass y ≤ 1 - r := by
        rw [h1mr]
        exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (μ.toOuterMeasure.mono fun _ h => h.1)
      have hsplit (x : X) (y : Y) : pubAcceptProb μ x y = aMass x + bMass y := by
        have htsum_set (S : Set (Protocol X Y Bool)) :
            (μ.toOuterMeasure S).toReal =
              ∑' P : Protocol X Y Bool, if P ∈ S then (μ P).toReal else 0 := by
          rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun P => by
            by_cases hP : P ∈ S
            · simp [Set.indicator_of_mem, hP, PMF.apply_ne_top]
            · simp [Set.indicator_of_notMem, hP]]
          refine tsum_congr fun P => ?_
          by_cases hP : P ∈ S
          · simp [Set.indicator_of_mem, hP]
          · simp [Set.indicator_of_notMem, hP]
        have hsumm (S : Set (Protocol X Y Bool)) :
            Summable fun P : Protocol X Y Bool => if P ∈ S then (μ P).toReal else 0 :=
          Summable.of_nonneg_of_le
            (fun P => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (fun P => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
            (PMF.summable_toReal μ)
        dsimp only [aMass, bMass]
        rw [pubAcceptProb, htsum_set, htsum_set, htsum_set, ← (hsumm _).tsum_add (hsumm _)]
        refine tsum_congr fun P => ?_
        by_cases hsupp : P ∈ μ.support
        · have hPd : P.depth ≤ 1 := Nat.cast_le.mp ((PublicCoin.depth_le_depth hsupp).trans hd)
          cases hA : isAliceProto P
          · have hrun : P.run x y = P.run x₀ y := run_eq_of_isBobProto hPd hA x x₀ y
            by_cases hr : P.run x₀ y = true <;> simp [hA, hrun, hr]
          · have hrun : P.run x y = P.run x y₀ := run_eq_of_isAliceProto hPd hA x y y₀
            by_cases hr : P.run x y₀ = true <;> simp [hA, hrun, hr]
        · have h0 : (μ P).toReal = 0 := by
            rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, ENNReal.toReal_zero]
          simp [h0]
      let p : X → ℝ := fun x => if r = 0 then 0 else aMass x / r
      let q : Y → ℝ := fun y => if 1 - r = 0 then 0 else bMass y / (1 - r)
      refine ⟨r, p, q, hr0, hr1, fun x => ?_, fun y => ?_, fun x y => ?_⟩
      · dsimp only [p]
        split_ifs with hr0'
        · exact ⟨le_rfl, zero_le_one⟩
        · have hr_pos : 0 < r := hr0.lt_of_ne' hr0'
          exact ⟨div_nonneg ENNReal.toReal_nonneg hr_pos.le, (div_le_one hr_pos).mpr (ha_le x)⟩
      · dsimp only [q]
        split_ifs with h1r0
        · exact ⟨le_rfl, zero_le_one⟩
        · have h1r_pos : 0 < 1 - r := (sub_nonneg.mpr hr1).lt_of_ne' h1r0
          exact ⟨div_nonneg ENNReal.toReal_nonneg h1r_pos.le, (div_le_one h1r_pos).mpr (hb_le y)⟩
      · have hcomb : r * p x + (1 - r) * q y = pubAcceptProb μ x y := by
          rw [hsplit x y]
          have h1 : r * p x = aMass x := by
            dsimp only [p]
            split_ifs with hr0'
            · have ha0 : aMass x = 0 :=
                le_antisymm ((ha_le x).trans_eq hr0') ENNReal.toReal_nonneg
              simp [hr0', ha0]
            · exact mul_div_cancel₀ _ hr0'
          have h2 : (1 - r) * q y = bMass y := by
            dsimp only [q]
            split_ifs with h1r0
            · have hb0 : bMass y = 0 :=
                le_antisymm ((hb_le y).trans_eq h1r0) ENNReal.toReal_nonneg
              simp [h1r0, hb0]
            · exact mul_div_cancel₀ _ h1r0
          rw [h1, h2]
        rw [hcomb]
        have hπ := hμ x y
        have h0 := pubAcceptProb_nonneg μ x y
        have h1 := pubAcceptProb_le_one μ x y
        cases hf : f x y
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, sub_zero] at hπ ⊢
          rw [abs_of_nonneg h0]; exact hπ
        · simp only [hf, ↓reduceIte] at hπ ⊢
          rw [abs_of_nonpos (by linarith)]; linarith
    · refine ⟨1 / 2, fun _ => 0, fun _ => 0, by norm_num, by norm_num,
        fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩, fun x y => ?_⟩
      exact absurd ⟨⟨x⟩, ⟨y⟩⟩ hXY
  have h24 : (∃ (r : ℝ) (p : X → ℝ) (q : Y → ℝ),
        0 ≤ r ∧ r ≤ 1 ∧ (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ 1) ∧
        ∀ x y, |r * p x + (1 - r) * q y - (if f x y = true then (1 : ℝ) else 0)| < 1 / 2) →
      ¬∃ (x x' : X) (y y' : Y),
        f x y = true ∧ f x' y' = true ∧ f x y' = false ∧ f x' y = false := by
    rintro ⟨r, p, q, _, _, _, _, hgap⟩ ⟨x, x', y, y', h11, h22, h12, h21⟩
    have e11 := hgap x y; simp only [h11, ↓reduceIte] at e11
    have e22 := hgap x' y'; simp only [h22, ↓reduceIte] at e22
    have e12 := hgap x y'; simp only [h12, Bool.false_eq_true, ↓reduceIte, sub_zero] at e12
    have e21 := hgap x' y; simp only [h21, Bool.false_eq_true, ↓reduceIte, sub_zero] at e21
    rw [abs_lt] at e11 e22 e12 e21
    linarith
  have h43 : (¬∃ (x x' : X) (y y' : Y),
        f x y = true ∧ f x' y' = true ∧ f x y' = false ∧ f x' y = false) →
      ∃ (σ : X ≃ Fin (Fintype.card X)) (τ : Y ≃ Fin (Fintype.card Y)),
        (∀ x y₁ y₂, τ y₁ ≤ τ y₂ → f x y₁ = true → f x y₂ = true) ∧
        (∀ x₁ x₂ y, σ x₁ ≤ σ x₂ → f x₁ y = true → f x₂ y = true) := by
    intro hno
    let rowSet (x : X) : Finset Y := Finset.univ.filter fun y => f x y = true
    let colSet (y : Y) : Finset X := Finset.univ.filter fun x => f x y = true
    have hrow_sub : ∀ x₁ x₂ : X, (rowSet x₁).card ≤ (rowSet x₂).card →
        rowSet x₁ ⊆ rowSet x₂ := by
      intro x₁ x₂ hle y₁ hy₁
      by_contra hy₁_not
      have hsub_ne : ¬rowSet x₂ ⊆ rowSet x₁ := by
        intro hsub
        have hlt : (rowSet x₂).card < (rowSet x₁).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq => hy₁_not (heq ▸ hy₁)⟩)
        omega
      rw [Finset.not_subset] at hsub_ne
      obtain ⟨y₂, hy₂_in, hy₂_not⟩ := hsub_ne
      simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₁_not hy₂_in hy₂_not
      exact hno ⟨x₁, x₂, y₁, y₂, hy₁, hy₂_in,
        Bool.eq_false_iff.mpr hy₂_not, Bool.eq_false_iff.mpr hy₁_not⟩
    have hcol_sub : ∀ y₁ y₂ : Y, (colSet y₁).card ≤ (colSet y₂).card →
        colSet y₁ ⊆ colSet y₂ := by
      intro y₁ y₂ hle x₁ hx₁
      by_contra hx₁_not
      have hsub_ne : ¬colSet y₂ ⊆ colSet y₁ := by
        intro hsub
        have hlt : (colSet y₂).card < (colSet y₁).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub, fun heq => hx₁_not (heq ▸ hx₁)⟩)
        omega
      rw [Finset.not_subset] at hsub_ne
      obtain ⟨x₂, hx₂_in, hx₂_not⟩ := hsub_ne
      simp only [colSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₁_not hx₂_in hx₂_not
      exact hno ⟨x₁, x₂, y₁, y₂, hx₁, hx₂_in,
        Bool.eq_false_iff.mpr hx₁_not, Bool.eq_false_iff.mpr hx₂_not⟩
    let eX0 : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    let eY0 : Fin (Fintype.card Y) ≃ Y := (Fintype.equivFin Y).symm
    let pX : Equiv.Perm (Fin (Fintype.card X)) := Tuple.sort fun i => (rowSet (eX0 i)).card
    let pY : Equiv.Perm (Fin (Fintype.card Y)) := Tuple.sort fun j => (colSet (eY0 j)).card
    let σ : X ≃ Fin (Fintype.card X) := (pX.trans eX0).symm
    let τ : Y ≃ Fin (Fintype.card Y) := (pY.trans eY0).symm
    refine ⟨σ, τ, ?_, ?_⟩
    · intro x y₁ y₂ hle hf1
      have hcard : (colSet y₁).card ≤ (colSet y₂).card := by
        have hm := Tuple.monotone_sort (fun j => (colSet (eY0 j)).card) hle
        simpa [τ, pY] using hm
      have hx_in : x ∈ colSet y₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf1⟩
      exact (Finset.mem_filter.mp (hcol_sub y₁ y₂ hcard hx_in)).2
    · intro x₁ x₂ y hle hf1
      have hcard : (rowSet x₁).card ≤ (rowSet x₂).card := by
        have hm := Tuple.monotone_sort (fun i => (rowSet (eX0 i)).card) hle
        simpa [σ, pX] using hm
      have hy_in : y ∈ rowSet x₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hf1⟩
      exact (Finset.mem_filter.mp (hrow_sub x₁ x₂ hcard hy_in)).2
  have h32 : (∃ (σ : X ≃ Fin (Fintype.card X)) (τ : Y ≃ Fin (Fintype.card Y)),
        (∀ x y₁ y₂, τ y₁ ≤ τ y₂ → f x y₁ = true → f x y₂ = true) ∧
        (∀ x₁ x₂ y, σ x₁ ≤ σ x₂ → f x₁ y = true → f x₂ y = true)) →
      ∃ (r : ℝ) (p : X → ℝ) (q : Y → ℝ),
        0 ≤ r ∧ r ≤ 1 ∧ (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ 1) ∧
        ∀ x y, |r * p x + (1 - r) * q y - (if f x y = true then (1 : ℝ) else 0)| < 1 / 2 := by
    rintro ⟨_, τ, hrow_mono, _⟩
    let m := Fintype.card Y
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hEmpty : IsEmpty Y := Fintype.card_eq_zero_iff.mp hm0
      exact ⟨1 / 2, fun _ => 0, fun _ => 0, by norm_num, by norm_num,
        fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩,
        fun _ y => hEmpty.elim y⟩
    · have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      let rowCard (x : X) : ℕ := (Finset.univ.filter fun y : Y => f x y = true).card
      let p : X → ℝ := fun x => (rowCard x : ℝ) / (m : ℝ)
      let q : Y → ℝ := fun y => ((τ y).val + (1 / 2 : ℝ)) / (m : ℝ)
      refine ⟨1 / 2, p, q, by norm_num, by norm_num, fun x => ?_, fun y => ?_, fun x y => ?_⟩
      · refine ⟨by positivity, (div_le_one hm_posR).mpr ?_⟩
        exact_mod_cast (Finset.card_le_univ _).trans_eq rfl
      · refine ⟨by positivity, (div_le_one hm_posR).mpr ?_⟩
        have hlt : (τ y).val + 1 ≤ m := (τ y).isLt
        have hltR : ((τ y).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        linarith
      · have hcard_tail (k : ℕ) (hk : k ≤ m) :
            (Finset.univ.filter fun y' : Y => k ≤ (τ y').val).card = m - k := by
          have hbij : (Finset.univ.filter fun y' : Y => k ≤ (τ y').val).card =
              (Finset.Ico k m).card := by
            refine Finset.card_bij (fun y' _ => (τ y').val) ?_ ?_ ?_
            · intro y' hy'
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hy' ⊢
              exact ⟨hy', (τ y').isLt⟩
            · intro y₁ _ y₂ _ h; exact τ.injective (Fin.ext h)
            · intro j hj
              simp only [Finset.mem_Ico] at hj
              exact ⟨τ.symm ⟨j, hj.2⟩, by simp [hj.1], by simp⟩
          rw [hbij, Nat.card_Ico]
        have hpos_iff : f x y = true → m ≤ rowCard x + (τ y).val := by
          intro hf
          have hsub : (Finset.univ.filter fun y' : Y => (τ y).val ≤ (τ y').val) ⊆
              Finset.univ.filter fun y' : Y => f x y' = true := fun y' hy' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
            exact hrow_mono x y y' (Fin.le_def.mpr hy') hf
          have hle := Finset.card_le_card hsub
          rw [hcard_tail (τ y).val (τ y).isLt.le] at hle
          dsimp only [rowCard]
          omega
        have hneg_iff : f x y = false → rowCard x + (τ y).val + 1 ≤ m := by
          intro hf
          have hsub : (Finset.univ.filter fun y' : Y => f x y' = true) ⊆
              Finset.univ.filter fun y' : Y => (τ y).val + 1 ≤ (τ y').val := fun y' hy' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
            by_contra hlt
            have hle' : τ y' ≤ τ y := Fin.le_def.mpr (by omega)
            have ht := hrow_mono x y' y hle' hy'
            rw [hf] at ht; exact Bool.noConfusion ht
          have hle := Finset.card_le_card hsub
          rw [hcard_tail ((τ y).val + 1) (τ y).isLt] at hle
          dsimp only [rowCard]
          omega
        have havg : (1 / 2 : ℝ) * p x + (1 - 1 / 2) * q y =
            ((rowCard x : ℝ) + (τ y).val + 1 / 2) / (2 * (m : ℝ)) := by
          dsimp only [p, q]; field_simp [hm_posR.ne']; ring
        rw [havg]
        have hrc_le : (rowCard x : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _ : rowCard x ≤ Fintype.card Y)
        have hτ_le : ((τ y).val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (τ y).isLt
        cases hf : f x y
        · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
          rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
          have hnatR : (rowCard x : ℝ) + (τ y).val + 1 ≤ (m : ℝ) := by
            exact_mod_cast hneg_iff hf
          linarith
        · simp only [↓reduceIte]
          have hnatR : (m : ℝ) ≤ (rowCard x : ℝ) + (τ y).val := by
            exact_mod_cast hpos_iff hf
          have hle1 : ((rowCard x : ℝ) + (τ y).val + 1 / 2) / (2 * (m : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have hgt : 1 / 2 < ((rowCard x : ℝ) + (τ y).val + 1 / 2) / (2 * (m : ℝ)) := by
            rw [lt_div_iff₀ (by positivity)]; linarith
          rw [abs_of_nonpos (by linarith)]; linarith
  have h21 : (∃ (r : ℝ) (p : X → ℝ) (q : Y → ℝ),
        0 ≤ r ∧ r ≤ 1 ∧ (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ 1) ∧
        ∀ x y, |r * p x + (1 - r) * q y - (if f x y = true then (1 : ℝ) else 0)| < 1 / 2) →
      pubUppComplexity f ≤ 1 := by
    rintro ⟨r, p, q, hr0, hr1, hp, hq, hgap⟩
    obtain ⟨μA, hdA, hprobA⟩ :=
      exists_alice_pub_eq (Y := Y) p (fun x => (hp x).1) (fun x => (hp x).2)
    obtain ⟨μB, hdB, hprobB⟩ :=
      exists_bob_pub_eq (X := X) q (fun y => (hq y).1) (fun y => (hq y).2)
    let μ : PublicCoin X Y Bool :=
      (PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal r else ENNReal.ofReal (1 - r)) (by
        rw [Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [← ENNReal.ofReal_add hr0 (by linarith)]
        simp)).bind fun b => if b then μA else μB
    have hd : μ.depth ≤ (1 : ℕ) := by
      refine PublicCoin.depth_le_iff.mpr fun P hP => ?_
      rw [PMF.mem_support_bind_iff] at hP
      obtain ⟨b, -, hPb⟩ := hP
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hPb
        exact (PublicCoin.depth_le_depth hPb).trans hdB
      · simp only [↓reduceIte] at hPb
        exact (PublicCoin.depth_le_depth hPb).trans hdA
    have hprob (x : X) (y : Y) : pubAcceptProb μ x y = r * p x + (1 - r) * q y := by
      rw [pubAcceptProb_eq_map_true, PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr0,
        ENNReal.toReal_ofReal (by linarith), ← pubAcceptProb_eq_map_true,
        ← pubAcceptProb_eq_map_true, hprobA, hprobB]
    have hsolves : PubSolvesUnbounded μ f := by
      intro x y
      rw [hprob]
      have hg := hgap x y
      cases hf : f x y
      · simp only [hf, Bool.false_eq_true, ↓reduceIte, sub_zero] at hg ⊢
        exact (abs_lt.mp hg).2
      · simp only [hf, ↓reduceIte] at hg ⊢
        linarith [(abs_lt.mp hg).1]
    exact (pubUppComplexity_le_depth hsolves).trans hd
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 3 := h43
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_finish

end CslibFrontier.Computability.Communication
