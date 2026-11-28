module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Method of Four Russians and Bit-Level `TrinomialField` Circuits

This module constructs compact De Morgan Boolean circuits via the Method of Four Russians for
arbitrary `𝔽₂`-linear maps and bit-level arithmetic in binary trinomial extension fields
`TrinomialField m` (`GF(2^{2 * 3^m})`).

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.tfBit`,
  `CslibFrontier.Computability.Circuit.Boolean.tfBitSet`: bit-coordinate extraction for
  `TrinomialField m`-valued functions.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.synthesis_allSubsetXors`: synthesis of all `2^|U|`
  subset XORs of a finite set of Boolean functions in `4 * 2^|U| + 1` De Morgan gates.
* `CslibFrontier.Computability.Circuit.Boolean.synthesis_linearMap_fourRussians`: Method of Four
  Russians synthesis of any fixed `q × p` `𝔽₂`-linear map in `B * (4 * 2^w + 1) + q * (4 * B + 1)`
  gates for block size `w ≥ 1` and `B = (p + w - 1) / w`.
* `CslibFrontier.Computability.Circuit.Boolean.synthesis_trinomial_add`,
  `CslibFrontier.Computability.Circuit.Boolean.synthesis_trinomial_constMul`,
  `CslibFrontier.Computability.Circuit.Boolean.synthesis_reduceTrinomial`,
  `CslibFrontier.Computability.Circuit.Boolean.synthesis_trinomial_varMul`: bit-level circuits
  for addition, constant multiplication, four-limb trinomial reduction, and schoolbook
  multiplication in `TrinomialField m`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Polynomial
open scoped BigOperators

/-! ### Method of Four Russians for `𝔽₂`-linear maps -/

/-- All subset XORs of a finite set `U` of available Boolean functions can be synthesized in
at most `4 * 2^|U| + 1` De Morgan gates. -/
theorem synthesis_allSubsetXors {N_in p : ℕ} {s : Set (BooleanFunction N_in)}
    (v : Fin p → BooleanFunction N_in) (U : Finset (Fin p)) (hv : ∀ i ∈ U, v i ∈ s) :
    Synthesis Boolean.interpretation s
      {f | ∃ T : Finset (Fin p), T ⊆ U ∧ f = fun x => ∑ i ∈ T, v i x}
      (4 * 2 ^ U.card + 1) := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    have hset : {f : BooleanFunction N_in | ∃ T : Finset (Fin p), T ⊆ ∅ ∧
        f = fun x => ∑ i ∈ T, v i x} = {fun _ => false} := by
      ext f
      simp only [Set.mem_ofPred_eq, Finset.subset_empty, Set.mem_singleton_iff]
      constructor
      · rintro ⟨T, rfl, rfl⟩; funext x; simp [Bool.zero_eq_false]
      · rintro rfl; exact ⟨∅, rfl, funext fun _ => by simp [Bool.zero_eq_false]⟩
    rw [hset, Finset.card_empty, pow_zero]
    exact (Synthesis.const false).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  | @insert a U ha ih =>
    have hvU : ∀ i ∈ U, v i ∈ s := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hva : v a ∈ s := hv a (Finset.mem_insert_self a U)
    have h1 := ih hvU
    set baseSet : Set (BooleanFunction N_in) :=
      {f | ∃ T : Finset (Fin p), T ⊆ U ∧ f = fun x => ∑ i ∈ T, v i x}
    -- For each `T ∈ U.powerset`, synthesize `v a ⊕ ∑_{i ∈ T} v i` in 4 gates.
    have h2 : Synthesis Boolean.interpretation (s ∪ baseSet)
        (⋃ T ∈ U.powerset, {fun x => v a x ^^ ∑ i ∈ T, v i x}) (∑ _T ∈ U.powerset, 4) := by
      refine Synthesis.biUnion U.powerset _ (fun _ => 4) fun T hT => ?_
      have hTsub : T ⊆ U := Finset.mem_powerset.mp hT
      have hmem1 : v a ∈ s ∪ baseSet := Or.inl hva
      have hmem2 : (fun x => ∑ i ∈ T, v i x) ∈ s ∪ baseSet := Or.inr ⟨T, hTsub, rfl⟩
      simpa using (Synthesis.of_mem hmem1).xor (Synthesis.of_mem hmem2)
    have hcomp := h1.comp h2
    refine hcomp.mono Set.Subset.rfl ?_ ?_
    · rintro f ⟨T, hTsub, rfl⟩
      by_cases haT : a ∈ T
      · refine Or.inr (Set.mem_biUnion (x := T.erase a) (Finset.mem_powerset.mpr ?_) ?_)
        · intro i hi
          rcases Finset.mem_insert.mp (hTsub (Finset.mem_erase.mp hi).2) with rfl | hiU
          · exact ((Finset.mem_erase.mp hi).1 rfl).elim
          · exact hiU
        · rw [Set.mem_singleton_iff]
          funext x
          rw [← Finset.add_sum_erase T (fun i => v i x) haT, Bool.add_eq_xor]
      · refine Or.inl ⟨T, fun i hi => ?_, rfl⟩
        rcases Finset.mem_insert.mp (hTsub hi) with rfl | hiU
        · exact (haT hi).elim
        · exact hiU
    · rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Finset.card_insert_of_notMem ha,
        pow_succ]
      have heq_cost : 4 * 2 ^ U.card + 1 + 2 ^ U.card * 4 = 4 * (2 ^ U.card * 2) + 1 := by ring
      exact heq_cost.le

/-- **Method of Four Russians** (`synthesis_linearMap_fourRussians`): any fixed `q × p` `𝔽₂`-linear
map on available Boolean functions `v : Fin p → BooleanFunction N_in` is synthesized in at most
`B * (4 * 2^w + 1) + q * (4 * B + 1)` De Morgan gates, for any block width `w ≥ 1` and
`B = (p + w - 1) / w`. -/
theorem synthesis_linearMap_fourRussians {N_in p q w : ℕ} (hw : 1 ≤ w)
    {s : Set (BooleanFunction N_in)} (v : Fin p → BooleanFunction N_in)
    (hv : ∀ i : Fin p, v i ∈ s) (M : Fin q → Fin p → Bool) :
    let B := (p + w - 1) / w
    Synthesis Boolean.interpretation s
      (Set.range fun j : Fin q => fun x : BitString N_in =>
        ∑ i : Fin p, if M j i then v i x else false)
      (B * (4 * 2 ^ w + 1) + q * (4 * B + 1)) := by
  classical
  intro B
  let block (b : Fin B) : Finset (Fin p) := Finset.univ.filter fun i : Fin p => i.1 / w = b.1
  have hblock_card (b : Fin B) : (block b).card ≤ w := by
    have hinj : Set.InjOn (fun i : Fin p => (⟨i.1 % w, Nat.mod_lt _ hw⟩ : Fin w))
        (block b : Set (Fin p)) := by
      intro i hi j hj hij
      have hi' : i.1 / w = b.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hj' : j.1 / w = b.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      have hmod : i.1 % w = j.1 % w := congrArg Fin.val hij
      exact Fin.ext (by
        have h1 := Nat.div_add_mod i.1 w
        have h2 := Nat.div_add_mod j.1 w
        rw [hi'] at h1
        rw [hj'] at h2
        omega)
    calc (block b).card
        = ((block b).image fun i : Fin p => (⟨i.1 % w, Nat.mod_lt _ hw⟩ : Fin w)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin w)).card := Finset.card_le_univ _
      _ = w := by simp
  -- Step 1: Precompute all subset XORs inside each block.
  let blkSet (b : Fin B) : Set (BooleanFunction N_in) :=
    {f | ∃ T : Finset (Fin p), T ⊆ block b ∧ f = fun x => ∑ i ∈ T, v i x}
  have hpre : Synthesis Boolean.interpretation s (⋃ b : Fin B, blkSet b) (B * (4 * 2 ^ w + 1)) := by
    have h := Synthesis.iUnion blkSet (fun _ => 4 * 2 ^ w + 1) fun b =>
      (synthesis_allSubsetXors v (block b) (fun i _ => hv i)).mono Set.Subset.rfl Set.Subset.rfl
        (Nat.add_le_add_right
          (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right two_pos (hblock_card b))) 1)
    simpa using h
  -- Step 2: Each output row `j` is the XOR of `B` precomputed block sums.
  have hrows : Synthesis Boolean.interpretation (s ∪ ⋃ b : Fin B, blkSet b)
      (Set.range fun j : Fin q => fun x : BitString N_in =>
        ∑ i : Fin p, if M j i then v i x else false)
      (q * (4 * B + 1)) := by
    have h := Synthesis.family (fun j : Fin q => fun x : BitString N_in =>
        ∑ i : Fin p, if M j i then v i x else false) (fun _ => 4 * B + 1) fun j => by
      have hsum_j := Synthesis.sum (s := s ∪ ⋃ b : Fin B, blkSet b) (Finset.univ : Finset (Fin B))
        (fun b x => ∑ i ∈ (block b).filter (fun i => M j i), v i x) (fun _ => 0) fun b _ =>
          Synthesis.of_mem (Or.inr (Set.mem_iUnion.mpr
            ⟨b, (block b).filter (fun i => M j i), Finset.filter_subset _ _, rfl⟩))
      have heq_j : (fun x => ∑ b : Fin B, ∑ i ∈ (block b).filter (fun i => M j i), v i x) =
          fun x => ∑ i : Fin p, if M j i then v i x else false := by
        funext x
        have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin B)) : Set (Fin B)) block := by
          intro b₁ _ b₂ _ hne
          change Disjoint (block b₁) (block b₂)
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          have h1 : i.1 / w = b₁.1 := (Finset.mem_filter.mp hi₁).2
          have h2 : i.1 / w = b₂.1 := (Finset.mem_filter.mp hi₂).2
          exact hne (Fin.ext (h1.symm.trans h2))
        have hbiUnion : (Finset.univ : Finset (Fin B)).biUnion block = Finset.univ := by
          ext i
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, block, Finset.mem_filter,
            iff_true]
          have hlt : i.1 / w < B := by
            dsimp only [B]
            have hi : i.1 + 1 ≤ p := i.2
            have h1 : i.1 < p := i.2
            have : (i.1 / w) * w ≤ i.1 := Nat.div_mul_le_self i.1 w
            have hmul : (i.1 / w + 1) * w ≤ p + w - 1 := by
              rw [Nat.add_mul, one_mul]
              omega
            have hdiv : i.1 / w + 1 ≤ (p + w - 1) / w :=
              (Nat.le_div_iff_mul_le hw).mpr hmul
            omega
          exact ⟨⟨i.1 / w, hlt⟩, rfl⟩
        have hpart :
            ∑ b : Fin B, ∑ i ∈ (block b).filter (fun i => M j i), v i x =
            ∑ b : Fin B, ∑ i ∈ block b, if M j i then v i x else false :=
          Finset.sum_congr rfl fun b _ => by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ => by simp [Bool.zero_eq_false]
        rw [hpart, ← Finset.sum_biUnion hdisj, hbiUnion]
      rw [heq_j] at hsum_j
      exact hsum_j.mono Set.Subset.rfl Set.Subset.rfl (by simp [mul_comm])
    simpa using h
  exact hpre.trans hrows

/-! ### Bit-level arithmetic over `TrinomialField m` -/

/-- Convenience helper: bits of an element of `TrinomialField m` as `BooleanFunction`s. -/
noncomputable def tfBit {N_in m : ℕ} (f : BitString N_in → TrinomialField m)
    (j : Fin (2 * 3 ^ m)) : BooleanFunction N_in :=
  fun x => TrinomialField.equivBits m (f x) j

/-- Pointwise evaluation of `tfBit`. -/
@[simp]
theorem tfBit_apply {N_in m : ℕ} (f : BitString N_in → TrinomialField m)
    (j : Fin (2 * 3 ^ m)) (x : BitString N_in) :
    tfBit f j x = TrinomialField.equivBits m (f x) j := by rfl

/-- All `2 * 3^m` coordinate bit functions of a `TrinomialField m`-valued function. -/
noncomputable def tfBitSet {N_in m : ℕ} (f : BitString N_in → TrinomialField m) :
    Set (BooleanFunction N_in) :=
  Set.range (tfBit f)

/-- `tfBitSet f` equals `Set.range (tfBit f)`. -/
theorem tfBitSet_eq_range {N_in m : ℕ} (f : BitString N_in → TrinomialField m) :
    tfBitSet f = Set.range (tfBit f) := by rfl

/-- Membership characterization for `tfBitSet`. -/
theorem mem_tfBitSet {N_in m : ℕ} {f : BitString N_in → TrinomialField m}
    {g : BooleanFunction N_in} :
    g ∈ tfBitSet f ↔ ∃ j, tfBit f j = g := by rfl

/-- Adding two `TrinomialField m`-valued functions costs `4 * (2 * 3^m)` De Morgan gates. -/
theorem synthesis_trinomial_add {N_in m : ℕ} {s : Set (BooleanFunction N_in)}
    (f g : BitString N_in → TrinomialField m)
    (hf : tfBitSet f ⊆ s) (hg : tfBitSet g ⊆ s) :
    Synthesis Boolean.interpretation s (tfBitSet fun x => f x + g x) (4 * (2 * 3 ^ m)) := by
  have h := Synthesis.family (tfBit fun x => f x + g x) (fun _ => 4) fun j => by
    have heq : tfBit (fun x => f x + g x) j = fun x => tfBit f j x ^^ tfBit g j x := by
      funext x
      simp only [tfBit, map_add, Pi.add_apply, Bool.add_eq_xor]
    rw [heq]
    simpa using (Synthesis.of_mem (hf ⟨j, rfl⟩)).xor (Synthesis.of_mem (hg ⟨j, rfl⟩))
  simpa [tfBitSet, mul_comm] using h

/-- Multiplying a `TrinomialField m`-valued function by a fixed constant `c` costs at most
`(2 * 3^m) * (4 * (2 * 3^m) + 1)` De Morgan gates. -/
theorem synthesis_trinomial_constMul {N_in m : ℕ} {s : Set (BooleanFunction N_in)}
    (c : TrinomialField m) (f : BitString N_in → TrinomialField m) (hf : tfBitSet f ⊆ s) :
    Synthesis Boolean.interpretation s (tfBitSet fun x => c * f x)
      ((2 * 3 ^ m) * (4 * (2 * 3 ^ m) + 1)) := by
  let b' := 2 * 3 ^ m
  let M : Fin b' → Fin b' → Bool := fun j i =>
    TrinomialField.equivBits m (c * TrinomialField.basis m i) j
  have hlin (x : BitString N_in) (j : Fin b') :
      tfBit (fun y => c * f y) j x = ∑ i : Fin b', if M j i then tfBit f i x else false := by
    have hdecomp : f x = ∑ i : Fin b', bitEquiv.symm (tfBit f i x) • TrinomialField.basis m i := by
      have h := TrinomialField.equivBits_symm_apply m (TrinomialField.equivBits m (f x))
      rw [(TrinomialField.equivBits m).symm_apply_apply] at h
      simpa [tfBit] using h
    have hmul : c * f x =
      ∑ i : Fin b', bitEquiv.symm (tfBit f i x) • (c * TrinomialField.basis m i) := by
      conv_lhs => rw [hdecomp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.mul_smul_comm]
    rw [tfBit, hmul, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hfi : tfBit f i x
    · simp [Bool.zero_eq_false]
    · simp only [bitEquiv_symm_true, one_smul, M]
      simp
  have h := Synthesis.family (tfBit fun x => c * f x) (fun _ => 4 * b' + 1) fun j => by
    have hsum := Synthesis.sum (s := s) (Finset.univ.filter fun i : Fin b' => M j i = true)
      (fun i => tfBit f i) (fun _ => 0) fun i _ => Synthesis.of_mem (hf ⟨i, rfl⟩)
    have heq : (fun x => ∑ i ∈ Finset.univ.filter fun i : Fin b' => M j i = true, tfBit f i x) =
        tfBit (fun x => c * f x) j := by
      funext x
      rw [hlin x j, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => by simp [Bool.zero_eq_false]
    rw [heq] at hsum
    refine hsum.mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [zero_add, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin b' => M j i = true).card ≤ b' :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin b')
    omega
  simpa [tfBitSet, b', mul_comm] using h

private theorem coeff_polyBits {N : ℕ} (b : Fin N → Bool) (t : ℕ) :
    (∑ j : Fin N, C (bitEquiv.symm (b j)) * X ^ (j : ℕ)).coeff t =
      if h : t < N then bitEquiv.symm (b ⟨t, h⟩) else 0 := by
  rw [finsetSum_coeff]
  by_cases h : t < N
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨t, h⟩]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro j _ hne
      simp [coeff_C_mul, coeff_X_pow, Fin.ext_iff.not.mp hne |> Ne.symm]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [dite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => by
      simp [coeff_C_mul, coeff_X_pow, show t ≠ j.1 by omega]

/-- 4-limb reduction modulo `trinomial k` (`N = 2 * 3^k`): given the `2 * N` binary coefficients
`c : Fin (2 * N) → BooleanFunction N_in` of a polynomial `P(x) = ∑_{j < 2N} c_j(x) X^j ∈ 𝔽₂[X]`,
synthesizes the `N` power-basis bits of `AdjoinRoot.mk (trinomial k) (P(x))` in at most `16 * N`
De Morgan gates (`4` XORs per output bit). -/
theorem synthesis_reduceTrinomial {N_in k : ℕ} {s : Set (BooleanFunction N_in)}
    (c : Fin (4 * 3 ^ k) → BooleanFunction N_in) (hc : ∀ j, c j ∈ s) :
    let P (x : BitString N_in) : (ZMod 2)[X] :=
      ∑ j : Fin (4 * 3 ^ k), C (bitEquiv.symm (c j x)) * X ^ (j : ℕ)
    Synthesis Boolean.interpretation s
      (tfBitSet fun x => AdjoinRoot.mk (trinomial k) (P x))
      (16 * (2 * 3 ^ k)) := by
  intro P
  let r : ℕ := 3 ^ k
  -- For each `j : Fin (2 * r)`, the `j`-th reduced bit is an XOR of at most 4 bits of `c`.
  have hbit (x : BitString N_in) (j : Fin (2 * 3 ^ k)) :
      tfBit (fun y => AdjoinRoot.mk (trinomial k) (P y)) j x =
        (((c ⟨j.1, by omega⟩ x ^^
        (if h1 : j.1 < r then c ⟨2 * r + j.1, by omega⟩ x else false)) ^^
        (if h2 : j.1 < r then c ⟨3 * r + j.1, by omega⟩ x else false)) ^^
        (if h3 : r ≤ j.1 then c ⟨r + j.1, by omega⟩ x else false)) := by
    -- Compute the reduced polynomial `R(x)` of degree `< 2 * r` congruent to `P(x)` mod `trinomial
    -- k`.
    let qBits (j : Fin (2 * 3 ^ k)) : Bool :=
      c ⟨j.1, by omega⟩ x ^^
      (if h1 : j.1 < r then c ⟨2 * r + j.1, by omega⟩ x else false) ^^
      (if h2 : j.1 < r then c ⟨3 * r + j.1, by omega⟩ x else false) ^^
      (if h3 : r ≤ j.1 then c ⟨r + j.1, by omega⟩ x else false)
    let R : (ZMod 2)[X] := ∑ j : Fin (2 * 3 ^ k), C (bitEquiv.symm (qBits j)) * X ^ (j : ℕ)
    let cLow : (ZMod 2)[X] :=
      ∑ j : Fin (2 * r), C (bitEquiv.symm (c ⟨j.1, by omega⟩ x)) * X ^ (j : ℕ)
    let c2 : (ZMod 2)[X] :=
      ∑ j : Fin r, C (bitEquiv.symm (c ⟨2 * r + j.1, by omega⟩ x)) * X ^ (j : ℕ)
    let c3 : (ZMod 2)[X] :=
      ∑ j : Fin r, C (bitEquiv.symm (c ⟨3 * r + j.1, by omega⟩ x)) * X ^ (j : ℕ)
    have hP_eq : P x = cLow + X ^ (2 * r) * c2 + X ^ (3 * r) * c3 := by
      ext t
      simp only [P, cLow, c2, c3, coeff_add, coeff_X_pow_mul', coeff_polyBits]
      by_cases ht2 : t < 2 * r
      · have ht4 : t < 4 * 3 ^ k := by dsimp only [r] at *; omega
        simp [ht2, ht4, show ¬ 2 * r ≤ t by omega, show ¬ 3 * r ≤ t by omega]
      · by_cases ht3 : t < 3 * r
        · have ht4 : t < 4 * 3 ^ k := by dsimp only [r] at *; omega
          have hsub : t - 2 * r < r := by omega
          have heq : 2 * r + (t - 2 * r) = t := by omega
          simp [ht2, ht4, hsub, heq, show 2 * r ≤ t by omega, show ¬ 3 * r ≤ t by omega]
        · by_cases ht4 : t < 4 * 3 ^ k
          · have hsub2 : ¬ t - 2 * r < r := by dsimp only [r] at *; omega
            have hsub3 : t - 3 * r < r := by dsimp only [r] at *; omega
            have heq : 3 * r + (t - 3 * r) = t := by omega
            simp [ht2, ht4, hsub2, hsub3, heq, show 2 * r ≤ t by omega, show 3 * r ≤ t by omega]
          · have hsub2 : ¬ t - 2 * r < r := by dsimp only [r] at *; omega
            have hsub3 : ¬ t - 3 * r < r := by dsimp only [r] at *; omega
            simp [ht2, ht4, hsub2, hsub3]
    have hR_eq : R = cLow + c3 + c2 + X ^ r * c2 := by
      have hxor (a b : Bool) : bitEquiv.symm (a ^^ b) = bitEquiv.symm a + bitEquiv.symm b := by
        cases a <;> cases b <;> decide
      have hfalse : bitEquiv.symm false = 0 := rfl
      ext t
      simp only [R, cLow, c2, c3, coeff_add, coeff_X_pow_mul', coeff_polyBits]
      by_cases ht2 : t < 2 * r
      · have ht2' : t < 2 * 3 ^ k := ht2
        by_cases htr : t < r
        · have hnotr : ¬ r ≤ t := by omega
          simp only [ht2, ht2', htr, hnotr, ↓reduceDIte, ↓reduceIte]
          dsimp only [qBits]
          simp only [htr, hnotr, ↓reduceDIte, hxor, hfalse, add_zero]
          ring
        · have hge : r ≤ t := by omega
          have hsub : t - r < r := by omega
          have heq : 2 * r + (t - r) = r + t := by omega
          simp only [ht2, ht2', htr, hge, hsub, heq, ↓reduceDIte, ↓reduceIte]
          dsimp only [qBits]
          simp only [htr, hge, ↓reduceDIte, hxor, hfalse, add_zero]
      · have ht2' : ¬ t < 2 * 3 ^ k := ht2
        have htr : ¬ t < r := by omega
        have hsub : ¬ t - r < r := by omega
        simp [ht2, ht2', htr, hsub]
    have hdiff : P x = R + (c2 + (X ^ r + 1) * c3) * trinomial k := by
      rw [hP_eq, hR_eq, show trinomial k = X ^ (2 * r) + X ^ r + 1 from rfl]
      have h3r : X ^ (3 * r) = (X ^ (2 * r) * X ^ r : (ZMod 2)[X]) := by
        rw [← pow_add, show 2 * r + r = 3 * r by omega]
      rw [h3r]
      linear_combination (-(c3 + c2 + X ^ r * c2 + X ^ (2 * r) * c3 + X ^ r * c3)) *
        CharTwo.two_eq_zero (R := (ZMod 2)[X])
    have hmk : AdjoinRoot.mk (trinomial k) (P x) = AdjoinRoot.mk (trinomial k) R := by
      rw [hdiff, map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero]
    have hdegR : R.degree < (2 * 3 ^ k : ℕ) := by
      refine (degree_sum_le _ _).trans_lt ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i _
      calc (C (bitEquiv.symm (qBits i)) * X ^ (i : ℕ)).degree
          ≤ (C (bitEquiv.symm (qBits i))).degree + (X ^ (i : ℕ)).degree := degree_mul_le _ _
        _ ≤ 0 + (i : ℕ) := add_le_add degree_C_le (degree_X_pow_le _)
        _ < (2 * 3 ^ k : ℕ) := by rw [zero_add]; exact_mod_cast i.2
    rw [tfBit, hmk, TrinomialField.equivBits_mk k hdegR j]
    have hcoeffR : R.coeff j.1 = bitEquiv.symm (qBits j) := by
      simp only [R, coeff_polyBits, j.2, ↓reduceDIte]
    rw [hcoeffR, bitEquiv.apply_symm_apply]
  -- Synthesize each output bit with at most 3 XORs + 1 constant (`≤ 16` gates).
  have h := Synthesis.family (tfBit fun x => AdjoinRoot.mk (trinomial k) (P x))
    (fun _ => 16) fun j => by
    have hconst : Synthesis Boolean.interpretation s {fun _ => false} 1 := Synthesis.const false
    have hterm1 : Synthesis Boolean.interpretation s {c ⟨j.1, by omega⟩} 0 :=
      Synthesis.of_mem (hc _)
    have hterm2 : Synthesis Boolean.interpretation s
        {fun x => if h1 : j.1 < r then c ⟨2 * r + j.1, by omega⟩ x else false} 1 := by
      by_cases h1 : j.1 < r
      · simpa [h1] using (Synthesis.of_mem (hc ⟨2 * r + j.1, by omega⟩)).mono Set.Subset.rfl
          Set.Subset.rfl (Nat.zero_le 1)
      · simpa [h1] using hconst
    have hterm3 : Synthesis Boolean.interpretation s
        {fun x => if h2 : j.1 < r then c ⟨3 * r + j.1, by omega⟩ x else false} 1 := by
      by_cases h2 : j.1 < r
      · simpa [h2] using (Synthesis.of_mem (hc ⟨3 * r + j.1, by omega⟩)).mono Set.Subset.rfl
          Set.Subset.rfl (Nat.zero_le 1)
      · simpa [h2] using hconst
    have hterm4 : Synthesis Boolean.interpretation s
        {fun x => if h3 : r ≤ j.1 then c ⟨r + j.1, by omega⟩ x else false} 1 := by
      by_cases h3 : r ≤ j.1
      · simpa [h3] using (Synthesis.of_mem (hc ⟨r + j.1, by omega⟩)).mono Set.Subset.rfl
          Set.Subset.rfl (Nat.zero_le 1)
      · simpa [h3] using hconst
    have hxor := ((hterm1.xor hterm2).xor hterm3).xor hterm4
    have heq : (fun x => (((c ⟨j.1, by omega⟩ x ^^
        (if h1 : j.1 < r then c ⟨2 * r + j.1, by omega⟩ x else false)) ^^
        (if h2 : j.1 < r then c ⟨3 * r + j.1, by omega⟩ x else false)) ^^
        (if h3 : r ≤ j.1 then c ⟨r + j.1, by omega⟩ x else false))) =
        tfBit (fun y => AdjoinRoot.mk (trinomial k) (P y)) j :=
      funext fun x => (hbit x j).symm
    rw [heq] at hxor
    exact hxor.mono Set.Subset.rfl Set.Subset.rfl (by omega)
  simpa [tfBitSet, mul_comm] using h

/-- Variable-by-variable schoolbook multiplication in `TrinomialField m` (`b' = 2 * 3^m`) takes at
most `25 * b'^2` De Morgan gates. -/
theorem synthesis_trinomial_varMul {N_in m : ℕ} {s : Set (BooleanFunction N_in)}
    (f g : BitString N_in → TrinomialField m)
    (hf : tfBitSet f ⊆ s) (hg : tfBitSet g ⊆ s) :
    Synthesis Boolean.interpretation s (tfBitSet fun x => f x * g x)
      (25 * (2 * 3 ^ m) ^ 2) := by
  classical
  set b' := 2 * 3 ^ m
  have hb'_ge2 : 2 ≤ b' := by
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by omega)
    omega
  -- Step 1: Compute all `b'^2` pairwise ANDs `p (i, j) x = tfBit f i x && tfBit g j x`.
  let pairFn (ij : Fin b' × Fin b') : BooleanFunction N_in :=
    fun x => tfBit f ij.1 x && tfBit g ij.2 x
  have h1 : Synthesis Boolean.interpretation s (Set.range pairFn) (b' * b') := by
    have h := Synthesis.family pairFn (fun _ => 1) fun ij =>
      (Synthesis.of_mem (hf ⟨ij.1, rfl⟩)).and (Synthesis.of_mem (hg ⟨ij.2, rfl⟩))
    simpa [Fintype.card_prod] using h
  -- Step 2: Sum into the `2 * b'` product polynomial coefficients.
  let idxSet (t : Fin (4 * 3 ^ m)) : Finset (Fin b' × Fin b') :=
    Finset.univ.filter fun ij => ij.1.1 + ij.2.1 = t.1
  let prodCoeff (t : Fin (4 * 3 ^ m)) : BooleanFunction N_in :=
    fun x => ∑ ij ∈ idxSet t, pairFn ij x
  have h2 : Synthesis Boolean.interpretation (s ∪ Set.range pairFn)
      (Set.range prodCoeff) (4 * (b' * b') + 2 * b') := by
    have h := Synthesis.family prodCoeff (fun t => 4 * (idxSet t).card + 1) fun t => by
      have hsum := Synthesis.sum (s := s ∪ Set.range pairFn) (idxSet t) pairFn (fun _ => 0)
        fun ij _ => Synthesis.of_mem (Or.inr ⟨ij, rfl⟩)
      exact hsum.mono Set.Subset.rfl Set.Subset.rfl (by simp [mul_comm])
    refine h.mono Set.Subset.rfl Set.Subset.rfl ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    have hcard_sum : ∑ t : Fin (4 * 3 ^ m), (idxSet t).card = b' * b' := by
      have hdisj :
          Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (4 * 3 ^ m))) : Set _) idxSet := by
        intro t₁ _ t₂ _ hne
        change Disjoint (idxSet t₁) (idxSet t₂)
        rw [Finset.disjoint_left]
        intro ij h1' h2'
        exact hne (Fin.ext ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2))
      have hbi : (Finset.univ : Finset (Fin (4 * 3 ^ m))).biUnion idxSet = Finset.univ := by
        ext ij
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, idxSet, Finset.mem_filter,
          iff_true]
        exact ⟨⟨ij.1.1 + ij.2.1, by have := ij.1.2; have := ij.2.2; omega⟩, rfl⟩
      rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    rw [hcard_sum]
    have h43 : 4 * 3 ^ m = 2 * b' := by dsimp only [b']; omega
    omega
  -- Step 3: Reduce modulo `trinomial m`.
  have h3 := synthesis_reduceTrinomial (s := (s ∪ Set.range pairFn) ∪ Set.range prodCoeff)
    prodCoeff (fun t => Or.inr ⟨t, rfl⟩)
  -- Show `AdjoinRoot.mk (trinomial m) (∑ prodCoeff t * X^t) = f x * g x`.
  have heq :
      (fun x => AdjoinRoot.mk (trinomial m)
        (∑ t : Fin (4 * 3 ^ m), C (bitEquiv.symm (prodCoeff t x)) * X ^ (t : ℕ))) =
      fun x => f x * g x := by
    funext x
    let Pf : (ZMod 2)[X] := ∑ i : Fin b', C (bitEquiv.symm (tfBit f i x)) * X ^ (i : ℕ)
    let Pg : (ZMod 2)[X] := ∑ j : Fin b', C (bitEquiv.symm (tfBit g j x)) * X ^ (j : ℕ)
    have hmk_f : AdjoinRoot.mk (trinomial m) Pf = f x := by
      simp only [Pf, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hdecomp :=
        (TrinomialField.equivBits_symm_apply m (TrinomialField.equivBits m (f x))).symm
      rw [(TrinomialField.equivBits m).symm_apply_apply] at hdecomp
      rw [← hdecomp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TrinomialField.basis_apply, Algebra.smul_def, tfBit]
      rfl
    have hmk_g : AdjoinRoot.mk (trinomial m) Pg = g x := by
      simp only [Pg, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hdecomp :=
        (TrinomialField.equivBits_symm_apply m (TrinomialField.equivBits m (g x))).symm
      rw [(TrinomialField.equivBits m).symm_apply_apply] at hdecomp
      rw [← hdecomp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [TrinomialField.basis_apply, Algebra.smul_def, tfBit]
      rfl
    have hprod_eq : ∑ t : Fin (4 * 3 ^ m), C (bitEquiv.symm (prodCoeff t x)) * X ^ (t : ℕ) =
        Pf * Pg := by
      dsimp only [Pf, Pg]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      have hdisj :
          Set.PairwiseDisjoint ((Finset.univ : Finset (Fin (4 * 3 ^ m))) : Set _) idxSet := by
        intro t₁ _ t₂ _ hne
        change Disjoint (idxSet t₁) (idxSet t₂)
        rw [Finset.disjoint_left]
        intro ij h1' h2'
        exact hne (Fin.ext ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2))
      have hbi : (Finset.univ : Finset (Fin (4 * 3 ^ m))).biUnion idxSet = Finset.univ := by
        ext ij
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, idxSet, Finset.mem_filter,
          iff_true]
        exact ⟨⟨ij.1.1 + ij.2.1, by have := ij.1.2; have := ij.2.2; omega⟩, rfl⟩
      rw [← hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [prodCoeff, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have hsum_ij : ij.1.1 + ij.2.1 = t.1 := (Finset.mem_filter.mp hij).2
      have hpair : bitEquiv.symm (pairFn ij x) =
          bitEquiv.symm (tfBit f ij.1 x) * bitEquiv.symm (tfBit g ij.2 x) := by
        simp only [pairFn]
        cases tfBit f ij.1 x <;> cases tfBit g ij.2 x <;> decide
      rw [hpair, ← hsum_ij, pow_add, map_mul]
      ring
    rw [hprod_eq, map_mul, hmk_f, hmk_g]
  dsimp only at h3
  rw [heq, Set.union_assoc] at h3
  have htot := (h1.comp h2).trans h3
  refine htot.mono Set.Subset.rfl Set.Subset.rfl ?_
  have hb' : 2 * 3 ^ m = b' := rfl
  have hsq : b' * b' = b' ^ 2 := (sq b').symm
  rw [hb']
  nlinarith



end CslibFrontier.Computability.Circuit.Boolean
