/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.ListDecoding
public import CslibFrontier.Foundations.Data.Code.ListDecoding.JohnsonBound
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reed–Solomon Concatenated with Hadamard Binary List-Decodable Codes

Constructs for every message length `n ≥ 1` and radius gap `ε ∈ (0, 1/2]` an explicit binary
error-correcting code `Cslib.Code.rshEncode : BitString n → Fin m → Bool` obtained by concatenating
an outer Reed–Solomon code over `Cslib.BinaryField w` with the inner Walsh–Hadamard code
`Cslib.BitString.hadamardCode`, establishing:

* polynomial blocklength `(n : ℝ) ^ 2 / ε ^ 4 ≤ rshLength n ε ≤ 16 * n ^ 2 / ε ^ 4`,
* injectivity (`Cslib.Code.rshEncode_injective`),
* combinatorial `(1 / 2 - ε, ⌊1 / ε ^ 2⌋₊)`-list-decodability via the binary Johnson bound
  (`Cslib.Code.rshEncode_isListDecodable`), and
* a `Cslib.ListCode` witness (`Cslib.Code.exists_rsh_listCode`).

## Main definitions

* `Cslib.Code.rshDegree`: binary field extension degree `w = max 1 (clog 2 ⌈n / ε²⌉₊)`.
* `Cslib.Code.rshLength`: blocklength `m = (2 ^ w) ^ 2`.
* `Cslib.Code.rshEncode`: concatenated Reed–Solomon + Hadamard binary encoder.

## Main results

* `Cslib.Code.rshLength_ge`, `Cslib.Code.rshLength_le`: `n² / ε⁴ ≤ m ≤ 16 n² / ε⁴`.
* `Cslib.Code.rshEncode_injective`: injectivity of `rshEncode`.
* `Cslib.Code.rshEncode_isListDecodable`: `(1 / 2 - ε, ⌊1 / ε ^ 2⌋₊)`-list decodability.
* `Cslib.Code.exists_rsh_listCode`: packaged `Cslib.ListCode` witness.
-/

public section

namespace Cslib.Code

open Cslib Cslib.BitString Polynomial

/-- Binary field extension degree `w = max 1 (Nat.clog 2 ⌈n / ε²⌉₊)` chosen so that
`q = 2 ^ w ≥ n / ε ^ 2` and `q ≥ 2`. -/
noncomputable def rshDegree (n : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.clog 2 ⌈(n : ℝ) / ε ^ 2⌉₊)

/-- Blocklength `m = (2 ^ w) ^ 2` of the Reed–Solomon + Hadamard concatenated code. -/
noncomputable def rshLength (n : ℕ) (ε : ℝ) : ℕ :=
  (2 ^ rshDegree n ε) ^ 2

theorem rshDegree_pos (n : ℕ) (ε : ℝ) : 0 < rshDegree n ε :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem rshDegree_ne_zero (n : ℕ) (ε : ℝ) : rshDegree n ε ≠ 0 :=
  (rshDegree_pos n ε).ne'

theorem rshLength_pos (n : ℕ) (ε : ℝ) : 0 < rshLength n ε := by
  unfold rshLength
  positivity

/-- The field size `2 ^ rshDegree n ε` is at least `n / ε ^ 2`. -/
theorem div_sq_le_two_pow_rshDegree (n : ℕ) (ε : ℝ) :
    (n : ℝ) / ε ^ 2 ≤ (2 ^ rshDegree n ε : ℕ) := by
  have h1 : ⌈(n : ℝ) / ε ^ 2⌉₊ ≤ 2 ^ Nat.clog 2 ⌈(n : ℝ) / ε ^ 2⌉₊ :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have h2 : 2 ^ Nat.clog 2 ⌈(n : ℝ) / ε ^ 2⌉₊ ≤ 2 ^ rshDegree n ε :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right _ _)
  have h3 : (n : ℝ) / ε ^ 2 ≤ (⌈(n : ℝ) / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  exact h3.trans (by exact_mod_cast h1.trans h2)

/-- For `0 < ε ≤ 1 / 2`, the message length `n` is at most the field size `2 ^ w`. -/
theorem le_two_pow_rshDegree (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    n ≤ 2 ^ rshDegree n ε := by
  have hbound := div_sq_le_two_pow_rshDegree n ε
  have hsq : ε ^ 2 ≤ 1 := by nlinarith
  have hle : (n : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact_mod_cast hle.trans hbound

/-- For `0 < ε`, the blocklength satisfies `(n : ℝ) ^ 2 / ε ^ 4 ≤ rshLength n ε`. -/
theorem rshLength_ge {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) ^ 2 / ε ^ 4 ≤ (rshLength n ε : ℝ) := by
  have hq := div_sq_le_two_pow_rshDegree n ε
  have hsq := pow_le_pow_left₀ (by positivity) hq 2
  have hlhs : ((n : ℝ) / ε ^ 2) ^ 2 = (n : ℝ) ^ 2 / ε ^ 4 := by field_simp [hε.ne']
  have hrhs : ((2 ^ rshDegree n ε : ℕ) : ℝ) ^ 2 = (rshLength n ε : ℝ) := by
    unfold rshLength; push_cast; rfl
  linarith

/-- For `n ≥ 1` and `0 < ε ≤ 1 / 2`, the blocklength satisfies
`rshLength n ε ≤ 16 * n ^ 2 / ε ^ 4` (`O(n^2 / ε^4)`). -/
theorem rshLength_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    (rshLength n ε : ℝ) ≤ 16 * (n : ℝ) ^ 2 / ε ^ 4 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq_le : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hratio_ge : (4 : ℝ) ≤ (n : ℝ) / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    nlinarith
  set K : ℕ := ⌈(n : ℝ) / ε ^ 2⌉₊
  have hK_ge4 : 4 ≤ K := by
    have h1 : (4 : ℝ) ≤ (K : ℝ) := hratio_ge.trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hclog_pos : 1 ≤ Nat.clog 2 K := by
    have hlt : 1 < K := by omega
    exact Nat.clog_pos (by decide : 1 < 2) hlt
  have hw_eq : rshDegree n ε = Nat.clog 2 K := max_eq_right hclog_pos
  have hq_lt : 2 ^ rshDegree n ε < 2 * K := by
    rw [hw_eq]
    have hprev : 2 ^ (Nat.clog 2 K - 1) < K := by
      by_contra hge
      push Not at hge
      have hle := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
      omega
    have hpow : 2 ^ Nat.clog 2 K = 2 * 2 ^ (Nat.clog 2 K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ, mul_comm]
    omega
  have hK_lt : (K : ℝ) < (n : ℝ) / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq_le : ((2 ^ rshDegree n ε : ℕ) : ℝ) ≤ 4 * (n : ℝ) / ε ^ 2 := by
    have h1 : ((2 ^ rshDegree n ε : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hq_lt.le
    have h2 : (K : ℝ) ≤ 2 * ((n : ℝ) / ε ^ 2) := by linarith
    linarith [show 2 * (2 * ((n : ℝ) / ε ^ 2)) = 4 * (n : ℝ) / ε ^ 2 by ring]
  have hq_nn : (0 : ℝ) ≤ (2 ^ rshDegree n ε : ℕ) := Nat.cast_nonneg _
  have hsq_pow : ((2 ^ rshDegree n ε : ℕ) : ℝ) ^ 2 ≤ (4 * (n : ℝ) / ε ^ 2) ^ 2 :=
    pow_le_pow_left₀ hq_nn hq_le 2
  have hrhs : (4 * (n : ℝ) / ε ^ 2) ^ 2 = 16 * (n : ℝ) ^ 2 / ε ^ 4 := by
    field_simp [hε.ne']
    ring
  unfold rshLength
  rw [Nat.cast_pow]
  linarith

/-- Message polynomial over `BinaryField w` with `{0, 1}` coefficients from `r : BitString n`. -/
private noncomputable def msgPoly (w : ℕ) {n : ℕ} (r : BitString n) : (BinaryField w)[X] :=
  ∑ j : Fin n, C (if r j then (1 : BinaryField w) else 0) * X ^ (j : ℕ)

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private theorem coeff_msgPoly (w : ℕ) {n : ℕ} (r : BitString n) (k : ℕ) :
    (msgPoly w r).coeff k =
      if h : k < n then (if r ⟨k, h⟩ then (1 : BinaryField w) else 0) else 0 := by
  unfold msgPoly
  rw [coeff_finset_sum]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩]
    · cases r ⟨k, hk⟩ <;> simp
    · intro j _ hne
      have hval : (j : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
      cases r j <;> simp [hval.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hk]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hval : (j : ℕ) ≠ k := fun h ↦ hk (h ▸ j.isLt)
    cases r j <;> simp [hval.symm]

private theorem degree_msgPoly_lt (w : ℕ) {n : ℕ} (r : BitString n) :
    (msgPoly w r).degree < (n : WithBot ℕ) := by
  unfold msgPoly
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_
  refine (Polynomial.degree_C_mul_X_pow_le (j : ℕ) _).trans_lt ?_
  exact WithBot.coe_lt_coe.mpr j.isLt

private theorem msgPoly_injective (w : ℕ) {n : ℕ} : Function.Injective (msgPoly w (n := n)) := by
  intro r₁ r₂ h
  funext j
  have hc := congrArg (fun p ↦ p.coeff j.1) h
  rw [coeff_msgPoly, coeff_msgPoly, dite_eq_left j.isLt, dite_eq_left j.isLt] at hc
  cases h1 : r₁ j <;> cases h2 : r₂ j <;> simp [h1, h2] at hc ⊢

/-- Outer Reed–Solomon encoding on `BinaryField w`. -/
private noncomputable def outerRS (w : ℕ) {n : ℕ} (r : BitString n) :
    BinaryField w → BinaryField w :=
  fun a ↦ (msgPoly w r).eval a

private theorem outerRS_mem_reedSolomon (w : ℕ) {n : ℕ} (r : BitString n) :
    outerRS w r ∈ reedSolomon (id : BinaryField w → BinaryField w) n :=
  eval_mem_reedSolomon id (degree_msgPoly_lt w r)

private theorem outerRS_injective {w n : ℕ} (hw : w ≠ 0) (hnw : n ≤ 2 ^ w) :
    Function.Injective (outerRS w (n := n)) := by
  intro r₁ r₂ h
  apply msgPoly_injective w
  by_contra hne
  have hp0 : msgPoly w r₁ - msgPoly w r₂ ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_lt : (msgPoly w r₁ - msgPoly w r₂).degree < (n : WithBot ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt (degree_msgPoly_lt w r₁) (degree_msgPoly_lt w r₂))
  have hnat_lt : (msgPoly w r₁ - msgPoly w r₂).natDegree < n :=
    (natDegree_lt_iff_degree_lt hp0).mpr hdeg_lt
  have hroots := card_filter_eval_eq_zero_le (Function.injective_id (α := BinaryField w)) hp0
  dsimp only [id_eq] at hroots
  have hall : (Finset.univ.filter fun a : BinaryField w ↦
      (msgPoly w r₁ - msgPoly w r₂).eval a = 0).card = 2 ^ w := by
    have hfilt : (Finset.univ.filter fun a : BinaryField w ↦
        (msgPoly w r₁ - msgPoly w r₂).eval a = 0) = Finset.univ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_sub, sub_eq_zero, iff_true]
      exact congrFun h a
    rw [hfilt, Finset.card_univ, BinaryField.card hw]
  omega

/-- Inner Hadamard encoding of `BinaryField w` elements into `BitString w → Bool`. -/
private noncomputable def innerHad {w : ℕ} (hw : w ≠ 0) (a : BinaryField w) :
    BitString w → Bool :=
  hadamardCode (BinaryField.equivBits hw a)

private theorem innerHad_injective {w : ℕ} (hw : w ≠ 0) :
    Function.Injective (innerHad hw) :=
  hadamardCode_injective.comp (BinaryField.equivBits hw).injective

private theorem innerHad_dist {w : ℕ} (hw : w ≠ 0) {a b : BinaryField w} (hab : a ≠ b) :
    2 ^ (w - 1) ≤ hammingDist (innerHad hw a) (innerHad hw b) := by
  have hne : BinaryField.equivBits hw a ≠ BinaryField.equivBits hw b :=
    fun h ↦ hab ((BinaryField.equivBits hw).injective h)
  have h2 := two_mul_hammingDist_hadamardCode hne
  have hcard : Fintype.card (Fin w) = w := Fintype.card_fin w
  rw [hcard] at h2
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hw), pow_succ, mul_comm]
  change 2 ^ (w - 1) ≤ hammingDist (hadamardCode (BinaryField.equivBits hw a))
    (hadamardCode (BinaryField.equivBits hw b))
  omega

/-- Coordinate equivalence between `Fin ((2 ^ w) ^ 2)` and `BinaryField w × BitString w`. -/
private noncomputable def coordEquiv {w : ℕ} (hw : w ≠ 0) :
    Fin ((2 ^ w) ^ 2) ≃ BinaryField w × BitString w :=
  ((finCongr (sq (2 ^ w))).trans finProdFinEquiv.symm).trans
    (Equiv.prodCongr (BinaryField.equivFin hw).symm (BitString.equivFin w).symm)

/-- Concatenated Reed–Solomon + Hadamard encoder `BitString n → Fin (rshLength n ε) → Bool`. -/
noncomputable def rshEncode (n : ℕ) (ε : ℝ) (r : BitString n) : Fin (rshLength n ε) → Bool :=
  fun idx ↦ concat (innerHad (rshDegree_ne_zero n ε)) (outerRS (rshDegree n ε) r)
    (coordEquiv (rshDegree_ne_zero n ε) idx)

/-- The concatenated RSH encoder is injective for all `0 < ε ≤ 1 / 2`. -/
theorem rshEncode_injective (n : ℕ) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    Function.Injective (rshEncode n ε) := by
  intro r₁ r₂ h
  have hw := rshDegree_ne_zero n ε
  have hnw := le_two_pow_rshDegree n hε hε_half
  apply outerRS_injective hw hnw
  apply concat_injective (innerHad_injective hw)
  funext p
  have := congrFun h ((coordEquiv hw).symm p)
  simpa [rshEncode] using this

/-- Hamming distance is invariant under reindexing coordinates by an equivalence. -/
private theorem hammingDist_comp_equiv {ι κ β : Type*} [Fintype ι] [Fintype κ] [DecidableEq β]
    (e : κ ≃ ι) (u v : ι → β) :
    hammingDist (u ∘ e) (v ∘ e) = hammingDist u v := by
  simp only [hammingDist]
  exact Finset.card_equiv e fun k ↦ by simp

/-- Combinatorial list-decodability of `rshEncode`: for every `n ≥ 1` and `0 < ε ≤ 1 / 2`, the
image of `rshEncode n ε` is `(1 / 2 - ε, ⌊1 / ε ^ 2⌋₊)`-list-decodable. -/
theorem rshEncode_isListDecodable {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    IsListDecodable (Set.range (rshEncode n ε)) (1 / 2 - ε) ⌊1 / ε ^ 2⌋₊ := by
  set w := rshDegree n ε
  have hw : w ≠ 0 := rshDegree_ne_zero n ε
  have hw_pos : 0 < w := rshDegree_pos n ε
  have hnw : n ≤ 2 ^ w := le_two_pow_rshDegree n hε hε_half
  set q := 2 ^ w
  have hq_pos : 0 < q := by positivity
  have hqR_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
  set dOut := q - n + 1
  set dIn := 2 ^ (w - 1)
  have h2dIn : 2 * dIn = q := by
    dsimp only [dIn, q]
    conv_rhs => rw [← Nat.sub_add_cancel hw_pos, pow_succ, mul_comm]
  have hd_out : (dOut : ℕ∞) ≤ minDist (reedSolomon (id : BinaryField w → BinaryField w) n :
      Set (BinaryField w → BinaryField w)) := by
    have h := le_minDist_reedSolomon (Function.injective_id (α := BinaryField w)) n
    rwa [BinaryField.card hw] at h
  have hd_cat : ((dOut * dIn : ℕ) : ℕ∞) ≤
      minDist (concat (innerHad hw) ''
        (reedSolomon (id : BinaryField w → BinaryField w) n :
          Set (BinaryField w → BinaryField w))) :=
    le_minDist_image_concat hd_out (fun _ _ hab ↦ innerHad_dist hw hab)
  have hcard_prod : Fintype.card (BinaryField w × BitString w) = q ^ 2 := by
    rw [Fintype.card_prod, BinaryField.card hw, BitString.card, sq]
  set δ : ℝ := ((dOut * dIn : ℕ) : ℝ) / (Fintype.card (BinaryField w × BitString w) : ℝ)
  have h1_sub_2δ : 1 - 2 * δ ≤ ε ^ 2 := by
    have h2δ_eq : 2 * δ = ((q - n + 1 : ℕ) : ℝ) / (q : ℝ) := by
      dsimp only [δ, dOut]
      rw [hcard_prod]
      have hcast : ((2 * dIn : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast h2dIn
      push_cast at hcast ⊢
      field_simp [hqR_pos.ne']
      linarith
    have hsub_le : 1 - ((q - n + 1 : ℕ) : ℝ) / (q : ℝ) ≤ (n : ℝ) / (q : ℝ) := by
      have hcast : ((q - n + 1 : ℕ) : ℝ) = (q : ℝ) - (n : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hnw, Nat.cast_one]
      rw [hcast, add_div, sub_div, div_self hqR_pos.ne']
      have : (0 : ℝ) < 1 / (q : ℝ) := by positivity
      linarith
    have hnq : (n : ℝ) / (q : ℝ) ≤ ε ^ 2 := by
      have hb := div_sq_le_two_pow_rshDegree n ε
      rw [div_le_iff₀ hqR_pos]
      rw [div_le_iff₀ (sq_pos_of_pos hε)] at hb
      linarith
    linarith
  have hsqrt_le : Real.sqrt (1 - 2 * δ) ≤ ε :=
    Real.sqrt_le_iff.mpr ⟨hε.le, h1_sub_2δ⟩
  have hρ_le : 1 / 2 - ε ≤ johnsonRadius (Fintype.card Bool) δ - ε / 2 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, johnsonRadius_two]
    linarith
  have : Nonempty (BinaryField w × BitString w) :=
    ⟨(0, fun _ ↦ false)⟩
  have hlist_cat := isListDecodable_of_le_johnsonRadius
    (α := Bool) (ι := BinaryField w × BitString w)
    (by simp : 2 ≤ Fintype.card Bool) hd_cat (ε := ε / 2) (by positivity) hρ_le
  have hL_le : ⌊((Fintype.card Bool : ℝ) - 1) * δ /
      ((Fintype.card Bool : ℝ) * (ε / 2) ^ 2)⌋₊ ≤ ⌊1 / ε ^ 2⌋₊ := by
    refine Nat.floor_mono ?_
    rw [Fintype.card_bool, Nat.cast_ofNat]
    have h2δ_le1 : 2 * δ ≤ 1 := by
      have hle_q : dOut ≤ q := by dsimp only [dOut]; omega
      have hmul : 2 * (dOut * dIn) ≤ q ^ 2 := by
        calc 2 * (dOut * dIn) = dOut * (2 * dIn) := by ring
          _ = dOut * q := by rw [h2dIn]
          _ ≤ q * q := Nat.mul_le_mul_right q hle_q
          _ = q ^ 2 := (sq q).symm
      dsimp only [δ]
      rw [hcard_prod, ← mul_div_assoc, Nat.cast_pow, div_le_one (sq_pos_of_pos hqR_pos)]
      exact_mod_cast hmul
    have heq : (2 - 1) * δ / (2 * (ε / 2) ^ 2) = 2 * δ / ε ^ 2 := by
      field_simp [hε.ne']
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right h2δ_le1 (sq_nonneg ε)
  have hlist_prod : IsListDecodable
      (concat (innerHad hw) ''
        (reedSolomon (id : BinaryField w → BinaryField w) n :
          Set (BinaryField w → BinaryField w)))
      (1 / 2 - ε) ⌊1 / ε ^ 2⌋₊ :=
    hlist_cat.mono subset_rfl le_rfl hL_le
  intro u
  set e := coordEquiv hw
  let v : BinaryField w × BitString w → Bool := u ∘ e.symm
  have hcard_eq : Fintype.card (Fin (rshLength n ε)) =
      Fintype.card (BinaryField w × BitString w) := by
    rw [Fintype.card_fin, hcard_prod]; rfl
  let f : (Fin (rshLength n ε) → Bool) → (BinaryField w × BitString w → Bool) :=
    fun c ↦ c ∘ e.symm
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ funext fun i ↦ by
    let i' : Fin ((2 ^ w) ^ 2) := i
    have h1 : c₁ (e.symm (e i')) = c₂ (e.symm (e i')) := congrFun h (e i')
    rw [Equiv.symm_apply_apply e i'] at h1
    exact h1
  have hsub : f '' {c ∈ Set.range (rshEncode n ε) |
      (hammingDist c u : ℝ) ≤ (1 / 2 - ε) * Fintype.card (Fin (rshLength n ε))} ⊆
      {c ∈ concat (innerHad hw) ''
        (reedSolomon (id : BinaryField w → BinaryField w) n :
          Set (BinaryField w → BinaryField w)) |
        (hammingDist c v : ℝ) ≤
          (1 / 2 - ε) * Fintype.card (BinaryField w × BitString w)} := by
    rintro _ ⟨c, ⟨⟨r, rfl⟩, hdist⟩, rfl⟩
    refine ⟨⟨outerRS w r, outerRS_mem_reedSolomon w r, ?_⟩, ?_⟩
    · funext p
      change concat (innerHad hw) (outerRS w r) p =
        concat (innerHad hw) (outerRS w r) (e (e.symm p))
      rw [Equiv.apply_symm_apply]
    · have hdeq : hammingDist (f (rshEncode n ε r)) v = hammingDist (rshEncode n ε r) u :=
        hammingDist_comp_equiv e.symm (rshEncode n ε r) u
      rw [hdeq, ← hcard_eq]
      exact hdist
  calc ({c ∈ Set.range (rshEncode n ε) |
          (hammingDist c u : ℝ) ≤
            (1 / 2 - ε) * Fintype.card (Fin (rshLength n ε))}).encard
      = (f '' {c ∈ Set.range (rshEncode n ε) |
          (hammingDist c u : ℝ) ≤
            (1 / 2 - ε) * Fintype.card (Fin (rshLength n ε))}).encard :=
        (hf_inj.injOn.encard_image).symm
    _ ≤ ({c ∈ concat (innerHad hw) ''
          (reedSolomon (id : BinaryField w → BinaryField w) n :
            Set (BinaryField w → BinaryField w)) |
          (hammingDist c v : ℝ) ≤
            (1 / 2 - ε) * Fintype.card (BinaryField w × BitString w)}).encard :=
        Set.encard_le_encard hsub
    _ ≤ ⌊1 / ε ^ 2⌋₊ := hlist_prod v

/-- For every `n ≥ 1` and `0 < ε ≤ 1 / 2`, there exists a binary `Cslib.ListCode` encoding `n`-bit
messages into `m = rshLength n ε ≤ 16 n² / ε⁴` bits with encoder `rshEncode n ε` that list-decodes
at radius `1 / 2 - ε` with list size `⌊1 / ε ^ 2⌋₊`. -/
theorem exists_rsh_listCode {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ D : ListCode (BitString n) (Fin (rshLength n ε)) Bool ⌊1 / ε ^ 2⌋₊,
      D.encode = rshEncode n ε ∧ D.ListDecodes (1 / 2 - ε) :=
  (isListDecodable_range_iff_exists_listCode (rshEncode_injective n hε hε_half)).mp
    (rshEncode_isListDecodable hn hε hε_half)

end Cslib.Code
