module

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.AdditiveFFT
public import CslibFrontier.Computability.Circuit.Boolean.FourRussians
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Multiplication Circuits in `TrinomialField`

This module combines the forward and inverse Cantor additive FFT circuits with four-limb
trinomial reduction to construct `O(N log^4 N)` De Morgan Boolean circuits for multiplication in
`TrinomialField k` (`N = 2 * 3^k`).

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.bitToTF`: embedding of `Bool` into
  `TrinomialField m`.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.equivBits_bitToTF`: coordinate characterization of
  the Boolean embedding.
* `CslibFrontier.Computability.Circuit.Boolean.polyOfVec_eq_of_eval_subspacePt_eq`: uniqueness of
  polynomial interpolation on the `2^b`-point `𝔽₂`-subspace.
* `CslibFrontier.Computability.Circuit.Boolean.synthesis_trinomialField_mul_fast`: fast
  `O(N log^4 N)` multiplication circuit synthesis in `TrinomialField k`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Polynomial
open scoped BigOperators

/-! ### Fast Multiplication in `TrinomialField k` via Cantor Additive FFT -/

/-- Lift a single Boolean bit into `TrinomialField m` (`false ↦ 0`, `true ↦ 1`). -/
noncomputable def bitToTF (m : ℕ) (b : Bool) : TrinomialField m :=
  if b then 1 else 0

/-- Evaluation of `bitToTF`. -/
@[simp]
theorem bitToTF_apply (m : ℕ) (b : Bool) : bitToTF m b = if b then 1 else 0 := by rfl

/-- Bit `0` of `bitToTF m b` is `b`, and all higher bits are `false`. -/
theorem equivBits_bitToTF (m : ℕ) (b : Bool) (r : Fin (2 * 3 ^ m)) :
    TrinomialField.equivBits m (bitToTF m b) r = if r.1 = 0 then b else false := by
  have h1 : (1 : TrinomialField m) = TrinomialField.basis m ⟨0, by positivity⟩ := by
    rw [TrinomialField.basis_apply, pow_zero]
  cases b
  · simp [bitToTF]; rfl
  · simp only [bitToTF, ↓reduceIte, h1, TrinomialField.equivBits_apply, Module.Basis.repr_self]
    by_cases hr : r.1 = 0
    · have hreq : r = ⟨0, by positivity⟩ := Fin.ext hr
      subst hreq; simp; rfl
    · have hrne : (⟨0, by positivity⟩ : Fin (2 * 3 ^ m)) ≠ r :=
        fun h => hr (congrArg Fin.val h.symm)
      rw [Finsupp.single_eq_of_ne hrne.symm]; simp [hr]; rfl

/-- Uniqueness of polynomial interpolation over a field on `2^b` distinct points `subspacePt`:
if `polyOfVec f` and `polyOfVec g` (of length `2^b`) agree on all `subspacePt hb le_rfl v`, then
`f = g`. -/
theorem polyOfVec_eq_of_eval_subspacePt_eq {m b : ℕ} (hb : b ≤ 2 * 3 ^ m)
    {f g : Fin (2 ^ b) → TrinomialField m}
    (heq : ∀ v : BitString b,
      (polyOfVec f).eval (subspacePt hb le_rfl v) = (polyOfVec g).eval (subspacePt hb le_rfl v)) :
    f = g := by
  classical
  have hpoly : polyOfVec f = polyOfVec g := by
    by_contra hne
    set h := polyOfVec f - polyOfVec g
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
    have hdeg : h.natDegree < 2 ^ b := by
      have hle (u : Fin (2 ^ b) → TrinomialField m) : (polyOfVec u).degree < (2 ^ b : ℕ) := by
        rw [polyOfVec_eq_sum]
        refine (degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i _
        calc (C (u i) * X ^ (i : ℕ)).degree
            ≤ (C (u i)).degree + (X ^ (i : ℕ)).degree := degree_mul_le _ _
          _ ≤ 0 + (i : ℕ) := add_le_add degree_C_le (degree_X_pow_le _)
          _ < (2 ^ b : ℕ) := by rw [zero_add]; exact_mod_cast i.2
      have hsub_deg : h.degree < (2 ^ b : ℕ) :=
        (degree_sub_le _ _).trans_lt (max_lt (hle f) (hle g))
      rw [degree_eq_natDegree hh_ne] at hsub_deg
      exact_mod_cast hsub_deg
    let R : Finset (TrinomialField m) := Finset.univ.image (subspacePt hb le_rfl)
    have hRcard : R.card = 2 ^ b := by
      rw [Finset.card_image_of_injective _ (subspacePt_injective hb le_rfl), Finset.card_univ]
      simp [BitString]
    have hRsub : R.val ⊆ h.roots := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
      rw [mem_roots hh_ne, IsRoot.def, eval_sub, heq v, sub_self]
    have hle_roots : R.card ≤ h.natDegree := by
      calc R.card = R.val.card := rfl
        _ ≤ h.roots.card := Multiset.card_le_card (Multiset.le_iff_subset R.nodup |>.mpr hRsub)
        _ ≤ h.natDegree := card_roots' h
    omega
  funext i
  have hcoeff := congrArg (fun p => p.coeff i.1) hpoly
  have hc (u : Fin (2 ^ b) → TrinomialField m) : (polyOfVec u).coeff i.1 = u i := by
    simp only [polyOfVec_eq_sum, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [hc f, hc g] at hcoeff

/-- **Fast multiplication in `TrinomialField k`** (`N = 2 * 3^k`): given any `b, m` with
`4 * 3^k ≤ 2^b` and `b ≤ 2 * 3^m` (`b' = 2 * 3^m`), multiplying two elements `f, g` of
`TrinomialField k` can be synthesized in at most
`2^b * (3 * b * (b + 2) * (b' * (4 * b' + 5) + 1) + 25 * b'^2) + 16 * (2 * 3^k) + 1`
De Morgan gates — i.e., `O(N * log^4 N)` gates when `b = Nat.clog 2 (2 * N)` and
`b' = O(log N)`. -/
theorem synthesis_trinomialField_mul_fast {N_in k m b : ℕ}
    (h2N : 4 * 3 ^ k ≤ 2 ^ b) (hb : b ≤ 2 * 3 ^ m)
    {s : Set (BooleanFunction N_in)}
    (f g : BitString N_in → TrinomialField k)
    (hf : tfBitSet f ⊆ s) (hg : tfBitSet g ⊆ s) :
    let b' := 2 * 3 ^ m
    Synthesis Boolean.interpretation s (tfBitSet fun x => f x * g x)
      (2 ^ b * (3 * b * (b + 2) * (b' * (4 * b' + 5) + 1) + 25 * b' ^ 2) + 16 * (2 * 3 ^ k) +
        1) := by
  intro b'
  set N := 2 * 3 ^ k
  -- Lift `f` and `g` to `Fin (2^b) → TrinomialField m` via `bitToTF m`.
  let fVec (i : Fin (2 ^ b)) (x : BitString N_in) : TrinomialField m :=
    if h : i.1 < N then bitToTF m (tfBit f ⟨i.1, h⟩ x) else 0
  let gVec (i : Fin (2 ^ b)) (x : BitString N_in) : TrinomialField m :=
    if h : i.1 < N then bitToTF m (tfBit g ⟨i.1, h⟩ x) else 0
  -- Step 0: Synthesize `false` constant (`1` gate) so all bits of `fVec` and `gVec` are available.
  have hconst0 : Synthesis Boolean.interpretation s {fun _ => false} 1 := Synthesis.const false
  set s0 := s ∪ {fun _ => false}
  have hfVec_avail : ∀ i, tfBitSet (fVec i) ⊆ s0 := by
    rintro i _ hmem
    obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hmem
    by_cases hlt : i.1 < N
    · by_cases hr0 : r.1 = 0
      · have heq : tfBit (fVec i) r = tfBit f ⟨i.1, hlt⟩ := by
          funext x; rw [tfBit_apply]; dsimp only [fVec]; rw [dite_eq_left hlt, equivBits_bitToTF]
          simp [hr0]
        rw [heq]; exact Or.inl (hf (mem_tfBitSet.mpr ⟨⟨i.1, hlt⟩, rfl⟩))
      · have heq : tfBit (fVec i) r = fun _ => false := by
          funext x; rw [tfBit_apply]; dsimp only [fVec]; rw [dite_eq_left hlt, equivBits_bitToTF]
          simp [hr0]
        rw [heq]; exact Or.inr rfl
    · have heq : tfBit (fVec i) r = fun _ => false := by
        funext x; simp [tfBit_apply, fVec, hlt]; rfl
      rw [heq]; exact Or.inr rfl
  have hgVec_avail : ∀ i, tfBitSet (gVec i) ⊆ s0 := by
    rintro i _ hmem
    obtain ⟨r, rfl⟩ := mem_tfBitSet.mp hmem
    by_cases hlt : i.1 < N
    · by_cases hr0 : r.1 = 0
      · have heq : tfBit (gVec i) r = tfBit g ⟨i.1, hlt⟩ := by
          funext x; rw [tfBit_apply]; dsimp only [gVec]; rw [dite_eq_left hlt, equivBits_bitToTF]
          simp [hr0]
        rw [heq]; exact Or.inl (hg (mem_tfBitSet.mpr ⟨⟨i.1, hlt⟩, rfl⟩))
      · have heq : tfBit (gVec i) r = fun _ => false := by
          funext x; rw [tfBit_apply]; dsimp only [gVec]; rw [dite_eq_left hlt, equivBits_bitToTF]
          simp [hr0]
        rw [heq]; exact Or.inr rfl
    · have heq : tfBit (gVec i) r = fun _ => false := by
        funext x; simp [tfBit_apply, gVec, hlt]; rfl
      rw [heq]; exact Or.inr rfl
  -- Step 1: Forward Additive FFT of `fVec` and `gVec` on `V_b`.
  have hfftF := synthesis_additiveFFT hb le_rfl (0 : TrinomialField m) fVec hfVec_avail
  have hfftG := synthesis_additiveFFT hb le_rfl (0 : TrinomialField m) gVec hgVec_avail
  have hfftFG := hfftF.union hfftG
  let valF (v : BitString b) (x : BitString N_in) : TrinomialField m :=
    (polyOfVec fun i => fVec i x).eval (0 + subspacePt hb le_rfl v)
  let valG (v : BitString b) (x : BitString N_in) : TrinomialField m :=
    (polyOfVec fun i => gVec i x).eval (0 + subspacePt hb le_rfl v)
  set s1 := s0 ∪ ((⋃ v : BitString b, tfBitSet (valF v)) ∪ ⋃ v : BitString b, tfBitSet (valG v))
  -- Step 2: `2^b` pointwise multiplications in `TrinomialField m`.
  have hmul_pt : Synthesis Boolean.interpretation s1
      (⋃ v : BitString b, tfBitSet fun x => valF v x * valG v x) (2 ^ b * (25 * b' ^ 2)) := by
    have h := Synthesis.iUnion (fun v : BitString b => tfBitSet fun x => valF v x * valG v x)
      (fun _ => 25 * b' ^ 2) fun v =>
      synthesis_trinomial_varMul (s := s1) (valF v) (valG v)
        (fun _ h => Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨v, h⟩)))
        (fun _ h => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨v, h⟩)))
    simpa [BitString] using h
  -- Step 3: Inverse Additive FFT on `V_b` to recover product polynomial coefficients `prodVec`.
  set s2 := s1 ∪ ⋃ v : BitString b, tfBitSet fun x => valF v x * valG v x
  obtain ⟨prodVec, hprodVec_eval, hinv⟩ := synthesis_invAdditiveFFT hb le_rfl (0 : TrinomialField m)
    (s := s2) (fun v x => valF v x * valG v x)
    (fun v _ h => Or.inr (Set.mem_iUnion.mpr ⟨v, h⟩))
  -- Step 4: Project bit 0 of `prodVec ⟨t, _⟩` for `t < 4 * 3^k` and apply 4-limb
  -- `synthesis_reduceTrinomial`.
  set s3 := s2 ∪ ⋃ i : Fin (2 ^ b), tfBitSet (prodVec i)
  let prodBits (t : Fin (4 * 3 ^ k)) : BooleanFunction N_in :=
    tfBit (prodVec ⟨t.1, t.2.trans_le h2N⟩) ⟨0, by positivity⟩
  have hred := synthesis_reduceTrinomial (k := k) (s := s3) prodBits
    (fun t => Or.inr (Set.mem_iUnion.mpr
      ⟨⟨t.1, t.2.trans_le h2N⟩, mem_tfBitSet.mpr ⟨⟨0, by positivity⟩, rfl⟩⟩))
  -- Verify semantic equality: `AdjoinRoot.mk (trinomial k) (∑ prodBits t * X^t) = f x * g x`.
  have heq_mul :
      (fun x => AdjoinRoot.mk (trinomial k)
        (∑ t : Fin (4 * 3 ^ k), C (bitEquiv.symm (prodBits t x)) * X ^ (t : ℕ))) =
      fun x => f x * g x := by
    funext x
    let Pf : (ZMod 2)[X] := ∑ i : Fin N, C (bitEquiv.symm (tfBit f i x)) * X ^ (i : ℕ)
    let Pg : (ZMod 2)[X] := ∑ j : Fin N, C (bitEquiv.symm (tfBit g j x)) * X ^ (j : ℕ)
    let ι : (ZMod 2) →+* TrinomialField m := algebraMap (ZMod 2) (TrinomialField m)
    have hι_bit (a : Bool) : ι (bitEquiv.symm a) = bitToTF m a := by
      cases a <;> simp [ι, bitToTF]
    have hPf_map : Pf.map ι = polyOfVec (fun i => fVec i x) := by
      simp only [Pf, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, polyOfVec_eq_sum, fVec, hι_bit]
      trans ∑ i : Fin N, if h : i.1 < N then C (bitToTF m (tfBit f ⟨i.1, h⟩ x)) * X ^ i.1 else 0
      · exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      rw [Fin.sum_univ_eq_sum_range (fun t =>
        if h : t < N then C (bitToTF m (tfBit f ⟨t, h⟩ x)) * X ^ t else 0)]
      symm
      trans ∑ i : Fin (2 ^ b), if h : i.1 < 2 ^ b then
          C (if h' : i.1 < N then bitToTF m (tfBit f ⟨i.1, h'⟩ x) else 0) * X ^ i.1 else 0
      · exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      rw [Fin.sum_univ_eq_sum_range (fun t => if h : t < 2 ^ b then
        C (if h' : t < N then bitToTF m (tfBit f ⟨t, h'⟩ x) else 0) * X ^ t else 0)]
      have hN_le : N ≤ 2 ^ b := by omega
      rw [← Finset.sum_subset (Finset.range_mono hN_le)]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < N := Finset.mem_range.mp ht
        simp [hlt, hlt.trans_le hN_le]
      · intro t ht hnot
        have hlt : t < 2 ^ b := Finset.mem_range.mp ht
        have hge : ¬ t < N := by simpa using hnot
        simp [hlt, hge]
    have hPg_map : Pg.map ι = polyOfVec (fun i => gVec i x) := by
      simp only [Pg, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, polyOfVec_eq_sum, gVec, hι_bit]
      trans ∑ i : Fin N, if h : i.1 < N then C (bitToTF m (tfBit g ⟨i.1, h⟩ x)) * X ^ i.1 else 0
      · exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      rw [Fin.sum_univ_eq_sum_range (fun t =>
        if h : t < N then C (bitToTF m (tfBit g ⟨t, h⟩ x)) * X ^ t else 0)]
      symm
      trans ∑ i : Fin (2 ^ b), if h : i.1 < 2 ^ b then
          C (if h' : i.1 < N then bitToTF m (tfBit g ⟨i.1, h'⟩ x) else 0) * X ^ i.1 else 0
      · exact Finset.sum_congr rfl fun i _ => by simp [i.2]
      rw [Fin.sum_univ_eq_sum_range (fun t => if h : t < 2 ^ b then
        C (if h' : t < N then bitToTF m (tfBit g ⟨t, h'⟩ x) else 0) * X ^ t else 0)]
      have hN_le : N ≤ 2 ^ b := by omega
      rw [← Finset.sum_subset (Finset.range_mono hN_le)]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < N := Finset.mem_range.mp ht
        simp [hlt, hlt.trans_le hN_le]
      · intro t ht hnot
        have hlt : t < 2 ^ b := Finset.mem_range.mp ht
        have hge : ¬ t < N := by simpa using hnot
        simp [hlt, hge]
    have hdeg_P (P : (ZMod 2)[X]) (hP : ∀ t ≥ N, P.coeff t = 0) : P.degree < (N : ℕ) := by
      by_cases h0 : P = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree h0]
        by_contra hge
        push Not at hge
        have hge' : N ≤ P.natDegree := by exact_mod_cast hge
        exact leadingCoeff_ne_zero.mpr h0 (hP P.natDegree hge')
    have hdeg_Pf : Pf.degree < (N : ℕ) := hdeg_P Pf fun t ht => by
      simp only [Pf, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      exact Finset.sum_eq_zero fun i _ => by simp [show t ≠ i.1 by omega]
    have hdeg_Pg : Pg.degree < (N : ℕ) := hdeg_P Pg fun t ht => by
      simp only [Pg, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      exact Finset.sum_eq_zero fun i _ => by simp [show t ≠ i.1 by omega]
    have hdeg_mul : (Pf * Pg).degree < (4 * 3 ^ k : ℕ) := by
      have h1 : (Pf * Pg).degree ≤ Pf.degree + Pg.degree := degree_mul_le _ _
      by_cases hf0 : Pf = 0
      · rw [hf0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      by_cases hg0 : Pg = 0
      · rw [hg0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
      rw [degree_eq_natDegree hf0] at hdeg_Pf
      rw [degree_eq_natDegree hg0] at hdeg_Pg
      have hnf : Pf.natDegree < N := by exact_mod_cast hdeg_Pf
      have hng : Pg.natDegree < N := by exact_mod_cast hdeg_Pg
      calc (Pf * Pg).degree ≤ Pf.degree + Pg.degree := h1
        _ = (Pf.natDegree + Pg.natDegree : ℕ) := by
            rw [degree_eq_natDegree hf0, degree_eq_natDegree hg0, Nat.cast_add]
        _ < (4 * 3 ^ k : ℕ) := by
          exact_mod_cast (by omega : Pf.natDegree + Pg.natDegree < 4 * 3 ^ k)
    let targetVec (i : Fin (2 ^ b)) : TrinomialField m := ι ((Pf * Pg).coeff i.1)
    have htarget_poly : polyOfVec targetVec = (Pf * Pg).map ι := by
      ext t
      simp only [polyOfVec_eq_sum, targetVec, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
        coeff_map]
      by_cases ht : t < 2 ^ b
      · rw [Finset.sum_eq_single ⟨t, ht⟩]
        · simp
        · intro i _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have h0 : (Pf * Pg).coeff t = 0 := by
          refine coeff_eq_zero_of_degree_lt ?_
          exact hdeg_mul.trans_le (by exact_mod_cast (by omega : 4 * 3 ^ k ≤ t))
        rw [h0, map_zero]
        exact Finset.sum_eq_zero fun i _ => by simp [show t ≠ i.1 by omega]
    have hvec_eq : (fun i => prodVec i x) = targetVec := by
      refine polyOfVec_eq_of_eval_subspacePt_eq hb fun v => ?_
      have h1 := hprodVec_eval x v
      simp only [zero_add] at h1
      rw [h1, htarget_poly, Polynomial.map_mul, eval_mul, hPf_map, hPg_map]
      simp [valF, valG]
    have hcoeff_eq (t : Fin (4 * 3 ^ k)) :
        bitEquiv.symm (prodBits t x) = (Pf * Pg).coeff t.1 := by
      have hval := congrFun hvec_eq ⟨t.1, t.2.trans_le h2N⟩
      dsimp only [prodBits, targetVec] at hval ⊢
      rw [tfBit_apply, hval]
      have hbt : ι ((Pf * Pg).coeff t.1) = bitToTF m (bitEquiv ((Pf * Pg).coeff t.1)) := by
        rw [← hι_bit, bitEquiv.symm_apply_apply]
      rw [hbt, equivBits_bitToTF]
      simp
    have hpoly_eq :
        ∑ t : Fin (4 * 3 ^ k), C (bitEquiv.symm (prodBits t x)) * X ^ (t : ℕ) = Pf * Pg := by
      ext t
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      by_cases ht : t < 4 * 3 ^ k
      · rw [Finset.sum_eq_single ⟨t, ht⟩]
        · simp [hcoeff_eq]
        · intro i _ hne; simp [Fin.ext_iff.not.mp hne |> Ne.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have h0 : (Pf * Pg).coeff t = 0 :=
          coeff_eq_zero_of_degree_lt
            (hdeg_mul.trans_le (by exact_mod_cast (by omega : 4 * 3 ^ k ≤ t)))
        rw [h0]
        exact Finset.sum_eq_zero fun i _ => by simp [show t ≠ i.1 by omega]
    have hmk_f : AdjoinRoot.mk (trinomial k) Pf = f x := by
      simp only [Pf, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hdecomp :=
        (TrinomialField.equivBits_symm_apply k (TrinomialField.equivBits k (f x))).symm
      rw [(TrinomialField.equivBits k).symm_apply_apply] at hdecomp
      rw [← hdecomp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TrinomialField.basis_apply, Algebra.smul_def, tfBit_apply]; rfl
    have hmk_g : AdjoinRoot.mk (trinomial k) Pg = g x := by
      simp only [Pg, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      have hdecomp :=
        (TrinomialField.equivBits_symm_apply k (TrinomialField.equivBits k (g x))).symm
      rw [(TrinomialField.equivBits k).symm_apply_apply] at hdecomp
      rw [← hdecomp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TrinomialField.basis_apply, Algebra.smul_def, tfBit_apply]; rfl
    rw [hpoly_eq, map_mul, hmk_f, hmk_g]
  dsimp only at hred
  rw [heq_mul] at hred
  have h12 := (hconst0.comp hfftFG).comp
    (hmul_pt.mono (fun z hz => by simp only [s1, s0, Set.mem_union] at hz ⊢; tauto)
      Set.Subset.rfl le_rfl)
  have h123 := h12.comp
    (hinv.mono (fun z hz => by simp only [s2, s1, s0, Set.mem_union] at hz ⊢; tauto)
      Set.Subset.rfl le_rfl)
  have htot := h123.trans
    (hred.mono (fun z hz => by simp only [s3, s2, s1, s0, Set.mem_union] at hz ⊢; tauto)
      Set.Subset.rfl le_rfl)
  refine htot.mono Set.Subset.rfl Set.Subset.rfl ?_
  exact le_of_eq (by dsimp only [b']; ring)


end CslibFrontier.Computability.Circuit.Boolean
