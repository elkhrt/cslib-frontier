module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Basic.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `ε`-Balanced Linear Codes via Reed–Solomon and Hadamard Concatenation

This module proves the existence of monic irreducible polynomials of every positive degree over
any finite field, the exact weight formula for `q`-ary Hadamard codes, and the existence of
explicit `ε`-balanced linear codes `C : F_q ^ n →ₗ[F_q] F_q ^ N` of blocklength
`N ≤ (q * n / ε) ^ 2` via concatenation of Reed–Solomon codes over `F_{q^m}` with the `q`-ary
Hadamard code.

## Main results

* `CslibFrontier.LinearAlgebra.exists_monic_irreducible_natDegree_eq`: existence of a monic
  irreducible polynomial of every positive degree over a finite field.
* `CslibFrontier.LinearAlgebra.card_filter_dotProduct_ne_zero`: exact nonzero-entry count of the
  `q`-ary Hadamard map `w ↦ v ⬝ᵥ w` for any nonzero `v : Fin m → F`.
* `CslibFrontier.LinearAlgebra.exists_eps_biased_code`: for every finite field `F` of size `q`,
  every `0 < ε < 1`, and every `n : ℕ`, there exists an injective linear map
  `C : (Fin n → F) →ₗ[F] (Fin N → F)` with `N ≤ (q * n / ε) ^ 2` whose nonzero codewords all have
  Hamming weight in `[(1 - ε) * (1 - 1 / q) * N, (1 - 1 / q) * N]`.
-/

public section

namespace CslibFrontier.LinearAlgebra

open Finset Matrix Polynomial

/-- Over any finite field `F`, there exists a monic irreducible polynomial of every positive
degree `m`. -/
theorem exists_monic_irreducible_natDegree_eq (F : Type*) [Field F] [Finite F]
    {m : ℕ} (hm : m ≠ 0) :
    ∃ f : F[X], f.Monic ∧ Irreducible f ∧ f.natDegree = m := by
  classical
  let ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero m := ⟨hm⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top F (FiniteField.Extension F p m)
  have hint : IsIntegral F α := .of_finite _ α
  refine ⟨minpoly F α, minpoly.monic hint, minpoly.irreducible hint, ?_⟩
  rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
    FiniteField.finrank_extension F p m]

/-- The `q`-ary Hadamard weight identity: for any nonzero vector `v : Fin m → F` over a finite
field `F` of size `q`, `q * #{w | v ⬝ᵥ w ≠ 0} = (q - 1) * q ^ m`. -/
theorem card_filter_dotProduct_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {v : Fin m → F} (hv : v ≠ 0) :
    Fintype.card F * (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w ≠ 0).card =
      (Fintype.card F - 1) * (Fintype.card F) ^ m := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hv
  have hzero : (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w = 0).card * Fintype.card F =
      (Fintype.card F) ^ m := by
    let φ : (Fin m → F) → F × (Fin m → F) := fun w =>
      (v ⬝ᵥ w, Function.update w i₀ (w i₀ - (v ⬝ᵥ w) / v i₀))
    have hbij : Finset.card (Finset.univ : Finset (Fin m → F)) =
        Finset.card ((Finset.univ : Finset F) ×ˢ
          (Finset.univ.filter fun u : Fin m → F => v ⬝ᵥ u = 0)) := by
      refine Finset.card_bij (fun w _ => φ w) ?_ ?_ ?_
      · intro w _
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, φ]
        have hdot : v ⬝ᵥ Function.update w i₀ (w i₀ - (v ⬝ᵥ w) / v i₀) =
            v ⬝ᵥ w - v i₀ * ((v ⬝ᵥ w) / v i₀) := by
          set s := v ⬝ᵥ w with hs
          have hrest : ∑ i ∈ Finset.univ.erase i₀,
              v i * Function.update w i₀ (w i₀ - s / v i₀) i =
              ∑ i ∈ Finset.univ.erase i₀, v i * w i :=
            Finset.sum_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          calc v ⬝ᵥ Function.update w i₀ (w i₀ - s / v i₀)
              = v i₀ * Function.update w i₀ (w i₀ - s / v i₀) i₀ +
                  ∑ i ∈ Finset.univ.erase i₀,
                    v i * Function.update w i₀ (w i₀ - s / v i₀) i :=
                (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
            _ = v i₀ * (w i₀ - s / v i₀) + ∑ i ∈ Finset.univ.erase i₀, v i * w i := by
                rw [Function.update_self, hrest]
            _ = (v i₀ * w i₀ + ∑ i ∈ Finset.univ.erase i₀, v i * w i) - v i₀ * (s / v i₀) := by
                ring
            _ = s - v i₀ * (s / v i₀) := by
                have hadd := Finset.add_sum_erase Finset.univ (fun i => v i * w i)
                  (Finset.mem_univ i₀)
                rw [hadd, ← dotProduct, ← hs]
        rw [hdot, mul_div_cancel₀ _ hi₀, sub_self]
      · intro w₁ _ w₂ _ h
        have hc : v ⬝ᵥ w₁ = v ⬝ᵥ w₂ := congrArg Prod.fst h
        have hu := congrArg Prod.snd h
        ext i
        by_cases hi : i = i₀
        · rw [hi]
          have h0 := congrFun hu i₀
          simp only [φ, hc, Function.update_self] at h0
          exact sub_left_inj.1 h0
        · have h0 := congrFun hu i
          simpa only [φ, Function.update_of_ne hi] using h0
      · rintro ⟨a, u⟩ hu
        simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hu
        let w : Fin m → F := Function.update u i₀ (u i₀ + a / v i₀)
        have hdot : v ⬝ᵥ w = a := by
          have : v ⬝ᵥ w = v ⬝ᵥ u + v i₀ * (a / v i₀) := by
            have hrest : ∑ i ∈ Finset.univ.erase i₀,
                v i * Function.update u i₀ (u i₀ + a / v i₀) i =
                ∑ i ∈ Finset.univ.erase i₀, v i * u i :=
              Finset.sum_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            calc v ⬝ᵥ w
                = v i₀ * Function.update u i₀ (u i₀ + a / v i₀) i₀ +
                    ∑ i ∈ Finset.univ.erase i₀,
                      v i * Function.update u i₀ (u i₀ + a / v i₀) i :=
                  (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
              _ = v i₀ * (u i₀ + a / v i₀) + ∑ i ∈ Finset.univ.erase i₀, v i * u i := by
                  rw [Function.update_self, hrest]
              _ = (v i₀ * u i₀ + ∑ i ∈ Finset.univ.erase i₀, v i * u i) + v i₀ * (a / v i₀) := by
                  ring
              _ = v ⬝ᵥ u + v i₀ * (a / v i₀) := by
                  have hadd := Finset.add_sum_erase Finset.univ (fun i => v i * u i)
                    (Finset.mem_univ i₀)
                  rw [hadd, ← dotProduct]
          rw [this, hu, zero_add, mul_div_cancel₀ _ hi₀]
        refine ⟨w, Finset.mem_univ _, Prod.ext hdot ?_⟩
        ext i
        by_cases hi : i = i₀
        · rw [hi]
          simp [φ, w, hdot]
        · simp [φ, w, hi]
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin] at hbij
    linarith
  have hpart : (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w = 0).card +
      (Finset.univ.filter fun w : Fin m → F => v ⬝ᵥ w ≠ 0).card = (Fintype.card F) ^ m := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → F)))
      (fun w => v ⬝ᵥ w = 0)
    simpa [Fintype.card_fun, Fintype.card_fin] using this
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [hq] at hzero hpart ⊢
  nlinarith

private lemma coeff_finset_sum {F : Type*} [Semiring F] {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Existence of `ε`-balanced linear codes via Reed–Solomon + Hadamard concatenation: for any
finite field `F` of size `q`, any `0 < ε < 1`, and any `n : ℕ`, there exist `N ≤ (q * n / ε) ^ 2`
and an injective linear map `C : F ^ n →ₗ[F] F ^ N` whose nonzero codewords all have Hamming weight
in `[(1 - ε) * (1 - 1 / q) * N, (1 - 1 / q) * N]`. -/
theorem exists_eps_biased_code (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (n : ℕ) :
    ∃ (N : ℕ) (C : (Fin n → F) →ₗ[F] (Fin N → F)),
      (N : ℝ) ≤ ((Fintype.card F : ℝ) * (n : ℝ) / ε) ^ 2 ∧
      Function.Injective C ∧
      ∀ x : Fin n → F, x ≠ 0 →
        (1 - ε) * (1 - 1 / (Fintype.card F : ℝ)) * (N : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧
        (hammingNorm (C x) : ℝ) ≤ (1 - 1 / (Fintype.card F : ℝ)) * (N : ℝ) := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hqR : (0 : ℝ) < (q : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 0, by simp, fun x y _ => Subsingleton.elim x y, fun x hx => ?_⟩
    exact absurd (Subsingleton.elim x 0) hx
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (n : ℝ) ≤ ε * (q : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℝ) / ε)
    refine ⟨m + 1, Nat.succ_pos m, ?_⟩
    have hpow : (m + 1 : ℝ) ≤ (q : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_pow_self (by omega : 1 < q)).le
    have h1 : (n : ℝ) / ε ≤ (q : ℝ) ^ (m + 1) := by linarith
    rw [mul_comm]
    exact (div_le_iff₀ hε0).1 h1
  classical
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ (n : ℝ) ≤ ε * (q : ℝ) ^ m := Nat.find_spec hex
  have hm1 : 1 ≤ m := hm_spec.1
  have hm_le : (n : ℝ) ≤ ε * (q : ℝ) ^ m := hm_spec.2
  have hQ_upper : ((q ^ m : ℕ) : ℝ) ≤ (q : ℝ) * (n : ℝ) / ε := by
    by_cases hm_eq : m = 1
    · rw [hm_eq, pow_one]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [le_div_iff₀ hε0]
      nlinarith
    · have hm_prev : m - 1 < m := by omega
      have hnot := Nat.find_min hex hm_prev
      push Not at hnot
      have hlt : ε * (q : ℝ) ^ (m - 1) < (n : ℝ) := hnot (by omega)
      have hpow : ((q ^ m : ℕ) : ℝ) = (q : ℝ) * (q : ℝ) ^ (m - 1) := by
        rw [Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel hm1]
      rw [hpow, le_div_iff₀ hε0]
      nlinarith
  obtain ⟨f, hf_mon, hf_irr, hf_deg⟩ := exists_monic_irreducible_natDegree_eq F (by omega : m ≠ 0)
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let K := AdjoinRoot f
  let pb : Module.Basis (Fin m) F K :=
    (AdjoinRoot.powerBasisAux' hf_mon).reindex (finCongr hf_deg)
  have : Module.Finite F K := Module.Finite.of_basis pb
  have hKfin : Finite K := Module.finite_of_finite F
  let _ : Fintype K := Fintype.ofFinite K
  have hKcard : Fintype.card K = q ^ m := by
    have h1 := Module.card_eq_pow_finrank (K := F) (V := K)
    have h2 : Module.finrank F K = m := by
      rw [Module.finrank_eq_card_basis pb, Fintype.card_fin]
    simpa [h2, q] using h1
  let eW' : Fin (q ^ m) ≃ (Fin m → F) :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_fin, q])).symm
  let eK' : Fin (q ^ m) ≃ K := (Fintype.equivFinOfCardEq hKcard).symm
  let N := q ^ m * q ^ m
  let evalAt : K → (Fin n → F) →ₗ[F] K := fun α =>
    { toFun := fun x => ∑ k : Fin n, (x k) • (α ^ k.val)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  let C : (Fin n → F) →ₗ[F] (Fin N → F) :=
    { toFun := fun x idx =>
        let p := finProdFinEquiv.symm idx
        (pb.repr (evalAt (eK' p.1) x) : Fin m → F) ⬝ᵥ eW' p.2
      map_add' := fun x y => by
        ext idx
        simp [map_add, add_dotProduct]
      map_smul' := fun c x => by
        ext idx
        simp [map_smul, smul_dotProduct] }
  have hN_le : (N : ℝ) ≤ ((q : ℝ) * (n : ℝ) / ε) ^ 2 := by
    have hN : (N : ℝ) = ((q ^ m : ℕ) : ℝ) ^ 2 := by
      simp only [N, Nat.cast_mul, sq]
    rw [hN]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_upper 2
  have hweight : ∀ x : Fin n → F, x ≠ 0 →
      (1 - ε) * (1 - 1 / (q : ℝ)) * (N : ℝ) ≤ (hammingNorm (C x) : ℝ) ∧
      (hammingNorm (C x) : ℝ) ≤ (1 - 1 / (q : ℝ)) * (N : ℝ) := by
    intro x hx0
    let P : K[X] := ∑ k : Fin n, Polynomial.C (algebraMap F K (x k)) * Polynomial.X ^ k.val
    have hPeval : ∀ α : K, P.eval α = evalAt α x := fun α => by
      rw [show P.eval α = Polynomial.evalRingHom α P from rfl, map_sum]
      simp [evalAt, Polynomial.coe_evalRingHom, Algebra.smul_def]
    have hPcoeff : ∀ k : Fin n, P.coeff k.val = algebraMap F K (x k) := fun k => by
      rw [show P = ∑ j : Fin n, Polynomial.C (algebraMap F K (x j)) * Polynomial.X ^ j.val from rfl,
        coeff_finset_sum]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [Fin.val_ne_of_ne hj.symm]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hPne : P ≠ 0 := by
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hx0
      intro h0
      have := hPcoeff k₀
      rw [h0, Polynomial.coeff_zero] at this
      exact hk₀ ((algebraMap F K).injective (by simpa using this.symm))
    have hPdeg : P.natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
      rw [show P = ∑ k : Fin n, Polynomial.C (algebraMap F K (x k)) * Polynomial.X ^ k.val from rfl,
        coeff_finset_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : j ≠ k.val := by omega
      simp [hne]
    let r := (Finset.univ.filter fun α : K => P.eval α ≠ 0).card
    have hr_le : r ≤ q ^ m := by
      calc r ≤ (Finset.univ : Finset K).card := Finset.card_filter_le _ _
        _ = q ^ m := by rw [Finset.card_univ, hKcard]
    have hroots : (Finset.univ.filter fun α : K => P.eval α = 0).card ≤ n - 1 := by
      calc (Finset.univ.filter fun α : K => P.eval α = 0).card
          ≤ P.roots.toFinset.card := by
            refine Finset.card_le_card fun α hα => ?_
            simp only [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
            exact (Finset.mem_filter.1 hα).2
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ n - 1 := hPdeg
    have hr_ge : q ^ m - (n - 1) ≤ r := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
        (fun α => P.eval α = 0)
      rw [Finset.card_univ, hKcard] at hpart
      have hr_eq : (Finset.univ.filter fun α : K => ¬ P.eval α = 0).card = r := rfl
      omega
    have hnorm : q * hammingNorm (C x) = r * ((q - 1) * q ^ m) := by
      have hsum : hammingNorm (C x) =
          ∑ i : Fin (q ^ m),
            (Finset.univ.filter fun j : Fin (q ^ m) =>
              (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ eW' j ≠ 0).card := by
        simp only [hammingNorm]
        have hbij : (Finset.univ.filter fun idx : Fin N => C x idx ≠ 0).card =
            (Finset.univ.filter fun p : Fin (q ^ m) × Fin (q ^ m) =>
              (pb.repr (evalAt (eK' p.1) x) : Fin m → F) ⬝ᵥ eW' p.2 ≠ 0).card := by
          refine Finset.card_bij (fun idx _ => finProdFinEquiv.symm idx) ?_ ?_ ?_
          · intro idx hidx
            rw [Finset.mem_filter] at hidx ⊢
            exact ⟨Finset.mem_univ _, hidx.2⟩
          · intro _ _ _ _ h; exact finProdFinEquiv.symm.injective h
          · intro p hp
            rw [Finset.mem_filter] at hp
            refine ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            change (pb.repr (evalAt (eK' (finProdFinEquiv.symm (finProdFinEquiv p)).1) x) :
              Fin m → F) ⬝ᵥ eW' (finProdFinEquiv.symm (finProdFinEquiv p)).2 ≠ 0
            rw [finProdFinEquiv.symm_apply_apply]
            exact hp.2
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
      rw [hsum, Finset.mul_sum]
      have hterm : ∀ i : Fin (q ^ m),
          q * (Finset.univ.filter fun j : Fin (q ^ m) =>
            (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ eW' j ≠ 0).card =
          if P.eval (eK' i) ≠ 0 then (q - 1) * q ^ m else 0 := by
        intro i
        have hcard_eq : (Finset.univ.filter fun j : Fin (q ^ m) =>
            (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ eW' j ≠ 0).card =
            (Finset.univ.filter fun w : Fin m → F =>
              (pb.repr (evalAt (eK' i) x) : Fin m → F) ⬝ᵥ w ≠ 0).card := by
          refine Finset.card_bij (fun j _ => eW' j) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
          · intro _ _ _ _ h; exact eW'.injective h
          · intro w hw
            refine ⟨eW'.symm w, ?_, eW'.apply_symm_apply w⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Equiv.apply_symm_apply] at hw ⊢; exact hw
        rw [hcard_eq, hPeval]
        by_cases hne : evalAt (eK' i) x = 0
        · simp [hne, dotProduct]
        · simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
          have hvec_ne : (pb.repr (evalAt (eK' i) x) : Fin m → F) ≠ 0 := by
            intro h0
            apply hne
            exact pb.repr.injective (by rw [map_zero]; ext j; exact congrFun h0 j)
          exact card_filter_dotProduct_ne_zero hvec_ne
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        smul_eq_mul]
      congr 1
      refine Finset.card_bij (fun i _ => eK' i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
      · intro _ _ _ _ h; exact eK'.injective h
      · intro α hα
        refine ⟨eK'.symm α, ?_, eK'.apply_symm_apply α⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply] at hα ⊢; exact hα
    have hnormR : (q : ℝ) * (hammingNorm (C x) : ℝ) = (r : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ m) := by
      have h1 : (q : ℝ) * (hammingNorm (C x) : ℝ) =
          (r : ℝ) * (((q - 1 : ℕ) : ℝ) * ((q ^ m : ℕ) : ℝ)) := by exact_mod_cast hnorm
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_pow] at h1
      exact h1
    have hN_eq : (N : ℝ) = (q : ℝ) ^ m * (q : ℝ) ^ m := by
      simp only [N, Nat.cast_mul, Nat.cast_pow]
    have h1q : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp
    have hr_leR : (r : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast hr_le
    have hr_geR : (1 - ε) * (q : ℝ) ^ m ≤ (r : ℝ) := by
      have h1 : (q : ℝ) ^ m - (n : ℝ) ≤ (r : ℝ) := by
        have hle_qm : n - 1 ≤ q ^ m := by
          have : (n : ℝ) ≤ (q : ℝ) ^ m := by nlinarith [pow_pos hqR m]
          have : n ≤ q ^ m := by exact_mod_cast this
          omega
        have hsub : ((q ^ m - (n - 1) : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
        rw [Nat.cast_sub hle_qm, Nat.cast_pow, Nat.cast_sub hn, Nat.cast_one] at hsub
        linarith
      linarith
    have hq1_nonneg : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      linarith
    have hqm_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ m := by positivity
    constructor
    · rw [hN_eq]
      have hmul : (q : ℝ) * ((1 - ε) * (1 - 1 / (q : ℝ)) * ((q : ℝ) ^ m * (q : ℝ) ^ m)) =
          ((1 - ε) * (q : ℝ) ^ m) * (((q : ℝ) - 1) * (q : ℝ) ^ m) := by
        field_simp
      have hle' : ((1 - ε) * (q : ℝ) ^ m) * (((q : ℝ) - 1) * (q : ℝ) ^ m) ≤
          (r : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hr_geR (mul_nonneg hq1_nonneg hqm_nonneg)
      nlinarith
    · rw [hN_eq]
      have hmul : (q : ℝ) * ((1 - 1 / (q : ℝ)) * ((q : ℝ) ^ m * (q : ℝ) ^ m)) =
          (q : ℝ) ^ m * (((q : ℝ) - 1) * (q : ℝ) ^ m) := by
        field_simp
      have hle' : (r : ℝ) * (((q : ℝ) - 1) * (q : ℝ) ^ m) ≤
          (q : ℝ) ^ m * (((q : ℝ) - 1) * (q : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_right hr_leR (mul_nonneg hq1_nonneg hqm_nonneg)
      nlinarith
  refine ⟨N, C, hN_le, ?_, hweight⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hlb := (hweight x hx0).1
  rw [hx, hammingNorm_zero, Nat.cast_zero] at hlb
  have hpos : (0 : ℝ) < (1 - ε) * (1 - 1 / (q : ℝ)) * (N : ℝ) := by
    have h1 : (0 : ℝ) < 1 - ε := by linarith
    have h2 : (0 : ℝ) < 1 - 1 / (q : ℝ) := by
      have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq2
      rw [sub_pos, div_lt_one hqR]
      exact this
    have h3 : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := mul_pos (pow_pos (by omega) m) (pow_pos (by omega) m)
      exact_mod_cast this
    positivity
  linarith

end CslibFrontier.LinearAlgebra
