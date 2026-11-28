module
-- upstream: candidate

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Grassmannians, Gaussian Binomials, and Zoom Geometry

Combinatorial foundations for finite-field Grassmannians: Gaussian binomial coefficients
defined via the q-Pascal recurrence, exact Grassmannian and zoom-in/zoom-out cardinalities,
uniform and restricted Grassmann measures, pseudorandomness over zoom sets, and explicit
containment-probability ratio estimates.

## Main definitions

* `CslibFrontier.LinearAlgebra.qBinomNat`: Gaussian binomial coefficient on `ℕ`.
* `CslibFrontier.LinearAlgebra.grassmann`: the finite Grassmannian of `ℓ`-dimensional subspaces.
* `CslibFrontier.LinearAlgebra.zoomSet`: subspaces containing a zoom-in `Q` and contained in a
  zoom-out `W`.
* `CslibFrontier.LinearAlgebra.grassmannMeasure`, `CslibFrontier.LinearAlgebra.zoomMeasure`:
  uniform and restricted probability measures on the Grassmannian.
* `CslibFrontier.LinearAlgebra.IsPseudorandom`: `(r, ε)`-pseudorandomness over zoom sets.

## Main results

* `CslibFrontier.LinearAlgebra.card_grassmann`,
  `CslibFrontier.LinearAlgebra.card_grassmann_eq_prod_div`: exact Grassmannian cardinality.
* `CslibFrontier.LinearAlgebra.card_zoomSet`: exact cardinality of a zoom set.
* `CslibFrontier.LinearAlgebra.zoomRatio_inf_le_sq`: pair-intersection zoom-ratio bound.
* `CslibFrontier.LinearAlgebra.abs_zoomRatio_sub_pow_le`: quantitative approximation of the
  zoom-out density by `q^(-r(j - a))`.
-/

public section

namespace CslibFrontier.LinearAlgebra


/-! ### Gaussian Binomial Coefficients -/

/-- The Gaussian binomial coefficient $\binom{n}{\ell}_q$ defined on `ℕ` via the $q$-Pascal
recurrence $\binom{n+1}{\ell+1}_q = q^{\ell+1} \binom{n}{\ell+1}_q + \binom{n}{\ell}_q$. -/
@[expose] def qBinomNat (q : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, ℓ + 1 => q ^ (ℓ + 1) * qBinomNat q n (ℓ + 1) + qBinomNat q n ℓ

@[simp]
theorem qBinomNat_zero (q n : ℕ) : qBinomNat q n 0 = 1 := by
  cases n <;> rfl

@[simp]
theorem qBinomNat_zero_succ (q ℓ : ℕ) : qBinomNat q 0 (ℓ + 1) = 0 := rfl

theorem qBinomNat_succ_succ (q n ℓ : ℕ) :
    qBinomNat q (n + 1) (ℓ + 1) = q ^ (ℓ + 1) * qBinomNat q n (ℓ + 1) + qBinomNat q n ℓ := rfl

theorem qBinomNat_eq_zero_of_lt {q n ℓ : ℕ} (h : n < ℓ) : qBinomNat q n ℓ = 0 := by
  induction n generalizing ℓ with
  | zero =>
    cases ℓ with
    | zero => omega
    | succ ℓ => rfl
  | succ n ih =>
    cases ℓ with
    | zero => omega
    | succ ℓ =>
      rw [qBinomNat_succ_succ, ih (by omega), ih (by omega)]
      simp

@[simp]
theorem qBinomNat_self (q n : ℕ) : qBinomNat q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [qBinomNat_succ_succ, qBinomNat_eq_zero_of_lt (Nat.lt_succ_self n), ih]
    simp

/-- Exact natural-number product identity for the Gaussian binomial coefficient:
$\binom{n}{\ell}_q \prod_{i=0}^{\ell-1} (q^\ell - q^i) = \prod_{i=0}^{\ell-1} (q^n - q^i)$. -/
theorem qBinomNat_mul_prod (q n ℓ : ℕ) :
    qBinomNat q n ℓ * ∏ i ∈ Finset.range ℓ, (q ^ ℓ - q ^ i) =
      ∏ i ∈ Finset.range ℓ, (q ^ n - q ^ i) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · cases ℓ with
    | zero => simp
    | succ ℓ =>
      have h0 : 0 ∈ Finset.range (ℓ + 1) := Finset.mem_range.mpr (Nat.succ_pos ℓ)
      have hlhs : ∏ i ∈ Finset.range (ℓ + 1), (0 ^ (ℓ + 1) - 0 ^ i) = 0 := by
        apply Finset.prod_eq_zero h0
        simp
      have hrhs : ∏ i ∈ Finset.range (ℓ + 1), (0 ^ n - 0 ^ i) = 0 := by
        cases n with
        | zero =>
          apply Finset.prod_eq_zero h0
          simp
        | succ n =>
          apply Finset.prod_eq_zero h0
          simp
      rw [hlhs, hrhs, mul_zero]
  · induction n generalizing ℓ with
    | zero =>
      cases ℓ with
      | zero => simp
      | succ ℓ =>
        rw [qBinomNat_zero_succ, zero_mul]
        symm
        apply Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos ℓ))
        simp
    | succ n ih =>
      cases ℓ with
      | zero => simp
      | succ ℓ =>
        by_cases hle : ℓ ≤ n
        · -- Express `∏_{i < ℓ + 1} (q^(m+1) - q^i)` by factoring out `i = 0` and pulling `q`
          -- from the remaining `ℓ` terms.
          have hprod_shift : ∀ m : ℕ, ℓ ≤ m →
              ∏ i ∈ Finset.range (ℓ + 1), (q ^ (m + 1) - q ^ i) =
                (q ^ (m + 1) - 1) * q ^ ℓ * ∏ i ∈ Finset.range ℓ, (q ^ m - q ^ i) := by
            intro m _
            rw [Finset.prod_range_succ']
            simp only [pow_zero]
            have hfac :
                ∏ i ∈ Finset.range ℓ, (q ^ (m + 1) - q ^ (i + 1)) =
                  q ^ ℓ * ∏ i ∈ Finset.range ℓ, (q ^ m - q ^ i) := by
              have hterm : ∀ i ∈ Finset.range ℓ,
                  q ^ (m + 1) - q ^ (i + 1) = q * (q ^ m - q ^ i) := by
                intro i _
                rw [pow_succ', pow_succ', ← Nat.mul_sub_left_distrib]
              rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_range]
            rw [hfac]
            ring
          rw [qBinomNat_succ_succ, add_mul, mul_assoc, ih (ℓ + 1), hprod_shift ℓ le_rfl,
            ← mul_assoc (qBinomNat q n ℓ), mul_comm (qBinomNat q n ℓ),
            mul_assoc ((q ^ (ℓ + 1) - 1) * q ^ ℓ), ih ℓ, hprod_shift n hle,
            Finset.prod_range_succ (fun i ↦ q ^ n - q ^ i) ℓ]
          -- Both sides share the common factor `∏ i ∈ range ℓ, (q ^ n - q ^ i)`.
          have h1 : 1 ≤ q ^ (ℓ + 1) := Nat.one_le_pow _ _ hq
          have h2 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow _ _ hq
          have h3 : q ^ ℓ ≤ q ^ n := Nat.pow_le_pow_right hq hle
          zify [h1, h2, h3]
          ring
        · have hlt : n + 1 < ℓ + 1 := by omega
          rw [qBinomNat_eq_zero_of_lt hlt, zero_mul]
          symm
          apply Finset.prod_eq_zero (Finset.mem_range.mpr hlt)
          simp

/-- Positivity of `qBinomNat q n ℓ` whenever `ℓ ≤ n`. -/
theorem qBinomNat_pos {q n ℓ : ℕ} (hℓ : ℓ ≤ n) : 0 < qBinomNat q n ℓ := by
  induction n generalizing ℓ with
  | zero =>
    have h0 : ℓ = 0 := by omega
    subst h0
    simp
  | succ n ih =>
    cases ℓ with
    | zero => simp
    | succ ℓ =>
      rw [qBinomNat_succ_succ]
      have hpos : 0 < qBinomNat q n ℓ := ih (by omega)
      omega

/-- Real product formula for the Gaussian binomial coefficient:
$\binom{n}{\ell}_q = \prod_{i=0}^{\ell-1} \frac{q^n - q^i}{q^\ell - q^i}$. -/
theorem qBinomNat_cast_eq_prod_div {q n ℓ : ℕ} (hq : 1 < q) :
    (qBinomNat q n ℓ : ℝ) =
      ∏ i ∈ Finset.range ℓ, (((q : ℝ) ^ n - (q : ℝ) ^ i) / ((q : ℝ) ^ ℓ - (q : ℝ) ^ i)) := by
  have hden_pos : ∀ i ∈ Finset.range ℓ, (0 : ℝ) < (q : ℝ) ^ ℓ - (q : ℝ) ^ i := by
    intro i hi
    have hil : i < ℓ := Finset.mem_range.mp hi
    have hqR : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq
    have hlt : (q : ℝ) ^ i < (q : ℝ) ^ ℓ := pow_lt_pow_right₀ hqR hil
    linarith
  have hden_prod_ne : (∏ i ∈ Finset.range ℓ, ((q : ℝ) ^ ℓ - (q : ℝ) ^ i)) ≠ 0 := by
    exact ne_of_gt (Finset.prod_pos hden_pos)
  rw [Finset.prod_div_distrib]
  apply (eq_div_iff hden_prod_ne).mpr
  have hnat := qBinomNat_mul_prod q n ℓ
  by_cases hle : ℓ ≤ n
  · have hcast := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
    push_cast at hcast
    have hcast_lhs :
        ∏ i ∈ Finset.range ℓ, ((q ^ ℓ - q ^ i : ℕ) : ℝ) =
          ∏ i ∈ Finset.range ℓ, ((q : ℝ) ^ ℓ - (q : ℝ) ^ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hil : i < ℓ := Finset.mem_range.mp hi
      have hpow : q ^ i ≤ q ^ ℓ := Nat.pow_le_pow_right (by omega) (le_of_lt hil)
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow]
    have hcast_rhs :
        ∏ i ∈ Finset.range ℓ, ((q ^ n - q ^ i : ℕ) : ℝ) =
          ∏ i ∈ Finset.range ℓ, ((q : ℝ) ^ n - (q : ℝ) ^ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
      have hpow : q ^ i ≤ q ^ n := Nat.pow_le_pow_right (by omega) hin
      rw [Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_pow]
    rw [← hcast_lhs, ← hcast_rhs]
    exact hcast
  · have hlt : n < ℓ := by omega
    rw [qBinomNat_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    symm
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hlt)
    ring

/-! ### Finite Grassmannian and Subspace Counting -/

section Grassmannian

variable (F : Type*) [Field F] [Fintype F]
variable (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- The finite Grassmannian $\mathsf{Grass}_q(V, \ell)$ consisting of all $\ell$-dimensional
subspaces of a finite-dimensional vector space $V$ over a finite field $F$. -/
noncomputable def grassmann (ℓ : ℕ) : Finset (Submodule F V) :=
  let _ : Finite V := Module.finite_of_finite F
  let _ : Finite (Submodule F V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  (Set.toFinite {L : Submodule F V | Module.finrank F L = ℓ}).toFinset

theorem mem_grassmann {ℓ : ℕ} {L : Submodule F V} :
    L ∈ grassmann F V ℓ ↔ Module.finrank F L = ℓ := by
  simp [grassmann]

/-- Linearly independent `ℓ`-tuples in a finite vector space `V`. -/
private noncomputable def linIndepTuples (ℓ : ℕ) : Finset (Fin ℓ → V) :=
  let _ : Finite V := Module.finite_of_finite F
  (Set.toFinite {v : Fin ℓ → V | LinearIndependent F v}).toFinset

private theorem mem_linIndepTuples {ℓ : ℕ} {v : Fin ℓ → V} :
    v ∈ linIndepTuples F V ℓ ↔ LinearIndependent F v := by
  simp [linIndepTuples]

/-- Number of linearly independent `ℓ`-tuples in a finite-dimensional `F`-vector space `V`
equals $\prod_{i=0}^{\ell-1} (q^{\dim V} - q^i)$. -/
private theorem card_linIndepTuples (ℓ : ℕ) :
    (linIndepTuples F V ℓ).card =
      ∏ i ∈ Finset.range ℓ, (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ i) := by
  classical
  have _ : Finite V := Module.finite_of_finite F
  have _ : Fintype V := Fintype.ofFinite V
  induction ℓ with
  | zero =>
    have hcard : (linIndepTuples F V 0).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext v
      simp only [mem_linIndepTuples, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro hv; subst hv; exact linearIndependent_empty_type
    simp [hcard]
  | succ ℓ ih =>
    rw [Finset.prod_range_succ, ← ih]
    let f : (Fin (ℓ + 1) → V) → (Fin ℓ → V) := Fin.init
    have hmaps : ∀ v ∈ linIndepTuples F V (ℓ + 1), f v ∈ linIndepTuples F V ℓ := by
      intro v hv
      rw [mem_linIndepTuples] at hv ⊢
      exact hv.comp Fin.castSucc (Fin.castSucc_injective ℓ)
    have hfib : ∀ u ∈ linIndepTuples F V ℓ,
        ((linIndepTuples F V (ℓ + 1)).filter (fun v ↦ f v = u)).card =
          Fintype.card F ^ Module.finrank F V - Fintype.card F ^ ℓ := by
      intro u hu
      rw [mem_linIndepTuples] at hu
      let spanFin : Finset V :=
        Finset.univ.filter (fun x : V ↦ x ∈ Submodule.span F (Set.range u))
      let S : Finset V := Finset.univ \ spanFin
      have hbij : ((linIndepTuples F V (ℓ + 1)).filter (fun v ↦ f v = u)).card = S.card := by
        apply Finset.card_bij (fun v _ ↦ v (Fin.last ℓ))
        · intro v hv
          simp only [Finset.mem_filter, mem_linIndepTuples] at hv
          simp only [S, spanFin, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
          have hsnoc : Fin.snoc u (v (Fin.last ℓ)) = v := by
            rw [← hv.2]
            exact Fin.snoc_init_self v
          have hli : LinearIndependent F (Fin.snoc u (v (Fin.last ℓ))) := hsnoc.symm ▸ hv.1
          exact (linearIndependent_finSnoc.mp hli).2
        · intro v₁ hv₁ v₂ hv₂ hlast
          simp only [Finset.mem_filter] at hv₁ hv₂
          have h1 : Fin.snoc u (v₁ (Fin.last ℓ)) = v₁ := by
            rw [← hv₁.2]; exact Fin.snoc_init_self v₁
          have h2 : Fin.snoc u (v₂ (Fin.last ℓ)) = v₂ := by
            rw [← hv₂.2]; exact Fin.snoc_init_self v₂
          rw [← h1, ← h2, hlast]
        · intro x hx
          simp only [S, spanFin, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and] at hx
          refine ⟨Fin.snoc u x, ?_, by simp⟩
          simp only [Finset.mem_filter, mem_linIndepTuples]
          refine ⟨linearIndependent_finSnoc.mpr ⟨hu, hx⟩, ?_⟩
          ext i
          simp [f]
      rw [hbij]
      have hcompl : S.card + spanFin.card = Fintype.card V := by
        simpa [S, Finset.card_univ] using
          Finset.card_sdiff_add_card_eq_card (Finset.subset_univ spanFin)
      have hVcard : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
        Module.card_eq_pow_finrank (K := F) (V := V)
      have hspan_card : spanFin.card = Fintype.card F ^ ℓ := by
        have h1 : spanFin.card = Fintype.card (Submodule.span F (Set.range u)) := by
          rw [← Fintype.card_subtype]
        rw [h1, Module.card_eq_pow_finrank (K := F) (V := Submodule.span F (Set.range u)),
          finrank_span_eq_card hu, Fintype.card_fin]
      omega
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- Exact cardinality of $\mathsf{Grass}_q(V, \ell)$ via the
Gaussian binomial coefficient `qBinomNat (Fintype.card F) (Module.finrank F V) ℓ`. -/
theorem card_grassmann (ℓ : ℕ) :
    (grassmann F V ℓ).card = qBinomNat (Fintype.card F) (Module.finrank F V) ℓ := by
  classical
  have hmaps : ∀ v ∈ linIndepTuples F V ℓ,
      Submodule.span F (Set.range v) ∈ grassmann F V ℓ := by
    intro v hv
    rw [mem_linIndepTuples] at hv
    rw [mem_grassmann, finrank_span_eq_card hv, Fintype.card_fin]
  have hfib : ∀ L ∈ grassmann F V ℓ,
      ((linIndepTuples F V ℓ).filter (fun v ↦ Submodule.span F (Set.range v) = L)).card =
        ∏ i ∈ Finset.range ℓ, (Fintype.card F ^ ℓ - Fintype.card F ^ i) := by
    intro L hL
    rw [mem_grassmann] at hL
    have hbij :
        ((linIndepTuples F V ℓ).filter (fun v ↦ Submodule.span F (Set.range v) = L)).card =
          (linIndepTuples F L ℓ).card := by
      apply Finset.card_bij
        (fun v hv ↦ fun i ↦ ⟨v i, by
          have hmem := (Finset.mem_filter.mp hv).2
          rw [← hmem]
          exact Submodule.subset_span (Set.mem_range_self i)⟩)
      · intro v hv
        rw [mem_linIndepTuples]
        have hli : LinearIndependent F v :=
          (mem_linIndepTuples F V).mp (Finset.mem_filter.mp hv).1
        have hmem_v : ∀ i : Fin ℓ, v i ∈ L := fun i ↦ by
          rw [← (Finset.mem_filter.mp hv).2]
          exact Submodule.subset_span (Set.mem_range_self i)
        have hcomp : LinearIndependent F (L.subtype ∘ fun i ↦ (⟨v i, hmem_v i⟩ : L)) := hli
        exact LinearIndependent.of_comp L.subtype hcomp
      · intro v₁ _ v₂ _ heq
        ext i
        exact congrArg Subtype.val (congrFun heq i)
      · intro w hw
        rw [mem_linIndepTuples] at hw
        have hli : LinearIndependent F (fun i ↦ (w i : V)) :=
          hw.map' L.subtype L.ker_subtype
        have hspanL : Submodule.span F (Set.range (fun i ↦ (w i : V))) = L := by
          have hle : Submodule.span F (Set.range (fun i ↦ (w i : V))) ≤ L := by
            rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact (w i).2
          apply Submodule.eq_of_le_of_finrank_eq hle
          rw [finrank_span_eq_card hli, Fintype.card_fin, hL]
        refine ⟨fun i ↦ (w i : V), ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨(mem_linIndepTuples F V).mpr hli, hspanL⟩
        · ext i; rfl
    rw [hbij, card_linIndepTuples F L ℓ, hL]
  have hcount :
      (linIndepTuples F V ℓ).card =
        (grassmann F V ℓ).card *
          ∏ i ∈ Finset.range ℓ, (Fintype.card F ^ ℓ - Fintype.card F ^ i) := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
      Finset.sum_const, smul_eq_mul]
  rw [card_linIndepTuples F V ℓ, ← qBinomNat_mul_prod] at hcount
  have hpos : 0 < ∏ i ∈ Finset.range ℓ, (Fintype.card F ^ ℓ - Fintype.card F ^ i) := by
    apply Finset.prod_pos
    intro i hi
    have hil : i < ℓ := Finset.mem_range.mp hi
    have hq : 1 < Fintype.card F := Fintype.one_lt_card
    have hlt : Fintype.card F ^ i < Fintype.card F ^ ℓ := Nat.pow_lt_pow_right hq hil
    omega
  exact (Nat.mul_right_cancel hpos hcount.symm)

/-- Real product formulation of the finite Grassmannian cardinality:
$|\mathsf{Grass}_q(V, \ell)| = \prod_{i=0}^{\ell-1} \frac{q^{\dim V} - q^i}{q^\ell - q^i}$. -/
theorem card_grassmann_eq_prod_div (ℓ : ℕ) :
    ((grassmann F V ℓ).card : ℝ) =
      ∏ i ∈ Finset.range ℓ,
        (((Fintype.card F : ℝ) ^ Module.finrank F V - (Fintype.card F : ℝ) ^ i) /
          ((Fintype.card F : ℝ) ^ ℓ - (Fintype.card F : ℝ) ^ i)) := by
  rw [card_grassmann F V ℓ, qBinomNat_cast_eq_prod_div Fintype.one_lt_card]

/-! ### Zoom-Ins, Zoom-Outs, Measures, and Pseudorandomness -/

/-- The zoom-in/zoom-out set $\mathsf{Zoom}[Q, W] = \{L \in \mathsf{Grass}_q(V, \ell) \mid
Q \subseteq L \subseteq W\}$. -/
noncomputable def zoomSet (Q W : Submodule F V) (ℓ : ℕ) : Finset (Submodule F V) :=
  let _ : DecidablePred (fun L : Submodule F V ↦ Q ≤ L ∧ L ≤ W) := Classical.decPred _
  (grassmann F V ℓ).filter (fun L ↦ Q ≤ L ∧ L ≤ W)

theorem mem_zoomSet {Q W L : Submodule F V} {ℓ : ℕ} :
    L ∈ zoomSet F V Q W ℓ ↔ Module.finrank F L = ℓ ∧ Q ≤ L ∧ L ≤ W := by
  simp [zoomSet, mem_grassmann]

theorem zoomSet_bot_top (ℓ : ℕ) :
    zoomSet F V ⊥ ⊤ ℓ = grassmann F V ℓ := by
  ext L
  simp [mem_zoomSet, mem_grassmann]

/-- Exact cardinality of $\mathsf{Zoom}[Q, W]$: when $Q \subseteq W$ and $\dim Q \le \ell$,
$|\mathsf{Zoom}[Q, W]| = \binom{\dim W - \dim Q}{\ell - \dim Q}_q$. -/
theorem card_zoomSet {Q W : Submodule F V} {ℓ : ℕ}
    (hQW : Q ≤ W) (hQℓ : Module.finrank F Q ≤ ℓ) :
    (zoomSet F V Q W ℓ).card =
      qBinomNat (Fintype.card F) (Module.finrank F W - Module.finrank F Q)
        (ℓ - Module.finrank F Q) := by
  classical
  let Q' : Submodule F W := Q.comap W.subtype
  have hfinQ' : Module.finrank F Q' = Module.finrank F Q := by
    have hmap : Q'.map W.subtype = Q := by
      rw [Submodule.map_comap_eq_of_le]
      simpa using hQW
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hfinQuot :
      Module.finrank F (W ⧸ Q') = Module.finrank F W - Module.finrank F Q := by
    rw [Submodule.finrank_quotient, hfinQ']
  rw [← hfinQuot, ← card_grassmann F (W ⧸ Q') (ℓ - Module.finrank F Q)]
  apply Finset.card_bij (fun L _ ↦ (L.comap W.subtype).map Q'.mkQ)
  · intro L hL
    rw [mem_zoomSet] at hL
    obtain ⟨hdimL, hQL, hLW⟩ := hL
    rw [mem_grassmann]
    have hfinLW : Module.finrank F (L.comap W.subtype) = ℓ := by
      have hmap : (L.comap W.subtype).map W.subtype = L := by
        rw [Submodule.map_comap_eq_of_le]
        simpa using hLW
      rw [← hdimL, ← Submodule.finrank_map_subtype_eq W (L.comap W.subtype), hmap]
    have hQ'le : Q' ≤ L.comap W.subtype := Submodule.comap_mono hQL
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (Q'.mkQ.domRestrict (L.comap W.subtype))
    have hrange : LinearMap.range (Q'.mkQ.domRestrict (L.comap W.subtype)) =
        (L.comap W.subtype).map Q'.mkQ := by
      ext y
      simp [Submodule.mem_map]
    have hker : Module.finrank F (LinearMap.ker (Q'.mkQ.domRestrict (L.comap W.subtype))) =
        Module.finrank F Q := by
      have heq : LinearMap.ker (Q'.mkQ.domRestrict (L.comap W.subtype)) =
          Q'.comap (L.comap W.subtype).subtype := by
        ext ⟨x, hx⟩
        simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [heq]
      have hmap : (Q'.comap (L.comap W.subtype).subtype).map (L.comap W.subtype).subtype = Q' := by
        rw [Submodule.map_comap_eq_of_le]
        simpa using hQ'le
      rw [← hfinQ', ← Submodule.finrank_map_subtype_eq (L.comap W.subtype)
        (Q'.comap (L.comap W.subtype).subtype), hmap]
    rw [hrange, hker, hfinLW] at hrn
    omega
  · intro L₁ hL₁ L₂ hL₂ heq
    rw [mem_zoomSet] at hL₁ hL₂
    have hQ1 : Q' ≤ L₁.comap W.subtype := Submodule.comap_mono hL₁.2.1
    have hQ2 : Q' ≤ L₂.comap W.subtype := Submodule.comap_mono hL₂.2.1
    have hcomap_eq : L₁.comap W.subtype = L₂.comap W.subtype := by
      have h1 : ((L₁.comap W.subtype).map Q'.mkQ).comap Q'.mkQ = L₁.comap W.subtype := by
        rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hQ1]
      have h2 : ((L₂.comap W.subtype).map Q'.mkQ).comap Q'.mkQ = L₂.comap W.subtype := by
        rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hQ2]
      rw [← h1, ← h2, heq]
    have hm1 : (L₁.comap W.subtype).map W.subtype = L₁ := by
      rw [Submodule.map_comap_eq_of_le]; simpa using hL₁.2.2
    have hm2 : (L₂.comap W.subtype).map W.subtype = L₂ := by
      rw [Submodule.map_comap_eq_of_le]; simpa using hL₂.2.2
    rw [← hm1, ← hm2, hcomap_eq]
  · intro K hK
    rw [mem_grassmann] at hK
    let M : Submodule F W := K.comap Q'.mkQ
    let L : Submodule F V := M.map W.subtype
    have hQ'leM : Q' ≤ M := Submodule.le_comap_mkQ (p := Q') K
    have hML : L.comap W.subtype = M := Submodule.comap_map_eq_of_injective W.injective_subtype M
    have hQL : Q ≤ L := by
      intro x hx
      refine ⟨⟨x, hQW hx⟩, hQ'leM hx, rfl⟩
    have hLW : L ≤ W := by
      rintro _ ⟨⟨x, hx⟩, _, rfl⟩
      exact hx
    have hmapK : M.map Q'.mkQ = K := Submodule.map_comap_eq_self (by
      rw [Submodule.range_mkQ]; exact le_top)
    have hdimM : Module.finrank F M = ℓ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Q'.mkQ.domRestrict M)
      have hrange : LinearMap.range (Q'.mkQ.domRestrict M) = K := by
        rw [← hmapK]
        ext y
        simp [Submodule.mem_map]
      have hker : Module.finrank F (LinearMap.ker (Q'.mkQ.domRestrict M)) =
          Module.finrank F Q := by
        have heq : LinearMap.ker (Q'.mkQ.domRestrict M) = Q'.comap M.subtype := by
          ext ⟨x, hx⟩
          simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [heq]
        have hmap : (Q'.comap M.subtype).map M.subtype = Q' := by
          rw [Submodule.map_comap_eq_of_le]; simpa using hQ'leM
        rw [← hfinQ', ← Submodule.finrank_map_subtype_eq M (Q'.comap M.subtype), hmap]
      rw [hrange, hK, hker] at hrn
      omega
    have hdimL : Module.finrank F L = ℓ := by
      rw [← hdimM]
      exact Submodule.finrank_map_subtype_eq W M
    refine ⟨L, (mem_zoomSet F V).mpr ⟨hdimL, hQL, hLW⟩, ?_⟩
    rw [hML, hmapK]

theorem card_zoomSet_pos {Q W : Submodule F V} {ℓ : ℕ}
    (hQW : Q ≤ W) (hQℓ : Module.finrank F Q ≤ ℓ) (hℓW : ℓ ≤ Module.finrank F W) :
    0 < (zoomSet F V Q W ℓ).card := by
  rw [card_zoomSet F V hQW hQℓ]
  exact qBinomNat_pos (by omega)

/-- The uniform measure $\mu(\mathcal{L})$ of a subset $\mathcal{L} \subseteq
\mathsf{Grass}_q(V, \ell)$. -/
noncomputable def grassmannMeasure (ℓ : ℕ) (Lset : Finset (Submodule F V)) : ℝ :=
  ((Lset ∩ grassmann F V ℓ).card : ℝ) / ((grassmann F V ℓ).card : ℝ)

/-- The restricted measure $\mu_{Q, W}(\mathcal{L})$ of $\mathcal{L}$ inside
$\mathsf{Zoom}[Q, W]$. -/
noncomputable def zoomMeasure (ℓ : ℕ) (Q W : Submodule F V)
    (Lset : Finset (Submodule F V)) : ℝ :=
  ((Lset ∩ zoomSet F V Q W ℓ).card : ℝ) / ((zoomSet F V Q W ℓ).card : ℝ)

theorem zoomMeasure_bot_top (ℓ : ℕ) (Lset : Finset (Submodule F V)) :
    zoomMeasure F V ℓ ⊥ ⊤ Lset = grassmannMeasure F V ℓ Lset := by
  simp [zoomMeasure, grassmannMeasure, zoomSet_bot_top]

theorem zoomMeasure_nonneg (ℓ : ℕ) (Q W : Submodule F V) (Lset : Finset (Submodule F V)) :
    0 ≤ zoomMeasure F V ℓ Q W Lset := by
  unfold zoomMeasure
  positivity

theorem zoomMeasure_le_one (ℓ : ℕ) (Q W : Submodule F V) (Lset : Finset (Submodule F V)) :
    zoomMeasure F V ℓ Q W Lset ≤ 1 := by
  unfold zoomMeasure
  by_cases h0 : (zoomSet F V Q W ℓ).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

/-- Codimension of a subspace $W \subseteq V$: $\mathrm{codim}_V(W) = \dim V - \dim W$. -/
noncomputable def codim (W : Submodule F V) : ℕ :=
  Module.finrank F V - Module.finrank F W

omit [Fintype F] [FiniteDimensional F V] in
theorem codim_eq_sub (W : Submodule F V) :
    codim F V W = Module.finrank F V - Module.finrank F W := by rfl

omit [Fintype F] in
theorem codim_add_finrank (W : Submodule F V) :
    codim F V W + Module.finrank F W = Module.finrank F V := by
  exact Nat.sub_add_cancel (Submodule.finrank_le W)

theorem zoomMeasure_eq_div (ℓ : ℕ) (Q W : Submodule F V) (Lset : Finset (Submodule F V)) :
    zoomMeasure F V ℓ Q W Lset =
      ((Lset ∩ zoomSet F V Q W ℓ).card : ℝ) / ((zoomSet F V Q W ℓ).card : ℝ) := by rfl

/-- **Definition**: a family of subspaces $\mathcal{L} \subseteq
\mathsf{Grass}_q(V, \ell)$ is $(r, \varepsilon)$-pseudorandom if for all $Q \subseteq W \subseteq V$
with $\dim(Q) + \mathrm{codim}(W) = r$, $\mu_{Q, W}(\mathcal{L}) \le \varepsilon$. -/
def IsPseudorandom (ℓ r : ℕ) (ε : ℝ) (Lset : Finset (Submodule F V)) : Prop :=
  ∀ Q W : Submodule F V, Q ≤ W → Module.finrank F Q + codim F V W = r →
    zoomMeasure F V ℓ Q W Lset ≤ ε

theorem isPseudorandom_iff {ℓ r : ℕ} {ε : ℝ} {Lset : Finset (Submodule F V)} :
    IsPseudorandom F V ℓ r ε Lset ↔
      ∀ Q W : Submodule F V, Q ≤ W → Module.finrank F Q + codim F V W = r →
        zoomMeasure F V ℓ Q W Lset ≤ ε := Iff.rfl

theorem IsPseudorandom.mono_eps {ℓ r : ℕ} {ε₁ ε₂ : ℝ} {Lset : Finset (Submodule F V)}
    (h : IsPseudorandom F V ℓ r ε₁ Lset) (hε : ε₁ ≤ ε₂) :
    IsPseudorandom F V ℓ r ε₂ Lset :=
  fun Q W hQW hdim ↦ (h Q W hQW hdim).trans hε

/-! ### Subspace Containment Probabilities and Density Bounds -/

/-- The containment probability $p_1(Q, W; j) = \Pr_{L \in \mathsf{Zoom}[Q, V]}[L \subseteq W]$. -/
noncomputable def zoomRatio (Q W : Submodule F V) (j : ℕ) : ℝ :=
  ((zoomSet F V Q W j).card : ℝ) / ((zoomSet F V Q ⊤ j).card : ℝ)

theorem zoomRatio_eq_div (Q W : Submodule F V) (j : ℕ) :
    zoomRatio F V Q W j =
      ((zoomSet F V Q W j).card : ℝ) / ((zoomSet F V Q ⊤ j).card : ℝ) := by rfl

theorem zoomRatio_nonneg (Q W : Submodule F V) (j : ℕ) :
    0 ≤ zoomRatio F V Q W j := by
  unfold zoomRatio; positivity

/-- Exact product formula for `zoomRatio F V Q W j` in terms of $q$, $\dim V$, $\dim Q$,
$\mathrm{codim}(W)$, and $j$. -/
theorem zoomRatio_eq_prod {Q W : Submodule F V} {j : ℕ}
    (hQW : Q ≤ W) (hQj : Module.finrank F Q ≤ j) (hjV : j ≤ Module.finrank F V) :
    zoomRatio F V Q W j =
      ∏ i ∈ Finset.range (j - Module.finrank F Q),
        (((Fintype.card F : ℝ) ^ (Module.finrank F W - Module.finrank F Q) -
            (Fintype.card F : ℝ) ^ i) /
          ((Fintype.card F : ℝ) ^ (Module.finrank F V - Module.finrank F Q) -
            (Fintype.card F : ℝ) ^ i)) := by
  unfold zoomRatio
  rw [card_zoomSet F V hQW hQj, card_zoomSet F V le_top hQj, finrank_top]
  rw [qBinomNat_cast_eq_prod_div Fintype.one_lt_card,
    qBinomNat_cast_eq_prod_div Fintype.one_lt_card]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi_lt : i < j - Module.finrank F Q := Finset.mem_range.mp hi
  have hqR : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hne : (Fintype.card F : ℝ) ^ (j - Module.finrank F Q) - (Fintype.card F : ℝ) ^ i ≠ 0 := by
    have hlt : (Fintype.card F : ℝ) ^ i < (Fintype.card F : ℝ) ^ (j - Module.finrank F Q) :=
      pow_lt_pow_right₀ hqR hi_lt
    linarith
  have hneV :
      (Fintype.card F : ℝ) ^ (Module.finrank F V - Module.finrank F Q) -
        (Fintype.card F : ℝ) ^ i ≠ 0 := by
    have hlt :
        (Fintype.card F : ℝ) ^ i <
          (Fintype.card F : ℝ) ^ (Module.finrank F V - Module.finrank F Q) :=
      pow_lt_pow_right₀ hqR (by omega)
    linarith
  field_simp [hne, hneV]

/-- Exact negative correlation $p_2 \le p_1^2$:
for subspaces $W_1, W_2 \supseteq Q$ of codimension $r$ whose intersection $W_1 \cap W_2$ has
codimension $2r$, we have
$\Pr_{L \in \mathsf{Zoom}[Q,V]}[L \subseteq W_1 \cap W_2] \le
\Pr_{L \in \mathsf{Zoom}[Q,V]}[L \subseteq W_1]^2$. -/
theorem zoomRatio_inf_le_sq {Q W₁ W₂ : Submodule F V} {r j : ℕ}
    (hQW₁ : Q ≤ W₁) (hQW₂ : Q ≤ W₂) (hQj : Module.finrank F Q ≤ j)
    (hjW : j + 2 * r ≤ Module.finrank F V)
    (hW₁ : codim F V W₁ = r) (hW₁₂ : codim F V (W₁ ⊓ W₂) = 2 * r) :
    zoomRatio F V Q (W₁ ⊓ W₂) j ≤ zoomRatio F V Q W₁ j ^ 2 := by
  have hfinW₁ : Module.finrank F W₁ = Module.finrank F V - r := by
    have hle : Module.finrank F W₁ ≤ Module.finrank F V := Submodule.finrank_le W₁
    unfold codim at hW₁
    omega
  have hfinW₁₂ : Module.finrank F (W₁ ⊓ W₂ : Submodule F V) = Module.finrank F V - 2 * r := by
    have hle : Module.finrank F (W₁ ⊓ W₂ : Submodule F V) ≤ Module.finrank F V :=
      Submodule.finrank_le (W₁ ⊓ W₂)
    unfold codim at hW₁₂
    omega
  rw [zoomRatio_eq_prod F V (le_inf hQW₁ hQW₂) hQj (by omega),
    zoomRatio_eq_prod F V hQW₁ hQj (by omega), ← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro i hi
    have hi_lt : i < j - Module.finrank F Q := Finset.mem_range.mp hi
    have hqR : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
    have hnum : 0 ≤ (Fintype.card F : ℝ) ^ (Module.finrank F (W₁ ⊓ W₂ : Submodule F V) -
        Module.finrank F Q) - (Fintype.card F : ℝ) ^ i := by
      have hle : i ≤ Module.finrank F (W₁ ⊓ W₂ : Submodule F V) - Module.finrank F Q := by
        rw [hfinW₁₂]; omega
      linarith [pow_le_pow_right₀ (le_of_lt hqR) hle]
    have hden : 0 < (Fintype.card F : ℝ) ^ (Module.finrank F V - Module.finrank F Q) -
        (Fintype.card F : ℝ) ^ i := by
      linarith [pow_lt_pow_right₀ hqR (show i < Module.finrank F V - Module.finrank F Q by omega)]
    exact div_nonneg hnum (le_of_lt hden)
  · intro i hi
    have hi_lt : i < j - Module.finrank F Q := Finset.mem_range.mp hi
    have hqR : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
    set q : ℝ := (Fintype.card F : ℝ)
    set m : ℕ := Module.finrank F V - Module.finrank F Q
    have h1 : Module.finrank F W₁ - Module.finrank F Q = m - r := by rw [hfinW₁]; omega
    have h2 : Module.finrank F (W₁ ⊓ W₂ : Submodule F V) - Module.finrank F Q = m - 2 * r := by
      rw [hfinW₁₂]; omega
    rw [h1, h2]
    have hden_pos : 0 < q ^ m - q ^ i := by
      linarith [pow_lt_pow_right₀ hqR (show i < m by omega)]
    rw [div_pow, div_le_div_iff₀ hden_pos (sq_pos_of_pos hden_pos)]
    -- Reduce `(q^(m - 2r) - q^i) * (q^m - q^i)^2 ≤ (q^(m - r) - q^i)^2 * (q^m - q^i)`.
    have hgoal : (q ^ (m - 2 * r) - q ^ i) * (q ^ m - q ^ i) ≤ (q ^ (m - r) - q ^ i) ^ 2 := by
      have hm1 : m = (m - 2 * r) + 2 * r := by omega
      have hm2 : m - r = (m - 2 * r) + r := by omega
      rw [hm2, pow_add]
      have hqm : q ^ m = q ^ (m - 2 * r) * (q ^ r) ^ 2 := by
        conv_lhs => rw [hm1]
        rw [pow_add, mul_comm 2 r, pow_mul]
      rw [hqm]
      have hdiff :
          (q ^ (m - 2 * r) * q ^ r - q ^ i) ^ 2 -
            (q ^ (m - 2 * r) - q ^ i) * (q ^ (m - 2 * r) * (q ^ r) ^ 2 - q ^ i) =
            q ^ (m - 2 * r) * q ^ i * (q ^ r - 1) ^ 2 := by ring
      have hnonneg : 0 ≤ q ^ (m - 2 * r) * q ^ i * (q ^ r - 1) ^ 2 := by positivity
      linarith
    nlinarith [hden_pos]

/-- Helper bound: each factor `(q^(m-r) - q^i) / (q^m - q^i)` lies in `[q^(-r) - q^(i-m), q^(-r)]`
and satisfies `q^(m-r) - q^i ≤ q^(-r) * (q^m - q^i)`. -/
private theorem factor_le_inv_pow {q : ℝ} (hq : 1 < q) {m r i : ℕ} (hi : i < m) (hrm : r ≤ m) :
    (q ^ (m - r) - q ^ i) / (q ^ m - q ^ i) ≤ (q ^ r)⁻¹ := by
  have hden : 0 < q ^ m - q ^ i := by linarith [pow_lt_pow_right₀ hq hi]
  have hqr : 0 < q ^ r := by positivity
  rw [div_le_iff₀ hden, mul_comm (q ^ r)⁻¹, ← div_eq_mul_inv, le_div_iff₀ hqr]
  have hm : q ^ (m - r) * q ^ r = q ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hrm]
  have hqi : q ^ i ≤ q ^ i * q ^ r := by
    have h1 : (1 : ℝ) ≤ q ^ r := one_le_pow₀ (le_of_lt hq)
    nlinarith [pow_pos (show 0 < q by linarith) i]
  nlinarith

/-- **Zoom-ratio density approximation**:
for $Q \subseteq W \subseteq V$ with $\dim(Q) = a$, $\mathrm{codim}_V(W) = r$,
and $a \le j \le \dim V$, $|p_1 - q^{-r(j-a)}| \le q^j / |V|$. -/
theorem abs_zoomRatio_sub_pow_le {Q W : Submodule F V} {r j : ℕ}
    (hQW : Q ≤ W) (hQj : Module.finrank F Q ≤ j) (hjW : j + r ≤ Module.finrank F V)
    (hW : codim F V W = r) :
    |zoomRatio F V Q W j - ((Fintype.card F : ℝ) ^ (r * (j - Module.finrank F Q)))⁻¹| ≤
      (Fintype.card F : ℝ) ^ j / (Fintype.card F : ℝ) ^ Module.finrank F V := by
  set q : ℝ := (Fintype.card F : ℝ)
  set n : ℕ := Module.finrank F V
  set a : ℕ := Module.finrank F Q
  set d : ℕ := j - a
  have hq : (1 : ℝ) < q := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := by linarith
  have hfinW : Module.finrank F W = n - r := by
    have hle : Module.finrank F W ≤ n := Submodule.finrank_le W
    unfold codim at hW
    omega
  rw [zoomRatio_eq_prod F V hQW hQj (by omega)]
  have hWsub : Module.finrank F W - a = (n - a) - r := by rw [hfinW]; omega
  rw [hWsub]
  -- Upper bound: `zoomRatio ≤ (q ^ (r * d))⁻¹`.
  have hupper :
      ∏ i ∈ Finset.range d, ((q ^ ((n - a) - r) - q ^ i) / (q ^ (n - a) - q ^ i)) ≤
        (q ^ (r * d))⁻¹ := by
    have hrhs : (q ^ (r * d))⁻¹ = ∏ _i ∈ Finset.range d, (q ^ r)⁻¹ := by
      rw [Finset.prod_const, Finset.card_range, pow_mul, inv_pow]
    rw [hrhs]
    apply Finset.prod_le_prod₀
    · intro i hi
      have hil : i < d := Finset.mem_range.mp hi
      have hnum : 0 ≤ q ^ ((n - a) - r) - q ^ i := by
        linarith [pow_le_pow_right₀ (le_of_lt hq) (show i ≤ (n - a) - r by omega)]
      have hden : 0 < q ^ (n - a) - q ^ i := by
        linarith [pow_lt_pow_right₀ hq (show i < n - a by omega)]
      exact div_nonneg hnum (le_of_lt hden)
    · intro i hi
      have hil : i < d := Finset.mem_range.mp hi
      exact factor_le_inv_pow hq (by omega) (by omega)
  have hlower :
      (q ^ (r * d))⁻¹ -
          ∏ i ∈ Finset.range d, ((q ^ ((n - a) - r) - q ^ i) / (q ^ (n - a) - q ^ i)) ≤
        q ^ j / q ^ n := by
    have hstep1 :
        ∏ i ∈ Finset.range d, ((q ^ r)⁻¹ - q ^ i / q ^ (n - a)) ≤
          ∏ i ∈ Finset.range d, ((q ^ ((n - a) - r) - q ^ i) / (q ^ (n - a) - q ^ i)) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        have hil : i < d := Finset.mem_range.mp hi
        rw [sub_nonneg, div_le_iff₀ (by positivity), mul_comm (q ^ r)⁻¹, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity)]
        have hle : i + r ≤ n - a := by omega
        have h1 : q ^ i * q ^ r ≤ q ^ (n - a) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ (le_of_lt hq) hle
        linarith
      · intro i hi
        have hil : i < d := Finset.mem_range.mp hi
        have hden1 : 0 < q ^ (n - a) - q ^ i := by
          linarith [pow_lt_pow_right₀ hq (show i < n - a by omega)]
        have hrew :
            (q ^ r)⁻¹ - q ^ i / q ^ (n - a) = (q ^ ((n - a) - r) - q ^ i) / q ^ (n - a) := by
          have hm : q ^ ((n - a) - r) * q ^ r = q ^ (n - a) := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          field_simp [ne_of_gt (pow_pos hq0 r), ne_of_gt (pow_pos hq0 (n - a))]
          linarith
        rw [hrew]
        have hnum_nn : 0 ≤ q ^ ((n - a) - r) - q ^ i := by
          linarith [pow_le_pow_right₀ (le_of_lt hq) (show i ≤ (n - a) - r by omega)]
        exact div_le_div_of_nonneg_left hnum_nn hden1 (by linarith [pow_pos hq0 i])
    have htelescope : ∀ (k : ℕ) (A B : ℕ → ℝ),
        (∀ i < k, 0 ≤ B i) → (∀ i < k, B i ≤ A i) → (∀ i < k, A i ≤ 1) →
        ∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i ≤
          ∑ i ∈ Finset.range k, (A i - B i) := by
      intro k A B hB hBA hA
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
        have hAk : 0 ≤ A k := le_trans (hB k (Nat.lt_succ_self k)) (hBA k (Nat.lt_succ_self k))
        have hAk1 : A k ≤ 1 := hA k (Nat.lt_succ_self k)
        have hBk : 0 ≤ B k := hB k (Nat.lt_succ_self k)
        have hprodB_le_one : ∏ i ∈ Finset.range k, B i ≤ 1 := by
          calc ∏ i ∈ Finset.range k, B i
              ≤ ∏ _i ∈ Finset.range k, (1 : ℝ) := by
                apply Finset.prod_le_prod₀
                · intro i hi
                  exact hB i (Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k))
                · intro i hi
                  have hil := Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k)
                  exact le_trans (hBA i hil) (hA i hil)
            _ = 1 := by simp
        have hprod_diff :
            0 ≤ ∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i := by
          rw [sub_nonneg]
          apply Finset.prod_le_prod₀
          · intro i hi; exact hB i (Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k))
          · intro i hi; exact hBA i (Nat.lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self k))
        have hih := ih
          (fun i hi ↦ hB i (Nat.lt_trans hi (Nat.lt_succ_self k)))
          (fun i hi ↦ hBA i (Nat.lt_trans hi (Nat.lt_succ_self k)))
          (fun i hi ↦ hA i (Nat.lt_trans hi (Nat.lt_succ_self k)))
        have h1 : (∏ i ∈ Finset.range k, A i) * A k - (∏ i ∈ Finset.range k, B i) * B k =
            (∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i) * A k +
              (∏ i ∈ Finset.range k, B i) * (A k - B k) := by ring
        rw [h1]
        have h2 : (∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i) * A k ≤
            ∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i := by nlinarith
        have h3 : (∏ i ∈ Finset.range k, B i) * (A k - B k) ≤ A k - B k := by
          have hABk : 0 ≤ A k - B k := sub_nonneg.mpr (hBA k (Nat.lt_succ_self k))
          nlinarith
        linarith
    have htele := htelescope d
      (fun _ ↦ (q ^ r)⁻¹)
      (fun i ↦ (q ^ r)⁻¹ - q ^ i / q ^ (n - a))
      (by
        intro i hi
        rw [sub_nonneg, div_le_iff₀ (by positivity), mul_comm (q ^ r)⁻¹, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity)]
        have hle : i + r ≤ n - a := by omega
        have h1 : q ^ i * q ^ r ≤ q ^ (n - a) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (le_of_lt hq) hle
        linarith)
      (by
        intro i _
        linarith [div_nonneg (pow_nonneg (le_of_lt hq0) i) (pow_nonneg (le_of_lt hq0) (n - a))])
      (by
        intro _ _
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_of_lt hq)))
    have hconst : ∏ _i ∈ Finset.range d, (q ^ r)⁻¹ = (q ^ (r * d))⁻¹ := by
      rw [Finset.prod_const, Finset.card_range, pow_mul, inv_pow]
    rw [hconst] at htele
    have hsum_simp :
        ∑ i ∈ Finset.range d, ((q ^ r)⁻¹ - ((q ^ r)⁻¹ - q ^ i / q ^ (n - a))) =
          (∑ i ∈ Finset.range d, q ^ i) / q ^ (n - a) := by
      simp only [sub_sub_cancel]
      rw [Finset.sum_div]
    rw [hsum_simp] at htele
    have hq2 : (2 : ℝ) ≤ q := by
      have h2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      exact Nat.ofNat_le_cast.mpr h2
    have hgeom : ∑ i ∈ Finset.range d, q ^ i ≤ q ^ d := by
      have hgeom' : ∀ k : ℕ, ∑ i ∈ Finset.range k, q ^ i ≤ q ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, pow_succ]
          nlinarith [pow_pos hq0 k]
      linarith [hgeom' d]
    have hdiv_le : (∑ i ∈ Finset.range d, q ^ i) / q ^ (n - a) ≤ q ^ j / q ^ n := by
      calc (∑ i ∈ Finset.range d, q ^ i) / q ^ (n - a)
          ≤ q ^ d / q ^ (n - a) := div_le_div_of_nonneg_right hgeom (by positivity)
        _ = (q ^ d * q ^ a) / (q ^ (n - a) * q ^ a) := by
            rw [mul_div_mul_right _ _ (ne_of_gt (pow_pos hq0 a))]
        _ = q ^ j / q ^ n := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel hQj,
              Nat.sub_add_cancel (le_trans hQj (by omega))]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · have hpos : 0 ≤ q ^ j / q ^ n := by positivity
    linarith

end Grassmannian

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness on $\mathbb{F}_2^4$: $|\mathsf{Grass}_2(\mathbb{F}_2^4, 2)| =
\binom{4}{2}_2 = 35$. -/
theorem card_grassmann_zmod_two_fin_four_two :
    (grassmann (ZMod 2) (Fin 4 → ZMod 2) 2).card = 35 := by
  rw [card_grassmann, Module.finrank_fin_fun, ZMod.card]
  decide

end CslibFrontier.LinearAlgebra

end
