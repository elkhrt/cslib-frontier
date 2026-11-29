module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bipartite Spectral Sampling and Adjoint Operators

This module develops normalized adjacency operators, stationary `L₂` inner products and norms,
second singular value bounds, adjoint duality, and the two-sided bipartite spectral sampling
(expander mixing) lemma for finite biregular bipartite graphs.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.IsBiregular`: `(degA, degB)`-biregularity of a finite
  bipartite relation.
* `CslibFrontier.Foundations.Combinatorics.bipartiteOp`, `bipartiteOpAdj`: normalized bipartite
  averaging operators `T : L₂(A) → L₂(B)` and `T* : L₂(B) → L₂(A)`.
* `CslibFrontier.Foundations.Combinatorics.HasSecondSingularValueLe`: spectral gap bound
  `‖T F‖₂² ≤ lam² · ‖F‖₂²` on mean-zero functions.

## Main results

* `l2Inner_bipartiteOp`: adjointness `⟨T F, G⟩ = ⟨F, T* G⟩` on biregular graphs.
* `hasSecondSingularValueLe_iff_adj`: second singular value duality between `T` and `T*`.
* `spectral_sampling`, `spectral_sampling_right`: bipartite spectral sampling bounds
  `|E_{a ∈ S, b ~ a}[G(b)] - E_{b ∈ B}[G(b)]| ≤ lam / √(|S| / |A|)` for `[0, 1]`-valued functions.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

open Finset Function
open scoped BigOperators

section SpectralSampling

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Stationary expectation `E_{x ∈ X}[f(x)]` with respect to the uniform distribution. -/
@[expose] noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  (∑ x : X, f x) / (Fintype.card X : ℝ)

/-- Stationary `L₂` inner product `⟨f, g⟩ = E_{x ∈ X}[f(x) g(x)]`. -/
@[expose] noncomputable def l2Inner {X : Type*} [Fintype X] (f g : X → ℝ) : ℝ :=
  avg fun x => f x * g x

/-- Squared stationary `L₂` norm `‖f‖₂² = E_{x ∈ X}[f(x)²]`. -/
@[expose] noncomputable def l2NormSq {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  l2Inner f f

/-- Stationary `L₂` norm `‖f‖₂ = √(E_{x ∈ X}[f(x)²])`. -/
@[expose] noncomputable def l2Norm {X : Type*} [Fintype X] (f : X → ℝ) : ℝ :=
  Real.sqrt (l2NormSq f)

/-- A bipartite relation `adj : A → B → Prop` is `(degA, degB)`-biregular if every `a : A` has
`degA > 0` neighbors in `B` and every `b : B` has `degB > 0` neighbors in `A`. -/
structure IsBiregular (adj : A → B → Prop) [DecidableRel adj] (degA degB : ℕ) : Prop where
  /-- Left degree is positive. -/
  degA_pos : 0 < degA
  /-- Right degree is positive. -/
  degB_pos : 0 < degB
  /-- Every left vertex has degree `degA`. -/
  left_deg : ∀ a : A, (Finset.univ.filter fun b : B => adj a b).card = degA
  /-- Every right vertex has degree `degB`. -/
  right_deg : ∀ b : B, (Finset.univ.filter fun a : A => adj a b).card = degB

/-- Double-counting edge identity for a biregular graph: `|A| * degA = |B| * degB`. -/
theorem IsBiregular.card_mul_eq {adj : A → B → Prop} [DecidableRel adj] {degA degB : ℕ}
    (h : IsBiregular adj degA degB) :
    Fintype.card A * degA = Fintype.card B * degB := by
  have h1 : ∑ a : A, (Finset.univ.filter fun b : B => adj a b).card =
      ∑ b : B, (Finset.univ.filter fun a : A => adj a b).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  simp only [h.left_deg, h.right_deg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  exact h1

/-- Normalized adjacency operator `T : L₂(A) → L₂(B)` given by `(T F)(b) = E_{a ~ b}[F(a)]`. -/
@[expose] noncomputable def bipartiteOp (adj : A → B → Prop) [DecidableRel adj] (F : A → ℝ)
    (b : B) : ℝ :=
  (∑ a ∈ Finset.univ.filter fun a : A => adj a b, F a) /
    ((Finset.univ.filter fun a : A => adj a b).card : ℝ)

/-- Adjoint normalized operator `T* : L₂(B) → L₂(A)` given by `(T* G)(a) = E_{b ~ a}[G(b)]`. -/
@[expose] noncomputable def bipartiteOpAdj (adj : A → B → Prop) [DecidableRel adj] (G : B → ℝ)
    (a : A) : ℝ :=
  (∑ b ∈ Finset.univ.filter fun b : B => adj a b, G b) /
    ((Finset.univ.filter fun b : B => adj a b).card : ℝ)

/-- Second singular value bound `λ(adj) ≤ lam` for a bipartite adjacency operator:
for every mean-zero `F : A → ℝ`, `‖T F‖₂² ≤ lam² · ‖F‖₂²`. -/
@[expose] def HasSecondSingularValueLe (adj : A → B → Prop) [DecidableRel adj] (lam : ℝ) : Prop :=
  0 ≤ lam ∧ ∀ F : A → ℝ, avg F = 0 → l2NormSq (bipartiteOp adj F) ≤ lam ^ 2 * l2NormSq F

/-- Cauchy–Schwarz for the stationary `L₂` inner product. -/
theorem l2Inner_sq_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    (l2Inner f g) ^ 2 ≤ l2NormSq f * l2NormSq g := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [l2Inner, l2NormSq, avg, h0]
  · have hN : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 hpos
    unfold l2NormSq l2Inner avg
    rw [div_pow, div_mul_div_comm, ← sq]
    gcongr
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

/-- Cauchy–Schwarz in `l2Norm` form: `|⟨f, g⟩| ≤ ‖f‖₂ · ‖g‖₂`. -/
theorem abs_l2Inner_le {X : Type*} [Fintype X] (f g : X → ℝ) :
    |l2Inner f g| ≤ l2Norm f * l2Norm g := by
  have h1 : 0 ≤ l2NormSq f := by
    unfold l2NormSq l2Inner avg
    exact div_nonneg (Finset.sum_nonneg fun x _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ l2NormSq g := by
    unfold l2NormSq l2Inner avg
    exact div_nonneg (Finset.sum_nonneg fun x _ => mul_self_nonneg _) (Nat.cast_nonneg _)
  unfold l2Norm
  rw [← Real.sqrt_mul h1, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (l2Inner_sq_le f g)

/-- Adjoint identity for a biregular bipartite graph: `⟨T F, G⟩ = ⟨F, T* G⟩`. -/
theorem l2Inner_bipartiteOp
    {adj : A → B → Prop} [DecidableRel adj] {degA degB : ℕ}
    (hreg : IsBiregular adj degA degB) (F : A → ℝ) (G : B → ℝ) :
    l2Inner (bipartiteOp adj F) G = l2Inner F (bipartiteOpAdj adj G) := by
  have hcnt : (Fintype.card A : ℝ) * (degA : ℝ) = (Fintype.card B : ℝ) * (degB : ℝ) := by
    exact_mod_cast hreg.card_mul_eq
  unfold l2Inner avg bipartiteOpAdj bipartiteOp
  simp only [hreg.left_deg, hreg.right_deg]
  have hL : (∑ b : B, (∑ a ∈ Finset.univ.filter fun a => adj a b, F a) / (degB : ℝ) * G b) =
      (∑ b : B, ∑ a : A, if adj a b then F a * G b else 0) / (degB : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_filter]
  have hR : (∑ a : A, F a * ((∑ b ∈ Finset.univ.filter fun b => adj a b, G b) / (degA : ℝ))) =
      (∑ a : A, ∑ b : B, if adj a b then F a * G b else 0) / (degA : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_filter]
  rw [hL, hR, Finset.sum_comm, div_div, div_div, mul_comm (degB : ℝ), mul_comm (degA : ℝ), hcnt]

/-- `bipartiteOp` preserves constant functions on a biregular graph. -/
theorem bipartiteOp_const {adj : A → B → Prop} [DecidableRel adj] {degA degB : ℕ}
    (hreg : IsBiregular adj degA degB) (c : ℝ) :
    bipartiteOp adj (fun _ => c) = fun _ => c := by
  funext b
  have hdB : (degB : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hreg.degB_pos.ne'
  unfold bipartiteOp
  simp only [hreg.right_deg, Finset.sum_const, nsmul_eq_mul]
  field_simp [hdB]

/-- `bipartiteOpAdj` preserves constant functions on a biregular graph. -/
theorem bipartiteOpAdj_const {adj : A → B → Prop} [DecidableRel adj] {degA degB : ℕ}
    (hreg : IsBiregular adj degA degB) (c : ℝ) :
    bipartiteOpAdj adj (fun _ => c) = fun _ => c := by
  funext a
  have hdA : (degA : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hreg.degA_pos.ne'
  unfold bipartiteOpAdj
  simp only [hreg.left_deg, Finset.sum_const, nsmul_eq_mul]
  field_simp [hdA]

/-- `bipartiteOp` preserves the stationary average on a biregular graph. -/
theorem avg_bipartiteOp {adj : A → B → Prop} [DecidableRel adj]
    {degA degB : ℕ} (hreg : IsBiregular adj degA degB) (F : A → ℝ) :
    avg (bipartiteOp adj F) = avg F := by
  have h1 := l2Inner_bipartiteOp hreg F (fun _ => 1)
  rw [bipartiteOpAdj_const hreg 1] at h1
  simpa only [l2Inner, mul_one] using h1

/-- `bipartiteOpAdj` preserves the stationary average on a biregular graph. -/
theorem avg_bipartiteOpAdj {adj : A → B → Prop} [DecidableRel adj]
    {degA degB : ℕ} (hreg : IsBiregular adj degA degB) (G : B → ℝ) :
    avg (bipartiteOpAdj adj G) = avg G := by
  have h1 := l2Inner_bipartiteOp hreg (fun _ => 1) G
  rw [bipartiteOp_const hreg 1] at h1
  simpa only [l2Inner, one_mul] using h1.symm

/-- Second singular value duality: for a biregular bipartite graph, `λ(adj) ≤ lam` iff the
adjoint operator satisfies `‖T* G‖₂² ≤ lam² ‖G‖₂²` on mean-zero functions `G : B → ℝ`. -/
theorem hasSecondSingularValueLe_iff_adj
    {adj : A → B → Prop} [DecidableRel adj] {degA degB : ℕ}
    (hreg : IsBiregular adj degA degB) {lam : ℝ} :
    HasSecondSingularValueLe adj lam ↔
      (0 ≤ lam ∧ ∀ G : B → ℝ, avg G = 0 →
        l2NormSq (bipartiteOpAdj adj G) ≤ lam ^ 2 * l2NormSq G) := by
  constructor
  · rintro ⟨hlam, hbound⟩
    refine ⟨hlam, fun G hG => ?_⟩
    let F : A → ℝ := bipartiteOpAdj adj G
    have hFavg : avg F = 0 := by rw [avg_bipartiteOpAdj hreg G, hG]
    have hinner : l2NormSq F = l2Inner (bipartiteOp adj F) G := by
      rw [l2Inner_bipartiteOp hreg F G]; rfl
    have hcs : (l2NormSq F) ^ 2 ≤ l2NormSq (bipartiteOp adj F) * l2NormSq G := by
      rw [hinner]; exact l2Inner_sq_le (bipartiteOp adj F) G
    have hTF : l2NormSq (bipartiteOp adj F) ≤ lam ^ 2 * l2NormSq F := hbound F hFavg
    have hF0 : 0 ≤ l2NormSq F := by
      unfold l2NormSq l2Inner avg
      exact div_nonneg (Finset.sum_nonneg fun x _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    have hG0 : 0 ≤ l2NormSq G := by
      unfold l2NormSq l2Inner avg
      exact div_nonneg (Finset.sum_nonneg fun y _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    rcases eq_or_lt_of_le hF0 with hzero | hpos
    · rw [← hzero]; positivity
    · have hmul : (l2NormSq F) ^ 2 ≤ (lam ^ 2 * l2NormSq F) * l2NormSq G :=
        hcs.trans (mul_le_mul_of_nonneg_right hTF hG0)
      nlinarith
  · rintro ⟨hlam, hbound⟩
    refine ⟨hlam, fun F hF => ?_⟩
    let G : B → ℝ := bipartiteOp adj F
    have hGavg : avg G = 0 := by rw [avg_bipartiteOp hreg F, hF]
    have hinner : l2NormSq G = l2Inner F (bipartiteOpAdj adj G) := by
      rw [← l2Inner_bipartiteOp hreg F G]; rfl
    have hcs : (l2NormSq G) ^ 2 ≤ l2NormSq F * l2NormSq (bipartiteOpAdj adj G) := by
      rw [hinner]; exact l2Inner_sq_le F (bipartiteOpAdj adj G)
    have hTG : l2NormSq (bipartiteOpAdj adj G) ≤ lam ^ 2 * l2NormSq G := hbound G hGavg
    have hF0 : 0 ≤ l2NormSq F := by
      unfold l2NormSq l2Inner avg
      exact div_nonneg (Finset.sum_nonneg fun x _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    have hG0 : 0 ≤ l2NormSq G := by
      unfold l2NormSq l2Inner avg
      exact div_nonneg (Finset.sum_nonneg fun y _ => mul_self_nonneg _) (Nat.cast_nonneg _)
    rcases eq_or_lt_of_le hG0 with hzero | hpos
    · rw [← hzero]; positivity
    · have hmul : (l2NormSq G) ^ 2 ≤ l2NormSq F * (lam ^ 2 * l2NormSq G) :=
        hcs.trans (mul_le_mul_of_nonneg_left hTG hF0)
      nlinarith

/-- Bipartite spectral sampling (expander mixing) lemma:
Let `adj` be a biregular bipartite graph with second singular value at most `lam`, let `S ⊆ A`
be nonempty of fractional size `ε = |S| / |A|`, and let `G : B → ℝ` satisfy `0 ≤ G b ≤ 1`.
Then `|E_{a ∈ S, b ~ a}[G(b)] - E_{b ∈ B}[G(b)]| ≤ lam / √ε`. -/
theorem spectral_sampling [Nonempty A] [Nonempty B]
    {adj : A → B → Prop} [DecidableRel adj] {degA degB : ℕ}
    (hreg : IsBiregular adj degA degB) {lam : ℝ} (hlam : HasSecondSingularValueLe adj lam)
    {S : Finset A} (hS : S.Nonempty) (G : B → ℝ) (hG : ∀ b : B, 0 ≤ G b ∧ G b ≤ 1) :
    |(∑ a ∈ S, bipartiteOpAdj adj G a) / (S.card : ℝ) - avg G| ≤
      lam / Real.sqrt ((S.card : ℝ) / (Fintype.card A : ℝ)) := by
  classical
  set ε : ℝ := (S.card : ℝ) / (Fintype.card A : ℝ)
  have hApos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have hSpos : (0 : ℝ) < S.card := Nat.cast_pos.2 (Finset.card_pos.2 hS)
  have hεpos : 0 < ε := div_pos hSpos hApos
  let F : A → ℝ := fun a => if a ∈ S then 1 else 0
  have hFavg : avg F = ε := by
    unfold avg; simp [F, ε]
  have hLHS : (∑ a ∈ S, bipartiteOpAdj adj G a) / (S.card : ℝ) =
      l2Inner (bipartiteOp adj F) G / ε := by
    rw [l2Inner_bipartiteOp hreg F G]
    unfold l2Inner avg
    have hsum : (∑ a : A, F a * bipartiteOpAdj adj G a) = ∑ a ∈ S, bipartiteOpAdj adj G a := by
      simp [F]
    rw [hsum]
    dsimp only [ε]
    field_simp [hApos.ne', hSpos.ne']
  let F' : A → ℝ := fun a => F a - ε
  let G' : B → ℝ := fun b => G b - avg G
  have hF'avg : avg F' = 0 := by
    unfold avg
    simp only [F', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      sub_div]
    rw [mul_div_cancel_left₀ _ hApos.ne']
    exact sub_eq_zero.2 hFavg
  have hTF_split : ∀ b : B, bipartiteOp adj F b = bipartiteOp adj F' b + ε := by
    intro b
    have hdB : (degB : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hreg.degB_pos.ne'
    unfold bipartiteOp
    simp only [F', hreg.right_deg, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sub_div]
    field_simp [hdB]
    ring
  have hinner_split :
      l2Inner (bipartiteOp adj F) G = ε * avg G + l2Inner (bipartiteOp adj F') G' := by
    have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
    have hTF'avg : avg (bipartiteOp adj F') = 0 := by rw [avg_bipartiteOp hreg, hF'avg]
    unfold l2Inner avg at hTF'avg ⊢
    simp only [hTF_split, G']
    have hexp : ∑ b : B, (bipartiteOp adj F' b + ε) * G b =
        (∑ b : B, bipartiteOp adj F' b * (G b - avg G)) +
          avg G * (∑ b : B, bipartiteOp adj F' b) + ε * (∑ b : B, G b) := by
      have hpoint : ∀ b : B, (bipartiteOp adj F' b + ε) * G b =
          bipartiteOp adj F' b * (G b - avg G) + avg G * bipartiteOp adj F' b + ε * G b := by
        intro b; ring
      simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum0 : ∑ b : B, bipartiteOp adj F' b = 0 :=
      (div_eq_zero_iff.1 hTF'avg).resolve_right hBpos.ne'
    rw [hexp, hsum0, mul_zero, add_zero, add_div, mul_div_assoc, add_comm]
  have hdiff : (∑ a ∈ S, bipartiteOpAdj adj G a) / (S.card : ℝ) - avg G =
      l2Inner (bipartiteOp adj F') G' / ε := by
    rw [hLHS, hinner_split, add_div, mul_div_cancel_left₀ _ hεpos.ne', add_sub_cancel_left]
  rw [hdiff, abs_div, abs_of_pos hεpos]
  have hF'norm : l2NormSq F' ≤ ε := by
    unfold l2NormSq l2Inner avg
    have hsq : ∑ a : A, F' a * F' a = (S.card : ℝ) - ε ^ 2 * (Fintype.card A : ℝ) := by
      have hpoint : ∀ a : A, F' a * F' a = F a - 2 * ε * F a + ε ^ 2 := by
        intro a; dsimp only [F', F]; split_ifs <;> ring
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsumF : ∑ a : A, F a = (S.card : ℝ) := by simp [F]
      rw [hsumF]
      have hεA : ε * (Fintype.card A : ℝ) = (S.card : ℝ) := by
        dsimp only [ε]; field_simp [hApos.ne']
      nlinarith
    rw [hsq, sub_div, mul_div_cancel_right₀ _ hApos.ne']
    have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
    dsimp only [ε] at hε2 ⊢
    linarith
  have hG'norm : l2NormSq G' ≤ 1 := by
    have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
    have hμ0 : 0 ≤ avg G := div_nonneg (Finset.sum_nonneg fun b _ => (hG b).1) hBpos.le
    have hμ1 : avg G ≤ 1 := by
      rw [avg, div_le_one hBpos]
      calc ∑ b : B, G b ≤ ∑ _b : B, (1 : ℝ) := Finset.sum_le_sum fun b _ => (hG b).2
        _ = (Fintype.card B : ℝ) := by simp
    unfold l2NormSq l2Inner avg
    rw [div_le_one hBpos]
    calc ∑ b : B, G' b * G' b ≤ ∑ _b : B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hb0 := (hG b).1
          have hb1 := (hG b).2
          have habs : |G b - avg G| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
          dsimp only [G']
          nlinarith [sq_abs (G b - avg G)]
      _ = (Fintype.card B : ℝ) := by simp
  have hcs := abs_l2Inner_le (bipartiteOp adj F') G'
  have hTF' : l2Norm (bipartiteOp adj F') ≤ lam * Real.sqrt ε := by
    unfold l2Norm
    calc Real.sqrt (l2NormSq (bipartiteOp adj F'))
        ≤ Real.sqrt (lam ^ 2 * l2NormSq F') := Real.sqrt_le_sqrt (hlam.2 F' hF'avg)
      _ ≤ Real.sqrt (lam ^ 2 * ε) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hF'norm (sq_nonneg lam))
      _ = lam * Real.sqrt ε := by
          rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.1]
  have hG'le : l2Norm G' ≤ 1 := by
    unfold l2Norm
    exact (Real.sqrt_le_sqrt hG'norm).trans (by simp)
  have hnum : |l2Inner (bipartiteOp adj F') G'| ≤ lam * Real.sqrt ε :=
    hcs.trans (by
      calc l2Norm (bipartiteOp adj F') * l2Norm G'
          ≤ (lam * Real.sqrt ε) * 1 :=
            mul_le_mul hTF' hG'le (Real.sqrt_nonneg _) (mul_nonneg hlam.1 (Real.sqrt_nonneg _))
        _ = lam * Real.sqrt ε := mul_one _)
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hεpos
  calc |l2Inner (bipartiteOp adj F') G'| / ε
      ≤ (lam * Real.sqrt ε) / ε := div_le_div_of_nonneg_right hnum hεpos.le
    _ = lam / Real.sqrt ε := by
        have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hεpos.le
        field_simp [hsqrt_pos.ne', hεpos.ne']
        rw [hsq]

/-- Symmetric spectral sampling lemma on the right side `T ⊆ B` for `F : A → ℝ` in `[0, 1]`. -/
theorem spectral_sampling_right [Nonempty A] [Nonempty B]
    {adj : A → B → Prop} [DecidableRel adj] {degA degB : ℕ}
    (hreg : IsBiregular adj degA degB) {lam : ℝ} (hlam : HasSecondSingularValueLe adj lam)
    {T : Finset B} (hT : T.Nonempty) (F : A → ℝ) (hF : ∀ a : A, 0 ≤ F a ∧ F a ≤ 1) :
    |(∑ b ∈ T, bipartiteOp adj F b) / (T.card : ℝ) - avg F| ≤
      lam / Real.sqrt ((T.card : ℝ) / (Fintype.card B : ℝ)) := by
  let _instFlip : DecidableRel (flip adj) := fun b a => inferInstanceAs (Decidable (adj a b))
  have hreg' : IsBiregular (flip adj) degB degA :=
    ⟨hreg.degB_pos, hreg.degA_pos, hreg.right_deg, hreg.left_deg⟩
  have hlam' : HasSecondSingularValueLe (flip adj) lam :=
    (hasSecondSingularValueLe_iff_adj hreg).1 hlam
  exact spectral_sampling hreg' hlam' hT F hF

end SpectralSampling

end CslibFrontier.Foundations.Combinatorics
