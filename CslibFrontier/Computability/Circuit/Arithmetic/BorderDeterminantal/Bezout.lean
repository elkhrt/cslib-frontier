/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.BezoutCore
import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal.Hensel
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Multihomogeneous Bézout Theorem for Bilinear-Block Polynomial Systems

Proves an elementary multihomogeneous Bézout upper bound on the number of Jacobian-nondegenerate
zeros of polynomial systems whose equations each have block-multidegree at most `e_{l₁} + e_{l₂}`,
together with two-block and three-block specializations used for symmetric and nonsymmetric
determinantal conormal systems.

## Main definitions

* `pairChoicesUp`: combinatorial leaf counter for binary block-choice trees.

## Main results

* `bezout_pair_system`: master multihomogeneous Bézout bound over any characteristic-zero field.
* `bezout_two_block_sym`: two-block specialization `2^(m - 2) * r.choose (m - 1)`.
* `bezout_three_block_nonsym`: three-block specialization `conormalFlagBound r m`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal

open scoped Matrix

/-- Combinatorial leaf counter for binary block-choice trees of bilinear/quadratic equations:
counts the number of choices `(l₁ or l₂)` along `L` that accumulate exact block counts `target`. -/
@[expose]
noncomputable def pairChoicesUp {p : ℕ} (target : Fin p → ℕ) :
    List (Fin p × Fin p) → (Fin p → ℕ) → ℕ :=
  fun L ↦
    List.rec (motive := fun _ ↦ (Fin p → ℕ) → ℕ)
      (fun counts ↦ if ∀ l : Fin p, counts l = target l then 1 else 0)
      (fun hd _ ih counts ↦
        ih (counts + (Pi.single hd.1 (1 : ℕ) : Fin p → ℕ)) +
        ih (counts + (Pi.single hd.2 (1 : ℕ) : Fin p → ℕ)))
      L

/-- Base case of `pairChoicesUp` on the empty list. -/
theorem pairChoicesUp_nil {p : ℕ} (target counts : Fin p → ℕ) :
    pairChoicesUp target [] counts =
      if ∀ l : Fin p, counts l = target l then 1 else 0 := rfl

/-- Step identity of `pairChoicesUp` on cons. -/
theorem pairChoicesUp_cons {p : ℕ} (target : Fin p → ℕ) (hd : Fin p × Fin p)
    (rest : List (Fin p × Fin p)) (counts : Fin p → ℕ) :
    pairChoicesUp target (hd :: rest) counts =
      pairChoicesUp target rest (counts + (Pi.single hd.1 (1 : ℕ) : Fin p → ℕ)) +
      pairChoicesUp target rest (counts + (Pi.single hd.2 (1 : ℕ) : Fin p → ℕ)) := rfl

/-- Binomial expansion of `pairChoicesUp` along a repeated block pair. -/
theorem pairChoicesUp_replicate {p : ℕ} (target : Fin p → ℕ)
    (l₁ l₂ : Fin p) (n : ℕ) (rest : List (Fin p × Fin p)) (counts : Fin p → ℕ) :
    pairChoicesUp target (List.replicate n (l₁, l₂) ++ rest) counts =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i *
          pairChoicesUp target rest
            (counts + i • (Pi.single l₁ (1 : ℕ) : Fin p → ℕ) +
              (n - i) • (Pi.single l₂ (1 : ℕ) : Fin p → ℕ)) := by
  induction n generalizing counts with
  | zero => simp
  | succ n ih =>
    let e₁ : Fin p → ℕ := Pi.single l₁ 1
    let e₂ : Fin p → ℕ := Pi.single l₂ 1
    let F_val : ℕ → ℕ := fun i ↦
      pairChoicesUp target rest (counts + i • e₁ + (n + 1 - i) • e₂)
    rw [List.replicate_succ, List.cons_append, pairChoicesUp_cons, ih, ih]
    have hs1 : (∑ i ∈ Finset.range (n + 1),
        n.choose i * pairChoicesUp target rest (counts + e₁ + i • e₁ + (n - i) • e₂)) =
        ∑ i ∈ Finset.range (n + 1), n.choose i * F_val (i + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      ext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_sub_add_right]
      ring
    have hs2 : (∑ i ∈ Finset.range (n + 1),
        n.choose i * pairChoicesUp target rest (counts + e₂ + i • e₁ + (n - i) • e₂)) =
        ∑ i ∈ Finset.range (n + 1), n.choose i * F_val i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      congr 2
      ext l
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub]
      ring
    rw [hs1, hs2]
    change (∑ i ∈ Finset.range (n + 1), n.choose i * F_val (i + 1)) +
        (∑ i ∈ Finset.range (n + 1), n.choose i * F_val i) =
      ∑ k ∈ Finset.range (n + 2), (n + 1).choose k * F_val k
    rw [Finset.sum_range_succ' (fun k ↦ (n + 1).choose k * F_val k) (n + 1),
        Nat.choose_zero_right, one_mul,
        Finset.sum_range_succ (fun i ↦ n.choose i * F_val (i + 1)) n,
        Nat.choose_self, one_mul,
        Finset.sum_range_succ' (fun i ↦ n.choose i * F_val i) n,
        Nat.choose_zero_right, one_mul,
        Finset.sum_range_succ (fun i ↦ (n + 1).choose (i + 1) * F_val (i + 1)) n,
        Nat.choose_self, one_mul]
    have hmid : (∑ i ∈ Finset.range n, n.choose i * F_val (i + 1)) +
        (∑ i ∈ Finset.range n, n.choose (i + 1) * F_val (i + 1)) =
        ∑ i ∈ Finset.range n, (n + 1).choose (i + 1) * F_val (i + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.choose_succ_succ, add_mul]
    linarith

private theorem nodup_move_to_middle {α : Type*} (a : α) :
    ∀ (xs ys : List α), (a :: (xs ++ ys)).Nodup → (xs ++ (a :: ys)).Nodup
  | [], ys, h => h
  | x :: xs, ys, h => by
    rw [List.cons_append, List.nodup_cons] at h
    rcases h with ⟨ha_not, hxs⟩
    rw [List.nodup_cons] at hxs
    rcases hxs with ⟨hx_not, hrest⟩
    have ha_ne_x : a ≠ x := fun heq ↦ ha_not (heq ▸ List.mem_cons_self)
    have ha_not_rest : a ∉ xs ++ ys := fun hm ↦ ha_not (List.mem_cons_of_mem x hm)
    have ih := nodup_move_to_middle a xs ys (List.nodup_cons.mpr ⟨ha_not_rest, hrest⟩)
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun hm ↦ ?_, ih⟩
    rcases List.mem_append.mp hm with hmx | hmy
    · exact hx_not (List.mem_append_left ys hmx)
    · rcases List.mem_cons.mp hmy with rfl | hmy'
      · exact ha_ne_x rfl
      · exact hx_not (List.mem_append_right xs hmy')

/-- Tree induction combining `codim_genSpan_mul_split` on unsplit quadratic Vandermonde products
with `codim_genSpan_vandermonde_leaf` at the leaves. -/
theorem codim_genSpan_quad_tree {F : Type*} [Field F] {D p : ℕ}
    (blk : Fin D → Fin p)
    (quads : List (Fin p × Fin p × F × F))
    (N : Fin p → ℕ) (lins : List (Fin p × F))
    (hlen : quads.length + lins.length = D)
    (hnodup : ((quads.flatMap fun q ↦ [q.2.2.1, q.2.2.2]) ++ lins.map Prod.snd).Nodup)
    (hnz_q : ∀ q ∈ quads, q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0)
    (hnz_l : ∀ x ∈ lins, x.2 ≠ 0)
    (hcap : ∀ l : Fin p,
      2 * quads.length + (lins.filter fun x ↦ decide (x.1 = l)).length + 1 ≤ N l) :
    Module.finrank F (blockDegSubmodule F blk N) -
        Module.finrank F
          ↥(genSpan blk N
            ((quads.map fun q ↦
              ((Pi.single q.1 (1 : ℕ) : Fin p → ℕ) + (Pi.single q.2.1 (1 : ℕ) : Fin p → ℕ),
                vandForm blk q.1 q.2.2.1 * vandForm blk q.2.1 q.2.2.2)) ++
             (lins.map fun x ↦
              ((Pi.single x.1 (1 : ℕ) : Fin p → ℕ), vandForm blk x.1 x.2)))) ≤
      pairChoicesUp (blockCard blk) (quads.map fun q ↦ (q.1, q.2.1))
        (fun l ↦ (lins.filter fun x ↦ decide (x.1 = l)).length) := by
  induction quads generalizing N lins with
  | nil =>
    simp only [List.length_nil, zero_add, Nat.mul_zero] at hlen hcap
    simp only [List.flatMap_nil, List.nil_append, List.map_nil, pairChoicesUp_nil] at hnodup ⊢
    exact codim_genSpan_vandermonde_leaf blk N lins hlen hnodup hnz_l hcap
  | cons hd rest ih =>
    rcases hd with ⟨l₁, l₂, α₁, α₂⟩
    let d₁ : Fin p → ℕ := Pi.single l₁ 1
    let d₂ : Fin p → ℕ := Pi.single l₂ 1
    let A : MvPolynomial (Fin D) F := vandForm blk l₁ α₁
    let B : MvPolynomial (Fin D) F := vandForm blk l₂ α₂
    let restQ := rest.map fun q ↦
      ((Pi.single q.1 (1 : ℕ) : Fin p → ℕ) + (Pi.single q.2.1 (1 : ℕ) : Fin p → ℕ),
        vandForm blk q.1 q.2.2.1 * vandForm blk q.2.1 q.2.2.2)
    let linG := lins.map fun x ↦ ((Pi.single x.1 (1 : ℕ) : Fin p → ℕ), vandForm blk x.1 x.2)
    have hd12 : ∀ l : Fin p, d₁ l + d₂ l ≤ N l := by
      intro l
      have hc := hcap l
      simp only [List.length_cons] at hc
      have hd1_le : d₁ l ≤ 1 := by
        by_cases h : l₁ = l
        · subst h; simp [d₁]
        · simp [d₁, Pi.single_eq_of_ne (Ne.symm h)]
      have hd2_le : d₂ l ≤ 1 := by
        by_cases h : l₂ = l
        · subst h; simp [d₂]
        · simp [d₂, Pi.single_eq_of_ne (Ne.symm h)]
      omega
    have htail_inv : ∀ dq ∈ restQ ++ linG,
        (∀ l : Fin p, dq.1 l + d₁ l ≤ N l) ∧ HasBlockDegLE blk dq.1 dq.2 := by
      intro dq hdq
      have hd1_le : ∀ l : Fin p, d₁ l ≤ 1 := fun l ↦ by
        by_cases h : l₁ = l
        · subst h; simp [d₁]
        · simp [d₁, Pi.single_eq_of_ne (Ne.symm h)]
      rcases List.mem_append.mp hdq with hq_mem | hl_mem
      · rcases List.mem_map.mp hq_mem with ⟨q, hq_in, rfl⟩
        refine ⟨fun l ↦ ?_, hasBlockDegLE_mul
          (hasBlockDegLE_vandForm blk q.1 q.2.2.1) (hasBlockDegLE_vandForm blk q.2.1 q.2.2.2)⟩
        have hc := hcap l
        have hpos_r : 1 ≤ rest.length := List.length_pos_of_mem hq_in
        have hq1_le : (Pi.single q.1 (1 : ℕ) : Fin p → ℕ) l ≤ 1 := by
          by_cases h : q.1 = l
          · subst h; simp
          · simp [Pi.single_eq_of_ne (Ne.symm h)]
        have hq2_le : (Pi.single q.2.1 (1 : ℕ) : Fin p → ℕ) l ≤ 1 := by
          by_cases h : q.2.1 = l
          · subst h; simp
          · simp [Pi.single_eq_of_ne (Ne.symm h)]
        have := hd1_le l
        simp only [List.length_cons, Pi.add_apply] at hc ⊢
        omega
      · rcases List.mem_map.mp hl_mem with ⟨x, hx_in, rfl⟩
        refine ⟨fun l ↦ ?_, hasBlockDegLE_vandForm blk x.1 x.2⟩
        have hc := hcap l
        have hx_le : (Pi.single x.1 (1 : ℕ) : Fin p → ℕ) l ≤ 1 := by
          by_cases h : x.1 = l
          · subst h; simp
          · simp [Pi.single_eq_of_ne (Ne.symm h)]
        have := hd1_le l
        simp only [List.length_cons] at hc ⊢
        omega
    have hsplit := codim_genSpan_mul_split blk N d₁ d₂ A B (restQ ++ linG)
      (coeff_zero_vandForm blk l₁ α₁) (hasBlockDegLE_vandForm blk l₁ α₁)
      (hasBlockDegLE_vandForm blk l₂ α₂) hd12 htail_inv
    have hswap1 : genSpan blk N ((d₁, A) :: (restQ ++ linG)) =
        genSpan blk N (restQ ++ ((d₁, A) :: linG)) := by
      rw [genSpan_cons, genSpan_append, genSpan_append, genSpan_cons, sup_left_comm]
    have hswap2 : genSpan blk (N - d₁) ((d₂, B) :: (restQ ++ linG)) =
        genSpan blk (N - d₁) (restQ ++ ((d₂, B) :: linG)) := by
      rw [genSpan_cons, genSpan_append, genSpan_append, genSpan_cons, sup_left_comm]
    rw [hswap1, hswap2] at hsplit
    simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnodup
    rcases List.nodup_cons.mp hnodup with ⟨hα1_not, hnod2⟩
    rcases List.nodup_cons.mp hnod2 with ⟨_, hnod_rest⟩
    have hα1_not' : α₁ ∉ (rest.flatMap fun q ↦ [q.2.2.1, q.2.2.2]) ++ lins.map Prod.snd :=
      fun hm ↦ hα1_not (List.mem_cons_of_mem α₂ hm)
    have hnod_b1 : ((rest.flatMap fun q ↦ [q.2.2.1, q.2.2.2]) ++
        ((l₁, α₁) :: lins).map Prod.snd).Nodup :=
      nodup_move_to_middle α₁ _ _ (List.nodup_cons.mpr ⟨hα1_not', hnod_rest⟩)
    have hnod_b2 : ((rest.flatMap fun q ↦ [q.2.2.1, q.2.2.2]) ++
        ((l₂, α₂) :: lins).map Prod.snd).Nodup :=
      nodup_move_to_middle α₂ _ _ hnod2
    have hα_nz : α₁ ≠ 0 ∧ α₂ ≠ 0 := hnz_q (l₁, l₂, α₁, α₂) List.mem_cons_self
    have hnz_rest : ∀ q ∈ rest, q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 :=
      fun q hq ↦ hnz_q q (List.mem_cons_of_mem _ hq)
    have hlen' : rest.length + (lins.length + 1) = D := by
      simp only [List.length_cons] at hlen; omega
    have hcnt_cons : ∀ (l₀ l : Fin p) (α : F),
        (((l₀, α) :: lins).filter fun x ↦ decide (x.1 = l)).length =
          (lins.filter fun x ↦ decide (x.1 = l)).length +
            (Pi.single l₀ (1 : ℕ) : Fin p → ℕ) l := by
      intro l₀ l α
      rw [List.filter_cons]
      by_cases hll : l₀ = l
      · subst hll; simp [Pi.single_eq_same]
      · simp [hll]
    have hcap1 : ∀ l : Fin p,
        2 * rest.length + (((l₁, α₁) :: lins).filter fun x ↦ decide (x.1 = l)).length + 1 ≤
          N l := by
      intro l
      have hc := hcap l
      rw [hcnt_cons]
      simp only [List.length_cons] at hc
      by_cases h : l₁ = l
      · subst h; simp only [Pi.single_eq_same]; omega
      · simp only [Pi.single_eq_of_ne (Ne.symm h)]; omega
    have hcap2 : ∀ l : Fin p,
        2 * rest.length + (((l₂, α₂) :: lins).filter fun x ↦ decide (x.1 = l)).length + 1 ≤
          (N - d₁) l := by
      intro l
      have hc := hcap l
      rw [hcnt_cons]
      simp only [List.length_cons, Pi.sub_apply] at hc ⊢
      have hd1_le : d₁ l ≤ 1 := by
        by_cases h : l₁ = l
        · subst h; simp [d₁]
        · simp [d₁, Pi.single_eq_of_ne (Ne.symm h)]
      have hl2_le : (Pi.single l₂ (1 : ℕ) : Fin p → ℕ) l ≤ 1 := by
        by_cases h : l₂ = l
        · subst h; simp
        · simp [Pi.single_eq_of_ne (Ne.symm h)]
      omega
    have ih1 := ih N ((l₁, α₁) :: lins) hlen' hnod_b1 hnz_rest
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hα_nz.1) (hnz_l x))
      hcap1
    have ih2 := ih (N - d₁) ((l₂, α₂) :: lins) hlen' hnod_b2 hnz_rest
      (fun x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hα_nz.2) (hnz_l x))
      hcap2
    simp only [List.map_cons, pairChoicesUp_cons]
    have hcnt1 : (fun l ↦ (((l₁, α₁) :: lins).filter fun x ↦ decide (x.1 = l)).length) =
        (fun l ↦ (lins.filter fun x ↦ decide (x.1 = l)).length) + d₁ := by
      ext l; exact hcnt_cons l₁ l α₁
    have hcnt2 : (fun l ↦ (((l₂, α₂) :: lins).filter fun x ↦ decide (x.1 = l)).length) =
        (fun l ↦ (lins.filter fun x ↦ decide (x.1 = l)).length) + d₂ := by
      ext l; exact hcnt_cons l₂ l α₂
    rw [hcnt1] at ih1
    rw [hcnt2] at ih2
    exact le_trans hsplit (Nat.add_le_add ih1 ih2)

/-- Top-degree `[X^R₀]` coefficient of `det(A + X • B)` over `Polynomial F` equals `det B`. -/
theorem coeff_det_linear_pencil_top {F : Type*} [CommRing F] {R₀ : ℕ}
    (A B : Matrix (Fin R₀) (Fin R₀) F) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial F) • B.map Polynomial.C).det.coeff R₀ =
      B.det := by
  have hprod : ∀ (s : Finset (Fin R₀)) (a b : Fin R₀ → F),
      (∀ k : ℕ, s.card < k →
        (∏ i ∈ s, (Polynomial.C (a i) +
            (Polynomial.X : Polynomial F) * Polynomial.C (b i))).coeff k = 0) ∧
      (∏ i ∈ s, (Polynomial.C (a i) + (Polynomial.X : Polynomial F) * Polynomial.C (b i))).coeff
          s.card =
        ∏ i ∈ s, b i := by
    intro s a b
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨fun k hk ↦ ?_, by simp⟩
      simp only [Finset.card_empty] at hk
      rw [Finset.prod_empty, Polynomial.coeff_one, ite_eq_right (by omega)]
    | cons i₀ s hi₀ ih =>
      rw [Finset.prod_cons, Finset.card_cons, Finset.prod_cons]
      let P := ∏ i ∈ s, (Polynomial.C (a i) + (Polynomial.X : Polynomial F) * Polynomial.C (b i))
      have hexp :
          (Polynomial.C (a i₀) + (Polynomial.X : Polynomial F) * Polynomial.C (b i₀)) * P =
          Polynomial.C (a i₀) * P + Polynomial.C (b i₀) * ((Polynomial.X : Polynomial F) * P) := by
        ring
      rw [hexp]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul, ih.1 (k' + 1) (by omega), ih.1 k' (by omega)]
        ring
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_mul, ih.1 (s.card + 1) (Nat.lt_succ_self _), ih.2]
        ring
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h1 := (hprod Finset.univ (fun i ↦ A (σ i) i) (fun i ↦ B (σ i) i)).2
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have heq_prod :
      (∏ i : Fin R₀, (A.map Polynomial.C + (Polynomial.X : Polynomial F) • B.map Polynomial.C)
        (σ i) i) =
      ∏ i : Fin R₀,
        (Polynomial.C (A (σ i) i) + (Polynomial.X : Polynomial F) * Polynomial.C (B (σ i) i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq_prod]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul, one_smul, h1]
  · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul, Polynomial.coeff_neg, h1]

/-- Evaluating a `Polynomial F` in `PowerSeries F` via `X ↦ PowerSeries.X` preserves all
coefficients. -/
theorem coeff_poly_to_powerSeries {F : Type*} [CommRing F] (P : Polynomial F) (k : ℕ) :
    PowerSeries.coeff k
      (Polynomial.eval₂RingHom (PowerSeries.C : F →+* PowerSeries F) PowerSeries.X P) =
      P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, Polynomial.coeff_add, ihp, ihq]
  | monomial n a =>
    change PowerSeries.coeff k
      (Polynomial.eval₂ (PowerSeries.C : F →+* PowerSeries F) PowerSeries.X
        (Polynomial.monomial n a)) = (Polynomial.monomial n a).coeff k
    rw [Polynomial.eval₂_monomial, mul_comm, PowerSeries.coeff_X_pow_mul',
      Polynomial.coeff_monomial]
    by_cases hnk : n = k
    · subst hnk; simp
    · by_cases hle : n ≤ k
      · rw [ite_eq_left hle, PowerSeries.coeff_C, ite_eq_right (by omega)]
        simp [hnk]
      · rw [ite_eq_right hle]
        simp [hnk]

/-- **Master Elementary Multihomogeneous Bézout Theorem (`bezout_pair_system`)**:
Over any characteristic-zero field `F`, let `S_0,..., S_{D-1} ∈ F[z_0,..., z_{D-1}]` be `D`
polynomials whose variable set is partitioned into `p` blocks by `blk: Fin D → Fin p` such that
each `S_j` has block-multidegree `≤ e_{l_{j, 1}} + e_{l_{j, 2}}` (`pairs j = (l_{j, 1}, l_{j, 2})`).
Then the number `K` of pairwise distinct zeros `pts α ∈ F^D` of `S` where `polyJacobian S (pts α)`
is nonsingular satisfies `K ≤ pairChoicesUp (blockCard blk) (List.ofFn pairs) 0`. -/
theorem bezout_pair_system {F : Type*} [Field F] [CharZero F] {D p K : ℕ}
    (blk : Fin D → Fin p)
    (pairs : Fin D → Fin p × Fin p)
    (S : Fin D → MvPolynomial (Fin D) F)
    (hS_deg : ∀ j : Fin D,
      HasBlockDegLE blk
        ((Pi.single (pairs j).1 (1 : ℕ) : Fin p → ℕ) +
          (Pi.single (pairs j).2 (1 : ℕ) : Fin p → ℕ))
        (S j))
    (pts : Fin K → Fin D → F)
    (hpts_inj : Function.Injective pts)
    (hpts_root : ∀ (α : Fin K) (j : Fin D), MvPolynomial.eval (pts α) (S j) = 0)
    (hpts_jac : ∀ α : Fin K, (polyJacobian S (pts α)).det ≠ 0) :
    K ≤ pairChoicesUp (blockCard blk) (List.ofFn pairs) 0 := by
  classical
  by_cases hK0 : K = 0
  · subst hK0; exact Nat.zero_le _
  let degs : Fin D → Fin p → ℕ := fun j ↦
    (Pi.single (pairs j).1 (1 : ℕ) : Fin p → ℕ) + (Pi.single (pairs j).2 (1 : ℕ) : Fin p → ℕ)
  let N : Fin p → ℕ := fun _ ↦ K + 2 * D + 1
  have hdegs_le_N : ∀ (j : Fin D) (l : Fin p), degs j l ≤ N l := by
    intro j l
    have h1 : (Pi.single (pairs j).1 (1 : ℕ) : Fin p → ℕ) l ≤ 1 := by
      by_cases h : (pairs j).1 = l
      · subst h; simp
      · simp [Pi.single_eq_of_ne (Ne.symm h)]
    have h2 : (Pi.single (pairs j).2 (1 : ℕ) : Fin p → ℕ) l ≤ 1 := by
      by_cases h : (pairs j).2 = l
      · subst h; simp
      · simp [Pi.single_eq_of_ne (Ne.symm h)]
    dsimp only [degs, N, Pi.add_apply]
    omega
  let quads : List (Fin p × Fin p × F × F) :=
    List.ofFn fun j : Fin D ↦
      ((pairs j).1, (pairs j).2, ((2 * j.val + 1 : ℕ) : F), ((2 * j.val + 2 : ℕ) : F))
  let Q : Fin D → MvPolynomial (Fin D) F := fun j ↦
    vandForm blk (pairs j).1 ((2 * j.val + 1 : ℕ) : F) *
      vandForm blk (pairs j).2 ((2 * j.val + 2 : ℕ) : F)
  have hQ_deg : ∀ j : Fin D, HasBlockDegLE blk (degs j) (Q j) := fun j ↦
    hasBlockDegLE_mul (hasBlockDegLE_vandForm blk _ _) (hasBlockDegLE_vandForm blk _ _)
  have hquads_nodup : ((quads.flatMap fun q ↦ [q.2.2.1, q.2.2.2]) ++
      ([] : List (Fin p × F)).map Prod.snd).Nodup := by
    rw [List.map_nil, List.append_nil]
    have hsub : ∀ (n : ℕ) (hn : n ≤ D),
        (((List.range n).attach.map fun ⟨j, hj⟩ ↦
          ((pairs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩).1,
           (pairs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩).2,
           ((2 * j + 1 : ℕ) : F), ((2 * j + 2 : ℕ) : F))).flatMap
          fun q ↦ [q.2.2.1, q.2.2.2]) =
        (List.range (2 * n)).map fun m ↦ ((m + 1 : ℕ) : F) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        have hn' : n ≤ D := by omega
        have heq_attach : ((List.range (n + 1)).attach.map fun ⟨j, hj⟩ ↦
            ((pairs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩).1,
             (pairs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩).2,
             ((2 * j + 1 : ℕ) : F), ((2 * j + 2 : ℕ) : F))) =
            ((List.range n).attach.map fun ⟨j, hj⟩ ↦
              ((pairs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn'⟩).1,
               (pairs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn'⟩).2,
               ((2 * j + 1 : ℕ) : F), ((2 * j + 2 : ℕ) : F))) ++
            [((pairs ⟨n, hn⟩).1, (pairs ⟨n, hn⟩).2,
              ((2 * n + 1 : ℕ) : F), ((2 * n + 2 : ℕ) : F))] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            rw [List.getElem_map, List.getElem_attach]
            simp only [List.getElem_range]
            by_cases hlt : idx < n
            · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map,
                  List.getElem_attach]
              simp
            · have heq_idx : idx = n := by simp at h1; omega
              subst heq_idx
              rw [List.getElem_append_right (by simp)]
              simp
        rw [heq_attach, List.flatMap_append, ihn hn']
        have hr2 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
        rw [hr2, List.range_succ, List.range_succ]
        simp [List.map_append]
        ring
    have hq_eq : (quads.flatMap fun q ↦ [q.2.2.1, q.2.2.2]) =
        (List.range (2 * D)).map fun m ↦ ((m + 1 : ℕ) : F) := by
      rw [← hsub D (le_refl D)]
      congr 1
      apply List.ext_getElem
      · simp [quads]
      · intro idx h1 h2
        simp [quads]
    rw [hq_eq, List.nodup_map_iff_inj_on List.nodup_range]
    intro a _ b _ hab
    have hnat : a + 1 = b + 1 := Nat.cast_injective hab
    omega
  have hquads_nz : ∀ q ∈ quads, q.2.2.1 ≠ 0 ∧ q.2.2.2 ≠ 0 := by
    intro q hq
    rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩
    exact ⟨Nat.cast_ne_zero.mpr (by omega), Nat.cast_ne_zero.mpr (by omega)⟩
  have htree := codim_genSpan_quad_tree blk quads N []
    (by simp [quads]) hquads_nodup hquads_nz (fun _ hx ↦ by cases hx)
    (fun l ↦ by simp [quads, N])
  rw [List.map_nil, List.append_nil] at htree
  have hq_map_eq : (quads.map fun q ↦
      ((Pi.single q.1 (1 : ℕ) : Fin p → ℕ) + (Pi.single q.2.1 (1 : ℕ) : Fin p → ℕ),
        vandForm blk q.1 q.2.2.1 * vandForm blk q.2.1 q.2.2.2)) =
      List.ofFn (fun j : Fin D ↦ (degs j, Q j)) := by
    apply List.ext_getElem
    · simp [quads]
    · intro idx h1 h2
      simp [quads, degs, Q]
  have hpairs_eq : (quads.map fun q ↦ (q.1, q.2.1)) = List.ofFn pairs := by
    apply List.ext_getElem
    · simp [quads]
    · intro idx h1 h2; simp [quads]
  have hcnt0 : (fun l : Fin p ↦ (([] : List (Fin p × F)).filter fun x ↦ decide (x.1 = l)).length) =
      (0 : Fin p → ℕ) := by ext l; rfl
  rw [hq_map_eq, hpairs_eq, hcnt0] at htree
  let B_bound := pairChoicesUp (blockCard blk) (List.ofFn pairs) 0
  let IdxCod := allowedMonoms blk N
  let IdxDom := Σ j : Fin D, allowedMonoms blk (N - degs j)
  let dimN := IdxCod.card
  have hdimN_eq : Fintype.card IdxCod = dimN := Fintype.card_coe IdxCod
  let eCod : IdxCod ≃ Fin dimN := (Fintype.equivFin IdxCod).trans (finCongr hdimN_eq)
  let domCard := Fintype.card IdxDom
  let eDom : IdxDom ≃ Fin domCard := Fintype.equivFin IdxDom
  let sysMat : ∀ (E : Type _) [CommRing E],
      (Fin D → MvPolynomial (Fin D) E) → Matrix (Fin dimN) (Fin domCard) E :=
    fun E _ P ↦ Matrix.of fun r c ↦
      (MvPolynomial.monomial (eDom.symm c).2.1 (1 : E) * P (eDom.symm c).1).coeff
        (eCod.symm r).1
  have hsysMat_rank : ∀ (E : Type _) [Field E]
      (P : Fin D → MvPolynomial (Fin D) E)
      (hP : ∀ j : Fin D, HasBlockDegLE blk (degs j) (P j)),
      (sysMat E P).rank =
        Module.finrank E ↥(genSpan blk N (List.ofFn fun j : Fin D ↦ (degs j, P j))) := by
    intro E _ P hP
    let W_P := genSpan blk N (List.ofFn fun j : Fin D ↦ (degs j, P j))
    let colVec : IdxDom → blockDegSubmodule E blk N := fun x ↦
      mulPolyLin blk (hdegs_le_N x.1) (hP x.1)
        ⟨MvPolynomial.monomial x.2.1 1, mem_blockDegSubmodule_iff.mpr
          (hasBlockDegLE_monomial blk x.2.1 1
            ((mem_allowedMonoms_iff blk (N - degs x.1) x.2.1).mp x.2.2))⟩
    have hspan_WP : Submodule.span E (Set.range colVec) = W_P := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨⟨j, ν⟩, rfl⟩
        have hmem_list : (degs j, P j) ∈ List.ofFn (fun k : Fin D ↦ (degs k, P k)) :=
          List.mem_ofFn.mpr ⟨j, rfl⟩
        refine mem_genSpan_of_mem blk N hmem_list ?_
        unfold singleGenSubmodule
        rw [dite_eq_left ⟨hdegs_le_N j, hP j⟩]
        exact ⟨_, rfl⟩
      · have hrec : ∀ (n : ℕ) (hn : n ≤ D),
            genSpan blk N ((List.range n).attach.map fun ⟨j, hj⟩ ↦
              (degs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩,
               P ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩)) ≤
              Submodule.span E (Set.range colVec) := by
          intro n hn
          induction n with
          | zero => simp [genSpan]
          | succ n ihn =>
            have hn' : n ≤ D := by omega
            have heq_l : ((List.range (n + 1)).attach.map fun ⟨j, hj⟩ ↦
                (degs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩,
                 P ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩)) =
                ((List.range n).attach.map fun ⟨j, hj⟩ ↦
                  (degs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn'⟩,
                   P ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn'⟩)) ++
                [(degs ⟨n, hn⟩, P ⟨n, hn⟩)] := by
              apply List.ext_getElem
              · simp
              · intro idx h1 h2
                rw [List.getElem_map, List.getElem_attach]
                simp only [List.getElem_range]
                by_cases hlt : idx < n
                · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map,
                      List.getElem_attach]
                  simp
                · have heq_idx : idx = n := by simp at h1; omega
                  subst heq_idx
                  rw [List.getElem_append_right (by simp)]
                  simp
            rw [heq_l, genSpan_append, genSpan_cons, genSpan_nil, sup_bot_eq]
            refine sup_le (ihn hn') ?_
            let jn : Fin D := ⟨n, hn⟩
            unfold singleGenSubmodule
            rw [dite_eq_left ⟨hdegs_le_N jn, hP jn⟩, LinearMap.range_eq_map,
                Submodule.map_le_iff_le_comap]
            intro g _
            change mulPolyLin blk (hdegs_le_N jn) (hP jn) g ∈
              Submodule.span E (Set.range colVec)
            rw [eq_sum_monomial_blockDegSubmodule blk (N - degs jn) g, map_sum]
            refine Submodule.sum_mem _ fun ν _ ↦ ?_
            rw [LinearMap.map_smul]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨jn, ν⟩, rfl⟩)
        have hlist_eq : List.ofFn (fun j : Fin D ↦ (degs j, P j)) =
            (List.range D).attach.map fun ⟨j, hj⟩ ↦
              (degs ⟨j, List.mem_range.mp hj⟩, P ⟨j, List.mem_range.mp hj⟩) := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2; simp
        dsimp only [W_P]
        rw [hlist_eq]
        exact hrec D (le_refl D)
    let reidxEquiv : (IdxCod → E) ≃ₗ[E] (Fin dimN → E) :=
      { toFun := fun c r ↦ c (eCod.symm r)
        invFun := fun v m ↦ v (eCod m)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun c ↦ funext fun m ↦ by simp
        right_inv := fun v ↦ funext fun r ↦ by simp }
    let isoCod : blockDegSubmodule E blk N ≃ₗ[E] (Fin dimN → E) :=
      (blockDegEquiv E blk N).trans reidxEquiv
    have hmap_W : Submodule.map isoCod.toLinearMap W_P =
        LinearMap.range (sysMat E P).mulVecLin := by
      rw [← hspan_WP, Submodule.map_span, Matrix.range_mulVecLin]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        have hx_eq : eDom.symm (eDom x) = x := eDom.symm_apply_apply x
        refine ⟨eDom x, ?_⟩
        funext r
        change ((MvPolynomial.monomial (eDom.symm (eDom x)).2.1 1) *
          P (eDom.symm (eDom x)).1).coeff (eCod.symm r).1 =
          ((MvPolynomial.monomial x.2.1 1) * P x.1).coeff (eCod.symm r).1
        rw [hx_eq]
      · rintro ⟨c, rfl⟩
        refine ⟨colVec (eDom.symm c), ⟨eDom.symm c, rfl⟩, ?_⟩
        funext r
        simp [sysMat, Matrix.col_apply, isoCod, reidxEquiv, blockDegEquiv, colVec, mulPolyLin]
    change Module.finrank E ↥(LinearMap.range (sysMat E P).mulVecLin) = Module.finrank E ↥W_P
    rw [← hmap_W]
    have hmap_eq' : Submodule.map isoCod.toLinearMap W_P =
        LinearMap.range (isoCod.toLinearMap.comp W_P.subtype) := by
      ext x
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.coe_comp,
        Function.comp_apply, Submodule.coe_subtype, Subtype.exists, exists_prop]
    rw [hmap_eq']
    exact LinearMap.finrank_range_of_inj (isoCod.injective.comp Subtype.val_injective)
  let ιPS : F →+* PowerSeries F := (PowerSeries.C : F →+* PowerSeries F)
  let ιL : PowerSeries F →+* LaurentSeries F := algebraMap (PowerSeries F) (LaurentSeries F)
  let cc : PowerSeries F →+* F := (PowerSeries.constantCoeff : PowerSeries F →+* F)
  let H_sys : Fin D → MvPolynomial (Fin D) (PowerSeries F) := fun j ↦
    MvPolynomial.map ιPS (S j) +
      MvPolynomial.C (PowerSeries.X : PowerSeries F) * MvPolynomial.map ιPS (Q j)
  have hH_mod : (fun j ↦ MvPolynomial.map cc (H_sys j)) = S := by
    funext j
    simp only [H_sys, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
    have hcc_C : cc.comp ιPS = RingHom.id F := by ext x; simp [cc, ιPS]
    have hcc_X : cc PowerSeries.X = 0 := PowerSeries.constantCoeff_X
    rw [hcc_C, MvPolynomial.map_id, hcc_X, map_zero, zero_mul, add_zero]
  have hex_lifts : ∀ α : Fin K, ∃ pHat : Fin D → PowerSeries F,
      (∀ i : Fin D, PowerSeries.constantCoeff (pHat i) = pts α i) ∧
      (∀ j : Fin D, MvPolynomial.eval pHat (H_sys j) = 0) := by
    intro α
    refine hensel_lift_mvPoly H_sys (pts α) ?_ ?_
    · intro j; rw [congrFun hH_mod j]; exact hpts_root α j
    · rw [hH_mod]; exact hpts_jac α
  choose pHat hpHat_const hpHat_root using hex_lifts
  let P_L : Fin D → MvPolynomial (Fin D) (LaurentSeries F) := fun j ↦
    MvPolynomial.map ιL (H_sys j)
  have hPL_deg : ∀ j : Fin D, HasBlockDegLE blk (degs j) (P_L j) := by
    intro j
    refine hasBlockDegLE_map ιL ?_
    exact hasBlockDegLE_add (hasBlockDegLE_map ιPS (hS_deg j))
      (hasBlockDegLE_C_mul _ (hasBlockDegLE_map ιPS (hQ_deg j)))
  have hPL_root : ∀ (α : Fin K) (j : Fin D),
      MvPolynomial.eval (ιL ∘ pHat α) (P_L j) = 0 := by
    intro α j
    rw [← ringHom_eval_mvPoly ιL (pHat α) (H_sys j), hpHat_root α j, map_zero]
  have hex_coord_diff : ∀ α β : Fin K, α ≠ β → ∃ i : Fin D, pts α i ≠ pts β i := by
    intro α β hne
    by_contra hall
    push Not at hall
    exact hne (hpts_inj (funext hall))
  choose sepVar hsepVar using hex_coord_diff
  let L_sep : Fin K → MvPolynomial (Fin D) F := fun β ↦
    ∏ γ ∈ Finset.univ.erase β,
      if hγ : β ≠ γ then
        MvPolynomial.C ((pts β (sepVar β γ hγ) - pts γ (sepVar β γ hγ))⁻¹) *
          (MvPolynomial.X (sepVar β γ hγ) - MvPolynomial.C (pts γ (sepVar β γ hγ)))
      else 1
  have hL_sep_eval : ∀ α β : Fin K,
      MvPolynomial.eval (pts α) (L_sep β) = if α = β then 1 else 0 := by
    intro α β
    dsimp only [L_sep]
    rw [map_prod]
    by_cases hαβ : α = β
    · subst hαβ
      rw [ite_eq_left rfl]
      refine Finset.prod_eq_one fun γ hγ_mem ↦ ?_
      have hne : α ≠ γ := (Finset.mem_erase.mp hγ_mem).1.symm
      rw [dite_eq_left hne]
      simp only [map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hsepVar α γ hne))
    · rw [ite_eq_right hαβ]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hαβ, Finset.mem_univ α⟩) ?_
      have hne : β ≠ α := Ne.symm hαβ
      rw [dite_eq_left hne]
      simp [map_mul, map_sub]
  have hL_sep_deg : ∀ β : Fin K, HasBlockDegLE blk N (L_sep β) := by
    intro β
    have hprod_deg : ∀ s : Finset (Fin K),
        HasBlockDegLE blk (fun _ ↦ s.card)
          (∏ γ ∈ s,
            if hγ : β ≠ γ then
              MvPolynomial.C ((pts β (sepVar β γ hγ) - pts γ (sepVar β γ hγ))⁻¹) *
                (MvPolynomial.X (sepVar β γ hγ) - MvPolynomial.C (pts γ (sepVar β γ hγ)))
            else 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using hasBlockDegLE_one blk _
      | cons γ s hγs ih =>
        rw [Finset.prod_cons, Finset.card_cons]
        have hfac : HasBlockDegLE blk (fun _ ↦ 1)
            (if hγ : β ≠ γ then
              MvPolynomial.C ((pts β (sepVar β γ hγ) - pts γ (sepVar β γ hγ))⁻¹) *
                (MvPolynomial.X (sepVar β γ hγ) - MvPolynomial.C (pts γ (sepVar β γ hγ)))
            else 1) := by
          split_ifs with hγ
          · refine hasBlockDegLE_C_mul _ (hasBlockDegLE_sub ?_ (hasBlockDegLE_C blk _ _))
            refine hasBlockDegLE_mono (fun l ↦ ?_) (hasBlockDegLE_X blk (sepVar β γ hγ))
            by_cases h : blk (sepVar β γ hγ) = l
            · subst h; simp
            · simp [Pi.single_eq_of_ne (Ne.symm h)]
          · exact hasBlockDegLE_one blk _
        refine hasBlockDegLE_mono (fun _ ↦ by simp only [Pi.add_apply]; omega)
          (hasBlockDegLE_mul hfac ih)
    refine hasBlockDegLE_mono (fun l ↦ ?_) (hprod_deg (Finset.univ.erase β))
    have hle_K : (Finset.univ.erase β).card ≤ K := by simp
    dsimp only [N]; omega
  let evL : blockDegSubmodule (LaurentSeries F) blk N →ₗ[LaurentSeries F]
      (Fin K → LaurentSeries F) :=
    { toFun := fun f α ↦ MvPolynomial.eval (ιL ∘ pHat α) f.1
      map_add' := fun f g ↦ by funext α; simp
      map_smul' := fun c f ↦ by funext α; simp }
  let L_sepL : Fin K → blockDegSubmodule (LaurentSeries F) blk N := fun β ↦
    ⟨MvPolynomial.map (ιL.comp ιPS) (L_sep β),
      mem_blockDegSubmodule_iff.mpr (hasBlockDegLE_map (ιL.comp ιPS) (hL_sep_deg β))⟩
  have hlin_ev : LinearIndependent (LaurentSeries F) (fun β : Fin K ↦ evL (L_sepL β)) := by
    let E_PS : Matrix (Fin K) (Fin K) (PowerSeries F) :=
      Matrix.of fun α β ↦ MvPolynomial.eval (pHat α) (MvPolynomial.map ιPS (L_sep β))
    have hE_const : cc.mapMatrix E_PS = 1 := by
      ext α β
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, E_PS, Matrix.of_apply,
        Matrix.one_apply]
      rw [ringHom_eval_mvPoly cc (pHat α) (MvPolynomial.map ιPS (L_sep β)),
          MvPolynomial.map_map]
      have hcc_C : cc.comp ιPS = RingHom.id F := by ext x; simp [cc, ιPS]
      have hp_eq : cc ∘ pHat α = pts α := funext (hpHat_const α)
      rw [hcc_C, MvPolynomial.map_id, hp_eq, hL_sep_eval α β]
    have hE_det_cc : cc E_PS.det = 1 := by
      rw [RingHom.map_det, hE_const, Matrix.det_one]
    have hE_PS_ne : E_PS.det ≠ 0 := by
      intro h0; rw [h0, map_zero] at hE_det_cc; exact one_ne_zero hE_det_cc.symm
    have hEL_det_ne : (ιL.mapMatrix E_PS).det ≠ 0 := by
      rw [← RingHom.map_det]
      intro h0
      exact hE_PS_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ιL).symm))
    have hEL_unit : IsUnit (ιL.mapMatrix E_PS).det := Ne.isUnit hEL_det_ne
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul0 : (ιL.mapMatrix E_PS) *ᵥ c = 0 := by
      funext α
      have hα := congrFun hc α
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hα
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, ← hα]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, E_PS, Matrix.of_apply, evL, L_sepL,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [← MvPolynomial.map_map, ← ringHom_eval_mvPoly ιL (pHat α)]
      ring
    have hc_eq : c = (ιL.mapMatrix E_PS)⁻¹ *ᵥ ((ιL.mapMatrix E_PS) *ᵥ c) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hEL_unit, Matrix.one_mulVec]
    rw [hmul0, Matrix.mulVec_zero] at hc_eq
    exact congrFun hc_eq
  have hK_le_range : K ≤ Module.finrank (LaurentSeries F) ↥(LinearMap.range evL) := by
    have hsub : Submodule.span (LaurentSeries F) (Set.range fun β : Fin K ↦ evL (L_sepL β)) ≤
        LinearMap.range evL := by
      rw [Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      exact ⟨L_sepL β, rfl⟩
    calc
      K = Fintype.card (Fin K) := (Fintype.card_fin K).symm
      _ = Module.finrank (LaurentSeries F)
            ↥(Submodule.span (LaurentSeries F) (Set.range fun β : Fin K ↦ evL (L_sepL β))) :=
          (finrank_span_eq_card hlin_ev).symm
      _ ≤ Module.finrank (LaurentSeries F) ↥(LinearMap.range evL) :=
          Submodule.finrank_mono hsub
  have hgen_le_ker :
      genSpan blk N (List.ofFn fun j : Fin D ↦ (degs j, P_L j)) ≤ LinearMap.ker evL := by
    have hrec : ∀ (n : ℕ) (hn : n ≤ D),
        genSpan blk N ((List.range n).attach.map fun ⟨j, hj⟩ ↦
          (degs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩,
           P_L ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩)) ≤
          LinearMap.ker evL := by
      intro n hn
      induction n with
      | zero => simp [genSpan]
      | succ n ihn =>
        have hn' : n ≤ D := by omega
        have heq_l : ((List.range (n + 1)).attach.map fun ⟨j, hj⟩ ↦
            (degs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩,
             P_L ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn⟩)) =
            ((List.range n).attach.map fun ⟨j, hj⟩ ↦
              (degs ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn'⟩,
               P_L ⟨j, lt_of_lt_of_le (List.mem_range.mp hj) hn'⟩)) ++
            [(degs ⟨n, hn⟩, P_L ⟨n, hn⟩)] := by
          apply List.ext_getElem
          · simp
          · intro idx h1 h2
            rw [List.getElem_map, List.getElem_attach]
            simp only [List.getElem_range]
            by_cases hlt : idx < n
            · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map,
                  List.getElem_attach]
              simp
            · have heq_idx : idx = n := by simp at h1; omega
              subst heq_idx
              rw [List.getElem_append_right (by simp)]
              simp
        rw [heq_l, genSpan_append, genSpan_cons, genSpan_nil, sup_bot_eq]
        refine sup_le (ihn hn') ?_
        let jn : Fin D := ⟨n, hn⟩
        unfold singleGenSubmodule
        rw [dite_eq_left ⟨hdegs_le_N jn, hPL_deg jn⟩, LinearMap.range_eq_map,
            Submodule.map_le_iff_le_comap]
        intro g _
        rw [Submodule.mem_comap, LinearMap.mem_ker]
        funext α
        change MvPolynomial.eval (ιL ∘ pHat α) (g.1 * P_L jn) = 0
        rw [map_mul, hPL_root α jn, mul_zero]
    have hlist_eq : List.ofFn (fun j : Fin D ↦ (degs j, P_L j)) =
        (List.range D).attach.map fun ⟨j, hj⟩ ↦
          (degs ⟨j, List.mem_range.mp hj⟩, P_L ⟨j, List.mem_range.mp hj⟩) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [hlist_eq]
    exact hrec D (le_refl D)
  have hrn := LinearMap.finrank_range_add_finrank_ker evL
  rw [finrank_blockDegSubmodule (LaurentSeries F) blk N] at hrn
  have hker_ge : (sysMat (LaurentSeries F) P_L).rank ≤
      Module.finrank (LaurentSeries F) ↥(LinearMap.ker evL) := by
    rw [hsysMat_rank (LaurentSeries F) P_L hPL_deg]
    exact Submodule.finrank_mono hgen_le_ker
  have hK_plus_rank : K + (sysMat (LaurentSeries F) P_L).rank ≤ dimN := by
    dsimp only [dimN, IdxCod]; omega
  by_cases hdim_le : dimN ≤ B_bound
  · omega
  · let R₀ := dimN - B_bound
    have hFQ_codim : dimN - (sysMat F Q).rank ≤ B_bound := by
      rw [hsysMat_rank F Q hQ_deg]
      simpa [dimN, IdxCod, B_bound, finrank_blockDegSubmodule F blk N] using htree
    have hR₀_le_FQ : R₀ ≤ (sysMat F Q).rank := by dsimp only [R₀]; omega
    obtain ⟨rowIdx, colIdx, hminor_Q⟩ :=
      exists_submatrix_det_ne_zero_of_rank_ge (sysMat F Q) hR₀_le_FQ
    let A_sub := (sysMat F S).submatrix rowIdx colIdx
    let B_sub := (sysMat F Q).submatrix rowIdx colIdx
    let φPolyPS : Polynomial F →+* PowerSeries F :=
      Polynomial.eval₂RingHom ιPS PowerSeries.X
    let M_poly : Matrix (Fin R₀) (Fin R₀) (Polynomial F) :=
      A_sub.map Polynomial.C + (Polynomial.X : Polynomial F) • B_sub.map Polynomial.C
    have hcoeff_top : M_poly.det.coeff R₀ = B_sub.det :=
      coeff_det_linear_pencil_top A_sub B_sub
    have hdet_ps_ne : φPolyPS M_poly.det ≠ 0 := by
      intro h0
      have hc := coeff_poly_to_powerSeries M_poly.det R₀
      rw [h0, map_zero, hcoeff_top] at hc
      exact hminor_Q hc.symm
    have hsub_eq : (sysMat (LaurentSeries F) P_L).submatrix rowIdx colIdx =
        ιL.mapMatrix (φPolyPS.mapMatrix M_poly) := by
      have hφC : ∀ c : F, φPolyPS (Polynomial.C c) = ιPS c := fun c ↦ by simp [φPolyPS]
      have hφX : φPolyPS Polynomial.X = PowerSeries.X := by simp [φPolyPS]
      refine Matrix.ext fun a b ↦ ?_
      change (MvPolynomial.monomial (eDom.symm (colIdx b)).2.1 (1 : LaurentSeries F) *
            P_L (eDom.symm (colIdx b)).1).coeff (eCod.symm (rowIdx a)).1 =
        ιL (φPolyPS (M_poly a b))
      let μ := (eCod.symm (rowIdx a)).1
      let j := (eDom.symm (colIdx b)).1
      let ν := (eDom.symm (colIdx b)).2.1
      have hM_ab : M_poly a b =
          Polynomial.C ((MvPolynomial.monomial ν (1 : F) * S j).coeff μ) +
            Polynomial.X *
              Polynomial.C ((MvPolynomial.monomial ν (1 : F) * Q j).coeff μ) := by
        simp [M_poly, A_sub, B_sub, sysMat, μ, j, ν, smul_eq_mul]
      have h1 : MvPolynomial.monomial ν (1 : LaurentSeries F) * P_L j =
          MvPolynomial.map (ιL.comp ιPS) (MvPolynomial.monomial ν 1 * S j) +
            MvPolynomial.C (ιL PowerSeries.X) *
              MvPolynomial.map (ιL.comp ιPS) (MvPolynomial.monomial ν 1 * Q j) := by
        dsimp only [P_L, H_sys]
        simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_monomial,
          MvPolynomial.map_map, map_one]
        ring
      change (MvPolynomial.monomial ν (1 : LaurentSeries F) * P_L j).coeff μ =
        ιL (φPolyPS (M_poly a b))
      conv_lhs =>
        rw [h1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_map, MvPolynomial.coeff_map]
      conv_rhs =>
        rw [hM_ab, map_add, hφC, map_mul, hφX, hφC, map_add, map_mul]
      rfl
    have hminor_L : ((sysMat (LaurentSeries F) P_L).submatrix rowIdx colIdx).det ≠ 0 := by
      rw [hsub_eq, ← RingHom.map_det, ← RingHom.map_det]
      intro h0
      exact hdet_ps_ne (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ιL).symm))
    have hR₀_le_L :=
      matrix_rank_ge_of_det_submatrix_ne_zero (sysMat (LaurentSeries F) P_L) rowIdx colIdx hminor_L
    dsimp only [R₀] at hR₀_le_L
    omega

/-- **Two-Block Multihomogeneous Bézout Bound (`bezout_two_block_sym`)**:
For `m ≥ 2`, `r ≥ 1`, and `D = (m - 1) + (r - 1)`, suppose `S: Fin D → MvPolynomial (Fin D) F`
consists of `r` equations of bidegree `≤ (1, 1)` followed by `m - 2` equations of bidegree
`≤ (0, 2)` on `F^{m - 1} × F^{r - 1}`. Then any `K` pairwise distinct zeros of `S` with
invertible Jacobian satisfy `K ≤ 2 ^ (m - 2) * r.choose (m - 1)`. -/
theorem bezout_two_block_sym {F : Type*} [Field F] [CharZero F] {m r K : ℕ}
    (hm : 2 ≤ m) (hr : 1 ≤ r)
    (S : Fin ((m - 1) + (r - 1)) → MvPolynomial (Fin ((m - 1) + (r - 1))) F)
    (hS_deg : ∀ j : Fin ((m - 1) + (r - 1)),
      HasBlockDegLE (fun i : Fin ((m - 1) + (r - 1)) ↦ if i.val < m - 1 then (0 : Fin 2) else 1)
        (if j.val < r then
          (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) + Pi.single (1 : Fin 2) 1
         else
          (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) + Pi.single (1 : Fin 2) 1)
        (S j))
    (pts : Fin K → Fin ((m - 1) + (r - 1)) → F)
    (hpts_inj : Function.Injective pts)
    (hpts_root : ∀ (α : Fin K) (j : Fin ((m - 1) + (r - 1))),
      MvPolynomial.eval (pts α) (S j) = 0)
    (hpts_jac : ∀ α : Fin K, (polyJacobian S (pts α)).det ≠ 0) :
    K ≤ 2 ^ (m - 2) * r.choose (m - 1) := by
  let D := (m - 1) + (r - 1)
  let blk : Fin D → Fin 2 := fun i ↦ if i.val < m - 1 then 0 else 1
  let pairs : Fin D → Fin 2 × Fin 2 := fun j ↦ if j.val < r then (0, 1) else (1, 1)
  have hS_deg' : ∀ j : Fin D,
      HasBlockDegLE blk
        ((Pi.single (pairs j).1 (1 : ℕ) : Fin 2 → ℕ) +
          (Pi.single (pairs j).2 (1 : ℕ) : Fin 2 → ℕ))
        (S j) := by
    intro j
    have hj := hS_deg j
    dsimp only [pairs]
    split_ifs with hlt <;> simpa [hlt] using hj
  have hbez := bezout_pair_system blk pairs S hS_deg' pts hpts_inj hpts_root hpts_jac
  have hbc0 : blockCard blk 0 = m - 1 := by
    let e0 : { i : Fin D // blk i = 0 } ≃ Fin (m - 1) :=
      { toFun := fun i ↦ ⟨i.1.val, by
          have hi := i.2
          dsimp only [blk] at hi
          by_cases hlt : i.1.val < m - 1
          · exact hlt
          · rw [ite_eq_right hlt] at hi; exact False.elim ((by decide : (1 : Fin 2) ≠ 0) hi)⟩
        invFun := fun y ↦ ⟨⟨y.val, by have := y.2; omega⟩, by simp [blk, y.2]⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl }
    rw [blockCard, ← Fintype.card_subtype]
    exact (Fintype.card_congr e0).trans (Fintype.card_fin _)
  have hbc1 : blockCard blk 1 = r - 1 := by
    have hsum := sum_blockCard blk
    rw [Fin.sum_univ_two, hbc0] at hsum
    omega
  have hlist_pairs : List.ofFn pairs =
      List.replicate r ((0 : Fin 2), (1 : Fin 2)) ++
        List.replicate (m - 2) ((1 : Fin 2), (1 : Fin 2)) := by
    apply List.ext_getElem
    · simp [D]; omega
    · intro idx h1 h2
      rw [List.getElem_ofFn]
      by_cases hlt : idx < r
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        simp [pairs, hlt]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [pairs, hlt]
  rw [hlist_pairs, ← List.append_nil (List.replicate (m - 2) _),
      pairChoicesUp_replicate] at hbez
  refine le_trans hbez ?_
  by_cases hmr : m - 1 ≤ r
  · have hsingle : (∑ i ∈ Finset.range (r + 1),
        r.choose i *
          pairChoicesUp (blockCard blk)
            (List.replicate (m - 2) ((1 : Fin 2), (1 : Fin 2)) ++ [])
            (0 + i • (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
              (r - i) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ))) =
        2 ^ (m - 2) * r.choose (m - 1) := by
      rw [Finset.sum_eq_single (m - 1)]
      · rw [pairChoicesUp_replicate]
        have hleaf : ∀ k ∈ Finset.range (m - 2 + 1),
            pairChoicesUp (blockCard blk) []
              (0 + (m - 1) • (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                (r - (m - 1)) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                k • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                (m - 2 - k) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ)) = 1 := by
          intro k hk
          have hk_le : k ≤ m - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [pairChoicesUp_nil, ite_eq_left]
          intro l
          refine Fin.cases ?_ (fun l' ↦ ?_) l
          · simp [hbc0]
          · have hl1 : l'.succ = (1 : Fin 2) := Subsingleton.elim l' 0 ▸ rfl
            rw [hl1]
            simp [hbc1]
            omega
        have hsum_k : (∑ k ∈ Finset.range (m - 2 + 1),
            (m - 2).choose k *
              pairChoicesUp (blockCard blk) []
                (0 + (m - 1) • (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                  (r - (m - 1)) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                  k • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                  (m - 2 - k) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ))) =
            2 ^ (m - 2) := by
          rw [← Nat.sum_range_choose (m - 2)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [hleaf k hk, mul_one]
        rw [hsum_k, mul_comm]
      · intro i _ hi_ne
        rw [pairChoicesUp_replicate]
        have h0 : (∑ k ∈ Finset.range (m - 2 + 1),
            (m - 2).choose k *
              pairChoicesUp (blockCard blk) []
                (0 + i • (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                  (r - i) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                  k • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                  (m - 2 - k) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [pairChoicesUp_nil, ite_eq_right, mul_zero]
          intro hall
          have h0_eq := hall 0
          simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
            mul_one, mul_zero, hbc0] at h0_eq
          exact hi_ne (by omega)
        rw [h0, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [hsingle]
  · have hsum0 : (∑ i ∈ Finset.range (r + 1),
        r.choose i *
          pairChoicesUp (blockCard blk)
            (List.replicate (m - 2) ((1 : Fin 2), (1 : Fin 2)) ++ [])
            (0 + i • (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
              (r - i) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_le : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [pairChoicesUp_replicate]
      have hk0 : (∑ k ∈ Finset.range (m - 2 + 1),
          (m - 2).choose k *
            pairChoicesUp (blockCard blk) []
              (0 + i • (Pi.single (0 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                (r - i) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                k • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ) +
                (m - 2 - k) • (Pi.single (1 : Fin 2) (1 : ℕ) : Fin 2 → ℕ))) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [pairChoicesUp_nil, ite_eq_right, mul_zero]
        intro hall
        have h0_eq := hall 0
        simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          mul_one, mul_zero, hbc0] at h0_eq
        omega
      rw [hk0, mul_zero]
    rw [hsum0]
    exact Nat.zero_le _

/-- **Three-Block Multihomogeneous Bézout Bound (`bezout_three_block_nonsym`)**:
For `m ≥ 2`, `r ≥ 2`, and `D = (m - 1) + (r - 1) + (r - 1)`, suppose
`S: Fin D → MvPolynomial (Fin D) F` consists of `r` equations of tridegree `≤ (1, 1, 0)`,
`r - 1` equations of tridegree `≤ (1, 0, 1)`, and `m - 2` equations of tridegree `≤ (0, 1, 1)` on
`F^{m - 1} × F^{r - 1} × F^{r - 1}`. Then any `K` pairwise distinct zeros of `S` with invertible
Jacobian satisfy `K ≤ conormalFlagBound r m`. -/
theorem bezout_three_block_nonsym {F : Type*} [Field F] [CharZero F] {m r K : ℕ}
    (hm : 2 ≤ m) (hr : 2 ≤ r)
    (S : Fin ((m - 1) + (r - 1) + (r - 1)) →
      MvPolynomial (Fin ((m - 1) + (r - 1) + (r - 1))) F)
    (hS_deg : ∀ j : Fin ((m - 1) + (r - 1) + (r - 1)),
      HasBlockDegLE
        (fun i : Fin ((m - 1) + (r - 1) + (r - 1)) ↦
          if i.val < m - 1 then (0 : Fin 3)
          else if i.val < (m - 1) + (r - 1) then 1 else 2)
        (if j.val < r then
          (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) + Pi.single (1 : Fin 3) 1
         else if j.val < r + (r - 1) then
          (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) + Pi.single (2 : Fin 3) 1
         else
          (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) + Pi.single (2 : Fin 3) 1)
        (S j))
    (pts : Fin K → Fin ((m - 1) + (r - 1) + (r - 1)) → F)
    (hpts_inj : Function.Injective pts)
    (hpts_root : ∀ (α : Fin K) (j : Fin ((m - 1) + (r - 1) + (r - 1))),
      MvPolynomial.eval (pts α) (S j) = 0)
    (hpts_jac : ∀ α : Fin K, (polyJacobian S (pts α)).det ≠ 0) :
    K ≤ conormalFlagBound r m := by
  let D := (m - 1) + (r - 1) + (r - 1)
  let blk : Fin D → Fin 3 := fun i ↦
    if i.val < m - 1 then 0 else if i.val < (m - 1) + (r - 1) then 1 else 2
  let pairs : Fin D → Fin 3 × Fin 3 := fun j ↦
    if j.val < r then (0, 1) else if j.val < r + (r - 1) then (0, 2) else (1, 2)
  have hS_deg' : ∀ j : Fin D,
      HasBlockDegLE blk
        ((Pi.single (pairs j).1 (1 : ℕ) : Fin 3 → ℕ) +
          (Pi.single (pairs j).2 (1 : ℕ) : Fin 3 → ℕ))
        (S j) := by
    intro j
    have hj := hS_deg j
    dsimp only [pairs]
    by_cases h1 : j.val < r
    · simpa [h1] using hj
    · by_cases h2 : j.val < r + (r - 1) <;> simpa [h1, h2] using hj
  have hbez := bezout_pair_system blk pairs S hS_deg' pts hpts_inj hpts_root hpts_jac
  have hbc0 : blockCard blk 0 = m - 1 := by
    let e0 : { i : Fin D // blk i = 0 } ≃ Fin (m - 1) :=
      { toFun := fun i ↦ ⟨i.1.val, by
          have hi := i.2
          dsimp only [blk] at hi
          by_cases h1 : i.1.val < m - 1
          · exact h1
          · rw [ite_eq_right h1] at hi
            by_cases h2 : i.1.val < (m - 1) + (r - 1)
            · rw [ite_eq_left h2] at hi; exact False.elim ((by decide : (1 : Fin 3) ≠ 0) hi)
            · rw [ite_eq_right h2] at hi; exact False.elim ((by decide : (2 : Fin 3) ≠ 0) hi)⟩
        invFun := fun y ↦ ⟨⟨y.val, by have := y.2; omega⟩, by simp [blk, y.2]⟩
        left_inv := fun i ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl }
    rw [blockCard, ← Fintype.card_subtype]
    exact (Fintype.card_congr e0).trans (Fintype.card_fin _)
  have hbc1 : blockCard blk 1 = r - 1 := by
    let e1 : { i : Fin D // blk i = 1 } ≃ Fin (r - 1) :=
      { toFun := fun i ↦ ⟨i.1.val - (m - 1), by
          have hi := i.2
          dsimp only [blk] at hi
          by_cases h1 : i.1.val < m - 1
          · rw [ite_eq_left h1] at hi; exact False.elim ((by decide : (0 : Fin 3) ≠ 1) hi)
          · rw [ite_eq_right h1] at hi
            by_cases h2 : i.1.val < (m - 1) + (r - 1)
            · omega
            · rw [ite_eq_right h2] at hi; exact False.elim ((by decide : (2 : Fin 3) ≠ 1) hi)⟩
        invFun := fun y ↦ ⟨⟨(m - 1) + y.val, by have := y.2; omega⟩, by
          dsimp only [blk]
          rw [ite_eq_right (by omega), ite_eq_left (by have := y.2; omega)]⟩
        left_inv := fun i ↦ by
          apply Subtype.ext; apply Fin.ext; dsimp only
          have hi := i.2
          dsimp only [blk] at hi
          by_cases h1 : i.1.val < m - 1
          · rw [ite_eq_left h1] at hi; exact False.elim ((by decide : (0 : Fin 3) ≠ 1) hi)
          · omega
        right_inv := fun y ↦ by apply Fin.ext; dsimp only; omega }
    rw [blockCard, ← Fintype.card_subtype]
    exact (Fintype.card_congr e1).trans (Fintype.card_fin _)
  have hbc2 : blockCard blk 2 = r - 1 := by
    have hsum := sum_blockCard blk
    rw [Fin.sum_univ_three, hbc0, hbc1] at hsum
    omega
  have hlist_pairs : List.ofFn pairs =
      List.replicate r ((0 : Fin 3), (1 : Fin 3)) ++
        (List.replicate (r - 1) ((0 : Fin 3), (2 : Fin 3)) ++
          (List.replicate (m - 2) ((1 : Fin 3), (2 : Fin 3)) ++ [])) := by
    apply List.ext_getElem
    · simp [D]; omega
    · intro idx h1 h2
      rw [List.getElem_ofFn]
      by_cases hlt1 : idx < r
      · rw [List.getElem_append_left (by simp [hlt1]), List.getElem_replicate]
        simp [pairs, hlt1]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hlt2 : idx < r + (r - 1)
        · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
          simp [pairs, hlt1, hlt2]
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_replicate, List.append_nil]
          rw [List.getElem_replicate]
          simp [pairs, hlt1, hlt2]
  rw [hlist_pairs, pairChoicesUp_replicate] at hbez
  refine le_trans hbez ?_
  let term3 : ℕ → ℕ := fun i ↦
    r.choose i * (r - 1).choose (m - 1 - i) * (m - 2).choose (i - 1)
  have hterm_le : ∀ i ∈ Finset.range (r + 1),
      r.choose i *
        pairChoicesUp (blockCard blk)
          (List.replicate (r - 1) ((0 : Fin 3), (2 : Fin 3)) ++
            (List.replicate (m - 2) ((1 : Fin 3), (2 : Fin 3)) ++ []))
          (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
            (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ)) ≤
      if 1 ≤ i ∧ i ≤ m - 1 then term3 i else 0 := by
    intro i hi
    have hi_le_r : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [pairChoicesUp_replicate]
    by_cases hi_valid : 1 ≤ i ∧ i ≤ m - 1
    · rw [ite_eq_left hi_valid]
      have hj_sum_le : (∑ j ∈ Finset.range (r - 1 + 1),
          (r - 1).choose j *
            pairChoicesUp (blockCard blk)
              (List.replicate (m - 2) ((1 : Fin 3), (2 : Fin 3)) ++ [])
              (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                j • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                (r - 1 - j) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ))) ≤
          (r - 1).choose (m - 1 - i) * (m - 2).choose (i - 1) := by
        by_cases hj_in : m - 1 - i ≤ r - 1
        · rw [Finset.sum_eq_single (m - 1 - i)]
          · rw [pairChoicesUp_replicate]
            by_cases hk_in : i - 1 ≤ m - 2
            · rw [Finset.sum_eq_single (i - 1)]
              · rw [pairChoicesUp_nil]
                split_ifs <;> simp
              · intro k _ hk_ne
                rw [pairChoicesUp_nil, ite_eq_right, mul_zero]
                intro hall
                have h1_eq := hall 1
                simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
                  Pi.single_eq_same,
                  Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
                  Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
                  mul_one, mul_zero, hbc1] at h1_eq
                exact hk_ne (by omega)
              · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
            · omega
          · intro j _ hj_ne
            rw [pairChoicesUp_replicate]
            have hk0 : (∑ k ∈ Finset.range (m - 2 + 1),
                (m - 2).choose k *
                  pairChoicesUp (blockCard blk) []
                    (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      j • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      (r - 1 - j) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      k • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      (m - 2 - k) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ))) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [pairChoicesUp_nil, ite_eq_right, mul_zero]
              intro hall
              have h0_eq := hall 0
              simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_eq_same,
                Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
                Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
                mul_one, mul_zero, hbc0] at h0_eq
              exact hj_ne (by omega)
            rw [hk0, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
        · have h0 : (∑ j ∈ Finset.range (r - 1 + 1),
              (r - 1).choose j *
                pairChoicesUp (blockCard blk)
                  (List.replicate (m - 2) ((1 : Fin 3), (2 : Fin 3)) ++ [])
                  (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                    (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                    j • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                    (r - 1 - j) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ))) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj_le : j ≤ r - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [pairChoicesUp_replicate]
            have hk0 : (∑ k ∈ Finset.range (m - 2 + 1),
                (m - 2).choose k *
                  pairChoicesUp (blockCard blk) []
                    (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      j • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      (r - 1 - j) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      k • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                      (m - 2 - k) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ))) = 0 := by
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              rw [pairChoicesUp_nil, ite_eq_right, mul_zero]
              intro hall
              have h0_eq := hall 0
              simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_eq_same,
                Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
                Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
                mul_one, mul_zero, hbc0] at h0_eq
              omega
            rw [hk0, mul_zero]
          rw [h0]; exact Nat.zero_le _
      calc
        r.choose i * _ ≤ r.choose i * ((r - 1).choose (m - 1 - i) * (m - 2).choose (i - 1)) :=
          Nat.mul_le_mul_left _ hj_sum_le
        _ = term3 i := by dsimp [term3]; ring
    · rw [ite_eq_right hi_valid]
      have hj0 : (∑ j ∈ Finset.range (r - 1 + 1),
          (r - 1).choose j *
            pairChoicesUp (blockCard blk)
              (List.replicate (m - 2) ((1 : Fin 3), (2 : Fin 3)) ++ [])
              (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                j • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                (r - 1 - j) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ))) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [pairChoicesUp_replicate]
        have hk0 : (∑ k ∈ Finset.range (m - 2 + 1),
            (m - 2).choose k *
              pairChoicesUp (blockCard blk) []
                (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                  (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                  j • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                  (r - 1 - j) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                  k • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
                  (m - 2 - k) • (Pi.single (2 : Fin 3) (1 : ℕ) : Fin 3 → ℕ))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [pairChoicesUp_nil, ite_eq_right, mul_zero]
          intro hall
          by_cases hi0 : i = 0
          · subst hi0
            have h1_eq := hall 1
            simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same,
              Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
              Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
              mul_one, mul_zero, hbc1] at h1_eq
            omega
          · have hi_gt : m - 1 < i := by omega
            have h0_eq := hall 0
            simp only [Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_eq_same,
              Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
              Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
              mul_one, mul_zero, hbc0] at h0_eq
            omega
        rw [hk0, mul_zero]
      rw [hj0, mul_zero]
  calc
    (∑ i ∈ Finset.range (r + 1),
        r.choose i *
          pairChoicesUp (blockCard blk)
            (List.replicate (r - 1) ((0 : Fin 3), (2 : Fin 3)) ++
              (List.replicate (m - 2) ((1 : Fin 3), (2 : Fin 3)) ++ []))
            (0 + i • (Pi.single (0 : Fin 3) (1 : ℕ) : Fin 3 → ℕ) +
              (r - i) • (Pi.single (1 : Fin 3) (1 : ℕ) : Fin 3 → ℕ)))
      ≤ ∑ i ∈ Finset.range (r + 1), if 1 ≤ i ∧ i ≤ m - 1 then term3 i else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ i ∈ (Finset.range (r + 1)).filter (fun i ↦ 1 ≤ i ∧ i ≤ m - 1), term3 i := by
        rw [Finset.sum_filter]
    _ ≤ ∑ i ∈ Finset.Icc 1 (m - 1), term3 i := by
        refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    _ = conormalFlagBound r m := rfl

end CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
