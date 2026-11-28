module

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enclosing Euclidean Balls, Simplex Quadratic Duality, and Helly Radius Characterization

Characterizes enclosing Euclidean balls in `ℝ^d` via quadratic maximization over the probability
simplex and via Helly's theorem for compact convex families.

## Main definitions

* `CslibFrontier.Foundations.Analysis.Convex.sqDist`: squared Euclidean distance on `Fin d → ℝ`.

## Main results

* `CslibFrontier.Foundations.Analysis.Convex.enclosingBall_iff_simplex_quadratic`: `m ≥ 1` points
  `y_0, …, y_{m-1} ∈ ℝ^d` are contained in some closed ball of radius `r` iff for every
  probability vector `z` on the standard simplex, `∑_k ∑_l z_k z_l ‖y_k - y_l‖^2 ≤ 2 r^2`.
* `CslibFrontier.Foundations.Analysis.Convex.enclosingBall_iff_forall_tuple`: an arbitrary subset
  `S ⊆ ℝ^d` is contained in some closed ball of radius `r ≥ 0` iff every `(d + 1)`-tuple of points
  of `S` is contained in some closed ball of radius `r`.
-/

public section

namespace CslibFrontier.Foundations.Analysis.Convex

open Filter Set
open scoped BigOperators Topology

/-- Squared Euclidean distance on `Fin d → ℝ`. -/
@[expose] def sqDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i - y i) ^ 2

/-- Squared Euclidean distance is nonnegative. -/
theorem sqDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Squared Euclidean distance is symmetric. -/
theorem sqDist_comm {d : ℕ} (x y : Fin d → ℝ) : sqDist x y = sqDist y x := by
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Dual simplex characterization of enclosing Euclidean balls: `m ≥ 1` points `y_0, …, y_{m-1}`
in `ℝ^d` lie in some closed Euclidean ball of radius `r` iff
`∑_k ∑_l z_k z_l ‖y_k - y_l‖^2 ≤ 2 r^2` for every convex combination `z` on the simplex. -/
theorem enclosingBall_iff_simplex_quadratic {d m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → Fin d → ℝ) (r : ℝ) :
    (∃ x : Fin d → ℝ, ∀ k : Fin m, sqDist x (y k) ≤ r ^ 2) ↔
      (∀ z : Fin m → ℝ, (∀ k, 0 ≤ z k) → (∑ k, z k) = 1 →
        ∑ k : Fin m, ∑ l : Fin m, z k * z l * sqDist (y k) (y l) ≤ 2 * r ^ 2) := by
  let avg (z : Fin m → ℝ) : Fin d → ℝ := fun i => ∑ k : Fin m, z k * y k i
  have hident : ∀ (x : Fin d → ℝ) (z : Fin m → ℝ), (∑ k, z k) = 1 →
      2 * (∑ k : Fin m, z k * sqDist x (y k)) =
        2 * sqDist x (avg z) + ∑ k : Fin m, ∑ l : Fin m, z k * z l * sqDist (y k) (y l) := by
    intro x z hz
    have hcoord : ∀ i : Fin d,
        2 * (∑ k : Fin m, z k * (x i - y k i) ^ 2) =
          2 * (x i - avg z i) ^ 2 +
            ∑ k : Fin m, ∑ l : Fin m, z k * z l * (y k i - y l i) ^ 2 := by
      intro i
      have h1 : ∑ k : Fin m, z k * (x i - y k i) ^ 2 =
          x i ^ 2 - 2 * x i * avg z i + ∑ k : Fin m, z k * (y k i) ^ 2 := by
        have hstep : ∀ k : Fin m, z k * (x i - y k i) ^ 2 =
            z k * x i ^ 2 - 2 * x i * (z k * y k i) + z k * (y k i) ^ 2 := fun k => by ring
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, hz, one_mul]
        rfl
      have h2 : ∑ k : Fin m, ∑ l : Fin m, z k * z l * (y k i - y l i) ^ 2 =
          2 * (∑ k : Fin m, z k * (y k i) ^ 2) - 2 * (avg z i) ^ 2 := by
        have hstep : ∀ k l : Fin m, z k * z l * (y k i - y l i) ^ 2 =
            (z k * (y k i) ^ 2) * z l + z k * (z l * (y l i) ^ 2) -
              2 * (z k * y k i) * (z l * y l i) := fun k l => by ring
        simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, hz, mul_one, one_mul]
        have hsq : (∑ k : Fin m, 2 * (z k * y k i)) * avg z i = 2 * (avg z i) ^ 2 := by
          rw [← Finset.mul_sum]
          change 2 * avg z i * avg z i = 2 * (avg z i) ^ 2
          ring
        rw [hsq]
        ring
      rw [h1, h2]
      ring
    simp only [sqDist]
    calc 2 * ∑ k : Fin m, z k * ∑ i : Fin d, (x i - y k i) ^ 2
        = ∑ i : Fin d, 2 * ∑ k : Fin m, z k * (x i - y k i) ^ 2 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
      _ = ∑ i : Fin d, (2 * (x i - avg z i) ^ 2 +
            ∑ k : Fin m, ∑ l : Fin m, z k * z l * (y k i - y l i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hcoord i
      _ = 2 * ∑ i : Fin d, (x i - avg z i) ^ 2 +
            ∑ k : Fin m, ∑ l : Fin m, z k * z l * ∑ i : Fin d, (y k i - y l i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.mul_sum]
  constructor
  · rintro ⟨x, hx⟩ z hz_nn hz_sum
    have hle : ∑ k : Fin m, z k * sqDist x (y k) ≤ r ^ 2 := by
      calc ∑ k : Fin m, z k * sqDist x (y k)
          ≤ ∑ k : Fin m, z k * r ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k) (hz_nn k)
        _ = (∑ k : Fin m, z k) * r ^ 2 := (Finset.sum_mul ..).symm
        _ = r ^ 2 := by rw [hz_sum, one_mul]
    have hid := hident x z hz_sum
    linarith [sqDist_nonneg x (avg z)]
  · intro hdual
    let Δ : Set (Fin m → ℝ) := {z | (∀ k, 0 ≤ z k) ∧ (∑ k, z k) = 1}
    have hcont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin m → ℝ) → ℝ),
        (∀ i ∈ s, Continuous (fun z => f i z)) → Continuous (fun z => ∑ i ∈ s, f i z) := by
      intro ι s
      classical
      induction s using Finset.induction_on with
      | empty => intro _ _; simpa using continuous_const
      | insert a s ha ih =>
        intro f hf
        have h1 : Continuous (fun z => f a z) := hf a (Finset.mem_insert_self a s)
        have h2 := ih f fun i hi => hf i (Finset.mem_insert_of_mem hi)
        exact (continuous_add.comp (h1.prodMk h2)).congr fun z => by
          dsimp only [Function.comp_apply]
          exact (Finset.sum_insert (f := fun i => f i z) ha).symm
    have hΔ_compact : IsCompact Δ := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m => Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_Icc
      have hclosed : IsClosed Δ := by
        have h1 : IsClosed {z : Fin m → ℝ | ∀ k, 0 ≤ z k} := by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
        have h2 : IsClosed {z : Fin m → ℝ | (∑ k, z k) = 1} :=
          isClosed_eq (hcont_sum Finset.univ (fun k z => z k) fun k _ => continuous_apply k)
            continuous_const
        exact h1.inter h2
      refine hbox.of_isClosed_subset hclosed fun z hz => ?_
      intro k _
      refine ⟨hz.1 k, ?_⟩
      have hle := Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ k)
      linarith [hz.2]
    let e0 : Fin m := ⟨0, hm⟩
    have hΔ_ne : Δ.Nonempty := by
      classical
      refine ⟨fun k => if k = e0 then 1 else 0,
        fun k => by dsimp only; split_ifs <;> norm_num, by simp⟩
    let Q : (Fin m → ℝ) → ℝ := fun z =>
      (1 / 2 : ℝ) * ∑ k : Fin m, ∑ l : Fin m, z k * z l * sqDist (y k) (y l)
    have hQ_cont : Continuous Q :=
      continuous_const.mul (hcont_sum Finset.univ
        (fun k z => ∑ l : Fin m, z k * z l * sqDist (y k) (y l)) fun k _ =>
        hcont_sum Finset.univ (fun l z => z k * z l * sqDist (y k) (y l)) fun l _ =>
          ((continuous_apply k).mul (continuous_apply l)).mul continuous_const)
    obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := hΔ_compact.exists_isMaxOn hΔ_ne hQ_cont.continuousOn
    refine ⟨avg z₀, fun k₀ => ?_⟩
    have hQ_le_r : Q z₀ ≤ r ^ 2 := by
      have := hdual z₀ hz₀_mem.1 hz₀_mem.2
      dsimp only [Q]
      linarith
    suffices hle : sqDist (avg z₀) (y k₀) ≤ Q z₀ from hle.trans hQ_le_r
    by_contra hgt
    push Not at hgt
    let t : ℝ := min 1 ((sqDist (avg z₀) (y k₀) - Q z₀) / (2 * (sqDist (avg z₀) (y k₀) + 1)))
    have ht_pos : 0 < t := lt_min zero_lt_one (by
      have := sqDist_nonneg (avg z₀) (y k₀)
      positivity)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    classical
    let zt : Fin m → ℝ := fun k => (1 - t) * z₀ k + if k = k₀ then t else 0
    have hzt_mem : zt ∈ Δ := by
      refine ⟨fun k => ?_, ?_⟩
      · have := hz₀_mem.1 k
        dsimp only [zt]
        split_ifs <;> nlinarith
      · simp only [zt, Finset.sum_add_distrib, ← Finset.mul_sum, hz₀_mem.2, mul_one,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    have hmax_t : Q zt ≤ Q z₀ := hz₀_max hzt_mem
    have havg_t : ∀ i : Fin d, avg zt i = avg z₀ i + t * (y k₀ i - avg z₀ i) := fun i => by
      simp only [avg, zt]
      have hstep : ∀ k : Fin m, ((1 - t) * z₀ k + if k = k₀ then t else 0) * y k i =
          (1 - t) * (z₀ k * y k i) + if k = k₀ then t * y k i else 0 := fun k => by
        split_ifs <;> ring
      simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hQt_diff : Q zt - Q z₀ =
        t * (sqDist (avg z₀) (y k₀) - Q z₀) - t ^ 2 * sqDist (avg z₀) (y k₀) := by
      have hid0 := hident (avg z₀) z₀ hz₀_mem.2
      have hidt := hident (avg z₀) zt hzt_mem.2
      have hdist_self : sqDist (avg z₀) (avg z₀) = 0 := by simp [sqDist]
      rw [hdist_self, mul_zero, zero_add] at hid0
      have hdist_avg : sqDist (avg z₀) (avg zt) = t ^ 2 * sqDist (avg z₀) (y k₀) := by
        simp only [sqDist, havg_t]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_zt : ∑ k : Fin m, zt k * sqDist (avg z₀) (y k) =
          (1 - t) * (∑ k : Fin m, z₀ k * sqDist (avg z₀) (y k)) +
            t * sqDist (avg z₀) (y k₀) := by
        simp only [zt]
        have hstep : ∀ k : Fin m, ((1 - t) * z₀ k + if k = k₀ then t else 0) *
            sqDist (avg z₀) (y k) =
            (1 - t) * (z₀ k * sqDist (avg z₀) (y k)) +
              if k = k₀ then t * sqDist (avg z₀) (y k) else 0 := fun k => by
          split_ifs <;> ring
        simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      have hQ0_eq : Q z₀ = ∑ k : Fin m, z₀ k * sqDist (avg z₀) (y k) := by
        dsimp only [Q]; linarith
      have hQt_eq : Q zt = (∑ k : Fin m, zt k * sqDist (avg z₀) (y k)) -
          sqDist (avg z₀) (avg zt) := by
        dsimp only [Q]; linarith
      rw [hQt_eq, hsum_zt, hdist_avg, hQ0_eq]
      ring
    have hstep_pos : t ^ 2 * sqDist (avg z₀) (y k₀) < t * (sqDist (avg z₀) (y k₀) - Q z₀) := by
      have htle : t ≤ (sqDist (avg z₀) (y k₀) - Q z₀) / (2 * (sqDist (avg z₀) (y k₀) + 1)) :=
        min_le_right _ _
      have hden_pos : 0 < 2 * (sqDist (avg z₀) (y k₀) + 1) := by
        linarith [sqDist_nonneg (avg z₀) (y k₀)]
      have hmul : t * (2 * (sqDist (avg z₀) (y k₀) + 1)) ≤ sqDist (avg z₀) (y k₀) - Q z₀ :=
        (le_div_iff₀ hden_pos).mp htle
      have hnn := sqDist_nonneg (avg z₀) (y k₀)
      nlinarith
    linarith

/-- Infinite Helly characterization for enclosing balls of radius `r` in `ℝ^d`: a set `S ⊆ ℝ^d`
is contained in some closed ball of radius `r ≥ 0` iff every `(d + 1)`-tuple of points of `S`
is contained in some closed ball of radius `r`. -/
theorem enclosingBall_iff_forall_tuple {d : ℕ} (S : Set (Fin d → ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    (∃ x : Fin d → ℝ, ∀ y ∈ S, sqDist x y ≤ r ^ 2) ↔
      (∀ y : Fin (d + 1) → Fin d → ℝ, (∀ k, y k ∈ S) →
        ∃ x : Fin d → ℝ, ∀ k, sqDist x (y k) ≤ r ^ 2) := by
  constructor
  · rintro ⟨x, hx⟩ y hy
    exact ⟨x, fun k => hx (y k) (hy k)⟩
  · intro hfin
    by_cases hSne : S.Nonempty
    · let e := (EuclideanSpace.equiv (Fin d) ℝ).symm
      let B (y : S) : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (e y.val) r
      have hdist_eq : ∀ (x y : Fin d → ℝ),
          dist (e x) (e y) ≤ r ↔ sqDist x y ≤ r ^ 2 := by
        intro x y
        rw [EuclideanSpace.dist_eq, sqDist]
        have hnn : 0 ≤ ∑ i : Fin d, (x i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsq : ∑ i : Fin d, dist (e x i) (e y i) ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Real.dist_eq, sq_abs]
          rfl
        rw [hsq]
        constructor
        · intro h
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
          rwa [Real.sq_sqrt hnn] at this
        · intro h
          exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hr)
      have hconv : ∀ y : S, Convex ℝ (B y) := fun y => convex_closedBall (e y.val) r
      have hcomp : ∀ y : S, IsCompact (B y) := fun y => isCompact_closedBall (e y.val) r
      have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by
        simp
      have hinter : ∀ I : Finset S, I.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 →
          (⋂ y ∈ I, B y).Nonempty := by
        intro I hI
        rw [hrank] at hI
        by_cases hIne : I.Nonempty
        · classical
          obtain ⟨y₀, hy₀⟩ := hIne
          let f : Fin (d + 1) → S := fun k =>
            if hk : k.val < I.toList.length then I.toList[k.val] else y₀
          have hf_mem : ∀ k, (f k).val ∈ S := fun k => (f k).property
          obtain ⟨x, hx⟩ := hfin (fun k => (f k).val) hf_mem
          refine ⟨e x, Set.mem_iInter₂.mpr fun y hy => ?_⟩
          have hy_list : y ∈ I.toList := Finset.mem_toList.mpr hy
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hy_list
          have hklt : k < d + 1 := by
            have hlen : I.toList.length = I.card := Finset.length_toList I
            omega
          have hfk : f ⟨k, hklt⟩ = y := by
            dsimp only [f]
            rw [dite_eq_left hk]
            exact hget
          have hdist : sqDist x y.val ≤ r ^ 2 := by
            simpa [hfk] using hx ⟨k, hklt⟩
          exact (hdist_eq x y.val).mpr hdist
        · rw [Finset.not_nonempty_iff_eq_empty] at hIne
          subst hIne
          exact ⟨0, by simp⟩
      obtain ⟨xE, hxE⟩ := Convex.helly_theorem_compact' hconv hcomp hinter
      refine ⟨EuclideanSpace.equiv (Fin d) ℝ xE, fun y hy => ?_⟩
      have hmem : xE ∈ B ⟨y, hy⟩ := Set.mem_iInter.mp hxE ⟨y, hy⟩
      have hxe : e (EuclideanSpace.equiv (Fin d) ℝ xE) = xE := by simp [e]
      exact (hdist_eq _ y).mp (by simpa [B, hxe] using hmem)
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      exact ⟨0, fun _ hy => hy.elim⟩

end CslibFrontier.Foundations.Analysis.Convex
