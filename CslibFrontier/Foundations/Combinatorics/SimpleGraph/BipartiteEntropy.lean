module
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary KL Divergence, Pinsker's Inequality, and Bipartite Partition Entropy

Self-contained entropy-decrement toolkit for finite bipartite graphs, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Binary Pinsker KL inequality and `Real.negMulLog` convexity inequality (`sum_mul_negMulLog_le`).
- Bipartite edge density (`bipDensity`), partitioned mean entropy (`bipPartEntropy`), and
  partition entropy drop (`bipEntropyDrop`).
- Refinement monotonicity (`bipPartEntropy_le_of_refines`), nonnegativity
  (`bipEntropyDrop_nonneg`), and quadratic cell-union Pinsker lower bound
  (`bipEntropyDrop_ge_two_mul_sq_of_cellUnion`).
-/

public section

namespace CslibFrontier.SimpleGraph

open Finset Real
open scoped BigOperators

/-! ### Binary KL Divergence, Pinsker's Inequality, and Weighted Entropy Drop -/

section EntropyPinsker

/-- Elementary calculus inequality:
`2 * (x - α)^2 ≤ x * log(x / α) + (1 - x) * log((1 - x)/(1 - α))` for `α, x ∈ (0, 1)`. -/
private theorem binary_kl_ge_two_sq_interior {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (x - α) ^ 2 ≤ x * Real.log (x / α) + (1 - x) * Real.log ((1 - x) / (1 - α)) := by
  let g (t : ℝ) : ℝ :=
    t * Real.log (t / α) + (1 - t) * Real.log ((1 - t) / (1 - α)) - 2 * (t - α) ^ 2
  let g' (t : ℝ) : ℝ := Real.log (t / α) - Real.log ((1 - t) / (1 - α)) - 4 * (t - α)
  have hderiv_g : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s => Real.log (s / α)) (t⁻¹) t :=
      (((hasDerivAt_id' t).div_const α).log (div_pos ht0 hα0).ne').congr_deriv
        (by field_simp [ht0.ne', hα0.ne'])
    have h2 : HasDerivAt (fun s => Real.log ((1 - s) / (1 - α))) (-(1 - t)⁻¹) t :=
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).div_const (1 - α)).log
        (div_pos ht1 (by linarith)).ne').congr_deriv
          (by field_simp [ht1.ne', (sub_pos.mpr hα1).ne']; ring)
    have hm1 : HasDerivAt (fun s => s * Real.log (s / α)) (Real.log (t / α) + 1) t :=
      ((hasDerivAt_id' t).fun_mul h1).congr_deriv (by field_simp [ht0.ne'])
    have hm2 : HasDerivAt (fun s => (1 - s) * Real.log ((1 - s) / (1 - α)))
        (-Real.log ((1 - t) / (1 - α)) - 1) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_mul h2).congr_deriv
        (by field_simp [ht1.ne']; ring)
    have hm3 : HasDerivAt (fun s => 2 * (s - α) ^ 2) (4 * (t - α)) t :=
      ((((hasDerivAt_id' t).sub_const α).pow 2).const_mul 2).congr_deriv (by ring)
    exact ((hm1.fun_add hm2).fun_sub hm3).congr_deriv (by simp only [g']; ring)
  have hderiv_g' : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g' ((1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have h1 : HasDerivAt (fun s => Real.log (s / α)) (t⁻¹) t :=
      (((hasDerivAt_id' t).div_const α).log (div_pos ht0 hα0).ne').congr_deriv
        (by field_simp [ht0.ne', hα0.ne'])
    have h2 : HasDerivAt (fun s => Real.log ((1 - s) / (1 - α))) (-(1 - t)⁻¹) t :=
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).div_const (1 - α)).log
        (div_pos ht1 (by linarith)).ne').congr_deriv
          (by field_simp [ht1.ne', (sub_pos.mpr hα1).ne']; ring)
    have h3 : HasDerivAt (fun s => 4 * (s - α)) 4 t :=
      (((hasDerivAt_id' t).sub_const α).const_mul 4).congr_deriv (by ring)
    exact ((h1.fun_sub h2).fun_sub h3).congr_deriv (by field_simp [ht0.ne', ht1.ne']; ring)
  have hg'_mono : MonotoneOn g' (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht => (hderiv_g' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv_g' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv_g' t ht').deriv]
      exact div_nonneg (sq_nonneg _) (mul_nonneg ht'.1.le (by linarith [ht'.2]))
  have hg'_α : g' α = 0 := by simp [g', div_self hα0.ne', div_self (sub_pos.mpr hα1).ne']
  have hg_α : g α = 0 := by simp [g, div_self hα0.ne', div_self (sub_pos.mpr hα1).ne']
  have hg_nonneg : 0 ≤ g x := by
    rcases le_total α x with hle | hle
    · have hmono : MonotoneOn g (Set.Icc α x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc α x) ?_ ?_ ?_
        · exact fun t ht => (hderiv_g t ⟨by linarith [ht.1],
          by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hderiv_g t ⟨by linarith [(interior_subset ht).1],
              by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨by linarith [(interior_subset ht).1], by linarith [(interior_subset ht).2]⟩
          rw [(hderiv_g t ht').deriv, ← hg'_α]
          exact hg'_mono ⟨hα0, hα1⟩ ht' (interior_subset ht).1
      rw [← hg_α]
      exact hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    · have hanti : AntitoneOn g (Set.Icc x α) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x α) ?_ ?_ ?_
        · exact fun t ht => (hderiv_g t ⟨by linarith [ht.1],
          by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hderiv_g t ⟨by linarith [(interior_subset ht).1],
              by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨by linarith [(interior_subset ht).1], by linarith [(interior_subset ht).2]⟩
          rw [(hderiv_g t ht').deriv, ← hg'_α]
          exact hg'_mono ht' ⟨hα0, hα1⟩ (interior_subset ht).2
      rw [← hg_α]
      exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  dsimp only [g] at hg_nonneg
  linarith

/-- Binary Pinsker entropy-drop inequality for `negMulLog`: for `d > 0`, `α ∈ (0, 1)`, and
`β ∈ [0, 1]`,
`2 * d * (β - α)^2 ≤
  negMulLog d - (α * negMulLog (β * d / α) + (1 - α) * negMulLog ((1 - β) * d / (1 - α)))`. -/
private theorem negMulLog_binary_drop {d α β : ℝ} (hd : 0 < d) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    2 * d * (β - α) ^ 2 ≤
      negMulLog d -
        (α * negMulLog (β * d / α) + (1 - α) * negMulLog ((1 - β) * d / (1 - α))) := by
  have h1α : 0 < 1 - α := by linarith
  rcases eq_or_lt_of_le hβ0 with rfl | hβpos
  · -- `β = 0`: pass to the limit `x → 0⁺` from `binary_kl_ge_two_sq_interior`.
    have hlim : Filter.Tendsto (fun x : ℝ =>
        negMulLog d - (α * negMulLog (x * d / α) + (1 - α) * negMulLog ((1 - x) * d / (1 - α))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (negMulLog d - (α * negMulLog (0 * d / α) +
          (1 - α) * negMulLog ((1 - 0) * d / (1 - α))))) := by
      have hc : Continuous fun x : ℝ =>
          negMulLog d - (α * negMulLog (x * d / α) + (1 - α) * negMulLog ((1 - x) * d / (1 - α))) :=
        continuous_const.sub
          ((continuous_const.mul
            (continuous_negMulLog.comp ((continuous_id.mul continuous_const).div_const α))).add
            (continuous_const.mul (continuous_negMulLog.comp
              (((continuous_const.sub continuous_id).mul continuous_const).div_const (1 - α)))))
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlimL : Filter.Tendsto (fun x : ℝ => 2 * d * (x - α) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * d * (0 - α) ^ 2)) :=
      (continuous_const.mul
        ((continuous_id.sub continuous_const).pow 2)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    have hev : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
        2 * d * (x - α) ^ 2 ≤
          negMulLog d - (α * negMulLog (x * d / α) +
            (1 - α) * negMulLog ((1 - x) * d / (1 - α))) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
      have hkl := binary_kl_ge_two_sq_interior hα0 hα1 hx.1 hx.2
      have hEq : negMulLog d -
            (α * negMulLog (x * d / α) + (1 - α) * negMulLog ((1 - x) * d / (1 - α))) =
          d * (x * Real.log (x / α) + (1 - x) * Real.log ((1 - x) / (1 - α))) := by
        simp only [negMulLog]
        have h1 : x * d / α = (x / α) * d := by ring
        have h2 : (1 - x) * d / (1 - α) = ((1 - x) / (1 - α)) * d := by ring
        rw [h1, h2, Real.log_mul (div_pos hx.1 hα0).ne' hd.ne',
          Real.log_mul (div_pos (by linarith [hx.2]) h1α).ne' hd.ne']
        field_simp [hα0.ne', h1α.ne']; ring
      rw [hEq]
      nlinarith
    exact le_of_tendsto_of_tendsto hlimL hlim hev
  · rcases eq_or_lt_of_le hβ1 with rfl | hβlt1
    · have hlim : Filter.Tendsto (fun x : ℝ =>
          negMulLog d - (α * negMulLog (x * d / α) + (1 - α) * negMulLog ((1 - x) * d / (1 - α))))
          (nhdsWithin 1 (Set.Iio 1))
          (nhds (negMulLog d - (α * negMulLog (1 * d / α) +
            (1 - α) * negMulLog ((1 - 1) * d / (1 - α))))) := by
        have hc : Continuous fun x : ℝ =>
            negMulLog d - (α * negMulLog (x * d / α) +
              (1 - α) * negMulLog ((1 - x) * d / (1 - α))) :=
          continuous_const.sub
            ((continuous_const.mul
              (continuous_negMulLog.comp ((continuous_id.mul continuous_const).div_const α))).add
              (continuous_const.mul (continuous_negMulLog.comp
                (((continuous_const.sub continuous_id).mul continuous_const).div_const (1 - α)))))
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlimL : Filter.Tendsto (fun x : ℝ => 2 * d * (x - α) ^ 2)
          (nhdsWithin 1 (Set.Iio 1)) (nhds (2 * d * (1 - α) ^ 2)) :=
        (continuous_const.mul
          ((continuous_id.sub continuous_const).pow 2)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have hev : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Iio 1),
          2 * d * (x - α) ^ 2 ≤
            negMulLog d - (α * negMulLog (x * d / α) +
              (1 - α) * negMulLog ((1 - x) * d / (1 - α))) := by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
        have hkl := binary_kl_ge_two_sq_interior hα0 hα1 hx.1 hx.2
        have hEq : negMulLog d -
              (α * negMulLog (x * d / α) + (1 - α) * negMulLog ((1 - x) * d / (1 - α))) =
            d * (x * Real.log (x / α) + (1 - x) * Real.log ((1 - x) / (1 - α))) := by
          simp only [negMulLog]
          have h1 : x * d / α = (x / α) * d := by ring
          have h2 : (1 - x) * d / (1 - α) = ((1 - x) / (1 - α)) * d := by ring
          rw [h1, h2, Real.log_mul (div_pos hx.1 hα0).ne' hd.ne',
            Real.log_mul (div_pos (by linarith [hx.2]) h1α).ne' hd.ne']
          field_simp [hα0.ne', h1α.ne']; ring
        rw [hEq]
        nlinarith
      exact le_of_tendsto_of_tendsto hlimL hlim hev
    · have hkl := binary_kl_ge_two_sq_interior hα0 hα1 hβpos hβlt1
      have hEq : negMulLog d -
            (α * negMulLog (β * d / α) + (1 - α) * negMulLog ((1 - β) * d / (1 - α))) =
          d * (β * Real.log (β / α) + (1 - β) * Real.log ((1 - β) / (1 - α))) := by
        simp only [negMulLog]
        have h1 : β * d / α = (β / α) * d := by ring
        have h2 : (1 - β) * d / (1 - α) = ((1 - β) / (1 - α)) * d := by ring
        rw [h1, h2, Real.log_mul (div_pos hβpos hα0).ne' hd.ne',
          Real.log_mul (div_pos (by linarith) h1α).ne' hd.ne']
        field_simp [hα0.ne', h1α.ne']; ring
      rw [hEq]
      nlinarith

/-- Jensen's inequality for `negMulLog` on a finite weighted average. -/
theorem sum_mul_negMulLog_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, w i * negMulLog (x i) ≤ negMulLog (∑ i ∈ s, w i * x i) := by
  simpa [smul_eq_mul] using
    concaveOn_negMulLog.le_map_sum hw hw1 (fun i hi => hx i hi)

/-- Number of edges of a bipartite relation `E : X → Y → Prop` between finite sets `A` and `B`. -/
@[expose] noncomputable def bipEdgeCount {X Y : Type*}
    (E : X → Y → Prop) [DecidableRel E] (A : Finset X) (B : Finset Y) : ℕ :=
  ((A ×ˢ B).filter fun p => E p.1 p.2).card

/-- Edge density of a bipartite relation `E : X → Y → Prop` between finite sets `A` and `B`
(defined as `0` when either set is empty). -/
@[expose] noncomputable def bipDensity {X Y : Type*}
    (E : X → Y → Prop) [DecidableRel E] (A : Finset X) (B : Finset Y) : ℝ :=
  if A.card = 0 ∨ B.card = 0 then 0
  else (bipEdgeCount E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

theorem bipDensity_nonneg {X Y : Type*}
    (E : X → Y → Prop) [DecidableRel E] (A : Finset X) (B : Finset Y) :
    0 ≤ bipDensity E A B := by
  unfold bipDensity; split_ifs <;> positivity

theorem bipDensity_le_one {X Y : Type*}
    (E : X → Y → Prop) [DecidableRel E] (A : Finset X) (B : Finset Y) :
    bipDensity E A B ≤ 1 := by
  unfold bipDensity
  split_ifs with h
  · norm_num
  · have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
      push Not at h
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h.1)
        (by exact_mod_cast Nat.pos_of_ne_zero h.2)
    rw [div_le_one hpos]
    have hle : bipEdgeCount E A B ≤ A.card * B.card := by
      simpa [bipEdgeCount, Finset.card_product] using
        Finset.card_filter_le (A ×ˢ B) (fun p => E p.1 p.2)
    exact_mod_cast hle

/-- Partitioned mean entropy of a bipartite relation `E` on `X × Y` under partitions `pX`, `pY`. -/
@[expose] noncomputable def bipPartEntropy {X Y ι κ : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : X → Y → Prop) [DecidableRel E] (pX : X → ι) (pY : Y → κ) : ℝ :=
  ∑ a : ι, ∑ b : κ,
    let A := Finset.univ.filter fun x => pX x = a
    let B := Finset.univ.filter fun y => pY y = b
    ((A.card : ℝ) * (B.card : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
      negMulLog (bipDensity E A B)

/-- Entropy drop `Δ(pX, pY) = negMulLog(d(X, Y)) - bipPartEntropy E pX pY`. -/
@[expose] noncomputable def bipEntropyDrop {X Y ι κ : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : X → Y → Prop) [DecidableRel E] (pX : X → ι) (pY : Y → κ) : ℝ :=
  negMulLog (bipDensity E Finset.univ Finset.univ) - bipPartEntropy E pX pY

/-- Monotonicity of `bipPartEntropy` under refinement: if `(pX', pY')` refines `(pX, pY)`, then
`bipPartEntropy E pX' pY' ≤ bipPartEntropy E pX pY`. -/
theorem bipPartEntropy_le_of_refines {X Y ι κ ι' κ' : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    (E : X → Y → Prop) [DecidableRel E]
    (pX : X → ι) (pY : Y → κ) (pX' : X → ι') (pY' : Y → κ')
    (fX : ι' → ι) (fY : κ' → κ) (hX : ∀ x, fX (pX' x) = pX x) (hY : ∀ y, fY (pY' y) = pY y) :
    bipPartEntropy E pX' pY' ≤ bipPartEntropy E pX pY := by
  rcases Nat.eq_zero_or_pos (Fintype.card X) with hX0 | hXpos
  · simp [bipPartEntropy, hX0]
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with hY0 | hYpos
  · simp [bipPartEntropy, hY0]
  have hXYpos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by positivity
  simp only [bipPartEntropy]
  rw [← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
    Finset.univ_product_univ]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : ι' × κ' => (fX q.1, fY q.2))
    (t := (Finset.univ : Finset (ι × κ))) (fun _ _ => mem_univ _)]
  refine Finset.sum_le_sum fun ⟨a, b⟩ _ => ?_
  dsimp only
  set A := Finset.univ.filter fun x => pX x = a
  set B := Finset.univ.filter fun y => pY y = b
  let fib := (Finset.univ : Finset (ι' × κ')).filter fun q => (fX q.1, fY q.2) = (a, b)
  let A' (a' : ι') := Finset.univ.filter fun x => pX' x = a'
  let B' (b' : κ') := Finset.univ.filter fun y => pY' y = b'
  change (∑ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
      negMulLog (bipDensity E (A' q.1) (B' q.2))) ≤ _
  have hcard_sum : ∑ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) := by
    have hnat : ∑ q ∈ fib, (A' q.1).card * (B' q.2).card = A.card * B.card := by
      rw [← Finset.card_product]
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : X × Y => (pX' p.1, pY' p.2)) (t := fib)
        fun ⟨x, y⟩ hp => by
          rw [Finset.mem_coe, mem_product] at hp
          have hx : pX x = a := (mem_filter.mp hp.1).2
          have hy : pY y = b := (mem_filter.mp hp.2).2
          exact mem_coe.mpr (mem_filter.mpr
            ⟨mem_univ _, Prod.ext ((hX x).trans hx) ((hY y).trans hy)⟩)]
      refine Finset.sum_congr rfl fun ⟨a', b'⟩ hq => ?_
      rw [mem_filter] at hq
      have hq' : fX a' = a ∧ fY b' = b := Prod.mk.injEq .. ▸ hq.2
      rw [← Finset.card_product]
      congr 1; ext ⟨x, y⟩
      simp only [mem_product, A', B', A, B, mem_filter, mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨(hX x).symm.trans hq'.1, (hY y).symm.trans hq'.2⟩, rfl, rfl⟩
      · rintro ⟨-, rfl, rfl⟩; exact ⟨rfl, rfl⟩
    exact_mod_cast hnat
  rcases Nat.eq_zero_or_pos (A.card * B.card) with hAB0 | hABpos
  · have hzero : ∀ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) = 0 := by
      have hsum0 : ∑ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) = 0 := by
        rw [hcard_sum]; exact_mod_cast hAB0
      exact fun q hq => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).mp hsum0 q hq
    have hlhs : ∑ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * negMulLog (bipDensity E (A' q.1) (B' q.2)) =
        0 := Finset.sum_eq_zero fun q hq => by rw [hzero q hq, zero_div, zero_mul]
    have hrhs : ((A.card : ℝ) * (B.card : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
        negMulLog (bipDensity E A B) = 0 := by
      have : (A.card : ℝ) * (B.card : ℝ) = 0 := by exact_mod_cast hAB0
      rw [this, zero_div, zero_mul]
    rw [hlhs, hrhs]
  · have hABposR : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hABpos
    have hApos : A.card ≠ 0 := (mul_ne_zero_iff.mp hABpos.ne').1
    have hBpos : B.card ≠ 0 := (mul_ne_zero_iff.mp hABpos.ne').2
    let w : ι' × κ' → ℝ :=
      fun q => ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) / ((A.card : ℝ) * (B.card : ℝ))
    have hw1 : ∑ q ∈ fib, w q = 1 := by
      simp only [w, ← Finset.sum_div, hcard_sum, div_self hABposR.ne']
    have hedge_sum : ∑ q ∈ fib, w q * bipDensity E (A' q.1) (B' q.2) = bipDensity E A B := by
      have hnum : ∑ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) *
          bipDensity E (A' q.1) (B' q.2) = (bipEdgeCount E A B : ℝ) := by
        have hterm : ∀ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) *
            bipDensity E (A' q.1) (B' q.2) = (bipEdgeCount E (A' q.1) (B' q.2) : ℝ) := by
          intro ⟨a', b'⟩ _
          unfold bipDensity
          split_ifs with h0
          · rcases h0 with ha0 | hb0
            · have he : bipEdgeCount E (A' a') (B' b') = 0 := by
                have hA0 : A' a' = ∅ := Finset.card_eq_zero.mp ha0
                simp [bipEdgeCount, hA0]
              simp [ha0, he]
            · have he : bipEdgeCount E (A' a') (B' b') = 0 := by
                have hB0 : B' b' = ∅ := Finset.card_eq_zero.mp hb0
                simp [bipEdgeCount, hB0]
              simp [hb0, he]
          · push Not at h0
            have hne : ((A' a').card : ℝ) * ((B' b').card : ℝ) ≠ 0 :=
              mul_ne_zero (by exact_mod_cast h0.1) (by exact_mod_cast h0.2)
            exact mul_div_cancel₀ _ hne
        rw [Finset.sum_congr rfl hterm]
        have hnat : ∑ q ∈ fib, bipEdgeCount E (A' q.1) (B' q.2) = bipEdgeCount E A B := by
          unfold bipEdgeCount
          rw [Finset.card_eq_sum_card_fiberwise (f := fun p : X × Y => (pX' p.1, pY' p.2))
            (t := fib) fun ⟨x, y⟩ hp => by
              rw [Finset.mem_coe, mem_filter, mem_product] at hp
              have hx : pX x = a := (mem_filter.mp hp.1.1).2
              have hy : pY y = b := (mem_filter.mp hp.1.2).2
              exact mem_coe.mpr (mem_filter.mpr
                ⟨mem_univ _, Prod.ext ((hX x).trans hx) ((hY y).trans hy)⟩)]
          refine Finset.sum_congr rfl fun ⟨a', b'⟩ hq => ?_
          rw [mem_filter] at hq
          have hq' : fX a' = a ∧ fY b' = b := Prod.mk.injEq .. ▸ hq.2
          congr 1; ext ⟨x, y⟩
          simp only [mem_filter, mem_product, A', B', A, B, mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨rfl, rfl⟩, hE⟩
            exact ⟨⟨⟨(hX x).symm.trans hq'.1, (hY y).symm.trans hq'.2⟩, hE⟩, rfl, rfl⟩
          · rintro ⟨⟨-, hE⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hE⟩
        exact_mod_cast hnat
      calc ∑ q ∈ fib, w q * bipDensity E (A' q.1) (B' q.2)
          = (∑ q ∈ fib, ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) *
              bipDensity E (A' q.1) (B' q.2)) / ((A.card : ℝ) * (B.card : ℝ)) := by
            simp only [w, div_mul_eq_mul_div, ← Finset.sum_div]
        _ = (bipEdgeCount E A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ)) := by rw [hnum]
        _ = bipDensity E A B := by simp [bipDensity, hApos, hBpos]
    have hjensen := sum_mul_negMulLog_le fib w (fun q => bipDensity E (A' q.1) (B' q.2))
      (fun _ _ => by positivity) hw1 (fun q _ => bipDensity_nonneg E _ _)
    rw [hedge_sum] at hjensen
    have hfactor : ∀ q ∈ fib,
        ((A' q.1).card : ℝ) * ((B' q.2).card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          negMulLog (bipDensity E (A' q.1) (B' q.2)) =
        (((A.card : ℝ) * (B.card : ℝ)) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
          (w q * negMulLog (bipDensity E (A' q.1) (B' q.2))) := fun q _ => by
      simp only [w]; field_simp [hABposR.ne', hXYpos.ne']
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hjensen (by positivity)

/-- Entropy drop is always nonnegative (`Δ(pX, pY) ≥ 0`). -/
theorem bipEntropyDrop_nonneg {X Y ι κ : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : X → Y → Prop) [DecidableRel E] (pX : X → ι) (pY : Y → κ) :
    0 ≤ bipEntropyDrop E pX pY := by
  have htriv : bipPartEntropy E (fun _ : X => ()) (fun _ : Y => ()) =
      negMulLog (bipDensity E Finset.univ Finset.univ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with hX0 | hXpos
    · simp [bipPartEntropy, bipDensity, hX0]
    rcases Nat.eq_zero_or_pos (Fintype.card Y) with hY0 | hYpos
    · simp [bipPartEntropy, bipDensity, hY0]
    simp only [bipPartEntropy, Fintype.sum_unique, Finset.filter_true]
    have hne : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≠ 0 := by positivity
    simp [div_self hne]
  have hle := bipPartEntropy_le_of_refines E (fun _ : X => ()) (fun _ : Y => ()) pX pY
    (fun _ => ()) (fun _ => ()) (fun _ => rfl) (fun _ => rfl)
  rw [htriv] at hle
  unfold bipEntropyDrop
  linarith

/-- If `U ⊆ X × Y` is a union of cells of `(pX, pY)` with area fraction `α = |U| / (|X||Y|)` and
edge fraction `β = |E ∩ U| / |E|`, then `bipEntropyDrop E pX pY ≥ 2 * d * (β - α)^2`. -/
theorem bipEntropyDrop_ge_two_mul_sq_of_cellUnion {X Y ι κ : Type*}
    [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : X → Y → Prop) [DecidableRel E] (pX : X → ι) (pY : Y → κ)
    (U : Finset (X × Y))
    (hcell : ∀ x₁ x₂ y₁ y₂, pX x₁ = pX x₂ → pY y₁ = pY y₂ →
      ((x₁, y₁) ∈ U ↔ (x₂, y₂) ∈ U))
    (hd : 0 < bipDensity E Finset.univ Finset.univ) :
    let d := bipDensity E Finset.univ Finset.univ
    let α := (U.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
    let β := ((U.filter fun p => E p.1 p.2).card : ℝ) / (bipEdgeCount E Finset.univ Finset.univ : ℝ)
    2 * d * (β - α) ^ 2 ≤ bipEntropyDrop E pX pY := by
  classical
  dsimp only
  set d := bipDensity E Finset.univ Finset.univ
  set α := (U.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))
  set β := ((U.filter fun p => E p.1 p.2).card : ℝ) / (bipEdgeCount E Finset.univ Finset.univ : ℝ)
  have hXY_ne : (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) ≠ 0 := by
    intro h0; simp only [d, bipDensity] at hd
    have : Fintype.card X = 0 ∨ Fintype.card Y = 0 := by
      rcases mul_eq_zero.mp h0 with h | h <;> [left; right] <;> exact_mod_cast h
    simp [Finset.card_univ, this] at hd
  have hXY_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
    lt_of_le_of_ne (by positivity) hXY_ne.symm
  have hE_eq : (bipEdgeCount E Finset.univ Finset.univ : ℝ) =
      d * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
    have hXne : Fintype.card X ≠ 0 := by
      intro h; apply hXY_ne; simp [h]
    have hYne : Fintype.card Y ≠ 0 := by
      intro h; apply hXY_ne; simp [h]
    simp only [d, bipDensity, Finset.card_univ, hXne, hYne, or_self, ite_false]
    exact (div_mul_cancel₀ _ hXY_ne).symm
  have hE_pos : (0 : ℝ) < (bipEdgeCount E Finset.univ Finset.univ : ℝ) := by
    rw [hE_eq]; exact mul_pos hd hXY_pos
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    rw [div_le_one hXY_pos]
    have : U.card ≤ Fintype.card X * Fintype.card Y := by
      simpa [Fintype.card_prod] using Finset.card_le_univ U
    exact_mod_cast this
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := by
    rw [div_le_one hE_pos]
    have hsub : U.filter (fun p => E p.1 p.2) ⊆
        (Finset.univ ×ˢ Finset.univ).filter fun p => E p.1 p.2 := fun p hp => by
      rw [mem_filter] at hp ⊢; exact ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hp.2⟩
    exact_mod_cast Finset.card_le_card hsub
  rcases eq_or_lt_of_le hα0 with hαeq0 | hαpos
  · have hU0 : U = ∅ := Finset.card_eq_zero.mp (by
      have : (U.card : ℝ) = 0 := (div_eq_zero_iff.mp hαeq0.symm).resolve_right hXY_ne
      exact_mod_cast this)
    have hβeq0 : β = 0 := by simp [β, hU0]
    rw [← hαeq0, hβeq0]; simp [bipEntropyDrop_nonneg]
  rcases eq_or_lt_of_le hα1 with hαeq1 | hαlt1
  · have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by
      have : (U.card : ℝ) = (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
        (div_eq_one_iff_eq hXY_ne).mp hαeq1
      rw [Fintype.card_prod]; exact_mod_cast this)
    have hβeq1 : β = 1 := by
      have hcard : (U.filter fun p => E p.1 p.2).card = bipEdgeCount E Finset.univ Finset.univ := by
        simp [bipEdgeCount, hUuniv, Finset.univ_product_univ]
      simp only [β, hcard, div_self hE_pos.ne']
    rw [hαeq1, hβeq1]; simp [bipEntropyDrop_nonneg]
  -- Partition cells `(a, b) : ι × κ` into those inside `U` (`C₁`) and those outside `U` (`C₀`).
  let A (a : ι) := Finset.univ.filter fun x => pX x = a
  let B (b : κ) := Finset.univ.filter fun y => pY y = b
  let inU (q : ι × κ) : Prop := ∃ x ∈ A q.1, ∃ y ∈ B q.2, (x, y) ∈ U
  let C₁ : Finset (ι × κ) := Finset.univ.filter inU
  let C₀ : Finset (ι × κ) := Finset.univ.filter fun q => ¬ inU q
  have hcell_inU : ∀ q ∈ C₁, ∀ x ∈ A q.1, ∀ y ∈ B q.2, (x, y) ∈ U := by
    intro q hq x hx y hy
    obtain ⟨x₀, hx₀, y₀, hy₀, h0⟩ := (mem_filter.mp hq).2
    exact (hcell x₀ x y₀ y ((mem_filter.mp hx₀).2.trans (mem_filter.mp hx).2.symm)
      ((mem_filter.mp hy₀).2.trans (mem_filter.mp hy).2.symm)).mp h0
  have hcell_notU : ∀ q ∈ C₀, ∀ x ∈ A q.1, ∀ y ∈ B q.2, (x, y) ∉ U := by
    intro q hq x hx y hy hmem
    exact (mem_filter.mp hq).2 ⟨x, hx, y, hy, hmem⟩
  have hsum_card₁ : ∑ q ∈ C₁, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) = (U.card : ℝ) := by
    have hnat : ∑ q ∈ C₁, (A q.1).card * (B q.2).card = U.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : X × Y => (pX p.1, pY p.2)) (t := C₁)
        fun ⟨x, y⟩ hp => mem_filter.mpr ⟨mem_univ _, x, mem_filter.mpr ⟨mem_univ _, rfl⟩,
          y, mem_filter.mpr ⟨mem_univ _, rfl⟩, hp⟩]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hq => ?_
      rw [← Finset.card_product]
      congr 1; ext ⟨x, y⟩
      simp only [mem_product, mem_filter, A, B, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hcell_inU (a, b) hq x (mem_filter.mpr ⟨mem_univ _, h1⟩)
        y (mem_filter.mpr ⟨mem_univ _, h2⟩), h1, h2⟩, fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
    exact_mod_cast hnat
  have hsum_card₀ : ∑ q ∈ C₀, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) =
      (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) - (U.card : ℝ) := by
    have htot : ∑ q : ι × κ, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) =
        (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
      have hnat : ∑ q : ι × κ, (A q.1).card * (B q.2).card = Fintype.card X * Fintype.card Y := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
        congr 1
        · exact (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
            (f := pX) fun _ _ => mem_univ _).symm.trans (by simp)
        · exact (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ)
            (f := pY) fun _ _ => mem_univ _).symm.trans (by simp)
      exact_mod_cast hnat
    have hsplit : ∑ q : ι × κ, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) =
        (∑ q ∈ C₁, ((A q.1).card : ℝ) * ((B q.2).card : ℝ)) +
        (∑ q ∈ C₀, ((A q.1).card : ℝ) * ((B q.2).card : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ inU _).symm
    linarith
  have hsum_edge₁ : ∑ q ∈ C₁, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) *
      bipDensity E (A q.1) (B q.2) = ((U.filter fun p => E p.1 p.2).card : ℝ) := by
    have hterm : ∀ q ∈ C₁, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) *
        bipDensity E (A q.1) (B q.2) = (bipEdgeCount E (A q.1) (B q.2) : ℝ) := fun q _ => by
      unfold bipDensity; split_ifs with h0
      · rcases h0 with ha0 | hb0
        · simp [bipEdgeCount, Finset.card_eq_zero.mp ha0]
        · simp [bipEdgeCount, Finset.card_eq_zero.mp hb0]
      · push Not at h0
        exact mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast h0.1) (by exact_mod_cast h0.2))
    rw [Finset.sum_congr rfl hterm]
    have hnat : ∑ q ∈ C₁, bipEdgeCount E (A q.1) (B q.2) = (U.filter fun p => E p.1 p.2).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : X × Y => (pX p.1, pY p.2)) (t := C₁)
        fun ⟨x, y⟩ hp => mem_filter.mpr ⟨mem_univ _, x, mem_filter.mpr ⟨mem_univ _, rfl⟩,
          y, mem_filter.mpr ⟨mem_univ _, rfl⟩, (mem_filter.mp hp).1⟩]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hq => ?_
      unfold bipEdgeCount; congr 1; ext ⟨x, y⟩
      simp only [mem_filter, mem_product, A, B, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨⟨h1, h2⟩, hE⟩ => ⟨⟨hcell_inU (a, b) hq x (mem_filter.mpr ⟨mem_univ _, h1⟩)
        y (mem_filter.mpr ⟨mem_univ _, h2⟩), hE⟩, h1, h2⟩, fun ⟨⟨_, hE⟩, h1, h2⟩ => ⟨⟨h1, h2⟩, hE⟩⟩
    exact_mod_cast hnat
  have hsum_edge₀ : ∑ q ∈ C₀, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) *
      bipDensity E (A q.1) (B q.2) =
      (bipEdgeCount E Finset.univ Finset.univ : ℝ) - ((U.filter fun p => E p.1 p.2).card : ℝ) := by
    have htot : ∑ q : ι × κ, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) *
        bipDensity E (A q.1) (B q.2) = (bipEdgeCount E Finset.univ Finset.univ : ℝ) := by
      have hterm : ∀ q : ι × κ, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) *
          bipDensity E (A q.1) (B q.2) = (bipEdgeCount E (A q.1) (B q.2) : ℝ) := fun q => by
        unfold bipDensity; split_ifs with h0
        · rcases h0 with ha0 | hb0
          · simp [bipEdgeCount, Finset.card_eq_zero.mp ha0]
          · simp [bipEdgeCount, Finset.card_eq_zero.mp hb0]
        · push Not at h0
          exact mul_div_cancel₀ _ (mul_ne_zero (by exact_mod_cast h0.1) (by exact_mod_cast h0.2))
      rw [Finset.sum_congr rfl fun q _ => hterm q]
      have hnat : ∑ q : ι × κ, bipEdgeCount E (A q.1) (B q.2) =
          bipEdgeCount E Finset.univ Finset.univ := by
        unfold bipEdgeCount
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p : X × Y => (pX p.1, pY p.2))
          (t := Finset.univ) fun _ _ => mem_univ _]
        refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
        congr 1; ext ⟨x, y⟩
        simp only [mem_filter, mem_product, A, B, mem_univ, true_and, Prod.mk.injEq]
        tauto
      exact_mod_cast hnat
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι × κ)) inU
      fun q => ((A q.1).card : ℝ) * ((B q.2).card : ℝ) * bipDensity E (A q.1) (B q.2)).symm
    linarith
  -- Apply Jensen on `C₁` and `C₀` separately, then combine with `negMulLog_binary_drop`.
  have hUpos : (0 : ℝ) < (U.card : ℝ) := by
    have : 0 < α * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := mul_pos hαpos hXY_pos
    rwa [show α * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) =
      U.card from div_mul_cancel₀ _ hXY_ne] at this
  have hUcpos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) - (U.card : ℝ) := by
    have : (U.card : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) :=
      (div_lt_one hXY_pos).mp hαlt1
    linarith
  have hXneR : (Fintype.card X : ℝ) ≠ 0 := (mul_ne_zero_iff.mp hXY_ne).1
  have hYneR : (Fintype.card Y : ℝ) ≠ 0 := (mul_ne_zero_iff.mp hXY_ne).2
  have hj1 : ∑ q ∈ C₁, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * negMulLog (bipDensity E (A q.1) (B q.2)) ≤
      α * negMulLog (β * d / α) := by
    let w₁ (q : ι × κ) : ℝ := ((A q.1).card : ℝ) * ((B q.2).card : ℝ) / (U.card : ℝ)
    have hw₁ : ∑ q ∈ C₁, w₁ q = 1 := by
      simp only [w₁, ← Finset.sum_div, hsum_card₁, div_self hUpos.ne']
    have havg₁ : ∑ q ∈ C₁, w₁ q * bipDensity E (A q.1) (B q.2) = β * d / α := by
      calc ∑ q ∈ C₁, w₁ q * bipDensity E (A q.1) (B q.2)
          = ((U.filter fun p => E p.1 p.2).card : ℝ) / (U.card : ℝ) := by
            simp only [w₁, div_mul_eq_mul_div, ← Finset.sum_div, hsum_edge₁]
        _ = β * d / α := by
            simp only [β, α, hE_eq]
            field_simp [hUpos.ne', hXneR, hYneR, hd.ne']
    have hjen := sum_mul_negMulLog_le C₁ w₁ (fun q => bipDensity E (A q.1) (B q.2))
      (fun q _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hUpos.le)
      hw₁ (fun q _ => bipDensity_nonneg E _ _)
    rw [havg₁] at hjen
    have hfac : ∀ q ∈ C₁, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * negMulLog (bipDensity E (A q.1) (B q.2)) =
        α * (w₁ q * negMulLog (bipDensity E (A q.1) (B q.2))) := fun q _ => by
      have hmul : ((A q.1).card : ℝ) * ((B q.2).card : ℝ) /
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) = α * w₁ q := by
        change _ = ((U.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
          (((A q.1).card : ℝ) * ((B q.2).card : ℝ) / (U.card : ℝ))
        rw [div_mul_div_comm, mul_comm (U.card : ℝ), mul_div_mul_right _ _ hUpos.ne']
      rw [hmul, mul_assoc]
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hjen hαpos.le
  have hj0 : ∑ q ∈ C₀, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * negMulLog (bipDensity E (A q.1) (B q.2)) ≤
      (1 - α) * negMulLog ((1 - β) * d / (1 - α)) := by
    let w₀ (q : ι × κ) : ℝ :=
      ((A q.1).card : ℝ) * ((B q.2).card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) -
        (U.card : ℝ))
    have hw₀ : ∑ q ∈ C₀, w₀ q = 1 := by
      simp only [w₀, ← Finset.sum_div, hsum_card₀, div_self hUcpos.ne']
    have h1α_eq : 1 - α = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) - (U.card : ℝ)) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) := by
      simp only [α]; field_simp [hXneR, hYneR]
    have havg₀ : ∑ q ∈ C₀, w₀ q * bipDensity E (A q.1) (B q.2) = (1 - β) * d / (1 - α) := by
      calc ∑ q ∈ C₀, w₀ q * bipDensity E (A q.1) (B q.2)
          = ((bipEdgeCount E Finset.univ Finset.univ : ℝ) -
              ((U.filter fun p => E p.1 p.2).card : ℝ)) /
              ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) - (U.card : ℝ)) := by
            simp only [w₀, div_mul_eq_mul_div, ← Finset.sum_div, hsum_edge₀]
        _ = (1 - β) * d / (1 - α) := by
            rw [h1α_eq]; simp only [β, hE_eq]
            field_simp [hUcpos.ne', hXneR, hYneR, hd.ne']
    have hjen := sum_mul_negMulLog_le C₀ w₀ (fun q => bipDensity E (A q.1) (B q.2))
      (fun q _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hUcpos.le)
      hw₀ (fun q _ => bipDensity_nonneg E _ _)
    rw [havg₀] at hjen
    have hfac : ∀ q ∈ C₀, ((A q.1).card : ℝ) * ((B q.2).card : ℝ) /
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * negMulLog (bipDensity E (A q.1) (B q.2)) =
        (1 - α) * (w₀ q * negMulLog (bipDensity E (A q.1) (B q.2))) := fun q _ => by
      have hmul : ((A q.1).card : ℝ) * ((B q.2).card : ℝ) /
          ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) = (1 - α) * w₀ q := by
        rw [h1α_eq]
        change _ = (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) - (U.card : ℝ)) /
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) *
          (((A q.1).card : ℝ) * ((B q.2).card : ℝ) /
            ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) - (U.card : ℝ)))
        rw [div_mul_div_comm,
          mul_comm ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ) - (U.card : ℝ)),
          mul_div_mul_right _ _ hUcpos.ne']
      rw [hmul, mul_assoc]
    rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hjen (by linarith)
  have hpart_le : bipPartEntropy E pX pY ≤
      α * negMulLog (β * d / α) + (1 - α) * negMulLog ((1 - β) * d / (1 - α)) := by
    simp only [bipPartEntropy]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ inU]
    exact add_le_add hj1 hj0
  have hdrop := negMulLog_binary_drop hd hαpos hαlt1 hβ0 hβ1
  unfold bipEntropyDrop
  linarith

end EntropyPinsker


end CslibFrontier.SimpleGraph
