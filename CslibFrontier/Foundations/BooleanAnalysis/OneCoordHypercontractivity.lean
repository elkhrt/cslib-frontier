module


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Coordinate Bonami–Beckner Hypercontractivity on Finite Alphabets

Uniform `L^p` norms, ANOVA / Efron–Stein decompositions, and the one-coordinate Bonami–Beckner
hypercontractive inequality for functions on uniform finite probability spaces of cardinality
at least 2:

- `unifExpect`, `unifLpNorm`: uniform expectation and `L^p` norms on finite types.
- `condExpect`, `anovaComponent`, `levelProj`, `HasDegreeLe`: coordinate conditional expectations,
  ANOVA decomposition, and degree-bounded functions on product spaces `ι → α`.
- `noiseOp`, `noiseOp1`, `hypercontractivity_oneCoord`: Bonami–Beckner noise operator and exact
  one-coordinate hypercontractive inequality for `q ≥ 2`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open scoped BigOperators

section ClassicalHypercontractivity

variable {ι α : Type*}

/-- Uniform expectation of a real-valued function on a finite nonempty type. -/
@[expose] noncomputable def unifExpect {β : Type*} [Fintype β] (f : β → ℝ) : ℝ :=
  (∑ x : β, f x) / (Fintype.card β : ℝ)

/-- Uniform `L^q` norm `(𝔼[|f|^q])^(1/q)` on a finite nonempty type. -/
@[expose] noncomputable def unifLpNorm {β : Type*} [Fintype β] (q : ℝ) (f : β → ℝ) : ℝ :=
  (unifExpect fun x => |f x| ^ q) ^ (1 / q)

lemma unifExpect_nonneg {β : Type*} [Fintype β] {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ unifExpect f :=
  div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

lemma unifExpect_const {β : Type*} [Fintype β] [Nonempty β] (c : ℝ) :
    unifExpect (fun _ : β => c) = c := by
  have hpos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
  simp [unifExpect, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hpos.ne']

lemma unifExpect_add {β : Type*} [Fintype β] (f g : β → ℝ) :
    unifExpect (fun x => f x + g x) = unifExpect f + unifExpect g := by
  simp [unifExpect, Finset.sum_add_distrib, add_div]

lemma unifExpect_smul {β : Type*} [Fintype β] (c : ℝ) (f : β → ℝ) :
    unifExpect (fun x => c * f x) = c * unifExpect f := by
  simp [unifExpect, ← Finset.mul_sum, mul_div_assoc]

lemma unifLpNorm_nonneg {β : Type*} [Fintype β] (q : ℝ) (f : β → ℝ) :
    0 ≤ unifLpNorm q f :=
  Real.rpow_nonneg (unifExpect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _

lemma unifLpNorm_one_eq {β : Type*} [Fintype β] (f : β → ℝ) :
    unifLpNorm 1 f = unifExpect fun x => |f x| := by
  simp [unifLpNorm]

lemma unifLpNorm_two_sq {β : Type*} [Fintype β] (f : β → ℝ) :
    (unifLpNorm 2 f) ^ 2 = unifExpect fun x => (f x) ^ 2 := by
  unfold unifLpNorm
  have hnonneg : 0 ≤ unifExpect fun x => |f x| ^ (2 : ℝ) :=
    unifExpect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg,
    show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  congr 1; ext x; rw [Real.rpow_two, sq_abs]

lemma unifLpNorm_rpow {β : Type*} [Fintype β] {q : ℝ} (hq : 0 < q) (f : β → ℝ) :
    (unifLpNorm q f) ^ q = unifExpect fun x => |f x| ^ q := by
  unfold unifLpNorm
  have hnonneg : 0 ≤ unifExpect fun x => |f x| ^ q :=
    unifExpect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [← Real.rpow_mul hnonneg, one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Conditional expectation `E_S f(x) = 𝔼_y[f(x_S, y_{Sᶜ})]` keeping coordinates in `S` fixed. -/
@[expose] noncomputable def condExpect [Fintype ι] [DecidableEq ι] [Fintype α]
    (S : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  unifExpect fun y : ι → α => f (fun i => if i ∈ S then x i else y i)

/-- Efron–Stein / ANOVA component `f^{=S}` of a function on a finite product space. -/
@[expose] noncomputable def anovaComponent [Fintype ι] [DecidableEq ι] [Fintype α]
    (S : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * condExpect T f x

/-- Degree-`d` homogeneous projection `f^{=d} = ∑_{|S|=d} f^{=S}`. -/
@[expose] noncomputable def levelProj [Fintype ι] [DecidableEq ι] [Fintype α]
    (d : ℕ) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = d), anovaComponent S f x

/-- A function on `α^ι` has degree at most `d` if `f^{=S} = 0` whenever `|S| > d`. -/
@[expose] def HasDegreeLe [Fintype ι] [DecidableEq ι] [Fintype α]
    (d : ℕ) (f : (ι → α) → ℝ) : Prop :=
  ∀ S : Finset ι, d < S.card → anovaComponent S f = 0

/-- Bonami–Beckner noise operator `T_ρ f = ∑_S ρ^|S| f^{=S}` on `α^ι`. -/
@[expose] noncomputable def noiseOp [Fintype ι] [DecidableEq ι] [Fintype α]
    (ρ : ℝ) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  ∑ S : Finset ι, ρ ^ S.card * anovaComponent S f x

/-- Single-coordinate noise operator `(T_ρ g)(x) = ρ g(x) + (1 - ρ) 𝔼[g]`. -/
@[expose] noncomputable def noiseOp1 [Fintype α] (ρ : ℝ) (g : α → ℝ) (x : α) : ℝ :=
  ρ * g x + (1 - ρ) * unifExpect g

/-- Single-coordinate hypercontractivity pointwise bound:
for `q ≥ 2`, `M > 0`, and `|u| ≤ M`, `|1 + u|^q ≤ 1 + q u + ((1+M)^q - 1 - qM)/M^2 * u^2`. -/
private lemma oneCoord_pointwise_rpow_le {q M u : ℝ} (hq : 2 ≤ q) (hM : 0 < M)
    (hu : |u| ≤ M) :
    |1 + u| ^ q ≤ 1 + q * u + ((1 + M) ^ q - 1 - q * M) / M ^ 2 * u ^ 2 := by
  let φ : ℝ → ℝ := fun t => |1 + t| ^ q - 1 - q * t
  -- Step 1: For `v ≥ 0`, `φ (-v) ≤ φ v` (i.e. `|1 - v|^q + 2 q v ≤ (1 + v)^q`).
  have hsymm : ∀ v : ℝ, 0 ≤ v → φ (-v) ≤ φ v := by
    intro v hv
    -- Show `ψ t = (1 + t)^q - |1 - t|^q - 2 q t ≥ 0` for `t ≥ 0`.
    let ψ : ℝ → ℝ := fun t => (1 + t) ^ q - |1 - t| ^ q - 2 * q * t
    have hψ_nonneg : 0 ≤ ψ v := by
      -- Split at `t ≤ 1` vs `t ≥ 1`; on `[0, 1]` and `[1, ∞)` we have explicit smooth derivatives.
      let ψ' : ℝ → ℝ := fun t =>
        q * ((1 + t) ^ (q - 1) + (if t ≤ 1 then (1 - t) ^ (q - 1) else -(t - 1) ^ (q - 1)) - 2)
      have hψ'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ψ' t := by
        intro t ht
        dsimp only [ψ']
        refine mul_nonneg (by linarith) ?_
        split_ifs with ht1
        · -- `0 ≤ t ≤ 1`: `(1 + t)^(q-1) + (1 - t)^(q-1) ≥ 2` by convexity of `s ↦ s^(q-1)`.
          have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun s : ℝ => s ^ (q - 1)) :=
            convexOn_rpow (by linarith)
          have hmid := hcvx.2 (show (0 : ℝ) ≤ 1 + t by linarith)
            (show (0 : ℝ) ≤ 1 - t by linarith) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
            (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
          simp only [smul_eq_mul] at hmid
          have harg : 1 / 2 * (1 + t) + 1 / 2 * (1 - t) = 1 := by ring
          rw [harg, Real.one_rpow] at hmid
          linarith
        · -- `1 < t`: `(1 + t)^(q-1) - (t - 1)^(q-1) ≥ 2` since `d/dt ≥ 0` and at `1` it is `≥ 2`.
          have ht1' : 1 < t := not_le.mp ht1
          let r : ℝ → ℝ := fun s => (1 + s) ^ (q - 1) - (s - 1) ^ (q - 1)
          have hr_mono : MonotoneOn r (Set.Ici 1) := by
            apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
            · intro s hs
              have hs1 : 1 ≤ s := hs
              exact ((continuous_const.add continuous_id).rpow_const
                (fun _ => Or.inr (by linarith))).continuousAt.continuousWithinAt.sub
                ((continuous_id.sub continuous_const).rpow_const
                  (fun _ => Or.inr (by linarith))).continuousAt.continuousWithinAt
            · intro s hs
              have hs1 : 1 < s := by simpa [interior_Ici] using hs
              exact (((hasDerivAt_id' s).const_add 1).rpow_const
                  (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub
                (((hasDerivAt_id' s).sub_const 1).rpow_const
                  (Or.inl (by linarith : (s - 1 : ℝ) ≠ 0)))
                |>.differentiableAt.differentiableWithinAt
            · intro s hs
              have hs1 : 1 < s := by simpa [interior_Ici] using hs
              have hd : HasDerivAt r
                  ((q - 1) * (1 + s) ^ (q - 2) - (q - 1) * (s - 1) ^ (q - 2)) s := by
                have h1 := ((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 1)
                  (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))
                have h2 := ((hasDerivAt_id' s).sub_const 1).rpow_const (p := q - 1)
                  (Or.inl (by linarith : (s - 1 : ℝ) ≠ 0))
                convert h1.sub h2 using 1
                have hexp : q - 1 - 1 = q - 2 := by ring
                rw [hexp]; ring
              rw [hd.deriv]
              have hle : (s - 1) ^ (q - 2) ≤ (1 + s) ^ (q - 2) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
              nlinarith
          have hr1 : 2 ≤ r 1 := by
            dsimp only [r]
            rw [sub_self, Real.zero_rpow (by linarith), sub_zero]
            calc
              (2 : ℝ) = (1 + 1) ^ (1 : ℝ) := by norm_num
              _ ≤ (1 + 1) ^ (q - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hge := hr_mono (Set.mem_Ici.2 le_rfl) ht1'.le ht1'.le
          dsimp only [r] at hge
          linarith
      -- Now `ψ` is monotone on `[0, 1]` and on `[1, ∞)`, and `ψ 0 = 0`.
      have hψ_mono_01 : MonotoneOn ψ (Set.Icc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · intro s hs
          have hcont1 : ContinuousAt (fun t : ℝ => (1 + t) ^ q) s :=
            ((continuous_const.add continuous_id).rpow_const
              (fun _ => Or.inr (by linarith))).continuousAt
          have hcont2 : ContinuousAt (fun t : ℝ => |1 - t| ^ q) s :=
            ((continuous_const.sub continuous_id).abs.rpow_const
              (fun _ => Or.inr (by linarith))).continuousAt
          have hcont3 : ContinuousAt (fun t : ℝ => 2 * q * t) s :=
            (continuous_const.mul continuous_id).continuousAt
          exact ((hcont1.sub hcont2).sub hcont3).continuousWithinAt
        · intro s hs
          have hs' : 0 < s ∧ s < 1 := by simpa [interior_Icc] using hs
          have heq : ψ =ᶠ[nhds s] fun t => (1 + t) ^ q - (1 - t) ^ q - 2 * q * t := by
            filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht
            simp [ψ, abs_of_pos (sub_pos.2 ht.2)]
          have hd : HasDerivAt (fun t => (1 + t) ^ q - (1 - t) ^ q - 2 * q * t) (ψ' s) s := by
            have h1 := ((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))
            have h2 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).rpow_const (p := q)
              (Or.inl (by linarith : (1 - s : ℝ) ≠ 0))
            have h3 := (hasDerivAt_id' s).const_mul (2 * q)
            convert (h1.sub h2).sub h3 using 1
            simp only [ψ', ite_eq_left hs'.2.le, Pi.sub_apply]; ring
          exact (hd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' : 0 < s ∧ s < 1 := by simpa [interior_Icc] using hs
          have heq : ψ =ᶠ[nhds s] fun t => (1 + t) ^ q - (1 - t) ^ q - 2 * q * t := by
            filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with t ht
            simp [ψ, abs_of_pos (sub_pos.2 ht.2)]
          have hd : HasDerivAt (fun t => (1 + t) ^ q - (1 - t) ^ q - 2 * q * t) (ψ' s) s := by
            have h1 := ((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))
            have h2 := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).rpow_const (p := q)
              (Or.inl (by linarith : (1 - s : ℝ) ≠ 0))
            have h3 := (hasDerivAt_id' s).const_mul (2 * q)
            convert (h1.sub h2).sub h3 using 1
            simp only [ψ', ite_eq_left hs'.2.le, Pi.sub_apply]; ring
          rw [(hd.congr_of_eventuallyEq heq).deriv]
          exact hψ'_nonneg s hs'.1.le
      have hψ_mono_1 : MonotoneOn ψ (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · intro s hs
          have hcont1 : ContinuousAt (fun t : ℝ => (1 + t) ^ q) s :=
            ((continuous_const.add continuous_id).rpow_const
              (fun _ => Or.inr (by linarith))).continuousAt
          have hcont2 : ContinuousAt (fun t : ℝ => |1 - t| ^ q) s :=
            ((continuous_const.sub continuous_id).abs.rpow_const
              (fun _ => Or.inr (by linarith))).continuousAt
          have hcont3 : ContinuousAt (fun t : ℝ => 2 * q * t) s :=
            (continuous_const.mul continuous_id).continuousAt
          exact ((hcont1.sub hcont2).sub hcont3).continuousWithinAt
        · intro s hs
          have hs1 : 1 < s := by simpa [interior_Ici] using hs
          have heq : ψ =ᶠ[nhds s] fun t => (1 + t) ^ q - (t - 1) ^ q - 2 * q * t := by
            filter_upwards [Ioi_mem_nhds hs1] with t ht
            have ht1 : 1 < t := ht
            have hneg : 1 - t < 0 := by linarith
            simp [ψ, abs_of_neg hneg]
          have hd : HasDerivAt (fun t => (1 + t) ^ q - (t - 1) ^ q - 2 * q * t) (ψ' s) s := by
            have h1 := ((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))
            have h2 := ((hasDerivAt_id' s).sub_const 1).rpow_const (p := q)
              (Or.inl (by linarith : (s - 1 : ℝ) ≠ 0))
            have h3 := (hasDerivAt_id' s).const_mul (2 * q)
            convert (h1.sub h2).sub h3 using 1
            simp only [ψ', ite_eq_right (not_le.mpr hs1)]; ring
          exact (hd.congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs1 : 1 < s := by simpa [interior_Ici] using hs
          have heq : ψ =ᶠ[nhds s] fun t => (1 + t) ^ q - (t - 1) ^ q - 2 * q * t := by
            filter_upwards [Ioi_mem_nhds hs1] with t ht
            have ht1 : 1 < t := ht
            have hneg : 1 - t < 0 := by linarith
            simp [ψ, abs_of_neg hneg]
          have hd : HasDerivAt (fun t => (1 + t) ^ q - (t - 1) ^ q - 2 * q * t) (ψ' s) s := by
            have h1 := ((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))
            have h2 := ((hasDerivAt_id' s).sub_const 1).rpow_const (p := q)
              (Or.inl (by linarith : (s - 1 : ℝ) ≠ 0))
            have h3 := (hasDerivAt_id' s).const_mul (2 * q)
            convert (h1.sub h2).sub h3 using 1
            simp only [ψ', ite_eq_right (not_le.mpr hs1)]; ring
          rw [(hd.congr_of_eventuallyEq heq).deriv]
          exact hψ'_nonneg s (by linarith)
      have hψ0 : ψ 0 = 0 := by simp [ψ]
      by_cases hv1 : v ≤ 1
      · exact hψ0 ▸ hψ_mono_01 ⟨le_rfl, zero_le_one⟩ ⟨hv, hv1⟩ hv
      · have h1 : 0 ≤ ψ 1 :=
          hψ0 ▸ hψ_mono_01 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
        exact h1.trans (hψ_mono_1 (Set.mem_Ici.2 le_rfl) (le_of_not_ge hv1) (le_of_not_ge hv1))
    dsimp only [φ, ψ] at hψ_nonneg ⊢
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + v)]
    have hsub : 1 + -v = 1 - v := by ring
    rw [hsub]
    linarith
  -- Step 2: For `0 < v ≤ M`, `φ v / v^2 ≤ φ M / M^2`.
  have hmono_ratio : ∀ v : ℝ, 0 < v → v ≤ M → φ v / v ^ 2 ≤ φ M / M ^ 2 := by
    let h : ℝ → ℝ := fun t => ((1 + t) ^ q - 1 - q * t) / t ^ 2
    let k : ℝ → ℝ := fun t => q * t * ((1 + t) ^ (q - 1) - 1) - 2 * ((1 + t) ^ q - 1 - q * t)
    let k' : ℝ → ℝ := fun t => q * (q - 1) * t * (1 + t) ^ (q - 2) - q * ((1 + t) ^ (q - 1) - 1)
    have hk'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ k' t := by
      have hmono : MonotoneOn k' (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro s hs
          have hs0 : 0 ≤ s := hs
          have h1 : ContinuousAt (fun t : ℝ => q * (q - 1) * t * (1 + t) ^ (q - 2)) s :=
            ((continuous_const.mul continuous_id).mul
              ((continuous_const.add continuous_id).rpow_const
                (fun _ => Or.inr (by linarith)))).continuousAt
          have h2 : ContinuousAt (fun t : ℝ => q * ((1 + t) ^ (q - 1) - 1)) s :=
            (continuous_const.mul (((continuous_const.add continuous_id).rpow_const
              (fun _ => Or.inr (by linarith))).sub continuous_const)).continuousAt
          exact (h1.sub h2).continuousWithinAt
        · intro s hs
          have hs0 : 0 < s := by simpa [interior_Ici] using hs
          have ha := ((hasDerivAt_id' s).const_mul (q * (q - 1))).mul
            (((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 2)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0)))
          have hb := ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 1)
            (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).const_mul q
          exact (ha.sub hb).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs0 : 0 < s := by simpa [interior_Ici] using hs
          have ha := ((hasDerivAt_id' s).const_mul (q * (q - 1))).mul
            (((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 2)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0)))
          have hb := ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 1)
            (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).const_mul q
          have hd : HasDerivAt k' (q * (q - 1) * (q - 2) * s * (1 + s) ^ (q - 3)) s := by
            convert ha.sub hb using 1
            have hexp : q - 1 - 1 = q - 2 := by ring
            have hexp2 : q - 2 - 1 = q - 3 := by ring
            rw [hexp, hexp2]; ring
          rw [hd.deriv]
          have hq1 : 0 ≤ q - 1 := by linarith
          have hq2 : 0 ≤ q - 2 := by linarith
          have h1 : 0 ≤ q * (q - 1) * (q - 2) * s := by positivity
          exact mul_nonneg h1 (Real.rpow_nonneg (by linarith) _)
      intro t ht
      have hk0 : k' 0 = 0 := by simp [k']
      exact hk0 ▸ hmono (Set.mem_Ici.2 le_rfl) ht ht
    have hk_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ k t := by
      have hmono : MonotoneOn k (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · intro s hs
          have h1 : ContinuousAt (fun t : ℝ => q * t * ((1 + t) ^ (q - 1) - 1)) s :=
            ((continuous_const.mul continuous_id).mul
              (((continuous_const.add continuous_id).rpow_const
                (fun _ => Or.inr (by linarith))).sub continuous_const)).continuousAt
          have h2 : ContinuousAt (fun t : ℝ => 2 * ((1 + t) ^ q - 1 - q * t)) s :=
            (continuous_const.mul ((((continuous_const.add continuous_id).rpow_const
              (fun _ => Or.inr (by linarith))).sub continuous_const).sub
              (continuous_const.mul continuous_id))).continuousAt
          exact (h1.sub h2).continuousWithinAt
        · intro s hs
          have hs0 : 0 < s := by simpa [interior_Ici] using hs
          have ha := ((hasDerivAt_id' s).const_mul q).mul
            ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 1)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1)
          have hb := (((((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
            (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).sub
              ((hasDerivAt_id' s).const_mul q)).const_mul 2
          exact (ha.sub hb).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs0 : 0 < s := by simpa [interior_Ici] using hs
          have ha := ((hasDerivAt_id' s).const_mul q).mul
            ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 1)
              (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1)
          have hb := (((((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
            (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).sub
              ((hasDerivAt_id' s).const_mul q)).const_mul 2
          have hd : HasDerivAt k (k' s) s := by
            convert ha.sub hb using 1
            have hexp : q - 1 - 1 = q - 2 := by ring
            rw [hexp]; dsimp only [k']; ring
          rw [hd.deriv]
          exact hk'_nonneg s hs0.le
      intro t ht
      have hk0 : k 0 = 0 := by simp [k]
      exact hk0 ▸ hmono (Set.mem_Ici.2 le_rfl) ht ht
    have hh_mono : MonotoneOn h (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      · intro s hs
        have hs0 : 0 < s := hs
        have hnum : ContinuousAt (fun t : ℝ => (1 + t) ^ q - 1 - q * t) s :=
          ((((continuous_const.add continuous_id).rpow_const
            (fun _ => Or.inr (by linarith))).sub continuous_const).sub
            (continuous_const.mul continuous_id)).continuousAt
        exact (hnum.div (continuous_id.pow 2).continuousAt
          (pow_ne_zero 2 hs0.ne')).continuousWithinAt
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ioi] using hs
        have hnum := ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
          (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).sub
            ((hasDerivAt_id' s).const_mul q)
        exact (hnum.div ((hasDerivAt_id' s).pow 2)
          (pow_ne_zero 2 hs0.ne')).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ioi] using hs
        have hnum := ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
          (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).sub
            ((hasDerivAt_id' s).const_mul q)
        have hd : HasDerivAt h (k s / s ^ 3) s := by
          convert hnum.div ((hasDerivAt_id' s).pow 2) (pow_ne_zero 2 hs0.ne') using 1
          dsimp only [k, Pi.sub_apply, Pi.pow_apply]; field_simp [hs0.ne']; ring
        rw [hd.deriv]
        exact div_nonneg (hk_nonneg s hs0.le) (by positivity)
    intro v hv hvM
    have hle := hh_mono hv hM hvM
    dsimp only [φ, h] at hle ⊢
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + v), abs_of_pos (by linarith : (0 : ℝ) < 1 + M)]
    exact hle
  -- Combine Steps 1 and 2.
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  · have hpos : 0 < |u| := abs_pos.2 hu0
    have hphi_le : φ u ≤ φ |u| := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]
        have hneg : -(-u) = u := neg_neg u
        simpa [hneg] using hsymm (-u) (by linarith)
    have hrat := hmono_ratio |u| hpos hu
    have hmul : φ |u| ≤ φ M / M ^ 2 * |u| ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos hpos)] at hrat
    rw [sq_abs] at hmul
    have hphiM : φ M = (1 + M) ^ q - 1 - q * M := by
      simp only [φ, abs_of_pos (by linarith : (0 : ℝ) < 1 + M)]
    rw [hphiM] at hmul
    dsimp only [φ] at hphi_le
    linarith

/-- Key scalar comparison for 1-coordinate hypercontractivity:
for `q ≥ 2` and `M ≥ 0`,
`(1 + (q-1)M^2)^(q/2) + (q/2)(q-1)M^2 (1 + (q-1)M^2)^(q/2 - 1) ≥ (1 + M)^q - q M`. -/
private lemma oneCoord_scalar_ineq {q M : ℝ} (hq : 2 ≤ q) (hM : 0 ≤ M) :
    (1 + M) ^ q - q * M ≤
      (1 + (q - 1) * M ^ 2) ^ (q / 2) +
        (q / 2) * (q - 1) * M ^ 2 * (1 + (q - 1) * M ^ 2) ^ (q / 2 - 1) := by
  -- Step 1: `2 (1 + (q-1)M^2)^((q-2)/2) ≥ (1 + M)^(q-2)` for all `M ≥ 0`.
  have hsecond : ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ (q - 2) ≤ 2 * (1 + (q - 1) * t ^ 2) ^ (q / 2 - 1) := by
    intro t ht
    have hq1 : 0 < q - 1 := by linarith
    have hcs : (1 + t) ^ 2 ≤ (1 + 1 / (q - 1)) * (1 + (q - 1) * t ^ 2) := by
      have hsq : 0 ≤ (1 - (q - 1) * t) ^ 2 / (q - 1) := by positivity
      have hid : (1 + 1 / (q - 1)) * (1 + (q - 1) * t ^ 2) - (1 + t) ^ 2 =
          (1 - (q - 1) * t) ^ 2 / (q - 1) := by field_simp [hq1.ne']; ring
      linarith
    have hpow := Real.rpow_le_rpow (sq_nonneg (1 + t)) hcs (show 0 ≤ (q - 2) / 2 by linarith)
    have hlhs : ((1 + t) ^ 2) ^ ((q - 2) / 2) = (1 + t) ^ (q - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + t)]
      congr 1; ring
    rw [hlhs, Real.mul_rpow (by positivity) (by positivity)] at hpow
    have hconst : (1 + 1 / (q - 1)) ^ ((q - 2) / 2) ≤ 2 := by
      have h1 : 1 + 1 / (q - 1) ≤ Real.exp (1 / (q - 1)) := by
        linarith [Real.add_one_le_exp (1 / (q - 1))]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ (q - 2) / 2 by linarith)
      rw [← Real.exp_mul] at h2
      have hexp_le : 1 / (q - 1) * ((q - 2) / 2) ≤ 1 / 2 := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h3 : Real.exp (1 / 2) ≤ 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have hlt : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2)]
      exact h2.trans ((Real.exp_le_exp.2 hexp_le).trans h3)
    have hexp_eq : (q - 2) / 2 = q / 2 - 1 := by ring
    rw [hexp_eq] at hpow hconst
    exact hpow.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (by positivity) _))
  -- Step 2: `L'(t) ≥ R'(t)` where `L'(t) = 2 q(q-1) t (1 + (q-1)t^2)^(q/2-1) + ...`
  let D : ℝ → ℝ := fun t =>
    (1 + (q - 1) * t ^ 2) ^ (q / 2) +
      (q / 2) * (q - 1) * t ^ 2 * (1 + (q - 1) * t ^ 2) ^ (q / 2 - 1) -
      ((1 + t) ^ q - q * t)
  let D1 : ℝ → ℝ := fun t =>
    2 * q * (q - 1) * t * (1 + (q - 1) * t ^ 2) ^ (q / 2 - 1) -
      q * ((1 + t) ^ (q - 1) - 1)
  have hD1_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ D1 t := by
    have hmono : MonotoneOn D1 (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro s hs
        have h1 : ContinuousAt (fun t : ℝ =>
            2 * q * (q - 1) * t * (1 + (q - 1) * t ^ 2) ^ (q / 2 - 1)) s :=
          ((continuous_const.mul continuous_id).mul
            ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).rpow_const
              (fun _ => Or.inr (by linarith)))).continuousAt
        have h2 : ContinuousAt (fun t : ℝ => q * ((1 + t) ^ (q - 1) - 1)) s :=
          (continuous_const.mul (((continuous_const.add continuous_id).rpow_const
            (fun _ => Or.inr (by linarith))).sub continuous_const)).continuousAt
        exact (h1.sub h2).continuousWithinAt
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        have hbase : HasDerivAt (fun t : ℝ => 1 + (q - 1) * t ^ 2) (2 * (q - 1) * s) s := by
          convert (((hasDerivAt_id' s).pow 2).const_mul (q - 1)).const_add 1 using 1; ring
        have h1 := ((hasDerivAt_id' s).const_mul (2 * q * (q - 1))).mul
          (hbase.rpow_const (p := q / 2 - 1)
            (Or.inl (by nlinarith : (1 + (q - 1) * s ^ 2 : ℝ) ≠ 0)))
        have h2 := ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 1)
          (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).const_mul q
        exact (h1.sub h2).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        have hbase : HasDerivAt (fun t : ℝ => 1 + (q - 1) * t ^ 2) (2 * (q - 1) * s) s := by
          convert (((hasDerivAt_id' s).pow 2).const_mul (q - 1)).const_add 1 using 1; ring
        have h1 := ((hasDerivAt_id' s).const_mul (2 * q * (q - 1))).mul
          (hbase.rpow_const (p := q / 2 - 1)
            (Or.inl (by nlinarith : (1 + (q - 1) * s ^ 2 : ℝ) ≠ 0)))
        have h2 := ((((hasDerivAt_id' s).const_add 1).rpow_const (p := q - 1)
          (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub_const 1).const_mul q
        have hd : HasDerivAt D1
            ((2 * q * (q - 1) * 1 * (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1) +
              2 * q * (q - 1) * s *
                (2 * (q - 1) * s * (q / 2 - 1) * (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1 - 1))) -
              q * (1 * (q - 1) * (1 + s) ^ (q - 1 - 1))) s := h1.sub h2
        rw [hd.deriv]
        have hsec := hsecond s hs0.le
        have hterm3 : 0 ≤ 2 * q * (q - 1) * s *
            (2 * (q - 1) * s * (q / 2 - 1) * (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1 - 1)) := by
          have hq1 : 0 ≤ q - 1 := by linarith
          have ha : 0 ≤ 2 * q * (q - 1) * s := by positivity
          have hb : 0 ≤ q / 2 - 1 := by linarith
          have hc : 0 ≤ (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1 - 1) :=
            Real.rpow_nonneg (by nlinarith) _
          have hd' : 0 ≤ 2 * (q - 1) * s := by positivity
          positivity
        have hexp : q - 1 - 1 = q - 2 := by ring
        rw [hexp]
        have hqpos : 0 ≤ q * (q - 1) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hsec hqpos
        linarith
    intro t ht
    have h0 : D1 0 = 0 := by simp [D1]
    exact h0 ▸ hmono (Set.mem_Ici.2 le_rfl) ht ht
  have hD_mono : MonotoneOn D (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro s hs
      have hbase_c : Continuous (fun t : ℝ => 1 + (q - 1) * t ^ 2) :=
        continuous_const.add (continuous_const.mul (continuous_id.pow 2))
      have h1 : ContinuousAt (fun t : ℝ => (1 + (q - 1) * t ^ 2) ^ (q / 2)) s :=
        (hbase_c.rpow_const (fun _ => Or.inr (by linarith))).continuousAt
      have h2 : ContinuousAt (fun t : ℝ =>
          (q / 2) * (q - 1) * t ^ 2 * (1 + (q - 1) * t ^ 2) ^ (q / 2 - 1)) s :=
        ((continuous_const.mul (continuous_id.pow 2)).mul
          (hbase_c.rpow_const (fun _ => Or.inr (by linarith)))).continuousAt
      have h3 : ContinuousAt (fun t : ℝ => (1 + t) ^ q - q * t) s :=
        (((continuous_const.add continuous_id).rpow_const
          (fun _ => Or.inr (by linarith))).sub (continuous_const.mul continuous_id)).continuousAt
      exact ((h1.add h2).sub h3).continuousWithinAt
    · intro s hs
      have hs0 : 0 < s := by simpa [interior_Ici] using hs
      have hbase : HasDerivAt (fun t : ℝ => 1 + (q - 1) * t ^ 2) (2 * (q - 1) * s) s := by
        convert (((hasDerivAt_id' s).pow 2).const_mul (q - 1)).const_add 1 using 1; ring
      have h1 := hbase.rpow_const (p := q / 2)
        (Or.inl (by nlinarith : (1 + (q - 1) * s ^ 2 : ℝ) ≠ 0))
      have h2 := (((hasDerivAt_id' s).pow 2).const_mul ((q / 2) * (q - 1))).mul
        (hbase.rpow_const (p := q / 2 - 1)
          (Or.inl (by nlinarith : (1 + (q - 1) * s ^ 2 : ℝ) ≠ 0)))
      have h3 := (((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
        (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub ((hasDerivAt_id' s).const_mul q)
      exact ((h1.add h2).sub h3).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs0 : 0 < s := by simpa [interior_Ici] using hs
      have hbase : HasDerivAt (fun t : ℝ => 1 + (q - 1) * t ^ 2) (2 * (q - 1) * s) s := by
        convert (((hasDerivAt_id' s).pow 2).const_mul (q - 1)).const_add 1 using 1; ring
      have h1 := hbase.rpow_const (p := q / 2)
        (Or.inl (by nlinarith : (1 + (q - 1) * s ^ 2 : ℝ) ≠ 0))
      have h2 := (((hasDerivAt_id' s).pow 2).const_mul ((q / 2) * (q - 1))).mul
        (hbase.rpow_const (p := q / 2 - 1)
          (Or.inl (by nlinarith : (1 + (q - 1) * s ^ 2 : ℝ) ≠ 0)))
      have h3 := (((hasDerivAt_id' s).const_add 1).rpow_const (p := q)
        (Or.inl (by linarith : (1 + s : ℝ) ≠ 0))).sub ((hasDerivAt_id' s).const_mul q)
      have hd : HasDerivAt D
          ((2 * (q - 1) * s * (q / 2) * (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1) +
            (q / 2 * (q - 1) * (↑(2 : ℕ) * s ^ (2 - 1) * 1) * (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1) +
              q / 2 * (q - 1) * s ^ 2 *
                (2 * (q - 1) * s * (q / 2 - 1) * (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1 - 1)))) -
            (1 * q * (1 + s) ^ (q - 1) - q * 1)) s := (h1.add h2).sub h3
      rw [hd.deriv]
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
      have hnonneg3 : 0 ≤ q / 2 * (q - 1) * s ^ 2 *
          (2 * (q - 1) * s * (q / 2 - 1) * (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1 - 1)) := by
        have hq1 : 0 ≤ q - 1 := by linarith
        have ha : 0 ≤ q / 2 * (q - 1) * s ^ 2 := by positivity
        have hb : 0 ≤ q / 2 - 1 := by linarith
        have hc : 0 ≤ (1 + (q - 1) * s ^ 2) ^ (q / 2 - 1 - 1) :=
          Real.rpow_nonneg (by nlinarith) _
        have hd' : 0 ≤ 2 * (q - 1) * s := by positivity
        positivity
      have hD1s := hD1_nonneg s hs0.le
      dsimp only [D1] at hD1s
      linarith
  have hD0 : D 0 = 0 := by simp [D]
  have hDM : 0 ≤ D M := hD0 ▸ hD_mono (Set.mem_Ici.2 le_rfl) hM hM
  dsimp only [D] at hDM
  linarith

/-- Convexity comparison step for 1-coordinate hypercontractivity:
for `q ≥ 2`, `M > 0`, and `0 < a ≤ 1`,
`1 + a * ((1 + M)^q - 1 - q M) ≤ (1 + (1 + a) * (q - 1) * M^2)^(q/2)`. -/
private lemma oneCoord_convex_step {q M a : ℝ} (hq : 2 ≤ q) (hM : 0 < M)
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    1 + a * ((1 + M) ^ q - 1 - q * M) ≤ (1 + (1 + a) * (q - 1) * M ^ 2) ^ (q / 2) := by
  have hq1 : 0 ≤ q - 1 := by linarith
  let F : ℝ → ℝ := fun s => (1 + (1 + s) * (q - 1) * M ^ 2) ^ (q / 2)
  have hF_deriv : ∀ s : ℝ, 0 ≤ s →
      HasDerivAt F ((q / 2) * (q - 1) * M ^ 2 *
        (1 + (1 + s) * (q - 1) * M ^ 2) ^ (q / 2 - 1)) s := by
    intro s hs
    have hbase : HasDerivAt (fun t : ℝ => 1 + (1 + t) * (q - 1) * M ^ 2)
        ((q - 1) * M ^ 2) s := by
      convert ((((hasDerivAt_id' s).const_add 1).mul_const (q - 1)).mul_const
        (M ^ 2)).const_add 1 using 1; ring
    have hpos : 0 < 1 + (1 + s) * (q - 1) * M ^ 2 := by
      have : 0 ≤ (1 + s) * (q - 1) * M ^ 2 := by positivity
      linarith
    convert hbase.rpow_const (p := q / 2) (Or.inl hpos.ne') using 1; ring
  have hF_tan : F 0 + a * ((q / 2) * (q - 1) * M ^ 2 *
      (1 + (q - 1) * M ^ 2) ^ (q / 2 - 1)) ≤ F a := by
    let slope : ℝ := (q / 2) * (q - 1) * M ^ 2 * (1 + (q - 1) * M ^ 2) ^ (q / 2 - 1)
    let G : ℝ → ℝ := fun s => F s - F 0 - s * slope
    have hG_mono : MonotoneOn G (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · intro s hs
        exact (((hF_deriv s hs).continuousAt.sub continuousAt_const).sub
          (continuous_id.mul continuous_const).continuousAt).continuousWithinAt
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        exact (((hF_deriv s hs0.le).sub_const (F 0)).sub
          ((hasDerivAt_id' s).mul_const slope)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs0 : 0 < s := by simpa [interior_Ici] using hs
        have hd : HasDerivAt G
            ((q / 2) * (q - 1) * M ^ 2 * (1 + (1 + s) * (q - 1) * M ^ 2) ^ (q / 2 - 1) -
              1 * slope) s :=
          ((hF_deriv s hs0.le).sub_const (F 0)).sub ((hasDerivAt_id' s).mul_const slope)
        rw [hd.deriv]
        have hbase_nn : 0 ≤ 1 + (q - 1) * M ^ 2 := by positivity
        have hinc : 0 ≤ s * (q - 1) * M ^ 2 := by positivity
        have hle : (1 + (q - 1) * M ^ 2) ^ (q / 2 - 1) ≤
            (1 + (1 + s) * (q - 1) * M ^ 2) ^ (q / 2 - 1) :=
          Real.rpow_le_rpow hbase_nn (by linarith) (by linarith)
        have hc : 0 ≤ (q / 2) * (q - 1) * M ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hle hc
        dsimp only [slope]
        linarith
    have hG0 : G 0 = 0 := by simp [G]
    have hGa : 0 ≤ G a := hG0 ▸ hG_mono (Set.mem_Ici.2 le_rfl) ha0.le ha0.le
    dsimp only [G, slope] at hGa
    linarith
  have hF0_eq : F 0 = (1 + (q - 1) * M ^ 2) ^ (q / 2) := by simp [F]
  have hF0_ge1 : 1 ≤ F 0 := by
    rw [hF0_eq]
    have : 1 ≤ 1 + (q - 1) * M ^ 2 := by nlinarith
    calc
      (1 : ℝ) = 1 ^ (q / 2) := (Real.one_rpow _).symm
      _ ≤ (1 + (q - 1) * M ^ 2) ^ (q / 2) := Real.rpow_le_rpow zero_le_one this (by linarith)
  have hsc := oneCoord_scalar_ineq hq hM.le
  have hstep1 : 1 + a * ((1 + M) ^ q - 1 - q * M) ≤
      1 + a * ((F 0 - 1) + (q / 2) * (q - 1) * M ^ 2 * (1 + (q - 1) * M ^ 2) ^ (q / 2 - 1)) := by
    rw [hF0_eq]
    have hinner : (1 + M) ^ q - 1 - q * M ≤
        ((1 + (q - 1) * M ^ 2) ^ (q / 2) - 1) +
          (q / 2) * (q - 1) * M ^ 2 * (1 + (q - 1) * M ^ 2) ^ (q / 2 - 1) := by linarith
    have := mul_le_mul_of_nonneg_left hinner ha0.le
    linarith
  have hstep2 : 1 + a * (F 0 - 1) ≤ F 0 := by nlinarith
  have hFa : F a = (1 + (1 + a) * (q - 1) * M ^ 2) ^ (q / 2) := rfl
  rw [← hFa]
  linarith

/-- Single-coordinate `(2, q)`-hypercontractivity on any finite space `α` of size `N ≥ 2`:
with `ρ = (N (q - 1))^(-1/2)`, `‖T_ρ g‖_q ≤ ‖g‖_2`. -/
theorem hypercontractivity_oneCoord [Fintype α]
    (hN : 2 ≤ Fintype.card α) {q : ℝ} (hq : 2 ≤ q) (g : α → ℝ) :
    unifLpNorm q (noiseOp1 (((Fintype.card α : ℝ) * (q - 1)) ^ (-(1 / 2 : ℝ))) g) ≤
      unifLpNorm 2 g := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  let N : ℝ := Fintype.card α
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hN
  have hNpos : 0 < N := by linarith
  have hqpos : 0 < q := by linarith
  let ρ : ℝ := (N * (q - 1)) ^ (-(1 / 2 : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by nlinarith) _
  have hρ_sq : ρ ^ 2 = (N * (q - 1))⁻¹ := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by nlinarith : 0 ≤ N * (q - 1)),
      show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  let μ : ℝ := unifExpect g
  let h : α → ℝ := fun x => g x - μ
  have hh_mean : unifExpect h = 0 := by
    simp only [h, unifExpect, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, sub_div]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp [μ, unifExpect]
  have hh_sum : ∑ x : α, h x = 0 := by
    have := hh_mean
    simp only [unifExpect, div_eq_zero_iff] at this
    exact this.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let σsq : ℝ := unifExpect fun x => (h x) ^ 2
  have hσsq_nonneg : 0 ≤ σsq := unifExpect_nonneg fun _ => sq_nonneg _
  have hvar : unifExpect (fun x => (g x) ^ 2) = μ ^ 2 + σsq := by
    have hexp : (fun x : α => (g x) ^ 2) = fun x => μ ^ 2 + 2 * μ * h x + (h x) ^ 2 := by
      ext x; dsimp only [h]; ring
    rw [hexp, unifExpect_add, unifExpect_add, unifExpect_const, unifExpect_smul, hh_mean,
      mul_zero, add_zero]
  have hnoise_eq : ∀ x : α, noiseOp1 ρ g x = μ + ρ * h x := fun x => by
    dsimp only [noiseOp1, h, μ]; ring
  -- Raise both sides to power `q`: suffices `unifExpect |μ + ρ h|^q ≤ (μ^2 + σsq)^(q/2)`.
  suffices hpow : unifExpect (fun x => |μ + ρ * h x| ^ q) ≤ (μ ^ 2 + σsq) ^ (q / 2) by
    have h1 := Real.rpow_le_rpow (unifExpect_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
      hpow (by positivity : 0 ≤ 1 / q)
    have hrhs : ((μ ^ 2 + σsq) ^ (q / 2)) ^ (1 / q) = unifLpNorm 2 g := by
      rw [← Real.rpow_mul (by positivity),
        show (q / 2) * (1 / q) = 1 / 2 by field_simp [hqpos.ne'], ← hvar, unifLpNorm]
      congr 1; congr 1; ext x; rw [Real.rpow_two, sq_abs]
    rw [unifLpNorm]
    have hfn : (fun x => |noiseOp1 ρ g x| ^ q) = fun x => |μ + ρ * h x| ^ q :=
      funext fun x => by rw [hnoise_eq x]
    change (unifExpect fun x => |noiseOp1 ρ g x| ^ q) ^ (1 / q) ≤ unifLpNorm 2 g
    rw [hfn, ← hrhs]
    exact h1
  -- Pointwise bound `|h x|^2 ≤ (N - 1) * σsq` from `∑ h = 0` via Cauchy-Schwarz.
  have hh_max : ∀ x : α, (h x) ^ 2 ≤ (N - 1) * σsq := by
    intro x
    have hx_eq : h x = -(∑ y ∈ Finset.univ.erase x, h y) := by
      have := Finset.add_sum_erase Finset.univ h (Finset.mem_univ x)
      linarith
    have hcs : (∑ y ∈ Finset.univ.erase x, h y) ^ 2 ≤
        ((Finset.univ.erase x).card : ℝ) * ∑ y ∈ Finset.univ.erase x, (h y) ^ 2 := by
      let s := Finset.univ.erase x
      have hnn : 0 ≤ ∑ y ∈ s, ∑ z ∈ s, (h y - h z) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : (∑ y ∈ s, ∑ z ∈ s, (h y - h z) ^ 2) =
          2 * (s.card : ℝ) * (∑ y ∈ s, (h y) ^ 2) - 2 * (∑ y ∈ s, h y) ^ 2 := by
        have h1 : ∀ y ∈ s, (∑ z ∈ s, (h y - h z) ^ 2) =
            (s.card : ℝ) * (h y) ^ 2 - 2 * h y * (∑ z ∈ s, h z) + ∑ z ∈ s, (h z) ^ 2 := by
          intro y _
          have hsub : ∀ z, (h y - h z) ^ 2 = (h y) ^ 2 - 2 * h y * h z + (h z) ^ 2 :=
            fun z => by ring
          simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      linarith
    have hcard_er : ((Finset.univ.erase x).card : ℝ) = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card α), Nat.cast_one]
    have hsum_er : (∑ y ∈ Finset.univ.erase x, (h y) ^ 2) = N * σsq - (h x) ^ 2 := by
      have htot : (∑ y : α, (h y) ^ 2) = N * σsq := by
        simp [σsq, unifExpect, N, mul_div_cancel₀ _ hNpos.ne']
      have := Finset.add_sum_erase Finset.univ (fun y => (h y) ^ 2) (Finset.mem_univ x)
      linarith
    have hsq_eq : (∑ y ∈ Finset.univ.erase x, h y) ^ 2 = (h x) ^ 2 := by rw [hx_eq, neg_sq]
    rw [hsq_eq, hcard_er, hsum_er] at hcs
    nlinarith
  rcases eq_or_lt_of_le hσsq_nonneg with hσ0 | hσpos
  · -- Constant function: `h x = 0` for all `x`.
    have hh0 : ∀ x : α, h x = 0 := fun x => by
      have := hh_max x; rw [← hσ0, mul_zero] at this
      exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg _))
    simp only [hh0, mul_zero, add_zero, ← hσ0, unifExpect_const]
    rw [← sq_abs μ, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg μ),
      show ((2 : ℕ) : ℝ) * (q / 2) = q by norm_num; ring]
  · by_cases hμ0 : μ = 0
    · -- Zero-mean case: `|ρ h x|^q ≤ ρ^q ((N-1) σsq)^((q-2)/2) (h x)^2`.
      rw [hμ0]
      simp only [zero_add, zero_pow two_ne_zero]
      have hterm : ∀ x : α, |ρ * h x| ^ q ≤
          ρ ^ q * ((N - 1) * σsq) ^ ((q - 2) / 2) * (h x) ^ 2 := by
        intro x
        rw [abs_mul, abs_of_pos hρ_pos, Real.mul_rpow hρ_pos.le (abs_nonneg _)]
        have hsplit : |h x| ^ q = |h x| ^ (q - 2) * (h x) ^ 2 := by
          rw [← sq_abs (h x), ← Real.rpow_natCast, ← Real.rpow_add' (abs_nonneg _)]
          · congr 1; push_cast; ring
          · push_cast; linarith
        rw [hsplit]
        have hle : |h x| ^ (q - 2) ≤ ((N - 1) * σsq) ^ ((q - 2) / 2) := by
          have := Real.rpow_le_rpow (sq_nonneg (h x)) (hh_max x) (show 0 ≤ (q - 2) / 2 by linarith)
          rwa [← sq_abs (h x), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
            show ((2 : ℕ) : ℝ) * ((q - 2) / 2) = q - 2 by push_cast; ring] at this
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hρ_pos.le q)) (sq_nonneg (h x))
        linarith
      calc
        unifExpect (fun x => |ρ * h x| ^ q)
          ≤ unifExpect (fun x => ρ ^ q * ((N - 1) * σsq) ^ ((q - 2) / 2) * (h x) ^ 2) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hterm x) hNpos.le
        _ = ρ ^ q * ((N - 1) * σsq) ^ ((q - 2) / 2) * σsq := by rw [unifExpect_smul]
        _ = (ρ ^ q * (N - 1) ^ ((q - 2) / 2)) * σsq ^ (q / 2) := by
            rw [Real.mul_rpow (by linarith) hσpos.le]
            have hσcomb : σsq ^ ((q - 2) / 2) * σsq = σsq ^ (q / 2) := by
              conv_lhs => rhs; rw [← Real.rpow_one σsq]
              rw [← Real.rpow_add hσpos]; congr 1; ring
            calc
              ρ ^ q * ((N - 1) ^ ((q - 2) / 2) * σsq ^ ((q - 2) / 2)) * σsq
                = (ρ ^ q * (N - 1) ^ ((q - 2) / 2)) * (σsq ^ ((q - 2) / 2) * σsq) := by ring
              _ = (ρ ^ q * (N - 1) ^ ((q - 2) / 2)) * σsq ^ (q / 2) := by rw [hσcomb]
        _ ≤ 1 * σsq ^ (q / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hσpos.le _)
            have h1 : (N - 1) ^ ((q - 2) / 2) ≤ (N * (q - 1)) ^ (q / 2) := by
              have hbase : N - 1 ≤ N * (q - 1) := by nlinarith
              calc
                (N - 1) ^ ((q - 2) / 2) ≤ (N * (q - 1)) ^ ((q - 2) / 2) :=
                  Real.rpow_le_rpow (by linarith) hbase (by linarith)
                _ ≤ (N * (q - 1)) ^ (q / 2) :=
                  Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
            have hρq : ρ ^ q = ((N * (q - 1)) ^ (q / 2))⁻¹ := by
              rw [show ρ ^ q = ((N * (q - 1)) ^ (-(1 / 2 : ℝ))) ^ q from rfl,
                ← Real.rpow_mul (by nlinarith : 0 ≤ N * (q - 1)),
                show -(1 / 2 : ℝ) * q = -(q / 2) by ring, Real.rpow_neg (by nlinarith)]
            rw [hρq, inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by nlinarith) _), mul_one]
            exact h1
        _ = σsq ^ (q / 2) := one_mul _
    · -- General case `μ ≠ 0, σsq > 0`: normalize by `μ`.
      let u : α → ℝ := fun x => ρ * (h x / μ)
      let σ : ℝ := Real.sqrt (σsq / μ ^ 2)
      have hμsq : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ0
      have hσ_pos : 0 < σ := Real.sqrt_pos.2 (div_pos hσpos hμsq)
      have hσ_sq : σ ^ 2 = σsq / μ ^ 2 := Real.sq_sqrt (div_nonneg hσpos.le hμsq.le)
      let M : ℝ := ρ * Real.sqrt (N - 1) * σ
      have hM_pos : 0 < M := mul_pos (mul_pos hρ_pos (Real.sqrt_pos.2 (by linarith))) hσ_pos
      have hM_sq : M ^ 2 = (N - 1) / (N * (q - 1)) * σ ^ 2 := by
        dsimp only [M]
        rw [mul_pow, mul_pow, hρ_sq, Real.sq_sqrt (by linarith : 0 ≤ N - 1)]
        field_simp [hNpos.ne', (show 0 < q - 1 by linarith).ne']
      have hu_bound : ∀ x : α, |u x| ≤ M := fun x => by
        have hsq : (u x) ^ 2 ≤ M ^ 2 := by
          dsimp only [u, M]
          rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ N - 1), hσ_sq]
          have := hh_max x
          have hdiv : (h x) ^ 2 / μ ^ 2 ≤ (N - 1) * (σsq / μ ^ 2) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right this hμsq.le
          have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
          nlinarith
        exact (sq_le_sq.1 hsq).trans_eq (abs_of_pos hM_pos)
      have hu_mean : unifExpect u = 0 := by
        have : u = fun x => (ρ / μ) * h x := by ext x; dsimp only [u]; ring
        rw [this, unifExpect_smul, hh_mean, mul_zero]
      have hu_sq_mean : unifExpect (fun x => (u x) ^ 2) = M ^ 2 / (N - 1) := by
        have : (fun x : α => (u x) ^ 2) = fun x => (ρ ^ 2 / μ ^ 2) * (h x) ^ 2 := by
          ext x; dsimp only [u]; ring
        rw [this, unifExpect_smul, show (unifExpect fun x => (h x) ^ 2) = σsq from rfl,
          hρ_sq, hM_sq, hσ_sq]
        field_simp [hNpos.ne', (show 0 < N - 1 by linarith).ne',
          (show 0 < q - 1 by linarith).ne', hμsq.ne']
      have hnorm_le : unifExpect (fun x => |1 + u x| ^ q) ≤ (1 + σ ^ 2) ^ (q / 2) := by
        have hpt := fun x => oneCoord_pointwise_rpow_le hq hM_pos (hu_bound x)
        have havg : unifExpect (fun x => |1 + u x| ^ q) ≤
            1 + ((1 + M) ^ q - 1 - q * M) / (N - 1) := by
          calc
            unifExpect (fun x => |1 + u x| ^ q)
              ≤ unifExpect (fun x => 1 + q * u x + ((1 + M) ^ q - 1 - q * M) / M ^ 2 * (u x) ^ 2) :=
                div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) hNpos.le
            _ = 1 + q * unifExpect u +
                  ((1 + M) ^ q - 1 - q * M) / M ^ 2 * unifExpect (fun x => (u x) ^ 2) := by
                rw [unifExpect_add, unifExpect_add, unifExpect_const,
                  unifExpect_smul q u, unifExpect_smul (((1 + M) ^ q - 1 - q * M) / M ^ 2)]
            _ = 1 + ((1 + M) ^ q - 1 - q * M) / (N - 1) := by
                rw [hu_mean, mul_zero, add_zero, hu_sq_mean]
                field_simp [hM_pos.ne', (show 0 < N - 1 by linarith).ne']
        -- Compare via convexity of `s ↦ (1 + (1 + s)(q - 1) M^2)^(q/2)` at `0` vs `1/(N-1)`.
        let a : ℝ := 1 / (N - 1)
        have ha_pos : 0 < a := by
          have : 0 < N - 1 := by linarith
          positivity
        have ha_le : a ≤ 1 := by
          rw [div_le_one (by linarith : (0 : ℝ) < N - 1)]; linarith
        have hσ_eq_a : σ ^ 2 = (1 + a) * (q - 1) * M ^ 2 := by
          rw [hM_sq]
          dsimp only [a]
          field_simp [hNpos.ne', (show 0 < N - 1 by linarith).ne',
            (show 0 < q - 1 by linarith).ne']
          ring
        have hdiv_eq : ((1 + M) ^ q - 1 - q * M) / (N - 1) =
            a * ((1 + M) ^ q - 1 - q * M) := by dsimp only [a]; ring
        rw [hdiv_eq] at havg
        rw [hσ_eq_a]
        exact havg.trans (oneCoord_convex_step hq hM_pos ha_pos ha_le)
      -- Undo normalization by `|μ|^q`.
      have hscale : unifExpect (fun x => |μ + ρ * h x| ^ q) =
          |μ| ^ q * unifExpect (fun x => |1 + u x| ^ q) := by
        rw [← unifExpect_smul]
        congr 1; ext x
        have heq : μ + ρ * h x = μ * (1 + u x) := by
          dsimp only [u]; field_simp [hμ0]
        rw [heq, abs_mul, Real.mul_rpow (abs_nonneg μ) (abs_nonneg _)]
      have hrhs_scale : (μ ^ 2 + σsq) ^ (q / 2) = |μ| ^ q * (1 + σ ^ 2) ^ (q / 2) := by
        have heq : μ ^ 2 + σsq = μ ^ 2 * (1 + σ ^ 2) := by
          rw [hσ_sq]; field_simp [hμsq.ne']
        rw [heq, Real.mul_rpow hμsq.le (by positivity)]
        congr 1
        rw [← sq_abs μ, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg μ)]
        congr 1; ring
      rw [hscale, hrhs_scale]
      exact mul_le_mul_of_nonneg_left hnorm_le (Real.rpow_nonneg (abs_nonneg μ) _)


end ClassicalHypercontractivity

end CslibFrontier.Foundations.BooleanAnalysis
