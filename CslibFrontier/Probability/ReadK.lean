module

public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Divergence.Pi
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration for Read-`d` Families of Boolean Functions

A family `Y_1, ..., Y_{k'}` of Boolean functions of independent random coordinates
`X = (X_1, ..., X_n)` is *read-`d`* (`CslibFrontier.Probability.IsReadD`) if each `Y_i` depends
only on a coordinate subset `S_i ⊆ Fin n` and every coordinate belongs to at most `d` subsets
`S_i`.

Using Shearer's KL-divergence inequality for product reference distributions and Pinsker's
inequality, the sum `∑ i, 1_{Y_i(X)}` satisfies the sub-Gaussian upper and lower tail bounds
`exp (-2 ε² k' / d)` (Gavinsky–Lovett–Saks–Srinivasan).

## Main definitions

* `CslibFrontier.Probability.restrictTuple`: projection of a dependent tuple onto a subset `S`.
* `CslibFrontier.Probability.IsReadD`: read-`d` family of Boolean functions.

## Main results

* `CslibFrontier.Probability.readD_sum_ge_le_exp`: upper tail bound `exp (-2 ε² k' / d)`.
* `CslibFrontier.Probability.readD_sum_le_le_exp`: lower tail bound `exp (-2 ε² k' / d)`.
-/

public section

namespace CslibFrontier.Probability

open InformationTheory
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-- Restriction of a dependent tuple `x : ∀ j : Fin n, α j` to a subset `S : Finset (Fin n)`. -/
@[expose]
def restrictTuple {n : ℕ} {α : Fin n → Type*} (S : Finset (Fin n))
    (x : ∀ j : Fin n, α j) : ∀ j : S, α j.1 :=
  fun j => x j.1

/-- A family `Y : Fin k' → (∀ j, α j) → Bool` is read-`d` if there are coordinate subsets
`S_i ⊆ Fin n` such that each `Y_i` depends only on coordinates in `S_i` and every coordinate
`j : Fin n` belongs to at most `d` of the sets `S_i`. -/
@[expose]
def IsReadD {n k' : ℕ} {α : Fin n → Type*} (d : ℕ)
    (Y : Fin k' → (∀ j : Fin n, α j) → Bool) : Prop :=
  ∃ S : Fin k' → Finset (Fin n),
    (∀ i x y, (∀ j ∈ S i, x j = y j) → Y i x = Y i y) ∧
    (∀ j : Fin n, (Finset.univ.filter fun i : Fin k' => j ∈ S i).card ≤ d)

section ReadKProof

private noncomputable def klSum {β : Type*} [Fintype β] (p q : PMF β) : ℝ :=
  ∑ b : β, (p b).toReal * Real.log ((p b).toReal / (q b).toReal)

private theorem klSum_eq_toReal_klDiv {β : Type*} [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {p q : PMF β} (h : p.support ⊆ q.support) :
    klSum p q = (klDiv p.toMeasure q.toMeasure).toReal :=
  (Cslib.Probability.PMF.toReal_klDiv_toMeasure h).symm

private theorem klSum_nonneg {β : Type*} [Fintype β] {p q : PMF β} (h : p.support ⊆ q.support) :
    0 ≤ klSum p q :=
  Cslib.Probability.PMF.sum_mul_log_div_nonneg h

private theorem klSum_map_le {β γ : Type*} [Fintype β] [Fintype γ] {p q : PMF β}
    (h : p.support ⊆ q.support) (f : β → γ) :
    klSum (p.map f) (q.map f) ≤ klSum p q := by
  let : MeasurableSpace β := ⊤
  let : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
  let : MeasurableSpace γ := ⊤
  let : MeasurableSingletonClass γ := ⟨fun _ => trivial⟩
  have hmap : (p.map f).support ⊆ (q.map f).support := by
    intro y hy
    rw [PMF.mem_support_map_iff] at hy ⊢
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨x, h hx, rfl⟩
  rw [klSum_eq_toReal_klDiv hmap, klSum_eq_toReal_klDiv h]
  exact ENNReal.toReal_mono (Cslib.Probability.PMF.klDiv_toMeasure_ne_top_iff.mpr h)
    (Cslib.Probability.PMF.klDiv_toMeasure_map_le p q f)

private theorem klSum_bind_le {V X : Type*} [Fintype V] [Fintype X]
    (μ : PMF V) (P : V → PMF X) {Q : PMF X}
    (hQ : ∀ v ∈ μ.support, (P v).support ⊆ Q.support) :
    klSum (μ.bind P) Q ≤ ∑ v : V, (μ v).toReal * klSum (P v) Q := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  have hsupp : (μ.bind P).support ⊆ Q.support := fun x hx => by
    rcases (PMF.mem_support_bind_iff μ P x).mp hx with ⟨v, hv, hxv⟩
    exact hQ v hv hxv
  have hmi := Cslib.Probability.PMF.mutualInfo_bind_mul_log_two_eq_sum_klDiv_sub μ P hQ
  have hmi_nn : 0 ≤ Cslib.Probability.PMF.mutualInfo (μ.bind fun v => (P v).map (·, v)) *
      Real.log 2 :=
    mul_nonneg (Cslib.Probability.PMF.mutualInfo_nonneg _) (Real.log_pos one_lt_two).le
  rw [klSum_eq_toReal_klDiv hsupp]
  have hsum_eq : ∑ v : V, (μ v).toReal * klSum (P v) Q =
      ∑ v : V, (μ v).toReal * (klDiv (P v).toMeasure Q.toMeasure).toReal := by
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ μ.support
    · rw [klSum_eq_toReal_klDiv (hQ v hv)]
    · simp [(PMF.apply_eq_zero_iff μ v).mpr hv]
  rw [hsum_eq]
  linarith

/-- Conditional PMF of `Y` given `X = x` for a joint distribution `μ : PMF (X × Y)` when `x` is in
the support of `μ.map Prod.fst`. -/
private noncomputable def condPMF {X Y : Type*} [Fintype Y] (μ : PMF (X × Y)) (x : X)
    (hx : (μ.map Prod.fst) x ≠ 0) : PMF Y :=
  ⟨fun y => μ (x, y) / (μ.map Prod.fst) x, by
    have hsum : ∑' y : Y, μ (x, y) = (μ.map Prod.fst) x := by
      rw [PMF.map_apply, tsum_prod']
      classical
      have h1 : ∀ x' : X, (∑' y : Y, if x = x' then μ (x', y) else 0) =
          if x = x' then ∑' y : Y, μ (x', y) else 0 := fun x' => by
        by_cases h : x = x'
        · subst h; simp
        · simp [h]
      simp_rw [h1, tsum_ite_eq']
    rw [tsum_fintype] at hsum
    convert hasSum_fintype (fun y : Y => μ (x, y) / (μ.map Prod.fst) x)
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum, ← div_eq_mul_inv,
      ENNReal.div_self hx ((μ.map Prod.fst).apply_ne_top x)]⟩

private theorem condPMF_apply {X Y : Type*} [Fintype Y] (μ : PMF (X × Y)) (x : X)
    (hx : (μ.map Prod.fst) x ≠ 0) (y : Y) :
    condPMF μ x hx y = μ (x, y) / (μ.map Prod.fst) x := rfl

private theorem klSum_prod_chain_rule {X Y : Type*} [Fintype X] [Fintype Y]
    (Q : PMF (X × Y)) (pX : PMF X) (pY : PMF Y)
    (hsupp : Q.support ⊆ (pX.bind fun x => pY.map (x, ·)).support) :
    klSum Q (pX.bind fun x => pY.map (x, ·)) =
      klSum (Q.map Prod.fst) pX +
        ∑ x : X, ((Q.map Prod.fst) x).toReal *
          (if hx : (Q.map Prod.fst) x ≠ 0 then klSum (condPMF Q x hx) pY else 0) := by
  classical
  have hp_apply : ∀ x y, (pX.bind fun x' => pY.map (x', ·)) (x, y) = pX x * pY y := by
    intro x y
    rw [PMF.bind_apply]
    have h1 : ∀ x' : X, pX x' * (pY.map (x', ·)) (x, y) = if x' = x then pX x * pY y else 0 := by
      intro x'
      by_cases hx' : x' = x
      · subst hx'; simp [PMF.map_apply]
      · simp [PMF.map_apply, hx', Ne.symm hx']
    simp_rw [h1, tsum_ite_eq]
  have hQfst : ∀ x : X, ((Q.map Prod.fst) x).toReal = ∑ y : Y, (Q (x, y)).toReal := by
    intro x
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun p _ => by
      split_ifs
      · exact Q.apply_ne_top _
      · exact ENNReal.zero_ne_top]
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x' : X, (∑ y : Y, (if x = x' then Q (x', y) else 0).toReal) =
        if x' = x then ∑ y : Y, (Q (x, y)).toReal else 0 := by
      intro x'
      by_cases h : x' = x
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  unfold klSum
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : (Q.map Prod.fst) x ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true hx)]
    have hx_pos : ((Q.map Prod.fst) x).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hx, (Q.map Prod.fst).apply_ne_top x⟩
    have hpX_ne : pX x ≠ 0 := by
      have hmem : x ∈ (Q.map Prod.fst).support := (PMF.mem_support_iff _ _).mpr hx
      rw [PMF.mem_support_map_iff] at hmem
      rcases hmem with ⟨⟨x', y'⟩, hxy', rfl⟩
      have := hsupp hxy'
      rw [PMF.mem_support_iff, hp_apply] at this
      exact left_ne_zero_of_mul this
    have hpX_pos : (pX x).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpX_ne, pX.apply_ne_top x⟩
    rw [Finset.mul_sum, hQfst x, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : Q (x, y) = 0
    · simp [hxy, condPMF_apply]
    · have hxy_pos : (Q (x, y)).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hxy, Q.apply_ne_top _⟩
      have hp_ne : pX x * pY y ≠ 0 := by
        rw [← hp_apply]
        exact (PMF.mem_support_iff _ _).mp (hsupp ((PMF.mem_support_iff _ _).mpr hxy))
      have hpY_ne : pY y ≠ 0 := right_ne_zero_of_mul hp_ne
      have hpY_pos : (pY y).toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hpY_ne, pY.apply_ne_top y⟩
      rw [hp_apply, condPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_div]
      have hdiv : (Q (x, y)).toReal / ((pX x).toReal * (pY y).toReal) =
          (((Q.map Prod.fst) x).toReal / (pX x).toReal) *
            (((Q (x, y)).toReal / ((Q.map Prod.fst) x).toReal) / (pY y).toReal) := by
        field_simp
      rw [hdiv, Real.log_mul (div_ne_zero hx_pos hpX_pos)
        (div_ne_zero (div_ne_zero hxy_pos hx_pos) hpY_pos)]
      have hmul : ((Q.map Prod.fst) x).toReal * ((Q (x, y)).toReal / ((Q.map Prod.fst) x).toReal) =
          (Q (x, y)).toReal := by field_simp
      rw [← hQfst x]
      calc (Q (x, y)).toReal * (Real.log (((Q.map Prod.fst) x).toReal / (pX x).toReal) +
              Real.log ((Q (x, y)).toReal / ((Q.map Prod.fst) x).toReal / (pY y).toReal))
          = (Q (x, y)).toReal * Real.log (((Q.map Prod.fst) x).toReal / (pX x).toReal) +
              (((Q.map Prod.fst) x).toReal * ((Q (x, y)).toReal / ((Q.map Prod.fst) x).toReal)) *
                Real.log ((Q (x, y)).toReal / ((Q.map Prod.fst) x).toReal / (pY y).toReal) := by
            rw [hmul]; ring
        _ = (Q (x, y)).toReal * Real.log (((Q.map Prod.fst) x).toReal / (pX x).toReal) +
              ((Q.map Prod.fst) x).toReal * ((Q (x, y)).toReal / ((Q.map Prod.fst) x).toReal *
                Real.log ((Q (x, y)).toReal / ((Q.map Prod.fst) x).toReal / (pY y).toReal)) := by
            ring
  · push Not at hx
    simp only [hx, ne_eq, not_true_eq_false, ↓reduceDIte, ENNReal.toReal_zero, zero_mul, add_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    have h0 : (Q (x, y)).toReal = 0 := by
      have hle : (Q (x, y)).toReal ≤ ∑ y' : Y, (Q (x, y')).toReal :=
        Finset.single_le_sum (f := fun y' : Y => (Q (x, y')).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ y)
      rw [← hQfst x, hx, ENNReal.toReal_zero] at hle
      exact le_antisymm hle ENNReal.toReal_nonneg
    simp [h0]

/-- Conditioning on a richer observation `X_B` only increases expected KL divergence to a fixed
reference law `pY`. -/
private theorem condKL_mono_of_map {A B Y : Type*} [Fintype A] [Fintype B] [Fintype Y]
    (Q : PMF (B × Y)) (proj : B → A) (pY : PMF Y)
    (hsupp : (Q.map Prod.snd).support ⊆ pY.support) :
    ∑ a : A, (((Q.map fun p => (proj p.1, p.2)).map Prod.fst) a).toReal *
        (if ha : ((Q.map fun p => (proj p.1, p.2)).map Prod.fst) a ≠ 0 then
          klSum (condPMF (Q.map fun p => (proj p.1, p.2)) a ha) pY else 0) ≤
      ∑ b : B, ((Q.map Prod.fst) b).toReal *
        (if hb : (Q.map Prod.fst) b ≠ 0 then klSum (condPMF Q b hb) pY else 0) := by
  classical
  set QA : PMF (A × Y) := Q.map fun p => (proj p.1, p.2)
  have hQAfst : QA.map Prod.fst = (Q.map Prod.fst).map proj := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := (Finset.univ : Finset A))
    (fun b _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : (QA.map Prod.fst) a ≠ 0
  · rw [dite_eq_left_of_eq_true (eq_true ha)]
    have hQa_sum : ((Q.map Prod.fst).map proj) a =
        ∑ b ∈ Finset.univ.filter (fun b => proj b = a), (Q.map Prod.fst) b := by
      rw [PMF.map_apply, tsum_fintype, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext b; simp [eq_comm]
    let μa : PMF B := ⟨fun b => if proj b = a then (Q.map Prod.fst) b / (QA.map Prod.fst) a else 0,
      by
        convert hasSum_fintype
          (fun b : B => if proj b = a then (Q.map Prod.fst) b / (QA.map Prod.fst) a else 0)
        rw [← Finset.sum_filter]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← hQa_sum, ← hQAfst, ← div_eq_mul_inv,
          ENNReal.div_self ha ((QA.map Prod.fst).apply_ne_top a)]⟩
    let P_cond : B → PMF Y := fun b =>
      if hb : (Q.map Prod.fst) b ≠ 0 then condPMF Q b hb else pY
    have hbind_eq : μa.bind P_cond = condPMF QA a ha := by
      ext y
      rw [PMF.bind_apply, tsum_fintype, condPMF_apply]
      have hterm : ∀ b : B, μa b * P_cond b y =
          if proj b = a then Q (b, y) / (QA.map Prod.fst) a else 0 := by
        intro b
        change (if proj b = a then (Q.map Prod.fst) b / (QA.map Prod.fst) a else 0) *
          (if hb : (Q.map Prod.fst) b ≠ 0 then condPMF Q b hb else pY) y = _
        by_cases hba : proj b = a
        · simp only [hba, ↓reduceIte]
          by_cases hb : (Q.map Prod.fst) b ≠ 0
          · rw [dite_eq_left_of_eq_true (eq_true hb), condPMF_apply]
            calc (Q.map Prod.fst) b / (QA.map Prod.fst) a * (Q (b, y) / (Q.map Prod.fst) b)
                = ((Q.map Prod.fst) b * ((Q.map Prod.fst) b)⁻¹) *
                    (Q (b, y) * ((QA.map Prod.fst) a)⁻¹) := by simp only [div_eq_mul_inv]; ring
              _ = Q (b, y) / (QA.map Prod.fst) a := by
                  rw [ENNReal.mul_inv_cancel hb ((Q.map Prod.fst).apply_ne_top b), one_mul,
                    div_eq_mul_inv]
          · push Not at hb
            have h0 : Q (b, y) = 0 := by
              have hle : Q (b, y) ≤ (Q.map Prod.fst) b := by
                rw [PMF.map_apply]
                exact le_trans (by simp) (le_tsum (fun p : B × Y => if b = p.1 then Q p else 0)
                  (b, y))
              rw [hb, nonpos_iff_eq_zero] at hle
              exact hle
            simp [hb, h0]
        · simp [hba]
      simp_rw [hterm, ← Finset.sum_filter, div_eq_mul_inv, ← Finset.sum_mul]
      congr 1
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      symm
      by_cases hba : proj b = a
      · simp only [hba, ↓reduceIte]
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [Ne.symm hy']
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · simp only [hba, ↓reduceIte]
        refine Finset.sum_eq_zero fun y' _ => ?_
        have hne : (a, y) ≠ (proj b, y') := fun h => hba (congrArg Prod.fst h).symm
        simp [hne]
    have hsupp_P : ∀ b ∈ μa.support, (P_cond b).support ⊆ pY.support := by
      intro b hb y hy
      dsimp only [P_cond] at hy
      split_ifs at hy with hQb
      · rw [PMF.mem_support_iff, condPMF_apply] at hy
        have hQby : Q (b, y) ≠ 0 := fun h0 => hy (by simp [h0])
        exact hsupp ((PMF.mem_support_map_iff Prod.snd Q y).mpr
          ⟨(b, y), (PMF.mem_support_iff _ _).mpr hQby, rfl⟩)
      · exact hy
    have hkl := klSum_bind_le μa P_cond hsupp_P
    rw [hbind_eq] at hkl
    have hmul := mul_le_mul_of_nonneg_left hkl (@ENNReal.toReal_nonneg ((QA.map Prod.fst) a))
    refine hmul.trans (le_of_eq ?_)
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    change ((QA.map Prod.fst) a).toReal *
      (((if proj b = a then (Q.map Prod.fst) b / (QA.map Prod.fst) a else 0).toReal) *
        klSum (P_cond b) pY) = _
    by_cases hb : proj b = a
    · simp only [hb, ↓reduceIte, ENNReal.toReal_div]
      have ha_pos : ((QA.map Prod.fst) a).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨ha, (QA.map Prod.fst).apply_ne_top a⟩
      by_cases hQb : (Q.map Prod.fst) b ≠ 0
      · dsimp only [P_cond]
        rw [dite_eq_left_of_eq_true (eq_true hQb), dite_eq_left_of_eq_true (eq_true hQb)]
        field_simp
      · push Not at hQb; simp [hQb]
    · simp [hb]
  · rw [dite_eq_right_of_eq_false (eq_false ha), mul_zero]
    refine Finset.sum_nonneg fun b _ => ?_
    by_cases hb : (Q.map Prod.fst) b ≠ 0
    · rw [dite_eq_left_of_eq_true (eq_true hb)]
      refine mul_nonneg ENNReal.toReal_nonneg (klSum_nonneg ?_)
      intro y hy
      rw [PMF.mem_support_iff, condPMF_apply] at hy
      have hQby : Q (b, y) ≠ 0 := fun h0 => hy (by simp [h0])
      exact hsupp ((PMF.mem_support_map_iff Prod.snd Q y).mpr
        ⟨(b, y), (PMF.mem_support_iff _ _).mpr hQby, rfl⟩)
    · rw [dite_eq_right_of_eq_false (eq_false hb), mul_zero]

/-- Expected conditional KL divergence of coordinate `j` given coordinates in `T ⊆ Fin n`. -/
private noncomputable def coordCondKL {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (Q : PMF (∀ j : Fin n, α j)) (p : ∀ j : Fin n, PMF (α j)) (T : Finset (Fin n)) (j : Fin n) :
    ℝ :=
  let joint : PMF ((∀ i : T, α i.1) × α j) := Q.map fun x => (restrictTuple T x, x j)
  ∑ u : (∀ i : T, α i.1), ((joint.map Prod.fst) u).toReal *
    (if hu : (joint.map Prod.fst) u ≠ 0 then klSum (condPMF joint u hu) (p j) else 0)

private theorem coordCondKL_mono {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (Q : PMF (∀ j : Fin n, α j)) (p : ∀ j : Fin n, PMF (α j))
    (hsupp : Q.support ⊆ (Cslib.Probability.PMF.pi p).support)
    {A B : Finset (Fin n)} (hAB : A ⊆ B) (j : Fin n) :
    coordCondKL Q p A j ≤ coordCondKL Q p B j := by
  let jointB : PMF ((∀ i : B, α i.1) × α j) := Q.map fun x => (restrictTuple B x, x j)
  let proj : (∀ i : B, α i.1) → (∀ i : A, α i.1) := fun u i => u ⟨i.1, hAB i.2⟩
  have hmap : jointB.map (fun pair => (proj pair.1, pair.2)) =
      Q.map (fun x => (restrictTuple A x, x j)) := by
    rw [PMF.map_comp]; rfl
  have hsupp_j : (jointB.map Prod.snd).support ⊆ (p j).support := by
    intro y hy
    rw [PMF.map_comp] at hy
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨x, hx, rfl⟩
    exact (Cslib.Probability.PMF.mem_support_pi_iff p x).mp (hsupp hx) j
  simpa only [coordCondKL, hmap] using condKL_mono_of_map jointB proj (p j) hsupp_j

private theorem klSum_restrict_insert {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (Q : PMF (∀ j : Fin n, α j)) (p : ∀ j : Fin n, PMF (α j))
    (hsupp : Q.support ⊆ (Cslib.Probability.PMF.pi p).support)
    (T : Finset (Fin n)) (j : Fin n) (hj : j ∉ T) :
    klSum (Q.map (restrictTuple (insert j T)))
        ((Cslib.Probability.PMF.pi p).map (restrictTuple (insert j T))) =
      klSum (Q.map (restrictTuple T)) ((Cslib.Probability.PMF.pi p).map (restrictTuple T)) +
        coordCondKL Q p T j := by
  classical
  let e : (∀ i : (insert j T : Finset (Fin n)), α i.1) ≃ ((∀ i : T, α i.1) × α j) :=
    { toFun := fun u => (fun i => u ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
        u ⟨j, Finset.mem_insert_self j T⟩)
      invFun := fun ⟨u, y⟩ i =>
        if h : i.1 = j then cast (congrArg α h.symm) y
        else u ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
      left_inv := fun u => by
        funext ⟨i, hi⟩
        dsimp only
        split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨u, y⟩ => by
        refine Prod.ext (funext fun i => ?_) ?_
        · have hne : i.1 ≠ j := fun h => hj (h ▸ i.2)
          simp [hne]
        · simp }
  have hQ_eq : (Q.map (restrictTuple (insert j T))).map e =
      Q.map (fun x => (restrictTuple T x, x j)) := by rw [PMF.map_comp]; rfl
  have hpi_eq : ((Cslib.Probability.PMF.pi p).map (restrictTuple (insert j T))).map e =
      ((Cslib.Probability.PMF.pi p).map (restrictTuple T)).bind fun u => (p j).map (u, ·) := by
    ext ⟨u, y⟩
    rw [PMF.map_comp, PMF.map_apply, PMF.bind_apply]
    have hfactor : ∀ S : Finset (Fin n), ∀ v : (∀ i : S, α i.1),
        ((Cslib.Probability.PMF.pi p).map (restrictTuple S) v) = ∏ i : S, p i.1 (v i) := by
      intro S v
      rw [PMF.map_apply, tsum_fintype]
      trans (∑ x ∈ Finset.univ.filter (fun x : ∀ i : Fin n, α i => restrictTuple S x = v),
          ∏ i : Fin n, p i (x i))
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : restrictTuple S x = v
        · simp [h, Cslib.Probability.PMF.pi_apply]
        · simp [h, Ne.symm h]
      let hbij : (Finset.univ.filter (fun x : ∀ i : Fin n, α i => restrictTuple S x = v)) ≃
          (∀ i : (Sᶜ : Finset (Fin n)), α i.1) :=
        { toFun := fun x i => x.1 i.1
          invFun := fun w => ⟨fun i => if hi : i ∈ S then v ⟨i, hi⟩ else w ⟨i, by simp [hi]⟩, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            funext ⟨i, hi⟩; simp [restrictTuple, hi]⟩
          left_inv := fun ⟨x, hx⟩ => by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            dsimp only
            split_ifs with hi
            · exact (congrFun hx ⟨i, hi⟩).symm
            · rfl
          right_inv := fun w => by
            funext ⟨i, hi⟩
            simp only [Finset.mem_compl] at hi
            simp [hi] }
      rw [← Finset.sum_coe_sort
        (Finset.univ.filter fun x : ∀ i : Fin n, α i => restrictTuple S x = v)]
      rw [Fintype.sum_equiv hbij _ (fun w =>
          (∏ i : S, p i.1 (v i)) * ∏ i : (Sᶜ : Finset (Fin n)), p i.1 (w i)) (fun ⟨x, hx⟩ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [← Finset.prod_mul_prod_compl S (fun i => p i (x i))]
        congr 1
        · rw [← Finset.prod_coe_sort S]
          refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
          have := congrFun hx ⟨i, hi⟩
          simp only [restrictTuple] at this
          rw [this]
        · rw [← Finset.prod_coe_sort Sᶜ]; rfl)]
      rw [← Finset.mul_sum, ← Fintype.prod_sum]
      have hone : ∀ i : (Sᶜ : Finset (Fin n)), ∑ a : α i.1, p i.1 a = 1 := fun i => by
        have h := (p i.1).tsum_coe
        rwa [tsum_fintype] at h
      simp [hone]
    have hprod : ((Cslib.Probability.PMF.pi p).map (restrictTuple T) u) * (p j y) =
        ∑' x : (∀ i : Fin n, α i),
          if (restrictTuple T x, x j) = (u, y) then Cslib.Probability.PMF.pi p x else 0 := by
      have hL := hfactor T u
      have hR := hfactor (insert j T) (e.symm (u, y))
      rw [hL]
      have hprod_ins : (∏ i : (insert j T : Finset (Fin n)), p i.1 (e.symm (u, y) i)) =
          (∏ i : T, p i.1 (u i)) * p j y := by
        let j₀ : ↥(insert j T) := ⟨j, Finset.mem_insert_self j T⟩
        rw [← Finset.mul_prod_erase Finset.univ
          (fun i : ↥(insert j T) => p i.1 (e.symm (u, y) i)) (Finset.mem_univ j₀), mul_comm]
        congr 1
        · refine (Finset.prod_bij
            (fun (i : ↥T) _ => (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : ↥(insert j T)))
            ?_ ?_ ?_ ?_).symm
          · intro i _
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro h
            have hval : i.1 = j := congrArg (Subtype.val : ↥(insert j T) → Fin n) h
            exact hj (hval ▸ i.2)
          · intro i₁ _ i₂ _ h
            have hval : i₁.1 = i₂.1 := congrArg (Subtype.val : ↥(insert j T) → Fin n) h
            exact Subtype.ext hval
          · intro i hi
            have hne : i.1 ≠ j := fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h)
            exact ⟨⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hne⟩, Finset.mem_univ _, rfl⟩
          · intro i _
            have hne : i.1 ≠ j := fun h => hj (h ▸ i.2)
            simp [e, hne]
        · simp [j₀, e]
      rw [← hprod_ins, ← hR, PMF.map_apply]
      refine tsum_congr fun x => ?_
      have hiff : e.symm (u, y) = restrictTuple (insert j T) x ↔
          (restrictTuple T x, x j) = (u, y) := by
        constructor
        · intro h
          have h' := congrArg e h
          rw [e.apply_symm_apply] at h'
          exact h'.symm
        · intro h
          apply e.injective
          rw [e.apply_symm_apply]
          exact h.symm
      simp [hiff]
    have hterm : ∀ u' : (∀ i : T, α i.1),
        ((Cslib.Probability.PMF.pi p).map (restrictTuple T) u') * ((p j).map (u', ·)) (u, y) =
          if u' = u then ((Cslib.Probability.PMF.pi p).map (restrictTuple T) u) * p j y else 0 := by
      intro u'
      by_cases hu' : u' = u
      · subst hu'; simp [PMF.map_apply]
      · simp [PMF.map_apply, hu', Ne.symm hu']
    simp_rw [hterm, tsum_ite_eq]
    rw [hprod]
    refine tsum_congr fun x => ?_
    have hcomp : (e ∘ restrictTuple (insert j T)) x = (restrictTuple T x, x j) := rfl
    rw [hcomp]
    by_cases hc : (restrictTuple T x, x j) = (u, y)
    · simp [hc]
    · simp [hc, Ne.symm hc]
  have hkl_equiv : ∀ (μ ν : PMF (∀ i : (insert j T : Finset (Fin n)), α i.1)),
      klSum μ ν = klSum (μ.map e) (ν.map e) := by
    intro μ ν
    unfold klSum
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have h1 : (μ.map e) (e x) = μ x := by
      rw [PMF.map_apply, tsum_eq_single x]
      · simp
      · intro x' hx'; simp [e.injective.ne hx'.symm]
    have h2 : (ν.map e) (e x) = ν x := by
      rw [PMF.map_apply, tsum_eq_single x]
      · simp
      · intro x' hx'; simp [e.injective.ne hx'.symm]
    rw [h1, h2]
  rw [hkl_equiv, hQ_eq, hpi_eq]
  have hsupp_e : (Q.map fun x => (restrictTuple T x, x j)).support ⊆
      (((Cslib.Probability.PMF.pi p).map (restrictTuple T)).bind fun u =>
        (p j).map (u, ·)).support := by
    rw [← hQ_eq, ← hpi_eq]
    intro z hz
    rw [PMF.mem_support_map_iff] at hz ⊢
    rcases hz with ⟨w, hw, rfl⟩
    rw [PMF.mem_support_map_iff] at hw
    rcases hw with ⟨x, hx, rfl⟩
    exact ⟨restrictTuple (insert j T) x,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hsupp hx, rfl⟩, rfl⟩
  have hchain := klSum_prod_chain_rule (Q.map fun x => (restrictTuple T x, x j))
    ((Cslib.Probability.PMF.pi p).map (restrictTuple T)) (p j) hsupp_e
  have hfst : (Q.map fun x => (restrictTuple T x, x j)).map Prod.fst = Q.map (restrictTuple T) := by
    rw [PMF.map_comp]; rfl
  rw [hchain]
  unfold coordCondKL
  congr 1
  rw [hfst]

private def prefixFinset (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < k

private theorem klSum_restrict_eq_sum_prefix {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (Q : PMF (∀ j : Fin n, α j)) (p : ∀ j : Fin n, PMF (α j))
    (hsupp : Q.support ⊆ (Cslib.Probability.PMF.pi p).support) (S : Finset (Fin n)) :
    ∀ k ≤ n,
      klSum (Q.map (restrictTuple (S ∩ prefixFinset n k)))
          ((Cslib.Probability.PMF.pi p).map (restrictTuple (S ∩ prefixFinset n k))) =
        ∑ j ∈ S ∩ prefixFinset n k, coordCondKL Q p (S ∩ prefixFinset n j.val) j := by
  intro k hk
  induction k with
  | zero =>
    have hemp : S ∩ prefixFinset n 0 = ∅ := by ext j; simp [prefixFinset]
    rw [hemp, Finset.sum_empty]
    unfold klSum
    have : Unique (∀ i : (∅ : Finset (Fin n)), α i.1) :=
      { default := fun i => absurd i.2 (Finset.notMem_empty _)
        uniq := fun f => funext fun i => absurd i.2 (Finset.notMem_empty _) }
    have h1 : ∀ (μ : PMF (∀ i : (∅ : Finset (Fin n)), α i.1)), μ default = 1 := fun μ => by
      have := μ.tsum_coe
      rw [tsum_fintype, Fintype.sum_unique] at this
      exact this
    rw [Fintype.sum_unique, h1, h1]
    simp
  | succ k ih =>
    let jk : Fin n := ⟨k, hk⟩
    by_cases hmem : jk ∈ S
    · have hins : S ∩ prefixFinset n (k + 1) = insert jk (S ∩ prefixFinset n k) := by
        ext i
        simp only [Finset.mem_inter, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Fin.ext_iff, jk]
        constructor
        · intro ⟨hiS, hik⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq
          · exact Or.inr ⟨hiS, hlt⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hiS, hlt⟩)
          · exact ⟨by rwa [show i = jk from Fin.ext heq], by omega⟩
          · exact ⟨hiS, by omega⟩
      have hnot : jk ∉ S ∩ prefixFinset n k := by simp [prefixFinset, jk]
      rw [hins, klSum_restrict_insert Q p hsupp _ jk hnot, Finset.sum_insert hnot,
        ih (by omega), add_comm]
    · have heq : S ∩ prefixFinset n (k + 1) = S ∩ prefixFinset n k := by
        ext i
        simp only [Finset.mem_inter, prefixFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hiS, hik⟩
          refine ⟨hiS, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | heq'
          · exact hlt
          · exact absurd (show jk ∈ S by rwa [show jk = i from Fin.ext heq'.symm]) hmem
        · intro ⟨hiS, hlt⟩
          exact ⟨hiS, by omega⟩
      rw [heq]
      exact ih (by omega)

private theorem klSum_restrict_congr {n : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (Q P : PMF (∀ j : Fin n, α j)) {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂) :
    klSum (Q.map (restrictTuple S₁)) (P.map (restrictTuple S₁)) =
      klSum (Q.map (restrictTuple S₂)) (P.map (restrictTuple S₂)) := by
  subst h; rfl

/-- **Shearer's KL-divergence inequality for product reference distributions**:
if every coordinate `j : Fin n` belongs to at most `d` subsets `S_i`, then
`∑_i D(Q_{S_i} ‖ P_{S_i}) ≤ d · D(Q ‖ P)`. -/
private theorem shearer_kl_le {n k' d : ℕ} {α : Fin n → Type*} [∀ j, Fintype (α j)]
    (Q : PMF (∀ j : Fin n, α j)) (p : ∀ j : Fin n, PMF (α j))
    (hsupp : Q.support ⊆ (Cslib.Probability.PMF.pi p).support) (S : Fin k' → Finset (Fin n))
    (hdeg : ∀ j : Fin n, (Finset.univ.filter fun i : Fin k' => j ∈ S i).card ≤ d) :
    ∑ i : Fin k', klSum (Q.map (restrictTuple (S i)))
        ((Cslib.Probability.PMF.pi p).map (restrictTuple (S i))) ≤
      (d : ℝ) * klSum Q (Cslib.Probability.PMF.pi p) := by
  have hfull_pref : prefixFinset n n = Finset.univ := by ext j; simp [prefixFinset]
  have hS_eq : ∀ i : Fin k',
      klSum (Q.map (restrictTuple (S i)))
          ((Cslib.Probability.PMF.pi p).map (restrictTuple (S i))) =
        ∑ j ∈ S i, coordCondKL Q p (S i ∩ prefixFinset n j.val) j := fun i => by
    have h1 := klSum_restrict_eq_sum_prefix Q p hsupp (S i) n le_rfl
    have hSi : S i ∩ prefixFinset n n = S i := by rw [hfull_pref, Finset.inter_univ]
    rw [klSum_restrict_congr Q (Cslib.Probability.PMF.pi p) hSi] at h1
    rw [hSi] at h1
    exact h1
  have hfull_eq : klSum Q (Cslib.Probability.PMF.pi p) =
      ∑ j : Fin n, coordCondKL Q p (prefixFinset n j.val) j := by
    have h1 := klSum_restrict_eq_sum_prefix Q p hsupp Finset.univ n le_rfl
    have hU : (Finset.univ : Finset (Fin n)) ∩ prefixFinset n n = Finset.univ := by
      rw [hfull_pref, Finset.inter_univ]
    rw [klSum_restrict_congr Q (Cslib.Probability.PMF.pi p) hU] at h1
    simp only [hfull_pref, Finset.inter_univ, Finset.univ_inter] at h1
    let e : (∀ j : Fin n, α j) ≃ (∀ j : (Finset.univ : Finset (Fin n)), α j.1) :=
      { toFun := restrictTuple Finset.univ
        invFun := fun u j => u ⟨j, Finset.mem_univ j⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hkl_e : klSum Q (Cslib.Probability.PMF.pi p) =
        klSum (Q.map e) ((Cslib.Probability.PMF.pi p).map e) := by
      unfold klSum
      refine Fintype.sum_equiv e _ _ fun x => ?_
      have hQ1 : (Q.map e) (e x) = Q x := by
        rw [PMF.map_apply, tsum_eq_single x]
        · simp
        · intro x' hx'; simp [e.injective.ne hx'.symm]
      have hP1 : ((Cslib.Probability.PMF.pi p).map e) (e x) = Cslib.Probability.PMF.pi p x := by
        rw [PMF.map_apply, tsum_eq_single x]
        · simp
        · intro x' hx'; simp [e.injective.ne hx'.symm]
      rw [hQ1, hP1]
    rw [hkl_e]
    exact h1
  have hcoord_nn : ∀ j : Fin n, 0 ≤ coordCondKL Q p (prefixFinset n j.val) j := fun j => by
    refine Finset.sum_nonneg fun u _ => ?_
    split_ifs with hu
    · refine mul_nonneg ENNReal.toReal_nonneg (klSum_nonneg ?_)
      intro y hy
      rw [PMF.mem_support_iff, condPMF_apply] at hy
      have hne : (Q.map fun x => (restrictTuple (prefixFinset n j.val) x, x j)) (u, y) ≠ 0 :=
        fun h0 => hy (by simp [h0])
      rcases (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hne) with
        ⟨x, hx, hxy⟩
      have hxj : x j = y := congrArg Prod.snd hxy
      rw [← hxj]
      exact (Cslib.Probability.PMF.mem_support_pi_iff p x).mp (hsupp hx) j
    · simp
  calc ∑ i : Fin k', klSum (Q.map (restrictTuple (S i)))
          ((Cslib.Probability.PMF.pi p).map (restrictTuple (S i)))
      = ∑ i : Fin k', ∑ j ∈ S i, coordCondKL Q p (S i ∩ prefixFinset n j.val) j :=
        Finset.sum_congr rfl fun i _ => hS_eq i
    _ ≤ ∑ i : Fin k', ∑ j ∈ S i, coordCondKL Q p (prefixFinset n j.val) j :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          coordCondKL_mono Q p hsupp Finset.inter_subset_right j
    _ = ∑ j : Fin n, ((Finset.univ.filter fun i : Fin k' => j ∈ S i).card : ℝ) *
          coordCondKL Q p (prefixFinset n j.val) j := by
        have hswap : ∑ i : Fin k', ∑ j ∈ S i, coordCondKL Q p (prefixFinset n j.val) j =
            ∑ i : Fin k', ∑ j : Fin n,
              if j ∈ S i then coordCondKL Q p (prefixFinset n j.val) j else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_mem Finset.univ (S i), Finset.univ_inter]
        rw [hswap, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j : Fin n, (d : ℝ) * coordCondKL Q p (prefixFinset n j.val) j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg j) (hcoord_nn j)
    _ = (d : ℝ) * klSum Q (Cslib.Probability.PMF.pi p) := by rw [← Finset.mul_sum, hfull_eq]

private theorem pmf_toOuterMeasure_ne_top {β : Type*} (P : PMF β) (E : Set β) :
    P.toOuterMeasure E ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc P.toOuterMeasure E ≤ P.toOuterMeasure Set.univ := P.toOuterMeasure.mono (Set.subset_univ E)
    _ = 1 := by simp [PMF.toOuterMeasure_apply, P.tsum_coe]

private theorem klSum_filter_eq_neg_log {β : Type*} [Fintype β] (P : PMF β) (E : Set β)
    (hE : ∃ b ∈ E, b ∈ P.support) :
    klSum (P.filter E hE) P = -Real.log ((P.toOuterMeasure E).toReal) := by
  classical
  have hm_ne : P.toOuterMeasure E ≠ 0 := by
    rcases hE with ⟨b, hbE, hbP⟩
    intro h0
    have hle : P b ≤ P.toOuterMeasure E := by
      simpa [PMF.toOuterMeasure_apply_singleton] using P.toOuterMeasure.mono
        (Set.singleton_subset_iff.mpr hbE)
    rw [h0, nonpos_iff_eq_zero] at hle
    exact (PMF.mem_support_iff P b).mp hbP hle
  have hm_top : P.toOuterMeasure E ≠ ⊤ := pmf_toOuterMeasure_ne_top P E
  have hm_pos : 0 < (P.toOuterMeasure E).toReal := ENNReal.toReal_pos hm_ne hm_top
  unfold klSum
  have hterm : ∀ b : β,
      ((P.filter E hE) b).toReal * Real.log (((P.filter E hE) b).toReal / (P b).toReal) =
        ((P.filter E hE) b).toReal * (-Real.log ((P.toOuterMeasure E).toReal)) := by
    intro b
    by_cases hPb : P b = 0
    · have hf0 : (P.filter E hE) b = 0 := by
        rw [PMF.filter_apply]
        by_cases hbE : b ∈ E <;> simp [hbE, hPb]
      simp [hf0]
    · by_cases hbE : b ∈ E
      · have hPb_pos : 0 < (P b).toReal := ENNReal.toReal_pos hPb (P.apply_ne_top b)
        rw [PMF.filter_apply, Set.indicator_of_mem hbE, ← PMF.toOuterMeasure_apply,
          ENNReal.toReal_mul, ENNReal.toReal_inv]
        have hratio : ((P b).toReal * ((P.toOuterMeasure E).toReal)⁻¹) / (P b).toReal =
            ((P.toOuterMeasure E).toReal)⁻¹ := by field_simp
        rw [hratio, Real.log_inv]
      · have hf0 : (P.filter E hE) b = 0 := by
          rw [PMF.filter_apply, Set.indicator_of_notMem hbE, zero_mul]
        simp [hf0]
  simp_rw [hterm, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

private theorem readD_event_le_exp {n k' d : ℕ} {α : Fin n → Type*} [∀ j, Finite (α j)]
    (hd : 0 < d) (p : ∀ j : Fin n, PMF (α j)) {Y : Fin k' → (∀ j : Fin n, α j) → Bool}
    (hY : IsReadD d Y) {E : Set (∀ j : Fin n, α j)} {ε : ℝ} (hε : 0 ≤ ε)
    (hshift : ∀ hE : ∃ x ∈ E, x ∈ (Cslib.Probability.PMF.pi p).support,
      ε * (k' : ℝ) ≤ |∑ i : Fin k',
        ((((Cslib.Probability.PMF.pi p).filter E hE).map (Y i) true).toReal -
          (((Cslib.Probability.PMF.pi p).map (Y i)) true).toReal)|) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure E).toReal ≤ Real.exp (-2 * ε ^ 2 * k' / d) := by
  classical
  let : ∀ j : Fin n, Fintype (α j) := fun j => Fintype.ofFinite (α j)
  rcases hY with ⟨S, hdep, hdeg⟩
  by_cases hE : ∃ x ∈ E, x ∈ (Cslib.Probability.PMF.pi p).support
  · set P := Cslib.Probability.PMF.pi p
    set Q := P.filter E hE
    have hQsupp : Q.support ⊆ P.support := fun x hx => by
      rw [PMF.mem_support_iff, PMF.filter_apply] at hx
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE] at hx
        exact (PMF.mem_support_iff P x).mpr fun h0 => hx (by simp [h0])
      · rw [Set.indicator_of_notMem hxE, zero_mul] at hx
        exact absurd rfl hx
    have hshearer := shearer_kl_le Q p hQsupp S hdeg
    have hstep_i : ∀ i : Fin k',
        2 * (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) ^ 2 ≤
          klSum (Q.map (restrictTuple (S i))) (P.map (restrictTuple (S i))) := by
      intro i
      let f_i : (∀ j : S i, α j.1) → Bool := fun u =>
        if h : ∃ x : ∀ j : Fin n, α j, restrictTuple (S i) x = u then Y i h.choose else false
      have hfactor : ∀ x, f_i (restrictTuple (S i) x) = Y i x := by
        intro x
        have hex : ∃ x', restrictTuple (S i) x' = restrictTuple (S i) x := ⟨x, rfl⟩
        dsimp only [f_i]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact hdep i hex.choose x fun j hj => congrFun hex.choose_spec ⟨j, hj⟩
      have hmapQ : (Q.map (restrictTuple (S i))).map f_i = Q.map (Y i) := by
        rw [PMF.map_comp]; congr 1; exact funext hfactor
      have hmapP : (P.map (restrictTuple (S i))).map f_i = P.map (Y i) := by
        rw [PMF.map_comp]; congr 1; exact funext hfactor
      have hsupp_Si : (Q.map (restrictTuple (S i))).support ⊆
          (P.map (restrictTuple (S i))).support := fun u hu => by
        rcases (PMF.mem_support_map_iff _ _ _).mp hu with ⟨x, hx, rfl⟩
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hQsupp hx, rfl⟩
      have hsupp_Yi : (Q.map (Y i)).support ⊆ (P.map (Y i)).support := fun b hb => by
        rcases (PMF.mem_support_map_iff _ _ _).mp hb with ⟨x, hx, rfl⟩
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hQsupp hx, rfl⟩
      have hdp := klSum_map_le hsupp_Si f_i
      rw [hmapQ, hmapP] at hdp
      have hpinsker := Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div hsupp_Yi
      have hdist_bool : |((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal| ≤
          dist (Q.map (Y i)) (P.map (Y i)) := by
        have hq1 := Cslib.Probability.PMF.toReal_true_add_toReal_false (Q.map (Y i))
        have hp1 := Cslib.Probability.PMF.toReal_true_add_toReal_false (P.map (Y i))
        rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
        have hfalse : ((Q.map (Y i)) false).toReal - ((P.map (Y i)) false).toReal =
            -(((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) := by linarith
        rw [hfalse, abs_neg]
        linarith
      have hsq : (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) ^ 2 ≤
          dist (Q.map (Y i)) (P.map (Y i)) ^ 2 := by
        rw [← sq_abs (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdist_bool 2
      exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (hpinsker.trans hdp)
    have hcs : (∑ i : Fin k',
          (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal)) ^ 2 ≤
        (k' : ℝ) * ∑ i : Fin k',
          (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) ^ 2 := by
      let g : Fin k' → ℝ := fun i => ((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal
      change (∑ i : Fin k', g i) ^ 2 ≤ (k' : ℝ) * ∑ i : Fin k', g i ^ 2
      have hnn : 0 ≤ ∑ i : Fin k', ∑ j : Fin k', (g i - g j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ i : Fin k', ∑ j : Fin k', (g i - g j) ^ 2 =
          2 * ((k' : ℝ) * ∑ i : Fin k', g i ^ 2 - (∑ i : Fin k', g i) ^ 2) := by
        have h1 : ∀ i : Fin k', ∑ j : Fin k', (g i - g j) ^ 2 =
            (k' : ℝ) * g i ^ 2 - 2 * g i * (∑ j : Fin k', g j) + ∑ j : Fin k', g j ^ 2 := by
          intro i
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        have h2 : ∑ i : Fin k', 2 * g i = 2 * ∑ i : Fin k', g i := (Finset.mul_sum _ _ _).symm
        rw [h2]
        ring
      linarith
    have hkl_val := klSum_filter_eq_neg_log P E hE
    have hcomb : 2 * (ε * (k' : ℝ)) ^ 2 ≤
        (k' : ℝ) * ((d : ℝ) * (-Real.log ((P.toOuterMeasure E).toReal))) := by
      have hsh := hshift hE
      have hsh2 : (ε * (k' : ℝ)) ^ 2 ≤
          (∑ i : Fin k', (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal)) ^ 2 := by
        rw [← sq_abs (∑ i : Fin k', _)]
        exact pow_le_pow_left₀ (by positivity) hsh 2
      have hsum_step : 2 * ∑ i : Fin k',
            (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) ^ 2 ≤
          (d : ℝ) * (-Real.log ((P.toOuterMeasure E).toReal)) := by
        rw [Finset.mul_sum, ← hkl_val]
        exact (Finset.sum_le_sum fun i _ => hstep_i i).trans hshearer
      calc 2 * (ε * (k' : ℝ)) ^ 2
          ≤ 2 * (∑ i : Fin k',
              (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsh2 (by norm_num)
        _ ≤ 2 * ((k' : ℝ) * ∑ i : Fin k',
              (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ = (k' : ℝ) * (2 * ∑ i : Fin k',
              (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) ^ 2) := by ring
        _ ≤ (k' : ℝ) * ((d : ℝ) * (-Real.log ((P.toOuterMeasure E).toReal))) :=
            mul_le_mul_of_nonneg_left hsum_step (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos k' with rfl | hk'
    · simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero]
      exact Cslib.Probability.PMF.toOuterMeasure_toReal_le_one P E
    · have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast hk'
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hlog_le : Real.log ((P.toOuterMeasure E).toReal) ≤ -2 * ε ^ 2 * k' / d := by
        rw [le_div_iff₀ hd_pos]
        have h1 : 2 * ε ^ 2 * (k' : ℝ) ≤ (d : ℝ) * (-Real.log ((P.toOuterMeasure E).toReal)) := by
          have h2 : (k' : ℝ) * (2 * ε ^ 2 * (k' : ℝ)) ≤
              (k' : ℝ) * ((d : ℝ) * (-Real.log ((P.toOuterMeasure E).toReal))) := by
            linarith [show (k' : ℝ) * (2 * ε ^ 2 * (k' : ℝ)) = 2 * (ε * (k' : ℝ)) ^ 2 by ring]
          exact le_of_mul_le_mul_left h2 hk'_pos
        linarith
      have hm_ne : P.toOuterMeasure E ≠ 0 := by
        rcases hE with ⟨x, hxE, hxP⟩
        intro h0
        have hle : P x ≤ P.toOuterMeasure E := by
          simpa [PMF.toOuterMeasure_apply_singleton] using
            P.toOuterMeasure.mono (Set.singleton_subset_iff.mpr hxE)
        rw [h0, nonpos_iff_eq_zero] at hle
        exact (PMF.mem_support_iff P x).mp hxP hle
      have hm_pos : 0 < (P.toOuterMeasure E).toReal :=
        ENNReal.toReal_pos hm_ne (pmf_toOuterMeasure_ne_top P E)
      exact (Real.log_le_iff_le_exp hm_pos).mp hlog_le
  · have hzero : (Cslib.Probability.PMF.pi p).toOuterMeasure E = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
      intro x
      by_cases hxE : x ∈ E
      · have hx0 : Cslib.Probability.PMF.pi p x = 0 := by
          by_contra hne
          exact hE ⟨x, hxE, (PMF.mem_support_iff _ _).mpr hne⟩
        simp [Set.indicator_of_mem hxE, hx0]
      · simp [Set.indicator_of_notMem hxE]
    rw [hzero, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le

end ReadKProof

/-- Upper tail inequality for a read-`d` family of Boolean indicator variables `Y_1, ..., Y_{k'}`
on independent coordinates: `Pr[∑ Y_i ≥ ∑ E[Y_i] + ε k'] ≤ exp (-2 ε² k' / d)`. -/
theorem readD_sum_ge_le_exp {n k' d : ℕ} {α : Fin n → Type*} [∀ j, Finite (α j)]
    (hd : 0 < d) (p : ∀ j : Fin n, PMF (α j)) {Y : Fin k' → (∀ j : Fin n, α j) → Bool}
    (hY : IsReadD d Y) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | (∑ i : Fin k', (((Cslib.Probability.PMF.pi p).map (Y i)) true).toReal) + ε * k' ≤
        ∑ i : Fin k', if Y i x then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-2 * ε ^ 2 * k' / d) := by
  classical
  let : ∀ j : Fin n, Fintype (α j) := fun j => Fintype.ofFinite (α j)
  refine readD_event_le_exp hd p hY hε fun hE => ?_
  set P := Cslib.Probability.PMF.pi p
  set Q := P.filter {x | (∑ i : Fin k', ((P.map (Y i)) true).toReal) + ε * k' ≤
      ∑ i : Fin k', if Y i x then (1 : ℝ) else 0} hE
  have hQ_exp : ∀ i : Fin k',
      ((Q.map (Y i)) true).toReal =
        ∑ x, (Q x).toReal * (if Y i x then (1 : ℝ) else 0) := fun i => by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      split_ifs
      · exact Q.apply_ne_top _
      · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases Y i x <;> simp
  have hmean_ge : (∑ i : Fin k', ((P.map (Y i)) true).toReal) + ε * k' ≤
      ∑ i : Fin k', ((Q.map (Y i)) true).toReal := by
    simp_rw [hQ_exp]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hpoint : ∀ x : (∀ j : Fin n, α j),
        (Q x).toReal * ((∑ i : Fin k', ((P.map (Y i)) true).toReal) + ε * k') ≤
          (Q x).toReal * ∑ i : Fin k', if Y i x then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : x ∈ Q.support
      · have hxE : (∑ i : Fin k', ((P.map (Y i)) true).toReal) + ε * k' ≤
            ∑ i : Fin k', if Y i x then (1 : ℝ) else 0 := by
          rw [PMF.mem_support_iff, PMF.filter_apply] at hx
          by_contra hnot
          rw [Set.indicator_of_notMem hnot, zero_mul] at hx
          exact hx rfl
        exact mul_le_mul_of_nonneg_left hxE ENNReal.toReal_nonneg
      · simp [(PMF.apply_eq_zero_iff Q x).mpr hx]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hsum
    exact hsum
  have hsub : ε * k' ≤
      ∑ i : Fin k', (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal) := by
    rw [Finset.sum_sub_distrib]; linarith
  exact hsub.trans (le_abs_self _)

/-- Lower tail inequality for a read-`d` family of Boolean indicator variables `Y_1, ..., Y_{k'}`
on independent coordinates: `Pr[∑ Y_i ≤ ∑ E[Y_i] - ε k'] ≤ exp (-2 ε² k' / d)`. -/
theorem readD_sum_le_le_exp {n k' d : ℕ} {α : Fin n → Type*} [∀ j, Finite (α j)]
    (hd : 0 < d) (p : ∀ j : Fin n, PMF (α j)) {Y : Fin k' → (∀ j : Fin n, α j) → Bool}
    (hY : IsReadD d Y) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {x | (∑ i : Fin k', if Y i x then (1 : ℝ) else 0) ≤
        (∑ i : Fin k', (((Cslib.Probability.PMF.pi p).map (Y i)) true).toReal) - ε * k'}).toReal ≤
      Real.exp (-2 * ε ^ 2 * k' / d) := by
  classical
  let : ∀ j : Fin n, Fintype (α j) := fun j => Fintype.ofFinite (α j)
  refine readD_event_le_exp hd p hY hε fun hE => ?_
  set P := Cslib.Probability.PMF.pi p
  set Q := P.filter {x | (∑ i : Fin k', if Y i x then (1 : ℝ) else 0) ≤
      (∑ i : Fin k', ((P.map (Y i)) true).toReal) - ε * k'} hE
  have hQ_exp : ∀ i : Fin k',
      ((Q.map (Y i)) true).toReal =
        ∑ x, (Q x).toReal * (if Y i x then (1 : ℝ) else 0) := fun i => by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      split_ifs
      · exact Q.apply_ne_top _
      · exact ENNReal.zero_ne_top]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases Y i x <;> simp
  have hmean_le : ∑ i : Fin k', ((Q.map (Y i)) true).toReal ≤
      (∑ i : Fin k', ((P.map (Y i)) true).toReal) - ε * k' := by
    simp_rw [hQ_exp]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hpoint : ∀ x : (∀ j : Fin n, α j),
        (Q x).toReal * (∑ i : Fin k', if Y i x then (1 : ℝ) else 0) ≤
          (Q x).toReal * ((∑ i : Fin k', ((P.map (Y i)) true).toReal) - ε * k') := by
      intro x
      by_cases hx : x ∈ Q.support
      · have hxE : (∑ i : Fin k', if Y i x then (1 : ℝ) else 0) ≤
            (∑ i : Fin k', ((P.map (Y i)) true).toReal) - ε * k' := by
          rw [PMF.mem_support_iff, PMF.filter_apply] at hx
          by_contra hnot
          rw [Set.indicator_of_notMem hnot, zero_mul] at hx
          exact hx rfl
        exact mul_le_mul_of_nonneg_left hxE ENNReal.toReal_nonneg
      · simp [(PMF.apply_eq_zero_iff Q x).mpr hx]
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
    rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul] at hsum
    exact hsum
  have hsub : ε * k' ≤
      -(∑ i : Fin k', (((Q.map (Y i)) true).toReal - ((P.map (Y i)) true).toReal)) := by
    rw [Finset.sum_sub_distrib]; linarith
  exact hsub.trans (neg_le_abs _)

end CslibFrontier.Probability
