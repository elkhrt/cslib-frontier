module

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.KWiseIndependent
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Finset.Density
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extractors from `t`-Wise Independent Hash Families

This module proves that `2s`-wise independent hash families concentrate statistical distance to
uniformity for min-entropy sources via a `2s`-th Walsh–Hadamard moment bound, yielding seedless
extractors for arbitrary finite source classes of size `|C|` using `t ≥ 2 log₂(k + |C|)`-wise
independence.

## Main results

* `CslibFrontier.Probability.Extractor.dens_kWiseIndependent_bad_le`: for a `2s`-wise independent
  hash family `h : ι → BitString n → BitString m` (`1 ≤ s`) and any source `X` with
  `H_∞(X) ≥ k` and `m ≤ k - 2 log₂(1 / ε) - log₂(2s) - 2`, at most a `(8 / 7) * (1 / 8) ^ s`
  fraction of indices `i : ι` fail to `ε`-extract from `X`.
* `CslibFrontier.Probability.Extractor.exists_kWiseIndependent_extractor_finset`: for any finite
  class `C` of sources with min-entropy at least `k` and `t ≥ 2 log₂(k + |C|)` (`2 ≤ t`), some
  member of any `t`-wise independent family `ε`-extracts from every source in `C`.
-/

public section

namespace CslibFrontier.Probability.Extractor

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

/-- Additive Walsh–Hadamard character `χ_α(y) = (-1)^{⟨α, y⟩}` on `BitString m`. -/
private def walshChar {m : ℕ} (α y : BitString m) : ℝ :=
  if α ⬝ᵥ y then -1 else 1

private theorem walshChar_abs {m : ℕ} (α y : BitString m) : |walshChar α y| = 1 := by
  dsimp only [walshChar]; split_ifs <;> norm_num

private theorem walshChar_sq {m : ℕ} (α y : BitString m) : walshChar α y ^ 2 = 1 := by
  dsimp only [walshChar]; split_ifs <;> norm_num

private theorem walshChar_zero_right {m : ℕ} (α : BitString m) : walshChar α 0 = 1 := by
  simp [walshChar]

private theorem walshChar_zero_left {m : ℕ} (y : BitString m) : walshChar 0 y = 1 := by
  simp [walshChar]

private theorem walshChar_add_right {m : ℕ} (α y z : BitString m) :
    walshChar α (y + z) = walshChar α y * walshChar α z := by
  simp only [walshChar, dotProduct_add, Bool.add_eq_xor]
  cases h1 : α ⬝ᵥ y <;> cases h2 : α ⬝ᵥ z <;> norm_num

private theorem walshChar_add_left {m : ℕ} (α β y : BitString m) :
    walshChar (α + β) y = walshChar α y * walshChar β y := by
  simp only [walshChar, add_dotProduct, Bool.add_eq_xor]
  cases h1 : α ⬝ᵥ y <;> cases h2 : β ⬝ᵥ y <;> norm_num

private theorem sum_walshChar_right {m : ℕ} {α : BitString m} (hα : α ≠ 0) :
    ∑ y : BitString m, walshChar α y = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, α j = true := by
    by_contra! h
    exact hα (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
  let ej : BitString m := Pi.single j true
  have hflip (y : BitString m) : walshChar α (y + ej) = -walshChar α y := by
    rw [walshChar_add_right]
    have hej : walshChar α ej = -1 := by
      simp [walshChar, ej, dotProduct_single, hj, Bool.mul_eq_and]
    rw [hej, mul_neg_one]
  have hsum : ∑ y : BitString m, walshChar α y = ∑ y : BitString m, walshChar α (y + ej) :=
    (Fintype.sum_equiv (Equiv.addRight ej) (fun y ↦ walshChar α (y + ej))
      (fun y ↦ walshChar α y) fun _ ↦ rfl).symm
  simp_rw [hflip, Finset.sum_neg_distrib] at hsum
  linarith

private theorem expect_walshChar_right {m : ℕ} {α : BitString m} (hα : α ≠ 0) :
    𝔼 y : BitString m, walshChar α y = 0 := by
  rw [Fintype.expect_eq_sum_div_card, sum_walshChar_right hα, zero_div]

private theorem sum_walshChar_left {m : ℕ} (y : BitString m) :
    ∑ α : BitString m, walshChar α y = if y = 0 then (2 : ℝ) ^ m else 0 := by
  by_cases hy : y = 0
  · subst hy
    simp [walshChar_zero_right]
  · rw [ite_eq_right hy]
    obtain ⟨j, hj⟩ : ∃ j, y j = true := by
      by_contra! h
      exact hy (funext fun i ↦ Bool.eq_false_iff.mpr (h i))
    let ej : BitString m := Pi.single j true
    have hflip (α : BitString m) : walshChar (α + ej) y = -walshChar α y := by
      rw [walshChar_add_left]
      have hej : walshChar ej y = -1 := by
        simp [walshChar, ej, single_dotProduct, hj, Bool.mul_eq_and]
      rw [hej, mul_neg_one]
    have hsum : ∑ α : BitString m, walshChar α y = ∑ α : BitString m, walshChar (α + ej) y :=
      (Fintype.sum_equiv (Equiv.addRight ej) (fun α ↦ walshChar (α + ej) y)
        (fun α ↦ walshChar α y) fun _ ↦ rfl).symm
    simp_rw [hflip, Finset.sum_neg_distrib] at hsum
    linarith

/-- Parseval / Cauchy–Schwarz bound: `4 * dist(q, U_m)^2 ≤ ∑_{α ≠ 0} (∑ y, q(y) χ_α(y))^2`. -/
private theorem four_mul_dist_sq_le_walsh_energy {m : ℕ} (q : PMF (BitString m)) :
    4 * (dist q (PMF.uniformOfFintype (BitString m))) ^ 2 ≤
      ∑ α ∈ (Finset.univ : Finset (BitString m)).erase 0,
        (∑ y : BitString m, (q y).toReal * walshChar α y) ^ 2 := by
  classical
  set Um := PMF.uniformOfFintype (BitString m)
  have h1 : 4 * (dist q Um) ^ 2 = (∑ y : BitString m, |(q y).toReal - (Um y).toReal|) ^ 2 := by
    rw [dist_eq, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_cancel₀ _ (by norm_num)]
  have hcs : (∑ y : BitString m, |(q y).toReal - (Um y).toReal|) ^ 2 ≤
      (2 : ℝ) ^ m * ∑ y : BitString m, ((q y).toReal - (Um y).toReal) ^ 2 := by
    let g : BitString m → ℝ := fun y ↦ |(q y).toReal - (Um y).toReal|
    have h0 : 0 ≤ ∑ x : BitString m, ∑ y : BitString m, (g x - g y) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ x : BitString m, ∑ y : BitString m, (g x - g y) ^ 2 =
        2 * ((2 : ℝ) ^ m * (∑ y : BitString m, (g y) ^ 2) - (∑ y : BitString m, g y) ^ 2) := by
      have hterm (x y : BitString m) : (g x - g y) ^ 2 = g x ^ 2 - 2 * (g x * g y) + g y ^ 2 := by
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, BitString.card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    have hsq : ∑ y : BitString m, (g y) ^ 2 =
        ∑ y : BitString m, ((q y).toReal - (Um y).toReal) ^ 2 :=
      Finset.sum_congr rfl fun y _ ↦ sq_abs _
    change (∑ y : BitString m, g y) ^ 2 ≤ _
    rw [← hsq]
    linarith
  have hUm (y : BitString m) : (Um y).toReal = ((2 : ℝ) ^ m)⁻¹ := by
    simp [Um, PMF.uniformOfFintype_apply]
  have hL2 : (2 : ℝ) ^ m * ∑ y : BitString m, ((q y).toReal - (Um y).toReal) ^ 2 =
      (2 : ℝ) ^ m * (∑ y : BitString m, ((q y).toReal) ^ 2) - 1 := by
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    have hexp : ∑ y : BitString m, ((q y).toReal - (Um y).toReal) ^ 2 =
        (∑ y : BitString m, ((q y).toReal) ^ 2) - ((2 : ℝ) ^ m)⁻¹ := by
      have hterm (y : BitString m) : ((q y).toReal - (Um y).toReal) ^ 2 =
          ((q y).toReal) ^ 2 - 2 * ((2 : ℝ) ^ m)⁻¹ * (q y).toReal + (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
        rw [hUm y]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_toReal, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp
      ring
    rw [hexp]
    field_simp
  have hparseval : ∑ α ∈ (Finset.univ : Finset (BitString m)).erase 0,
      (∑ y : BitString m, (q y).toReal * walshChar α y) ^ 2 =
      (2 : ℝ) ^ m * (∑ y : BitString m, ((q y).toReal) ^ 2) - 1 := by
    have hfull : ∑ α : BitString m, (∑ y : BitString m, (q y).toReal * walshChar α y) ^ 2 =
        1 + ∑ α ∈ (Finset.univ : Finset (BitString m)).erase 0,
          (∑ y : BitString m, (q y).toReal * walshChar α y) ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitString m))]
      congr 1
      simp [walshChar_zero_left, sum_toReal]
    have hcalc : ∑ α : BitString m, (∑ y : BitString m, (q y).toReal * walshChar α y) ^ 2 =
        (2 : ℝ) ^ m * ∑ y : BitString m, ((q y).toReal) ^ 2 := by
      have hsq (α : BitString m) :
          (∑ y : BitString m, (q y).toReal * walshChar α y) ^ 2 =
          ∑ y : BitString m, ∑ z : BitString m,
            (q y).toReal * (q z).toReal * walshChar α (y + z) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [walshChar_add_right]; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      calc ∑ y : BitString m, ∑ α : BitString m, ∑ z : BitString m,
              (q y).toReal * (q z).toReal * walshChar α (y + z)
          = ∑ y : BitString m, ∑ z : BitString m,
              (q y).toReal * (q z).toReal * ∑ α : BitString m, walshChar α (y + z) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ y : BitString m, (q y).toReal * (q y).toReal * (2 : ℝ) ^ m := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_eq_single y]
            · rw [BitString.add_self, sum_walshChar_left, ite_eq_left rfl]
            · intro z _ hzy
              have hne : y + z ≠ 0 := by
                intro h0
                have h1 := congrArg (y + ·) h0
                rw [BitString.add_cancel_left, add_zero] at h1
                exact hzy h1
              rw [sum_walshChar_left, ite_eq_right hne, mul_zero]
            · intro h; exact absurd (Finset.mem_univ y) h
        _ = (2 : ℝ) ^ m * ∑ y : BitString m, ((q y).toReal) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
    linarith
  linarith

/-- Number of surjective maps `q : Fin N → Fin v` is at most `v! * 2 ^ N * v ^ (N - v)`. -/
private theorem card_surjective_fin_le (N v : ℕ) :
    #(Finset.univ.filter fun q : Fin N → Fin v ↦ Function.Surjective q) ≤
      v.factorial * 2 ^ N * v ^ (N - v) := by
  classical
  -- Map each surjective `q` to `(π, F, rest)` where `π ∈ Perm (Fin v)` orders the first
  -- occurrences of the values of `q`, `F` is the `v`-element set of first occurrences, and
  -- `rest` records `π (q j)` on `j ∉ F`.
  rcases Nat.lt_or_ge N v with hNv | hvN
  · have hemp : Finset.univ.filter (fun q : Fin N → Fin v ↦ Function.Surjective q) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hq
      have := Fintype.card_le_of_surjective q hq
      simp only [Fintype.card_fin] at this
      omega
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  let Surj := Finset.univ.filter fun q : Fin N → Fin v ↦ Function.Surjective q
  -- A canonical surjection has strictly increasing first-occurrence indices `0, 1, ..., v-1`.
  let firstIdx (q : Fin N → Fin v) (hq : Function.Surjective q) (a : Fin v) : Fin N :=
    (Finset.univ.filter fun j : Fin N ↦ q j = a).min'
      (by obtain ⟨j, hj⟩ := hq a; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hfirst_eq (q : Fin N → Fin v) (hq : Function.Surjective q) (a : Fin v) :
      q (firstIdx q hq a) = a :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun j : Fin N ↦ q j = a) _)).2
  have hfirst_inj (q : Fin N → Fin v) (hq : Function.Surjective q) :
      Function.Injective (firstIdx q hq) := by
    intro a b hab
    have h := congrArg q hab
    rwa [hfirst_eq q hq a, hfirst_eq q hq b] at h
  -- For any surjective `q`, its `v` first occurrences form a `v`-element subset `F ⊆ Fin N`.
  let Canon := Finset.univ.filter fun q : Fin N → Fin v ↦
    ∃ hq : Function.Surjective q, StrictMono (firstIdx q hq)
  -- Step 1: `#Surj ≤ v! * #Canon` via sorting `firstIdx q hq`.
  have hsurj_le : #Surj ≤ v.factorial * #Canon := by
    let Φ : {q // q ∈ Surj} → Equiv.Perm (Fin v) × {q // q ∈ Canon} := fun ⟨q, hq_mem⟩ ↦
      have hq : Function.Surjective q := (Finset.mem_filter.mp hq_mem).2
      let F : Finset (Fin N) := Finset.univ.image (firstIdx q hq)
      have hF : #F = v := by
        rw [Finset.card_image_of_injective _ (hfirst_inj q hq), Finset.card_univ, Fintype.card_fin]
      let eF : Fin v ≃o F := F.orderIsoOfFin hF
      let π : Equiv.Perm (Fin v) := Equiv.ofBijective (fun a ↦ eF.symm ⟨firstIdx q hq a,
        Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩) (by
        rw [← Finite.injective_iff_bijective]
        intro a b hab
        exact hfirst_inj q hq (congrArg Subtype.val (eF.symm.injective hab)))
      let q' : Fin N → Fin v := π ∘ q
      have hq'_surj : Function.Surjective q' := π.surjective.comp hq
      have hq'_first (b : Fin v) : firstIdx q' hq'_surj b = (eF b).1 := by
        have hfilt : (Finset.univ.filter fun j : Fin N ↦ q' j = b) =
            (Finset.univ.filter fun j : Fin N ↦ q j = π.symm b) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, q', Function.comp_apply]
          exact (Equiv.eq_symm_apply π).symm
        have heq1 : firstIdx q' hq'_surj b = firstIdx q hq (π.symm b) := by
          simp only [firstIdx, hfilt]
        rw [heq1]
        have hπ_app : π (π.symm b) = b := π.apply_symm_apply b
        dsimp only [π] at hπ_app
        simp only [Equiv.ofBijective_apply] at hπ_app
        have := congrArg (fun x ↦ (eF x).1) hπ_app
        simpa using this
      have hq'_mono : StrictMono (firstIdx q' hq'_surj) := by
        intro a b hab
        rw [hq'_first a, hq'_first b]
        exact eF.strictMono hab
      (π, ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hq'_surj, hq'_mono⟩⟩⟩)
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ hEq
      have hπ := congrArg Prod.fst hEq
      have hq' := congrArg (fun p ↦ p.2.1) hEq
      apply Subtype.ext
      funext j
      have h1 := congrFun hq' j
      dsimp only [Φ, Function.comp_apply] at hπ h1
      rw [hπ] at h1
      exact (Φ ⟨q₂, h₂⟩).1.injective h1
    have hc := Fintype.card_le_of_injective Φ hΦ_inj
    simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] using hc
  -- Step 2: `#Canon ≤ 2 ^ N * v ^ (N - v)` via recording `F` (`#F = v`) and `q` on `Fᶜ`.
  have hcanon_le : #Canon ≤ 2 ^ N * v ^ (N - v) := by
    let Fset (q : {q // q ∈ Canon}) : Finset (Fin N) :=
      Finset.univ.image (firstIdx q.1 (Finset.mem_filter.mp q.2).2.choose)
    have hFset_card (q : {q // q ∈ Canon}) : #(Fset q) = v := by
      have hq := (Finset.mem_filter.mp q.2).2.choose
      rw [Finset.card_image_of_injective _ (hfirst_inj q.1 hq), Finset.card_univ, Fintype.card_fin]
    -- Fiber over each `F : Finset (Fin N)` of size `v`.
    have hfiber (F : Finset (Fin N)) (hF : #F = v) :
        #(Canon.filter fun q ↦ ∃ hq : Function.Surjective q,
            Finset.univ.image (firstIdx q hq) = F) ≤ v ^ (N - v) := by
      let S := Canon.filter fun q ↦ ∃ hq : Function.Surjective q,
        Finset.univ.image (firstIdx q hq) = F
      let eF : Fin v ≃o F := F.orderIsoOfFin hF
      have hinj :
          Set.InjOn (fun (q : Fin N → Fin v) (j : ↥Fᶜ) ↦ q j.1) (S : Set (Fin N → Fin v)) := by
        intro q₁ hq₁ q₂ hq₂ heq
        have h1_mem := (Finset.mem_filter.mp hq₁).1
        have h2_mem := (Finset.mem_filter.mp hq₂).1
        obtain ⟨hq₁_s, hq₁_m⟩ := (Finset.mem_filter.mp h1_mem).2
        obtain ⟨hq₂_s, hq₂_m⟩ := (Finset.mem_filter.mp h2_mem).2
        obtain ⟨_, hF₁⟩ := (Finset.mem_filter.mp hq₁).2
        obtain ⟨_, hF₂⟩ := (Finset.mem_filter.mp hq₂).2
        -- Both `firstIdx q₁` and `firstIdx q₂` are strictly increasing bijections `Fin v → F`,
        -- hence both equal `eF`!
        have hfirst_eq_eF (q : Fin N → Fin v) (hq : Function.Surjective q)
            (hm : StrictMono (firstIdx q hq)) (himg : Finset.univ.image (firstIdx q hq) = F) :
            ∀ a : Fin v, firstIdx q hq a = (eF a).1 := by
          let g : Fin v ↪o F :=
            { toFun := fun a ↦
                ⟨firstIdx q hq a, himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
              inj' := fun a b h ↦ hfirst_inj q hq (congrArg Subtype.val h)
              map_rel_iff' := hm.le_iff_le }
          have hsurj_g : Function.Surjective g := by
            intro ⟨x, hx⟩
            rw [← himg] at hx
            obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact ⟨a, rfl⟩
          have horder : ∀ a : Fin v, g a = eF a := by
            have hbij : Function.Bijective g := ⟨g.injective, hsurj_g⟩
            let iso : Fin v ≃o F :=
              { toEquiv := Equiv.ofBijective g hbij
                map_rel_iff' := hm.le_iff_le }
            have hiso_eq : iso = eF := OrderIso.ext (by
              have hsub : Subsingleton (Fin v ≃o Fin v) := inferInstance
              have hcomp := Subsingleton.elim (iso.trans eF.symm) (OrderIso.refl (Fin v))
              funext a
              have := congrArg (fun φ : Fin v ≃o Fin v ↦ eF (φ a)) hcomp
              simpa using this)
            intro a
            exact congrArg (fun φ : Fin v ≃o F ↦ φ a) hiso_eq
          intro a
          exact congrArg Subtype.val (horder a)
        funext j
        by_cases hj : j ∈ F
        · obtain ⟨a, ha⟩ := eF.surjective ⟨j, hj⟩
          have hj1 : firstIdx q₁ hq₁_s a = j := by
            rw [hfirst_eq_eF q₁ hq₁_s hq₁_m hF₁ a, ha]
          have hj2 : firstIdx q₂ hq₂_s a = j := by
            rw [hfirst_eq_eF q₂ hq₂_s hq₂_m hF₂ a, ha]
          calc q₁ j = q₁ (firstIdx q₁ hq₁_s a) := by rw [hj1]
            _ = a := hfirst_eq q₁ hq₁_s a
            _ = q₂ (firstIdx q₂ hq₂_s a) := (hfirst_eq q₂ hq₂_s a).symm
            _ = q₂ j := by rw [hj2]
        · exact congrFun heq ⟨j, Finset.mem_compl.mpr hj⟩
      calc #S = #(S.image fun (q : Fin N → Fin v) (j : ↥Fᶜ) ↦ q j.1) :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ : Finset (↥Fᶜ → Fin v)) := Finset.card_le_univ _
        _ = v ^ (N - v) := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
              Finset.card_compl, Fintype.card_fin, hF]
    have hsub : Canon ⊆ (Finset.univ.filter fun F : Finset (Fin N) ↦ #F = v).biUnion
        (fun F ↦ Canon.filter fun q ↦ ∃ hq : Function.Surjective q,
          Finset.univ.image (firstIdx q hq) = F) := by
      intro q hq
      have hqs := (Finset.mem_filter.mp hq).2.choose
      refine Finset.mem_biUnion.mpr ⟨Finset.univ.image (firstIdx q hqs), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.card_image_of_injective _ (hfirst_inj q hqs), Finset.card_univ, Fintype.card_fin]
      · exact Finset.mem_filter.mpr ⟨hq, hqs, rfl⟩
    calc #Canon
        ≤ #((Finset.univ.filter fun F : Finset (Fin N) ↦ #F = v).biUnion _) :=
          Finset.card_le_card hsub
      _ ≤ ∑ F ∈ Finset.univ.filter (fun F : Finset (Fin N) ↦ #F = v),
            #(Canon.filter fun q ↦ ∃ hq : Function.Surjective q,
              Finset.univ.image (firstIdx q hq) = F) := Finset.card_biUnion_le
      _ ≤ ∑ _F ∈ Finset.univ.filter (fun F : Finset (Fin N) ↦ #F = v), v ^ (N - v) :=
          Finset.sum_le_sum fun F hF ↦ hfiber F (Finset.mem_filter.mp hF).2
      _ ≤ #(Finset.univ : Finset (Finset (Fin N))) * v ^ (N - v) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 2 ^ N * v ^ (N - v) := by
          rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  calc #Surj ≤ v.factorial * #Canon := hsurj_le
    _ ≤ v.factorial * (2 ^ N * v ^ (N - v)) := Nat.mul_le_mul_left _ hcanon_le
    _ = v.factorial * 2 ^ N * v ^ (N - v) := by ring

/-- Weighted tuple sum over tuples `w : Fin (2 * s) → α` with image size `v` and every image
element appearing at least twice is bounded by `2 ^ (2s) * s ^ (2s - v) * 2 ^ (-k * (2s - v))`. -/
private theorem sum_weighted_tuples_mult_ge_two_le {α : Type*} [Fintype α] [DecidableEq α]
    (X : PMF α) {k : ℝ} (hX : k ≤ minEntropy X) (s v : ℕ) (hv1 : 1 ≤ v) (hvs : v ≤ s) :
    (∑ w ∈ Finset.univ.filter (fun w : Fin (2 * s) → α ↦
        #(Finset.univ.image w) = v ∧ ∀ x ∈ Finset.univ.image w, 2 ≤ #{j | w j = x}),
      ∏ j : Fin (2 * s), (X (w j)).toReal) ≤
      (2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) * (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by
  classical
  set W := Finset.univ.filter fun w : Fin (2 * s) → α ↦
    #(Finset.univ.image w) = v ∧ ∀ x ∈ Finset.univ.image w, 2 ≤ #{j | w j = x}
  set Surj := Finset.univ.filter fun q : Fin (2 * s) → Fin v ↦ Function.Surjective q
  -- Multiply by `v!` and map `(w, σ) ∈ W × Perm (Fin v)` injectively into `Surj × (Fin v → α)`.
  let Dom := W ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin v)))
  let Cod := Surj ×ˢ (Finset.univ : Finset (Fin v → α))
  let Ψ (item : {p // p ∈ Dom}) : (Fin (2 * s) → Fin v) × (Fin v → α) :=
    let w := item.1.1
    let σ := item.1.2
    have hv : #(Finset.univ.image w) = v :=
      (Finset.mem_filter.mp (Finset.mem_product.mp item.2).1).2.1
    let e : (Finset.univ.image w) ≃ Fin v := (Finset.univ.image w).equivFin.trans (finCongr hv)
    (fun j ↦ σ (e ⟨w j, Finset.mem_image_of_mem w (Finset.mem_univ j)⟩),
     fun a ↦ (e.symm (σ.symm a)).1)
  have hmaps : Dom.attach.image Ψ ⊆ Cod := by
    intro qu hqu
    obtain ⟨item, -, rfl⟩ := Finset.mem_image.mp hqu
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    intro a
    have hv : #(Finset.univ.image item.1.1) = v :=
      (Finset.mem_filter.mp (Finset.mem_product.mp item.2).1).2.1
    let e : (Finset.univ.image item.1.1) ≃ Fin v :=
      (Finset.univ.image item.1.1).equivFin.trans (finCongr hv)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (e.symm (item.1.2.symm a)).2
    refine ⟨j, ?_⟩
    dsimp only [Ψ]
    have hsub : (⟨item.1.1 j, Finset.mem_image_of_mem item.1.1 (Finset.mem_univ j)⟩ :
        Finset.univ.image item.1.1) = e.symm (item.1.2.symm a) := Subtype.ext hj
    rw [hsub, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hinj : Set.InjOn Ψ (Dom.attach : Set {p // p ∈ Dom}) := by
    intro item₁ _ item₂ _ heq
    have hq := congrArg Prod.fst heq
    have hu := congrArg Prod.snd heq
    have hw_eq : item₁.1.1 = item₂.1.1 := by
      funext j
      have h1 : (Ψ item₁).2 ((Ψ item₁).1 j) = item₁.1.1 j := by simp [Ψ]
      have h2 : (Ψ item₂).2 ((Ψ item₂).1 j) = item₂.1.1 j := by simp [Ψ]
      rw [← h1, ← h2, hq, hu]
    rcases item₁ with ⟨⟨w₁, σ₁⟩, h₁⟩
    rcases item₂ with ⟨⟨w₂, σ₂⟩, h₂⟩
    dsimp only at hw_eq
    subst hw_eq
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hsymm : σ₁.symm = σ₂.symm := by
      refine Equiv.ext fun a ↦ ?_
      have ha := congrFun hu a
      dsimp only [Ψ] at ha
      have hv : #(Finset.univ.image w₁) = v :=
        (Finset.mem_filter.mp (Finset.mem_product.mp h₁).1).2.1
      let e : (Finset.univ.image w₁) ≃ Fin v := (Finset.univ.image w₁).equivFin.trans (finCongr hv)
      exact e.symm.injective (Subtype.ext ha)
    exact Equiv.symm_bijective.injective hsymm
  have hwt (item : {p // p ∈ Dom}) :
      (∏ j : Fin (2 * s), (X ((Ψ item).2 ((Ψ item).1 j))).toReal) =
      ∏ j : Fin (2 * s), (X (item.1.1 j)).toReal := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [Ψ]
  -- Bound the sum over `u : Fin v → α` for any fixed surjective `q : Fin (2 * s) → Fin v`.
  have hsum_u (q : Fin (2 * s) → Fin v) (hq : Function.Surjective q) :
      (∑ u : Fin v → α, ∏ j : Fin (2 * s), (X (u (q j))).toReal) ≤
        (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by
    have hfactor (u : Fin v → α) :
        (∏ j : Fin (2 * s), (X (u (q j))).toReal) =
        ∏ a : Fin v, ((X (u a)).toReal) ^ #{j : Fin (2 * s) | q j = a} := by
      rw [← Finset.prod_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin v)))
        (g := q) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [(Finset.mem_filter.mp hj).2]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun a x ↦ ((X x).toReal) ^ #{j : Fin (2 * s) | q j = a})]
    have hfiber_pos (a : Fin v) : 1 ≤ #{j : Fin (2 * s) | q j = a} := by
      obtain ⟨j, hj⟩ := hq a
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hsum_deg : ∑ a : Fin v, (#{j : Fin (2 * s) | q j = a} - 1) = 2 * s - v := by
      have htot : ∑ a : Fin v, #{j : Fin (2 * s) | q j = a} = 2 * s := by
        rw [← Finset.card_biUnion]
        · have hU : (Finset.univ.biUnion fun a : Fin v ↦
              Finset.univ.filter fun j : Fin (2 * s) ↦ q j = a) = Finset.univ := by
            ext j; simp
          rw [hU, Finset.card_univ, Fintype.card_fin]
        · intro a _ b _ hab
          exact Finset.disjoint_filter.mpr fun j _ ha hb ↦ hab (ha.symm.trans hb)
      have hadd : ∑ a : Fin v, (#{j : Fin (2 * s) | q j = a} - 1) + v = 2 * s := by
        calc ∑ a : Fin v, (#{j : Fin (2 * s) | q j = a} - 1) + v
            = ∑ a : Fin v, (#{j : Fin (2 * s) | q j = a} - 1) + ∑ _a : Fin v, 1 := by
              simp
          _ = ∑ a : Fin v, (#{j : Fin (2 * s) | q j = a} - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ a : Fin v, #{j : Fin (2 * s) | q j = a} :=
              Finset.sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (hfiber_pos a)
          _ = 2 * s := htot
      omega
    have hpow_le (a : Fin v) :
        (∑ x : α, ((X x).toReal) ^ #{j : Fin (2 * s) | q j = a}) ≤
          ((2 : ℝ) ^ (-k)) ^ (#{j : Fin (2 * s) | q j = a} - 1) := by
      have hsplit (x : α) : ((X x).toReal) ^ #{j : Fin (2 * s) | q j = a} ≤
          (X x).toReal * ((2 : ℝ) ^ (-k)) ^ (#{j : Fin (2 * s) | q j = a} - 1) := by
        have hda : #{j : Fin (2 * s) | q j = a} = 1 + (#{j : Fin (2 * s) | q j = a} - 1) := by
          have := hfiber_pos a; omega
        conv_lhs => rw [hda, pow_add, pow_one]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact pow_le_pow_left₀ ENNReal.toReal_nonneg ((le_minEntropy_iff X).mp hX x) _
      calc ∑ x : α, ((X x).toReal) ^ #{j : Fin (2 * s) | q j = a}
          ≤ ∑ x : α, (X x).toReal * ((2 : ℝ) ^ (-k)) ^ (#{j : Fin (2 * s) | q j = a} - 1) :=
            Finset.sum_le_sum fun x _ ↦ hsplit x
        _ = (∑ x : α, (X x).toReal) * ((2 : ℝ) ^ (-k)) ^ (#{j : Fin (2 * s) | q j = a} - 1) :=
            (Finset.sum_mul _ _ _).symm
        _ = ((2 : ℝ) ^ (-k)) ^ (#{j : Fin (2 * s) | q j = a} - 1) := by rw [sum_toReal, one_mul]
    calc ∏ a : Fin v, ∑ x : α, ((X x).toReal) ^ #{j : Fin (2 * s) | q j = a}
        ≤ ∏ a : Fin v, ((2 : ℝ) ^ (-k)) ^ (#{j : Fin (2 * s) | q j = a} - 1) := by
          gcongr with a _
          exact hpow_le a
      _ = ((2 : ℝ) ^ (-k)) ^ (∑ a : Fin v, (#{j : Fin (2 * s) | q j = a} - 1)) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ = (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by
          rw [hsum_deg, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  -- Combine via the `v!`-to-1 injection `Ψ`.
  have hfac_pos : (0 : ℝ) < (v.factorial : ℝ) := by positivity
  refine le_of_mul_le_mul_left ?_ hfac_pos
  calc (v.factorial : ℝ) * ∑ w ∈ W, ∏ j : Fin (2 * s), (X (w j)).toReal
      = ∑ p ∈ Dom, ∏ j : Fin (2 * s), (X (p.1 j)).toReal := by
          rw [Finset.sum_product]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          exact Finset.mul_sum W _ _
    _ = ∑ item ∈ Dom.attach, ∏ j : Fin (2 * s), (X ((Ψ item).2 ((Ψ item).1 j))).toReal := by
          rw [← Finset.sum_attach Dom (fun p ↦ ∏ j : Fin (2 * s), (X (p.1 j)).toReal)]
          exact Finset.sum_congr rfl fun item _ ↦ (hwt item).symm
    _ = ∑ qu ∈ Dom.attach.image Ψ, ∏ j : Fin (2 * s), (X (qu.2 (qu.1 j))).toReal :=
          (Finset.sum_image (f := fun qu : (Fin (2 * s) → Fin v) × (Fin v → α) ↦
            ∏ j : Fin (2 * s), (X (qu.2 (qu.1 j))).toReal) hinj).symm
    _ ≤ ∑ qu ∈ Cod, ∏ j : Fin (2 * s), (X (qu.2 (qu.1 j))).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    _ = ∑ q ∈ Surj, ∑ u : Fin v → α, ∏ j : Fin (2 * s), (X (u (q j))).toReal :=
          Finset.sum_product _ _ _
    _ ≤ ∑ _q ∈ Surj, (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun q hq ↦ hsum_u q (Finset.mem_filter.mp hq).2
    _ = (#Surj : ℝ) * (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((v.factorial * 2 ^ (2 * s) * v ^ (2 * s - v) : ℕ) : ℝ) *
          (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by
          gcongr
          exact_mod_cast card_surjective_fin_le (2 * s) v
    _ ≤ (v.factorial : ℝ) * ((2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) *
          (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ))) := by
          push_cast
          have hvs' : (v : ℝ) ^ (2 * s - v) ≤ (s : ℝ) ^ (2 * s - v) := by
            gcongr
          have hnn : 0 ≤ (v.factorial : ℝ) * (2 : ℝ) ^ (2 * s) *
              (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by positivity
          nlinarith

/-- Moment tail bound for a single source under `2 * s`-wise independent hashing: if
`m ≤ k - 2 log₂ (1 / ε) - log₂ (2 * s) - 2` (`0 < ε ≤ 1`, `1 ≤ s`), then the density of seeds
failing to `ε`-extract from `X` is at most `(8 / 7) * (1 / 8) ^ s`. -/
theorem dens_kWiseIndependent_bad_le {ι : Type*} [Fintype ι] {n m s : ℕ}
    (hs : 1 ≤ s) {h : ι → BitString n → BitString m}
    (hh : IsKWiseIndependentHash (2 * s) h)
    {k ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 ε⁻¹ - Real.logb 2 ((2 * s : ℕ) : ℝ) - 2)
    (X : PMF (BitString n)) (hX : k ≤ minEntropy X) :
    (dens (Finset.univ.filter fun i : ι ↦
        ε < dist (X.map (h i)) (PMF.uniformOfFintype (BitString m))) : ℝ) ≤
      (8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s := by
  classical
  have : Nonempty ι := hh.nonempty
  set Um := PMF.uniformOfFintype (BitString m)
  set NonZero : Finset (BitString m) := Finset.univ.erase 0
  let Y (i : ι) : ℝ :=
    ∑ α ∈ NonZero, (∑ x : BitString n, (X x).toReal * walshChar α (h i x)) ^ 2
  have hY_nonneg (i : ι) : 0 ≤ Y i :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdist_le_Y (i : ι) : 4 * (dist (X.map (h i)) Um) ^ 2 ≤ Y i := by
    have h1 := four_mul_dist_sq_le_walsh_energy (X.map (h i))
    refine h1.trans_eq ?_
    refine Finset.sum_congr rfl fun α _ ↦ congrArg (· ^ 2) ?_
    exact sum_map_mul X (h i) (walshChar α)
  -- Bound `𝔼 i, (Y i) ^ s`.
  have hmoment : 𝔼 i : ι, (Y i) ^ s ≤
      (4 * ε ^ 2) ^ s * ((8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s) := by
    -- Expand `(Y i) ^ s` over `α : Fin s → NonZero` and `w : Fin (2 * s) → BitString n`.
    let ePair : Fin (2 * s) ≃ Fin s × Fin 2 :=
      (finCongr (mul_comm 2 s)).trans finProdFinEquiv.symm
    have hYs (i : ι) : (Y i) ^ s =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin s ↦ NonZero),
          ∑ w : Fin (2 * s) → BitString n,
            (∏ j : Fin (2 * s), (X (w j)).toReal) *
              ∏ r : Fin s, (walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
                walshChar (α r) (h i (w (ePair.symm (r, 1))))) := by
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hsq_factor (r : Fin s) :
          (∑ x : BitString n, (X x).toReal * walshChar (α r) (h i x)) ^ 2 =
          ∑ p : Fin 2 → BitString n,
            ((X (p 0)).toReal * (X (p 1)).toReal) *
              (walshChar (α r) (h i (p 0)) * walshChar (α r) (h i (p 1))) := by
        rw [sq, Finset.sum_mul]
        have hfin2 : ∑ p : Fin 2 → BitString n,
            ((X (p 0)).toReal * (X (p 1)).toReal) *
              (walshChar (α r) (h i (p 0)) * walshChar (α r) (h i (p 1))) =
            ∑ x : BitString n, ∑ y : BitString n,
              ((X x).toReal * (X y).toReal) *
                (walshChar (α r) (h i x) * walshChar (α r) (h i y)) := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (finTwoArrowEquiv (BitString n)) _ _ fun p ↦ rfl
        rw [hfin2]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [hsq_factor]
      rw [Fintype.prod_sum]
      let eTuple : (Fin s → Fin 2 → BitString n) ≃ (Fin (2 * s) → BitString n) :=
        (Equiv.curry (Fin s) (Fin 2) (BitString n)).symm.trans
          (Equiv.arrowCongr ePair.symm (Equiv.refl (BitString n)))
      refine Fintype.sum_equiv eTuple _ _ fun f ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      · have hprod_eq : ∏ r : Fin s, ((X (f r 0)).toReal * (X (f r 1)).toReal) =
            ∏ p : Fin s × Fin 2, (X (f p.1 p.2)).toReal := by
          rw [Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun r _ ↦ by rw [Fin.prod_univ_two]
        rw [hprod_eq]
        exact (Fintype.prod_equiv ePair _ _ fun j ↦ rfl).symm
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [eTuple]
    simp_rw [hYs]
    rw [Finset.expect_sum_comm]
    -- For each `α` and `w`, the expectation vanishes if any value in `w` occurs only once,
    -- and is at most `∏ j, (X (w j)).toReal` otherwise.
    have hinner (α : Fin s → BitString m)
        (hα : α ∈ Fintype.piFinset (fun _ : Fin s ↦ NonZero)) :
        (𝔼 i : ι, ∑ w : Fin (2 * s) → BitString n,
          (∏ j : Fin (2 * s), (X (w j)).toReal) *
            ∏ r : Fin s, (walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
              walshChar (α r) (h i (w (ePair.symm (r, 1)))))) ≤
        ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * s) → BitString n ↦
            ∀ x ∈ Finset.univ.image w, 2 ≤ #{j | w j = x}),
          ∏ j : Fin (2 * s), (X (w j)).toReal := by
      rw [Finset.expect_sum_comm, Finset.sum_filter]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      rw [← Finset.mul_expect]
      by_cases hall2 : ∀ x ∈ Finset.univ.image w, 2 ≤ #{j | w j = x}
      · rw [ite_eq_left hall2]
        have he_le : (𝔼 i : ι, ∏ r : Fin s, (walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
            walshChar (α r) (h i (w (ePair.symm (r, 1)))))) ≤ 1 := by
          refine Finset.expect_le Finset.univ_nonempty fun i _ ↦ ?_
          refine (le_abs_self _).trans ?_
          rw [abs_prod]
          have hone : ∏ r : Fin s, |walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
              walshChar (α r) (h i (w (ePair.symm (r, 1))))| = 1 :=
            Finset.prod_eq_one fun r _ ↦ by rw [abs_mul, walshChar_abs, walshChar_abs, mul_one]
          exact hone.le
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) he_le
      · rw [ite_eq_right hall2]
        push Not at hall2
        obtain ⟨x₀, hx₀_img, hx₀_lt2⟩ := hall2
        obtain ⟨j₀, -, hj₀_eq⟩ := Finset.mem_image.mp hx₀_img
        have hj₀_pos : 0 < #{j | w j = x₀} :=
          Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_eq⟩⟩
        have hcard1 : #{j | w j = x₀} = 1 := by omega
        have hj₀_uniq : ∀ j : Fin (2 * s), w j = x₀ → j = j₀ := fun j hj ↦ by
          have hsub : ({j, j₀} : Finset (Fin (2 * s))) ⊆ Finset.univ.filter (fun k ↦ w k = x₀) := by
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            · rw [Finset.mem_singleton.mp hk']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_eq⟩
          have hc := Finset.card_le_card hsub
          by_contra hne
          rw [Finset.card_pair hne, hcard1] at hc
          omega
        -- Factor the product over `x ∈ Finset.univ.image w` using `walshChar_add_left`.
        have hprod_factor (i : ι) :
            (∏ r : Fin s, (walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
              walshChar (α r) (h i (w (ePair.symm (r, 1)))))) =
            ∏ x ∈ Finset.univ.image w,
              walshChar (∑ j ∈ Finset.univ.filter (fun j ↦ w j = x), α (ePair j).1) (h i x) := by
          have h1 : (∏ r : Fin s, (walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
              walshChar (α r) (h i (w (ePair.symm (r, 1)))))) =
              ∏ j : Fin (2 * s), walshChar (α (ePair j).1) (h i (w j)) := by
            have hp : (∏ r : Fin s, (walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
                walshChar (α r) (h i (w (ePair.symm (r, 1)))))) =
                ∏ p : Fin s × Fin 2, walshChar (α p.1) (h i (w (ePair.symm p))) := by
              rw [Fintype.prod_prod_type]
              refine Finset.prod_congr rfl fun r _ ↦ by rw [Fin.prod_univ_two]
            rw [hp]
            exact (Fintype.prod_equiv ePair _ _ fun j ↦ by simp).symm
          rw [h1, ← Finset.prod_fiberwise_of_maps_to (t := Finset.univ.image w) (g := w)
            (fun j _ ↦ Finset.mem_image_of_mem w (Finset.mem_univ j))]
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          have hsum_char : ∀ (F : Finset (Fin (2 * s))) (y : BitString m),
              ∏ j ∈ F, walshChar (α (ePair j).1) y = walshChar (∑ j ∈ F, α (ePair j).1) y := by
            intro F y
            induction F using Finset.induction_on with
            | empty => simp [walshChar_zero_left]
            | insert j F hj ih =>
              rw [Finset.prod_insert hj, Finset.sum_insert hj, walshChar_add_left, ih]
          rw [← hsum_char]
          refine Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
        simp_rw [hprod_factor]
        have hcard_img : #(Finset.univ.image w) ≤ 2 * s :=
          Finset.card_image_le.trans (by simp)
        rw [hh.expect_prod hcard_img]
        have hzero_x₀ : 𝔼 y : BitString m,
            walshChar (∑ j ∈ Finset.univ.filter (fun j ↦ w j = x₀), α (ePair j).1) y = 0 := by
          have hfilt : Finset.univ.filter (fun j ↦ w j = x₀) = {j₀} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨hj₀_uniq j, fun h ↦ h ▸ hj₀_eq⟩
          rw [hfilt, Finset.sum_singleton]
          have hα_ne : α (ePair j₀).1 ≠ 0 :=
            Finset.ne_of_mem_erase (Fintype.mem_piFinset.mp hα (ePair j₀).1)
          exact expect_walshChar_right hα_ne
        rw [Finset.prod_eq_zero hx₀_img hzero_x₀, mul_zero]
    -- Sum over `α` (at most `(2^m)^s` choices) and partition `w` by `v = #(image w) ∈ Icc 1 s`.
    have hW_bound : ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * s) → BitString n ↦
          ∀ x ∈ Finset.univ.image w, 2 ≤ #{j | w j = x}),
        ∏ j : Fin (2 * s), (X (w j)).toReal ≤
        ∑ v ∈ Finset.Icc 1 s,
          (2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) * (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by
      have hpart : (∑ w ∈ Finset.univ.filter (fun w : Fin (2 * s) → BitString n ↦
            ∀ x ∈ Finset.univ.image w, 2 ≤ #{j | w j = x}),
          ∏ j : Fin (2 * s), (X (w j)).toReal) =
          ∑ v ∈ Finset.Icc 1 s,
            ∑ w ∈ Finset.univ.filter (fun w : Fin (2 * s) → BitString n ↦
              #(Finset.univ.image w) = v ∧ ∀ x ∈ Finset.univ.image w, 2 ≤ #{j | w j = x}),
            ∏ j : Fin (2 * s), (X (w j)).toReal := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin (2 * s) → BitString n ↦
            #(Finset.univ.image w)) (t := Finset.Icc 1 s)]
        · refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.filter_filter]
          refine Finset.sum_congr (Finset.filter_congr fun _ _ ↦ and_comm) fun _ _ ↦ rfl
        · intro w hw
          have hall2 := (Finset.mem_filter.mp hw).2
          refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
          · exact Finset.card_pos.mpr
              ⟨w ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
          · have h2 := Finset.sum_le_sum hall2
            have htot : ∑ x ∈ Finset.univ.image w, #{j : Fin (2 * s) | w j = x} = 2 * s := by
              rw [← Finset.card_biUnion]
              · have hU : ((Finset.univ.image w).biUnion fun x ↦
                    Finset.univ.filter fun j : Fin (2 * s) ↦ w j = x) = Finset.univ := by
                  ext j; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
                    Finset.mem_filter, iff_true]
                  exact ⟨w j, ⟨j, rfl⟩, rfl⟩
                rw [hU, Finset.card_univ, Fintype.card_fin]
              · intro a _ b _ hab
                exact Finset.disjoint_filter.mpr fun j _ ha hb ↦ hab (ha.symm.trans hb)
            rw [htot, Finset.sum_const, smul_eq_mul] at h2
            omega
      rw [hpart]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      exact sum_weighted_tuples_mult_ge_two_le X hX s v (Finset.mem_Icc.mp hv).1
        (Finset.mem_Icc.mp hv).2
    have hcard_alpha : (#(Fintype.piFinset fun _ : Fin s ↦ NonZero) : ℝ) ≤ (2 : ℝ) ^ (m * s) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hnz : #NonZero ≤ 2 ^ m :=
        (Finset.card_erase_le).trans (by rw [Finset.card_univ, BitString.card])
      exact_mod_cast (Nat.pow_le_pow_left hnz s).trans_eq (pow_mul 2 m s).symm
    -- Bound each `v ∈ Icc 1 s` term by `(4 * ε ^ 2) ^ s * (1 / 8) ^ (2 * s - v)`.
    have hterm_le (v : ℕ) (hv : v ∈ Finset.Icc 1 s) :
        (2 : ℝ) ^ (m * s) * ((2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) *
          (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ))) ≤
        (4 * ε ^ 2) ^ s * ((1 : ℝ) / 8) ^ (2 * s - v) := by
      have hv_le : v ≤ s := (Finset.mem_Icc.mp hv).2
      set d := 2 * s - v
      have hsd : s ≤ d := by omega
      have hΔ : (2 : ℝ) ^ (-(k - (m : ℝ))) ≤ ε ^ 2 / (8 * (s : ℝ)) := by
        have hexp : -(k - (m : ℝ)) ≤ -(2 * Real.logb 2 ε⁻¹ +
            Real.logb 2 ((2 * s : ℕ) : ℝ) + 2) := by linarith
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
        refine h1.trans_eq ?_
        have h2s_pos : (0 : ℝ) < ((2 * s : ℕ) : ℝ) := by positivity
        rw [Real.rpow_neg two_pos.le, Real.rpow_add two_pos, Real.rpow_add two_pos,
          mul_comm (2 : ℝ), Real.rpow_mul two_pos.le,
          Real.rpow_logb two_pos (by norm_num) (inv_pos.mpr hε0),
          Real.rpow_logb two_pos (by norm_num) h2s_pos, Real.rpow_two, Real.rpow_two,
          inv_pow, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring
      have hms_le :
          (2 : ℝ) ^ (m * s) * (2 : ℝ) ^ (-k * (d : ℝ)) ≤ ((2 : ℝ) ^ (-(k - (m : ℝ)))) ^ d := by
        rw [← Real.rpow_natCast (2 : ℝ) (m * s), ← Real.rpow_add two_pos,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(k - (m : ℝ)))) d, ← Real.rpow_mul two_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hsd' : (s : ℝ) ≤ (d : ℝ) := by exact_mod_cast hsd
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast
        nlinarith
      have hε_pow : (ε ^ 2) ^ d ≤ (ε ^ 2) ^ s :=
        pow_le_pow_of_le_one (sq_nonneg ε) (by nlinarith) hsd
      have h4s : (2 : ℝ) ^ (2 * s) = (4 : ℝ) ^ s := by
        rw [pow_mul]; norm_num
      have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
      calc (2 : ℝ) ^ (m * s) * ((2 : ℝ) ^ (2 * s) * (s : ℝ) ^ d * (2 : ℝ) ^ (-k * (d : ℝ)))
          = (4 : ℝ) ^ s * (s : ℝ) ^ d * ((2 : ℝ) ^ (m * s) * (2 : ℝ) ^ (-k * (d : ℝ))) := by
              rw [h4s]; ring
        _ ≤ (4 : ℝ) ^ s * (s : ℝ) ^ d * ((2 : ℝ) ^ (-(k - (m : ℝ)))) ^ d := by gcongr
        _ ≤ (4 : ℝ) ^ s * (s : ℝ) ^ d * (ε ^ 2 / (8 * (s : ℝ))) ^ d := by
              gcongr
        _ = (4 : ℝ) ^ s * (ε ^ 2) ^ d * ((1 : ℝ) / 8) ^ d := by
              rw [div_pow, mul_pow, one_div, inv_pow]
              field_simp [hs_pos.ne']
        _ ≤ (4 : ℝ) ^ s * (ε ^ 2) ^ s * ((1 : ℝ) / 8) ^ d := by gcongr
        _ = (4 * ε ^ 2) ^ s * ((1 : ℝ) / 8) ^ d := by rw [mul_pow]
    -- Geometric series `∑_{v=1}^s (1/8)^{2s - v} ≤ (8/7) * (1/8)^s`.
    have hgeom : ∑ v ∈ Finset.Icc 1 s, ((1 : ℝ) / 8) ^ (2 * s - v) ≤
        (8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s := by
      have hbij : ∑ v ∈ Finset.Icc 1 s, ((1 : ℝ) / 8) ^ (2 * s - v) =
          ((1 : ℝ) / 8) ^ s * ∑ j ∈ Finset.range s, ((1 : ℝ) / 8) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun v ↦ s - v) (fun j ↦ s - j) ?_ ?_ ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_Icc, Finset.mem_range] at hv ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
        · intro v hv; simp only [Finset.mem_Icc] at hv; omega
        · intro j hj; simp only [Finset.mem_range] at hj; omega
        · intro v hv
          simp only [Finset.mem_Icc] at hv
          rw [← pow_add, show s + (s - v) = 2 * s - v by omega]
      rw [hbij, geom_sum_eq (by norm_num : ((1 : ℝ) / 8) ≠ 1)]
      have h1 : (((1 : ℝ) / 8) ^ s - 1) / ((1 : ℝ) / 8 - 1) ≤ 8 / 7 := by
        have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ s := by positivity
        rw [div_le_iff_of_neg (by norm_num : ((1 : ℝ) / 8 - 1) < 0)]
        linarith
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) s]
    calc ∑ α ∈ Fintype.piFinset (fun _ : Fin s ↦ NonZero),
          𝔼 i : ι, ∑ w : Fin (2 * s) → BitString n,
            (∏ j : Fin (2 * s), (X (w j)).toReal) *
              ∏ r : Fin s, (walshChar (α r) (h i (w (ePair.symm (r, 0)))) *
                walshChar (α r) (h i (w (ePair.symm (r, 1)))))
        ≤ ∑ _α ∈ Fintype.piFinset (fun _ : Fin s ↦ NonZero),
            ∑ v ∈ Finset.Icc 1 s,
              (2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) *
                (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun α hα ↦ (hinner α hα).trans hW_bound
      _ = (#(Fintype.piFinset fun _ : Fin s ↦ NonZero) : ℝ) *
            ∑ v ∈ Finset.Icc 1 s,
              (2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) *
                (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (m * s) * ∑ v ∈ Finset.Icc 1 s,
            (2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) *
              (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_alpha (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ = ∑ v ∈ Finset.Icc 1 s, (2 : ℝ) ^ (m * s) *
            ((2 : ℝ) ^ (2 * s) * (s : ℝ) ^ (2 * s - v) *
              (2 : ℝ) ^ (-k * ((2 * s - v : ℕ) : ℝ))) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ v ∈ Finset.Icc 1 s, (4 * ε ^ 2) ^ s * ((1 : ℝ) / 8) ^ (2 * s - v) :=
          Finset.sum_le_sum hterm_le
      _ = (4 * ε ^ 2) ^ s * ∑ v ∈ Finset.Icc 1 s, ((1 : ℝ) / 8) ^ (2 * s - v) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * ε ^ 2) ^ s * ((8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s) := by gcongr
  -- Markov's inequality on `(Y i) ^ s ≥ (4 * ε ^ 2) ^ s`.
  have hmarkov := Fintype.mul_dens_filter_le_expect (f := fun i : ι ↦ (Y i) ^ s)
    (fun i ↦ pow_nonneg (hY_nonneg i) s) ((4 * ε ^ 2) ^ s)
  have hsub : (Finset.univ.filter fun i : ι ↦ ε < dist (X.map (h i)) Um) ⊆
      Finset.univ.filter fun i : ι ↦ (4 * ε ^ 2) ^ s ≤ (Y i) ^ s := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    have h4 : 4 * ε ^ 2 ≤ Y i := by
      have hsq : ε ^ 2 ≤ (dist (X.map (h i)) Um) ^ 2 := by nlinarith [hε0, hlt]
      linarith [hdist_le_Y i]
    exact pow_le_pow_left₀ (by positivity) h4 s
  have hdens_le : (dens (Finset.univ.filter fun i : ι ↦ ε < dist (X.map (h i)) Um) : ℝ) ≤
      (dens (Finset.univ.filter fun i : ι ↦ (4 * ε ^ 2) ^ s ≤ (Y i) ^ s) : ℝ) := by
    exact_mod_cast dens_le_dens hsub
  have h4pos : (0 : ℝ) < (4 * ε ^ 2) ^ s := by positivity
  have hmul : (4 * ε ^ 2) ^ s *
      (dens (Finset.univ.filter fun i : ι ↦ ε < dist (X.map (h i)) Um) : ℝ) ≤
      (4 * ε ^ 2) ^ s * ((8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s) :=
    (mul_le_mul_of_nonneg_left hdens_le h4pos.le).trans (hmarkov.trans hmoment)
  exact le_of_mul_le_mul_left hmul h4pos

/-- **Finite-class extractor existence from `t`-wise independent hash families**: for any
finite class `C` of distributions over `BitString n` with min-entropy at least `k ≥ 0` and any
`t`-wise independent hash family `h : ι → BitString n → BitString m` with `2 ≤ t`,
`2 * Real.logb 2 (k + C.card) ≤ t`, `0 < ε ≤ 1`, and
`m ≤ k - 2 * Real.logb 2 ε⁻¹ - Real.logb 2 t - 2`, there exists `i : ι` such that
`dist (X.map (h i)) U_m ≤ ε` for every `X ∈ C`. -/
theorem exists_kWiseIndependent_extractor_finset {ι : Type*} [Fintype ι] {n m t : ℕ}
    {h : ι → BitString n → BitString m} (hh : IsKWiseIndependentHash t h)
    (C : Finset (PMF (BitString n))) {k ε : ℝ} (hk0 : 0 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (ht2 : 2 ≤ t) (ht : 2 * Real.logb 2 (k + C.card) ≤ (t : ℝ))
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 ε⁻¹ - Real.logb 2 (t : ℝ) - 2)
    (hC : ∀ X ∈ C, k ≤ minEntropy X) :
    ∃ i : ι, ∀ X ∈ C, dist (X.map (h i)) (PMF.uniformOfFintype (BitString m)) ≤ ε := by
  classical
  have : Nonempty ι := hh.nonempty
  set s := t / 2
  have hs1 : 1 ≤ s := by omega
  have h2s_le : 2 * s ≤ t := Nat.mul_div_le t 2
  have hh2s : IsKWiseIndependentHash (2 * s) h := hh.mono h2s_le
  have hm' : (m : ℝ) ≤ k - 2 * Real.logb 2 ε⁻¹ - Real.logb 2 ((2 * s : ℕ) : ℝ) - 2 := by
    have hlog_le : Real.logb 2 ((2 * s : ℕ) : ℝ) ≤ Real.logb 2 (t : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h2s_le)
    linarith
  -- Show `C.card * (8 / 7) * (1 / 8) ^ s < 1`.
  have hunion_lt : (C.card : ℝ) * ((8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s) < 1 := by
    rcases Nat.lt_or_ge C.card 2 with hC_small | hC_ge2
    · have hC_le1 : (C.card : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hC_small
      have hpow : ((1 : ℝ) / 8) ^ s ≤ 1 / 8 :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1).trans_eq (pow_one _)
      nlinarith
    · have hC_pos : (0 : ℝ) < (C.card : ℝ) := by positivity
      have hC_ge2' : (2 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC_ge2
      have hlog_C : 2 * Real.logb 2 (C.card : ℝ) ≤ (t : ℝ) := by
        have hle : Real.logb 2 (C.card : ℝ) ≤ Real.logb 2 (k + (C.card : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hC_pos (by linarith)
        linarith
      have h2s_ge : (t : ℝ) - 1 ≤ (2 * s : ℝ) := by
        have : t ≤ 2 * s + 1 := by omega
        have : (t : ℝ) ≤ (2 * s : ℝ) + 1 := by exact_mod_cast this
        linarith
      -- `8 ^ s = 2 ^ (3 * s)` and `2 ^ (6 * s) ≥ 2 ^ (3 * (t - 1)) ≥ C.card ^ 6 / 8`.
      have hsq : ((C.card : ℝ) * (8 / 7 : ℝ)) ^ 2 < ((8 : ℝ) ^ s) ^ 2 := by
        have h6s : (6 * (s : ℝ)) ≥ 6 * Real.logb 2 (C.card : ℝ) - 3 := by linarith
        have hpow_ge : (2 : ℝ) ^ (6 * Real.logb 2 (C.card : ℝ) - 3) ≤ (2 : ℝ) ^ (6 * (s : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h6s
        have hlhs : (2 : ℝ) ^ (6 * Real.logb 2 (C.card : ℝ) - 3) = (C.card : ℝ) ^ 6 / 8 := by
          rw [sub_eq_add_neg, Real.rpow_add two_pos, mul_comm (6 : ℝ), Real.rpow_mul two_pos.le,
            Real.rpow_logb two_pos (by norm_num) hC_pos, Real.rpow_neg two_pos.le,
            show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num, div_eq_mul_inv,
            show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hrhs : (2 : ℝ) ^ (6 * (s : ℝ)) = ((8 : ℝ) ^ s) ^ 2 := by
          rw [show (6 * (s : ℝ)) = ((6 * s : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            show 6 * s = 3 * (s * 2) by ring, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num, pow_mul]
        rw [hlhs, hrhs] at hpow_ge
        have hC4 : (16 : ℝ) ≤ (C.card : ℝ) ^ 4 := by
          have : (2 : ℝ) ^ 4 ≤ (C.card : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hC_ge2' 4
          norm_num at this; exact this
        have hC6 : (C.card : ℝ) ^ 6 = (C.card : ℝ) ^ 2 * (C.card : ℝ) ^ 4 := by ring
        nlinarith [sq_pos_of_pos hC_pos]
      have hlt : (C.card : ℝ) * (8 / 7 : ℝ) < (8 : ℝ) ^ s := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 8) s]
      rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact hlt
  -- Union bound over all `X ∈ C`.
  let BadAll : Finset ι :=
    C.biUnion fun X ↦ Finset.univ.filter fun i : ι ↦
      ε < dist (X.map (h i)) (PMF.uniformOfFintype (BitString m))
  have hBad_dens : (dens BadAll : ℝ) < 1 := by
    have h1 : (dens BadAll : ℝ) ≤ ∑ X ∈ C,
        (dens (Finset.univ.filter fun i : ι ↦
          ε < dist (X.map (h i)) (PMF.uniformOfFintype (BitString m))) : ℝ) := by
      simp_rw [nnratCast_dens, ← Finset.sum_div, ← Nat.cast_sum]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ X ∈ C, (dens (Finset.univ.filter fun i : ι ↦
          ε < dist (X.map (h i)) (PMF.uniformOfFintype (BitString m))) : ℝ) ≤
        (C.card : ℝ) * ((8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s) := by
      calc _ ≤ ∑ _X ∈ C, ((8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s) :=
            Finset.sum_le_sum fun X hX ↦
              dens_kWiseIndependent_bad_le hs1 hh2s hε0 hε1 hm' X (hC X hX)
        _ = (C.card : ℝ) * ((8 / 7 : ℝ) * ((1 : ℝ) / 8) ^ s) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    exact (h1.trans h2).trans_lt hunion_lt
  have hlt_card : #BadAll < Fintype.card ι := by
    rw [nnratCast_dens, div_lt_one (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card ι)]
      at hBad_dens
    exact_mod_cast hBad_dens
  have hex : ∃ i : ι, i ∉ BadAll := by
    by_contra hno
    push Not at hno
    have hsub : (Finset.univ : Finset ι) ⊆ BadAll := fun i _ ↦ hno i
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, fun X hX ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  exact hi (Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩)


end CslibFrontier.Probability.Extractor
