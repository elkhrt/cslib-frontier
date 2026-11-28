module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hoeffding's Inequality for Sampling Without Replacement

Proves Hoeffding's upper-tail concentration inequality for sampling without replacement from a
finite population, both for uniformly random ordered injections `Fin s ↪ U` and for uniformly
random `s`-element subsets `S ∈ Finset.powersetCard s Finset.univ`.

The proof constructs an exact codomain-symmetric coupling kernel dominating the convex
expectations of the without-replacement sample sum by those of the with-replacement sample sum,
then applies Jensen's inequality for `Real.exp` and `Cslib.Probability.HasBoundedDifferences`.

## Main results

- `CslibFrontier.Probability.hoeffding_without_replacement_ordered`: upper tail bound for a
  uniformly random injection `Fin s ↪ U`.
- `CslibFrontier.Probability.hoeffding_without_replacement_finset`: upper tail bound for a
  uniformly random `s`-element subset of a finite type.
-/

public section

namespace CslibFrontier.Probability

open Finset Fintype Cslib.Probability
open scoped BigOperators

/-- Falling-factorial splitting:
`N.descFactorial r * (N - r).descFactorial (s - r) = N.descFactorial s`. -/
private theorem descFactorial_mul_sub {N r s : ℕ} (hrs : r ≤ s) :
    N.descFactorial r * (N - r).descFactorial (s - r) = N.descFactorial s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ (N - r) d, ← Nat.add_assoc, Nat.descFactorial_succ N (r + d)]
    have hsub : N - r - d = N - (r + d) := by omega
    rw [hsub]
    calc N.descFactorial r * ((N - (r + d)) * (N - r).descFactorial d)
        = (N - (r + d)) * (N.descFactorial r * (N - r).descFactorial d) := by ring
      _ = (N - (r + d)) * N.descFactorial (r + d) := by rw [ih (Nat.le_add_right r d)]

/-- Exact count of pairs `(x : Fin s ↪ U, τ : Fin s → Fin s)` composing to a fixed
`z : Fin s → U`. -/
private theorem card_pairs_comp_eq {U : Type*} [Fintype U] [DecidableEq U] {s : ℕ}
    (z : Fin s → U) :
    (Finset.univ.filter fun p : (Fin s ↪ U) × (Fin s → Fin s) =>
      (fun i => p.1 (p.2 i)) = z).card =
      s.descFactorial (Finset.univ.image z).card *
        (Fintype.card U - (Finset.univ.image z).card).descFactorial
          (s - (Finset.univ.image z).card) := by
  classical
  let R : Finset U := Finset.univ.image z
  let Dom := {p : (Fin s ↪ U) × (Fin s → Fin s) // (fun i => p.1 (p.2 i)) = z}
  let Cod := Σ k : (R ↪ Fin s),
    ({j : Fin s // j ∉ Finset.univ.image k} ↪ {u : U // u ∉ R})
  let fwd : Dom → Cod := fun ⟨⟨x, τ⟩, hcomp⟩ =>
    have hk_ex : ∀ u : R, ∃ j : Fin s, x j = u.1 := fun u => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp u.2
      exact ⟨τ i, (congrFun hcomp i).trans hi⟩
    let kFun : R → Fin s := fun u => Classical.choose (hk_ex u)
    have hk_spec : ∀ u : R, x (kFun u) = u.1 := fun u => Classical.choose_spec (hk_ex u)
    have hk_inj : Function.Injective kFun := fun u₁ u₂ heq =>
      Subtype.ext ((hk_spec u₁).symm.trans (congrArg x heq |>.trans (hk_spec u₂)))
    let k : R ↪ Fin s := ⟨kFun, hk_inj⟩
    let yFun : {j : Fin s // j ∉ Finset.univ.image k} → {u : U // u ∉ R} := fun j =>
      ⟨x j.1, fun hxR => by
        apply j.2
        have heq : k ⟨x j.1, hxR⟩ = j.1 := x.injective (hk_spec ⟨x j.1, hxR⟩)
        exact heq ▸ Finset.mem_image_of_mem k (Finset.mem_univ _)⟩
    have hy_inj : Function.Injective yFun := fun j₁ j₂ heq =>
      Subtype.ext (x.injective (congrArg Subtype.val heq))
    ⟨k, ⟨yFun, hy_inj⟩⟩
  have hfwd_k_spec : ∀ (p : Dom) (u : R), p.1.1 ((fwd p).1 u) = u.1 := fun ⟨⟨x, τ⟩, hcomp⟩ u =>
    Classical.choose_spec (show ∃ j : Fin s, x j = u.1 from by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp u.2
      exact ⟨τ i, (congrFun hcomp i).trans hi⟩)
  let bwd : Cod → Dom := fun ⟨k, y⟩ =>
    let τ : Fin s → Fin s := fun i =>
      k ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩
    let xFun : Fin s → U := fun j =>
      if hj : j ∈ Finset.univ.image k then
        (Classical.choose (Finset.mem_image.mp hj)).1
      else (y ⟨j, hj⟩).1
    have hx_on_k : ∀ u : R, xFun (k u) = u.1 := fun u => by
      have hmem : k u ∈ Finset.univ.image k := Finset.mem_image_of_mem k (Finset.mem_univ u)
      simp only [xFun, hmem, ↓reduceDIte]
      have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
      exact congrArg Subtype.val (k.injective hspec)
    have hx_inj : Function.Injective xFun := by
      intro j₁ j₂ heq
      by_cases h1 : j₁ ∈ Finset.univ.image k <;> by_cases h2 : j₂ ∈ Finset.univ.image k
      · obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp h2
        rw [hx_on_k u₁, hx_on_k u₂] at heq
        exact congrArg k (Subtype.ext heq)
      · obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp h1
        rw [hx_on_k u₁] at heq
        simp only [xFun, h2, ↓reduceDIte] at heq
        exact False.elim ((y ⟨j₂, h2⟩).2 (heq ▸ u₁.2))
      · obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp h2
        rw [hx_on_k u₂] at heq
        simp only [xFun, h1, ↓reduceDIte] at heq
        exact False.elim ((y ⟨j₁, h1⟩).2 (heq.symm ▸ u₂.2))
      · simp only [xFun, h1, h2, ↓reduceDIte] at heq
        exact congrArg Subtype.val (y.injective (Subtype.ext heq))
    ⟨(⟨xFun, hx_inj⟩, τ), funext fun i => hx_on_k ⟨z i, _⟩⟩
  have hbwd_on_k : ∀ (q : Cod) (u : R), (bwd q).1.1 (q.1 u) = u.1 := fun ⟨k, y⟩ u => by
    change (if hj : k u ∈ Finset.univ.image k then
      (Classical.choose (Finset.mem_image.mp hj)).1 else (y ⟨k u, hj⟩).1) = u.1
    have hmem : k u ∈ Finset.univ.image k := Finset.mem_image_of_mem k (Finset.mem_univ u)
    simp only [hmem, ↓reduceDIte]
    exact congrArg Subtype.val (k.injective (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
  have hbwd_off_k : ∀ (q : Cod) (j : Fin s) (hj : j ∉ Finset.univ.image q.1),
      (bwd q).1.1 j = (q.2 ⟨j, hj⟩).1 := fun ⟨k, y⟩ j hj => by
    change (if h : j ∈ Finset.univ.image k then
      (Classical.choose (Finset.mem_image.mp h)).1 else (y ⟨j, h⟩).1) = (y ⟨j, hj⟩).1
    simp only [hj, ↓reduceDIte]
  let e : Dom ≃ Cod :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun p => by
        rcases p with ⟨⟨x, τ⟩, hcomp⟩
        apply Subtype.ext
        apply Prod.ext
        · ext j
          by_cases hj : j ∈ Finset.univ.image (fwd ⟨(x, τ), hcomp⟩).1
          · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hj
            exact (hbwd_on_k (fwd ⟨(x, τ), hcomp⟩) u).trans
              (hfwd_k_spec ⟨(x, τ), hcomp⟩ u).symm
          · rw [hbwd_off_k _ j hj]; rfl
        · funext i
          apply x.injective
          exact (hfwd_k_spec ⟨(x, τ), hcomp⟩
              ⟨z i, Finset.mem_image_of_mem z (Finset.mem_univ i)⟩).trans
            (congrFun hcomp i).symm
      right_inv := fun q => by
        rcases q with ⟨k, y⟩
        have hk_eq : (fwd (bwd ⟨k, y⟩)).1 = k := by
          refine DFunLike.ext _ _ fun u => ?_
          apply (bwd ⟨k, y⟩).1.1.injective
          exact (hfwd_k_spec (bwd ⟨k, y⟩) u).trans (hbwd_on_k ⟨k, y⟩ u).symm
        refine Sigma.ext hk_eq ?_
        have hval : ∀ (k' : R ↪ Fin s) (hk' : k' = k)
            (y' : {j : Fin s // j ∉ Finset.univ.image k'} ↪ {u : U // u ∉ R}),
            (∀ j (hj : j ∉ Finset.univ.image k') (hj0 : j ∉ Finset.univ.image k),
              (y' ⟨j, hj⟩).1 = (y ⟨j, hj0⟩).1) → y' ≍ y := by
          rintro k' rfl y' hagree
          apply heq_of_eq
          ext ⟨j, hj⟩
          exact hagree j hj hj
        exact hval _ hk_eq _ fun j hj hj0 => by
          change (bwd ⟨k, y⟩).1.1 j = (y ⟨j, hj0⟩).1
          exact hbwd_off_k ⟨k, y⟩ j hj0 }
  have hcard_dom : Fintype.card Dom =
      (Finset.univ.filter fun p : (Fin s ↪ U) × (Fin s → Fin s) =>
        (fun i => p.1 (p.2 i)) = z).card := by
    simp [Dom, Fintype.card_subtype]
  have hcard_cod : Fintype.card Cod =
      s.descFactorial R.card * (Fintype.card U - R.card).descFactorial (s - R.card) := by
    simp only [Cod, Fintype.card_sigma]
    have heach : ∀ k : R ↪ Fin s,
        Fintype.card ({j : Fin s // j ∉ Finset.univ.image k} ↪ {u : U // u ∉ R}) =
          (Fintype.card U - R.card).descFactorial (s - R.card) := fun k => by
      rw [Fintype.card_embedding_eq]
      have hc1 : Fintype.card {u : U // u ∉ R} = Fintype.card U - R.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      have hc2 : Fintype.card {j : Fin s // j ∉ Finset.univ.image k} = s - R.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe,
          Finset.card_image_of_injective _ k.injective, Finset.card_univ, Fintype.card_coe,
          Fintype.card_fin]
      rw [hc1, hc2]
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_coe]
  rw [← hcard_dom, Fintype.card_congr e, hcard_cod]

/-- **Hoeffding's inequality for sampling without replacement (ordered tuple form)**:
For a finite population `U` of size `N`, `1 ≤ s ≤ N`, a function `f : U → [a, b]` (`a < b`) with
population mean `μ = (∑ u, f u) / N`, and any `t ≥ 0`, the fraction of injections `x : Fin s ↪ U`
satisfying `∑ i, f (x i) ≥ s * μ + t` is at most `exp (-2 * t ^ 2 / (s * (b - a) ^ 2))`. -/
theorem hoeffding_without_replacement_ordered {U : Type*} [Fintype U]
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card U)
    (f : U → ℝ) {a b : ℝ} (hab : a < b) (hf : ∀ u : U, f u ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter fun x : Fin s ↪ U =>
        (s : ℝ) * ((∑ u : U, f u) / (Fintype.card U : ℝ)) + t ≤ ∑ i : Fin s, f (x i)).card : ℝ) /
      (Fintype.card (Fin s ↪ U) : ℝ) ≤
      Real.exp (-2 * t ^ 2 / ((s : ℝ) * (b - a) ^ 2)) := by
  classical
  set N : ℕ := Fintype.card U
  have hN1 : 1 ≤ N := hs1.trans hsN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hNdesc_pos : 0 < N.descFactorial s := Nat.descFactorial_pos.mpr hsN
  have hNdesc_rpos : (0 : ℝ) < (N.descFactorial s : ℝ) := Nat.cast_pos.mpr hNdesc_pos
  have hcard_inj : Fintype.card (Fin s ↪ U) = N.descFactorial s := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin]
  let μ : ℝ := (∑ u : U, f u) / (N : ℝ)
  -- Define the codomain-symmetric coupling weight `w τ`.
  let w : (Fin s → Fin s) → ℝ := fun τ =>
    let r := (Finset.univ.image τ).card
    (N.descFactorial r : ℝ) / ((N : ℝ) ^ s * (s.descFactorial r : ℝ))
  have hw_nn : ∀ τ : Fin s → Fin s, 0 ≤ w τ := fun τ => by
    dsimp only [w]; positivity
  -- Key identity: coupling `(x : Fin s ↪ U, τ)` pushes forward to the uniform law on `Fin s → U`.
  have hcoupling : ∀ F : (Fin s → U) → ℝ,
      ∑ x : Fin s ↪ U, ((N.descFactorial s : ℝ))⁻¹ *
        ∑ τ : Fin s → Fin s, w τ * F (fun i => x (τ i)) =
      ∑ z : Fin s → U, ((N : ℝ) ^ s)⁻¹ * F z := by
    intro F
    have hreidx :
        (∑ x : Fin s ↪ U, ((N.descFactorial s : ℝ))⁻¹ *
          ∑ τ : Fin s → Fin s, w τ * F (fun i => x (τ i))) =
        ∑ z : Fin s → U,
          (∑ p ∈ Finset.univ.filter (fun p : (Fin s ↪ U) × (Fin s → Fin s) =>
              (fun i => p.1 (p.2 i)) = z),
            ((N.descFactorial s : ℝ))⁻¹ * w p.2) * F z := by
      have h1 :
          (∑ x : Fin s ↪ U, ((N.descFactorial s : ℝ))⁻¹ *
            ∑ τ : Fin s → Fin s, w τ * F (fun i => x (τ i))) =
          ∑ p : (Fin s ↪ U) × (Fin s → Fin s),
            ((N.descFactorial s : ℝ))⁻¹ * w p.2 * F (fun i => p.1 (p.2 i)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring
      rw [h1]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : (Fin s ↪ U) × (Fin s → Fin s) =>
        fun i => p.1 (p.2 i)) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    rw [hreidx]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    let r := (Finset.univ.image z).card
    have hr_le_s : r ≤ s := (Finset.card_image_le).trans_eq (by simp)
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : (Fin s ↪ U) × (Fin s → Fin s) =>
          (fun i => p.1 (p.2 i)) = z),
        ((N.descFactorial s : ℝ))⁻¹ * w p.2 =
          ((N.descFactorial s : ℝ))⁻¹ *
            ((N.descFactorial r : ℝ) / ((N : ℝ) ^ s * (s.descFactorial r : ℝ))) := by
      intro p hp
      have hcomp : (fun i => p.1 (p.2 i)) = z := (Finset.mem_filter.mp hp).2
      have himg_eq : (Finset.univ.image p.2).card = r := by
        have h1 : Finset.univ.image z = (Finset.univ.image p.2).image p.1 := by
          rw [← hcomp, Finset.image_image]; rfl
        rw [show r = (Finset.univ.image z).card from rfl, h1,
          Finset.card_image_of_injective _ p.1.injective]
      simp only [w, himg_eq]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_pairs_comp_eq z]
    have hsdesc_rpos : (0 : ℝ) < (s.descFactorial r : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hr_le_s)
    have hmul_eq : (N.descFactorial r : ℝ) * ((N - r).descFactorial (s - r) : ℝ) =
        (N.descFactorial s : ℝ) := by
      exact_mod_cast descFactorial_mul_sub (N := N) hr_le_s
    rw [show Fintype.card U = N from rfl, show (Finset.univ.image z).card = r from rfl]
    push_cast
    field_simp [ne_of_gt hNdesc_rpos, ne_of_gt hN_pos, ne_of_gt hsdesc_rpos]
    nlinarith [hmul_eq]
  -- Consequence 1: `∑ τ, w τ = 1`.
  have hw_sum : ∑ τ : Fin s → Fin s, w τ = 1 := by
    have h1 := hcoupling (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_inj,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h1
    have hLHS : (N.descFactorial s : ℝ) * (((N.descFactorial s : ℝ))⁻¹ * ∑ τ, w τ) = ∑ τ, w τ := by
      field_simp [ne_of_gt hNdesc_rpos]
    have hRHS : (N : ℝ) ^ s * ((N : ℝ) ^ s)⁻¹ = 1 := by field_simp [ne_of_gt hN_pos]
    linarith
  -- Consequence 2: By `S_s`-symmetry, `∑ τ, w τ * (∑ i, f (x (τ i))) = ∑ j, f (x j)`.
  have hw_mean : ∀ x : Fin s ↪ U,
      ∑ τ : Fin s → Fin s, w τ * (∑ i : Fin s, f (x (τ i))) = ∑ j : Fin s, f (x j) := by
    intro x
    let coeff (j : Fin s) : ℝ :=
      ∑ τ : Fin s → Fin s, w τ * ((Finset.univ.filter fun i : Fin s => τ i = j).card : ℝ)
    have hcoeff_const : ∀ j₁ j₂ : Fin s, coeff j₁ = coeff j₂ := fun j₁ j₂ => by
      let σ : Equiv.Perm (Fin s) := Equiv.swap j₁ j₂
      let eτ : (Fin s → Fin s) ≃ (Fin s → Fin s) :=
        { toFun := fun τ => σ ∘ τ
          invFun := fun τ => σ.symm ∘ τ
          left_inv := fun τ => by funext i; simp
          right_inv := fun τ => by funext i; simp }
      dsimp only [coeff]
      rw [← Equiv.sum_comp eτ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hw_inv : w (σ ∘ τ) = w τ := by
        have himg : (Finset.univ.image (σ ∘ τ)).card = (Finset.univ.image τ).card := by
          rw [← Finset.image_image, Finset.card_image_of_injective _ σ.injective]
        simp only [w, himg]
      have hfilt : (Finset.univ.filter fun i : Fin s => (σ ∘ τ) i = j₁) =
          Finset.univ.filter fun i : Fin s => τ i = j₂ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, σ]
        constructor
        · intro h
          have := congrArg (Equiv.swap j₁ j₂) h
          simpa using this
        · intro h; simp [h]
      simp only [eτ, Equiv.coe_fn_mk, hw_inv, hfilt]
    have hcoeff_sum : ∑ j : Fin s, coeff j = (s : ℝ) := by
      calc ∑ j : Fin s, coeff j
          = ∑ τ : Fin s → Fin s, w τ *
              ∑ j : Fin s, ((Finset.univ.filter fun i : Fin s => τ i = j).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ τ : Fin s → Fin s, w τ * (s : ℝ) := by
            refine Finset.sum_congr rfl fun τ _ => congrArg (w τ * ·) ?_
            have hnat : ∑ j : Fin s, (Finset.univ.filter fun i : Fin s => τ i = j).card = s := by
              simpa [Fintype.card_fin] using
                Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ) (t := Finset.univ)
                  (fun _ _ => Finset.mem_univ _) |>.symm
            exact_mod_cast hnat
        _ = (s : ℝ) := by rw [← Finset.sum_mul, hw_sum, one_mul]
    have hcoeff_one : ∀ j : Fin s, coeff j = 1 := fun j => by
      have hsum_eq : ∑ j' : Fin s, coeff j' = (s : ℝ) * coeff j := by
        calc ∑ j' : Fin s, coeff j' = ∑ _j' : Fin s, coeff j :=
              Finset.sum_congr rfl fun j' _ => hcoeff_const j' j
          _ = (s : ℝ) * coeff j := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsc : (s : ℝ) * coeff j = (s : ℝ) := hsum_eq.symm.trans hcoeff_sum
      have := mul_left_cancel₀ (ne_of_gt hs_pos) (hsc.trans (mul_one (s : ℝ)).symm)
      exact this
    have hinner : ∀ τ : Fin s → Fin s,
        ∑ i : Fin s, f (x (τ i)) =
          ∑ j : Fin s, ((Finset.univ.filter fun i : Fin s => τ i = j).card : ℝ) * f (x j) := by
      intro τ
      rw [← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin s => τ i = j), f (x (τ i))
          = ∑ _i ∈ Finset.univ.filter (fun i : Fin s => τ i = j), f (x j) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    conv_lhs => arg 2; ext τ; rw [hinner τ]
    calc ∑ τ : Fin s → Fin s, w τ *
            ∑ j : Fin s, ((Finset.univ.filter fun i : Fin s => τ i = j).card : ℝ) * f (x j)
        = ∑ j : Fin s, coeff j * f (x j) := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j : Fin s, f (x j) := Finset.sum_congr rfl fun j _ => by rw [hcoeff_one j, one_mul]
  -- Step 3: MGF comparison via Jensen + `HasBoundedDifferences.sum_pi_mul_exp_le` + Markov.
  let lam : ℝ := 4 * t / ((s : ℝ) * (b - a) ^ 2)
  have hlam_nn : 0 ≤ lam := by positivity
  have hmgf_le :
      ∑ x : Fin s ↪ U, ((N.descFactorial s : ℝ))⁻¹ *
        Real.exp (lam * (∑ i : Fin s, f (x i) - (s : ℝ) * μ)) ≤
      Real.exp (lam ^ 2 * ((s : ℝ) * (b - a) ^ 2) / 8) := by
    have hjensen : ∀ x : Fin s ↪ U,
        Real.exp (lam * (∑ i : Fin s, f (x i) - (s : ℝ) * μ)) ≤
          ∑ τ : Fin s → Fin s, w τ * Real.exp (lam * (∑ i : Fin s, f (x (τ i)) - (s : ℝ) * μ)) := by
      intro x
      have harg : lam * (∑ i : Fin s, f (x i) - (s : ℝ) * μ) =
          ∑ τ : Fin s → Fin s, w τ * (lam * (∑ i : Fin s, f (x (τ i)) - (s : ℝ) * μ)) := by
        rw [← hw_mean x]
        calc lam * ((∑ τ, w τ * ∑ i, f (x (τ i))) - (s : ℝ) * μ)
            = (∑ τ, w τ * (lam * ∑ i, f (x (τ i)))) - (∑ τ, w τ) * (lam * ((s : ℝ) * μ)) := by
              rw [hw_sum, one_mul, mul_sub, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun τ _ => by ring
          _ = ∑ τ, w τ * (lam * (∑ i, f (x (τ i)) - (s : ℝ) * μ)) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun τ _ => by ring
      rw [harg]
      exact convexOn_exp.map_sum_le (fun τ _ => hw_nn τ) hw_sum (fun _ _ => Set.mem_univ _)
    have hstep1 :
        ∑ x : Fin s ↪ U, ((N.descFactorial s : ℝ))⁻¹ *
          Real.exp (lam * (∑ i : Fin s, f (x i) - (s : ℝ) * μ)) ≤
        ∑ z : Fin s → U, ((N : ℝ) ^ s)⁻¹ *
          Real.exp (lam * (∑ i : Fin s, f (z i) - (s : ℝ) * μ)) := by
      rw [← hcoupling (fun z => Real.exp (lam * (∑ i : Fin s, f (z i) - (s : ℝ) * μ)))]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hjensen x) (by positivity)
    refine hstep1.trans ?_
    have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
    let p : Fin s → PMF U := fun _ => PMF.uniformOfFintype U
    have hbd : HasBoundedDifferences (fun z : Fin s → U => ∑ i : Fin s, f (z i)) (fun _ => b - a) :=
      hasBoundedDifferences_sum fun _ u v => by
        rw [abs_sub_le_iff]
        exact ⟨by linarith [(hf u).2, (hf v).1], by linarith [(hf v).2, (hf u).1]⟩
    have hpi_apply : ∀ z : Fin s → U, (PMF.pi p z).toReal = ((N : ℝ) ^ s)⁻¹ := fun z => by
      simp only [PMF.pi_apply, p, PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow]
      rfl
    have hpi_mean :
        ∑ y : Fin s → U, (PMF.pi p y).toReal * (∑ i : Fin s, f (y i)) = (s : ℝ) * μ := by
      simp_rw [hpi_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have heach : ∀ i : Fin s, ∑ y : Fin s → U, ((N : ℝ) ^ s)⁻¹ * f (y i) = μ := fun i => by
        rw [← Finset.mul_sum]
        have hfib : ∑ y : Fin s → U, f (y i) = (N : ℝ) ^ (s - 1) * ∑ u : U, f u := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin s → U => y i)
            (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hconst : ∑ y ∈ Finset.univ.filter (fun y : Fin s → U => y i = u), f (y i) =
              ((Finset.univ.filter fun y : Fin s → U => y i = u).card : ℝ) * f u := by
            calc ∑ y ∈ Finset.univ.filter (fun y : Fin s → U => y i = u), f (y i)
                = ∑ _y ∈ Finset.univ.filter (fun y : Fin s → U => y i = u), f u :=
                  Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hconst]
          congr 1
          let eqF : {y : Fin s → U // y i = u} ≃ ({j : Fin s // j ≠ i} → U) :=
            { toFun := fun y j => y.1 j.1
              invFun := fun g =>
                ⟨fun j => if h : j = i then u else g ⟨j, h⟩, by simp⟩
              left_inv := fun y => by
                apply Subtype.ext; funext j
                by_cases h : j = i
                · subst h; simp [y.2]
                · simp [h]
              right_inv := fun g => by
                funext ⟨j, hj⟩; simp [hj] }
          have hcf : (Finset.univ.filter fun y : Fin s → U => y i = u).card = N ^ (s - 1) := by
            have h1 : Fintype.card {x : Fin s // x = i} = 1 := Fintype.card_unique
            rw [← Fintype.card_subtype, Fintype.card_congr eqF, Fintype.card_fun,
              Fintype.card_subtype_compl, h1, Fintype.card_fin]
          exact_mod_cast hcf
        rw [hfib]
        have hpow : (N : ℝ) ^ s = (N : ℝ) * (N : ℝ) ^ (s - 1) := by
          conv_lhs => rw [show s = 1 + (s - 1) by omega, pow_add, pow_one]
        dsimp only [μ]
        rw [hpow]
        field_simp [ne_of_gt hN_pos]
      simp_rw [heach]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_c : ∑ _i : Fin s, (b - a) ^ 2 = (s : ℝ) * (b - a) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hbd_mgf := hbd.sum_pi_mul_exp_le p lam
    simp_rw [hpi_apply] at hbd_mgf
    have hpi_mean' : ∑ y : Fin s → U, ((N : ℝ) ^ s)⁻¹ * (∑ i : Fin s, f (y i)) = (s : ℝ) * μ := by
      simpa only [hpi_apply] using hpi_mean
    rw [hpi_mean', hsum_c] at hbd_mgf
    exact hbd_mgf
  -- Markov inequality.
  let Bad := Finset.univ.filter fun x : Fin s ↪ U => (s : ℝ) * μ + t ≤ ∑ i : Fin s, f (x i)
  have hmarkov : (Bad.card : ℝ) / (N.descFactorial s : ℝ) * Real.exp (lam * t) ≤
      Real.exp (lam ^ 2 * ((s : ℝ) * (b - a) ^ 2) / 8) := by
    have h1 : (Bad.card : ℝ) / (N.descFactorial s : ℝ) * Real.exp (lam * t) =
        ∑ _x ∈ Bad, ((N.descFactorial s : ℝ))⁻¹ * Real.exp (lam * t) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    calc ∑ _x ∈ Bad, ((N.descFactorial s : ℝ))⁻¹ * Real.exp (lam * t)
        ≤ ∑ x ∈ Bad, ((N.descFactorial s : ℝ))⁻¹ *
            Real.exp (lam * (∑ i : Fin s, f (x i) - (s : ℝ) * μ)) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hge : t ≤ ∑ i : Fin s, f (x i) - (s : ℝ) * μ := by
            linarith [(Finset.mem_filter.mp hx).2]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hlam_nn)) (by positivity)
      _ ≤ ∑ x : Fin s ↪ U, ((N.descFactorial s : ℝ))⁻¹ *
            Real.exp (lam * (∑ i : Fin s, f (x i) - (s : ℝ) * μ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ ≤ Real.exp (lam ^ 2 * ((s : ℝ) * (b - a) ^ 2) / 8) := hmgf_le
  rw [hcard_inj]
  have hexp_eq : Real.exp (lam ^ 2 * ((s : ℝ) * (b - a) ^ 2) / 8) / Real.exp (lam * t) =
      Real.exp (-2 * t ^ 2 / ((s : ℝ) * (b - a) ^ 2)) := by
    rw [← Real.exp_sub]
    congr 1
    dsimp only [lam]
    field_simp [ne_of_gt hs_pos, ne_of_gt hba_pos]
    ring
  rw [← hexp_eq, le_div_iff₀ (Real.exp_pos _)]
  exact hmarkov

/-- **Hoeffding's inequality for sampling without replacement (unordered `s`-subset form)**:
For a finite population `U` of size `N`, `1 ≤ s ≤ N`, a function `f : U → [a, b]` (`a < b`) with
population mean `μ = (∑ u, f u) / N`, and any `t ≥ 0`, the fraction of `s`-element subsets
`S ⊆ U` satisfying `∑ u ∈ S, f u ≥ s * μ + t` is at most
`exp (-2 * t ^ 2 / (s * (b - a) ^ 2))`. -/
theorem hoeffding_without_replacement_finset {U : Type*} [Fintype U]
    {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card U)
    (f : U → ℝ) {a b : ℝ} (hab : a < b) (hf : ∀ u : U, f u ∈ Set.Icc a b)
    {t : ℝ} (ht : 0 ≤ t) :
    (((Finset.powersetCard s (Finset.univ : Finset U)).filter fun S =>
        (s : ℝ) * ((∑ u : U, f u) / (Fintype.card U : ℝ)) + t ≤ ∑ u ∈ S, f u).card : ℝ) /
      ((Finset.powersetCard s (Finset.univ : Finset U)).card : ℝ) ≤
      Real.exp (-2 * t ^ 2 / ((s : ℝ) * (b - a) ^ 2)) := by
  classical
  let μ : ℝ := (∑ u : U, f u) / (Fintype.card U : ℝ)
  let GoodSub := (Finset.powersetCard s (Finset.univ : Finset U)).filter fun S =>
    (s : ℝ) * μ + t ≤ ∑ u ∈ S, f u
  let GoodInj := Finset.univ.filter fun x : Fin s ↪ U => (s : ℝ) * μ + t ≤ ∑ i : Fin s, f (x i)
  -- Every `S ∈ powersetCard s univ` has exactly `s!` injections `x : Fin s ↪ U` with `im x = S`.
  have hfib_card : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset U),
      (Finset.univ.filter fun x : Fin s ↪ U => Finset.univ.image x = S).card = s.factorial := by
    intro S hS
    have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
    let eS : {x : Fin s ↪ U // Finset.univ.image x = S} ≃ (Fin s ≃ S) :=
      { toFun := fun ⟨x, hx⟩ =>
          let toF : Fin s → S := fun i => ⟨x i, hx ▸ Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
          have hinj : Function.Injective toF := fun i₁ i₂ h => x.injective (congrArg Subtype.val h)
          Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
            ⟨hinj, by simp [hScard]⟩)
        invFun := fun eqv =>
          ⟨⟨fun i => (eqv i).1, fun i₁ i₂ h => eqv.injective (Subtype.ext h)⟩, by
            ext u
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (eqv i).2
            · intro hu
              exact ⟨eqv.symm ⟨u, hu⟩, congrArg Subtype.val (eqv.apply_symm_apply ⟨u, hu⟩)⟩⟩
        left_inv := fun ⟨x, hx⟩ => by apply Subtype.ext; ext i; rfl
        right_inv := fun eqv => by ext i; rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr eS]
    let e0 : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    have heq : (Fin s ≃ S) ≃ Equiv.Perm (Fin s) :=
      { toFun := fun e => e.trans e0.symm
        invFun := fun σ => σ.trans e0
        left_inv := fun e => by ext i; simp
        right_inv := fun σ => by ext i; simp }
    rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]
  have hnum : GoodInj.card = GoodSub.card * s.factorial := by
    have hmaps : ∀ x ∈ GoodInj, Finset.univ.image (⇑x) ∈ GoodSub := fun x hx => by
      have himg_card : (Finset.univ.image (⇑x)).card = s := by
        rw [Finset.card_image_of_injective _ x.injective, Finset.card_univ, Fintype.card_fin]
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, himg_card⟩, ?_⟩
      have hsum : ∑ u ∈ Finset.univ.image (⇑x), f u = ∑ i : Fin s, f (x i) :=
        Finset.sum_image fun _ _ _ _ h => x.injective h
      rw [hsum]
      exact (Finset.mem_filter.mp hx).2
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : Fin s ↪ U => Finset.univ.image (⇑x)) hmaps]
    calc ∑ S ∈ GoodSub, (GoodInj.filter fun x : Fin s ↪ U => Finset.univ.image (⇑x) = S).card
        = ∑ S ∈ GoodSub,
            (Finset.univ.filter fun x : Fin s ↪ U => Finset.univ.image (⇑x) = S).card := by
          refine Finset.sum_congr rfl fun S hS => congrArg Finset.card ?_
          ext x
          simp only [GoodInj, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨And.right, fun himg => ⟨?_, himg⟩⟩
          have hsum : ∑ i : Fin s, f (x i) = ∑ u ∈ S, f u := by
            rw [← himg]; exact (Finset.sum_image fun _ _ _ _ h => x.injective h).symm
          rw [hsum]; exact (Finset.mem_filter.mp hS).2
      _ = ∑ _S ∈ GoodSub, s.factorial :=
          Finset.sum_congr rfl fun S hS => hfib_card S (Finset.mem_filter.mp hS).1
      _ = GoodSub.card * s.factorial := by rw [Finset.sum_const, smul_eq_mul]
  have hden : Fintype.card (Fin s ↪ U) =
      (Finset.powersetCard s (Finset.univ : Finset U)).card * s.factorial := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Finset.card_powersetCard, Finset.card_univ,
      Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by positivity
  have hratio : (GoodSub.card : ℝ) / ((Finset.powersetCard s (Finset.univ : Finset U)).card : ℝ) =
      (GoodInj.card : ℝ) / (Fintype.card (Fin s ↪ U) : ℝ) := by
    rw [hnum, hden, Nat.cast_mul, Nat.cast_mul]
    exact (mul_div_mul_right _ _ (ne_of_gt hfac_pos)).symm
  rw [hratio]
  exact hoeffding_without_replacement_ordered hs1 hsN f hab hf ht

end CslibFrontier.Probability
