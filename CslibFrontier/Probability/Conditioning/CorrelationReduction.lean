module

public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Inequalities and Global Correlation Reduction

This module builds on `Cslib.Probability.PMF` to establish finite-alphabet information-theoretic
bounds and the Raghavendra–Tan global correlation reduction theorem for marginal-consistent local
distributions:

* Pinsker's inequality bounding total variation distance to the product of marginals by the square
  root of mutual information, together with the induced indicator-covariance bound.
* The data processing inequality `I(f(X); g(Y)) ≤ I(X; Y)` and additivity of mutual information
  across independent joint laws.
* Marginal-consistent local distribution families (`ConsistentLocalDist`) over subsets of size at
  most `d`, conditional entropy, conditional mutual information, and the telescoping entropy-drop
  argument showing that conditioning on `t < r` random coordinates reduces average pairwise mutual
  information to at most `log₂ |Ω| / r`.

## Main definitions

* `CslibFrontier.Probability.Conditioning.ConsistentLocalDist`: a marginal-consistent family of
  finite `PMF`s on subsets of size at most `d`.
* `CslibFrontier.Probability.Conditioning.localCondMutualInfo`: conditional mutual information
  `I(Y_i; Y_j | Y_S)` under a `ConsistentLocalDist`.
* `CslibFrontier.Probability.Conditioning.localCondEntropy`: conditional entropy `H(Y_i | Y_S)`
  under a `ConsistentLocalDist`.

## Main results

* `CslibFrontier.Probability.Conditioning.tv_dist_le_sqrt_mutualInfo`: Pinsker's inequality for
  mutual information.
* `CslibFrontier.Probability.Conditioning.mutualInfo_map_prod_le`: data processing inequality.
* `CslibFrontier.Probability.Conditioning.abs_sum_event_sub_le_dist`,
  `CslibFrontier.Probability.Conditioning.cov_indicator_le_sqrt_mutualInfo`: event-gap and
  indicator-covariance bounds.
* `CslibFrontier.Probability.Conditioning.mutualInfo_indep_prod_eq_add`: additivity of mutual
  information on independent pairs.
* `CslibFrontier.Probability.Conditioning.raghavendra_tan_correlation_reduction`: global
  correlation reduction via random coordinate conditioning.
-/

public section

namespace CslibFrontier.Probability.Conditioning

open Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Mutual Information Bounds -/

section InfoTheory

variable {α β γ δ : Type*}

private lemma mutualInfo_eq_entropy_add_sub [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
  have h := mutualInfo_map joint Prod.fst Prod.snd
  rwa [show (fun ω : α × β ↦ (ω.1, ω.2)) = id by rfl, PMF.map_id] at h

/-- Pinsker's inequality for mutual information:
`TV(joint, marginal₁ × marginal₂) ≤ √((ln 2 / 2) * I(X; Y))`. -/
theorem tv_dist_le_sqrt_mutualInfo [Fintype α] [Fintype β] (joint : PMF (α × β)) :
    dist joint ((joint.map Prod.fst).bind fun a ↦ (joint.map Prod.snd).map (a, ·)) ≤
      Real.sqrt (Real.log 2 / 2 * mutualInfo joint) := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have hmi := entropy_map_fst_add_entropy_map_snd_sub_entropy joint
  rw [← mutualInfo_eq_entropy_add_sub] at hmi
  have hkl : (InformationTheory.klDiv joint.toMeasure
      (((joint.map Prod.fst).bind fun a ↦ (joint.map Prod.snd).map (a, ·)).toMeasure)).toReal =
      Real.log 2 * mutualInfo joint := by
    rw [Cslib.Probability.PMF.toMeasure_bind_pair, hmi]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
  have hp := dist_le_sqrt_toReal_klDiv_div_two (support_subset_bind_map_prodMk joint)
  rw [hkl] at hp
  simpa [mul_div_assoc, div_mul_eq_mul_div] using hp

/-- Data processing inequality: applying deterministic functions `f, g` to the components
cannot increase mutual information: `I(f(X); g(Y)) ≤ I(X; Y)`. -/
theorem mutualInfo_map_prod_le [Finite α] [Finite β] [Finite γ] [Finite δ]
    (joint : PMF (α × β)) (f : α → γ) (g : β → δ) :
    mutualInfo (joint.map (Prod.map f g)) ≤ mutualInfo joint := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤
  let _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace δ := ⊤
  let _ : MeasurableSingletonClass δ := ⟨fun _ ↦ trivial⟩
  let prodLaw := (joint.map Prod.fst).bind fun a ↦ (joint.map Prod.snd).map (a, ·)
  let prodMap := ((joint.map (Prod.map f g)).map Prod.fst).bind fun c ↦
    ((joint.map (Prod.map f g)).map Prod.snd).map (c, ·)
  have hmap_prod : prodLaw.map (Prod.map f g) = prodMap := by
    simp only [prodLaw, prodMap, PMF.map_bind, PMF.map_comp, PMF.bind_map]
    congr 1; funext x
    simp only [Function.comp_apply, PMF.map_comp]
    rfl
  have hle := klDiv_toMeasure_map_le joint prodLaw (Prod.map f g)
  rw [hmap_prod] at hle
  have hne : InformationTheory.klDiv joint.toMeasure prodLaw.toMeasure ≠ ⊤ :=
    klDiv_toMeasure_ne_top_iff.2 (support_subset_bind_map_prodMk joint)
  have htoReal := ENNReal.toReal_mono hne hle
  have h1 := entropy_map_fst_add_entropy_map_snd_sub_entropy (joint.map (Prod.map f g))
  have h2 := entropy_map_fst_add_entropy_map_snd_sub_entropy joint
  rw [← mutualInfo_eq_entropy_add_sub, ← Cslib.Probability.PMF.toMeasure_bind_pair] at h1 h2
  rw [h1, h2]
  exact div_le_div_of_nonneg_right htoReal (Real.log_pos (by norm_num)).le

/-- Event probability gap is bounded by total variation distance `dist p q`. -/
theorem abs_sum_event_sub_le_dist [Fintype α] (p q : PMF α) (S : Finset α) :
    |(∑ a ∈ S, (p a).toReal) - (∑ a ∈ S, (q a).toReal)| ≤ dist p q := by
  classical
  have hsum_all : ∑ a : α, ((p a).toReal - (q a).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
  have hsplit : (∑ a ∈ S, ((p a).toReal - (q a).toReal)) +
      (∑ a ∈ Finset.univ \ S, ((p a).toReal - (q a).toReal)) = 0 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    exact hsum_all
  have hcompl : |∑ a ∈ S, ((p a).toReal - (q a).toReal)| =
      |∑ a ∈ Finset.univ \ S, ((p a).toReal - (q a).toReal)| := by
    have : ∑ a ∈ Finset.univ \ S, ((p a).toReal - (q a).toReal) =
        -(∑ a ∈ S, ((p a).toReal - (q a).toReal)) := by linarith
    rw [this, abs_neg]
  have hle1 : |∑ a ∈ S, ((p a).toReal - (q a).toReal)| ≤
      ∑ a ∈ S, |(p a).toReal - (q a).toReal| := Finset.abs_sum_le_sum_abs _ _
  have hle2 : |∑ a ∈ Finset.univ \ S, ((p a).toReal - (q a).toReal)| ≤
      ∑ a ∈ Finset.univ \ S, |(p a).toReal - (q a).toReal| := Finset.abs_sum_le_sum_abs _ _
  have htot : (∑ a ∈ S, |(p a).toReal - (q a).toReal|) +
      (∑ a ∈ Finset.univ \ S, |(p a).toReal - (q a).toReal|) = 2 * dist p q := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ _), dist_eq]
    ring
  rw [← Finset.sum_sub_distrib]
  linarith

/-- Covariance of two indicator events under `joint : PMF (α × β)` is bounded by
`√((ln 2 / 2) * I(A; B))`. -/
theorem cov_indicator_le_sqrt_mutualInfo [Finite α] [Finite β]
    (joint : PMF (α × β)) (A : Finset α) (B : Finset β) :
    |(∑ x ∈ A ×ˢ B, (joint x).toReal) -
      (∑ a ∈ A, (joint.map Prod.fst a).toReal) * (∑ b ∈ B, (joint.map Prod.snd b).toReal)| ≤
      Real.sqrt (Real.log 2 / 2 * mutualInfo joint) := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let prodLaw := (joint.map Prod.fst).bind fun a ↦ (joint.map Prod.snd).map (a, ·)
  have hprod_sum : ∑ x ∈ A ×ˢ B, (prodLaw x).toReal =
      (∑ a ∈ A, (joint.map Prod.fst a).toReal) * (∑ b ∈ B, (joint.map Prod.snd b).toReal) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show prodLaw (a, b) = joint.map Prod.fst a * joint.map Prod.snd b from
      bind_map_prodMk_apply _ _ (a, b), ENNReal.toReal_mul]
  rw [← hprod_sum]
  exact (abs_sum_event_sub_le_dist joint prodLaw (A ×ˢ B)).trans (tv_dist_le_sqrt_mutualInfo joint)

/-- Mutual information is additive across two independent joint laws:
`I((A₁, A₂); (B₁, B₂)) = I(A₁; B₁) + I(A₂; B₂)`. -/
theorem mutualInfo_indep_prod_eq_add {α₁ β₁ α₂ β₂ : Type*}
    [Finite α₁] [Finite β₁] [Finite α₂] [Finite β₂]
    (p₁ : PMF (α₁ × β₁)) (p₂ : PMF (α₂ × β₂)) :
    mutualInfo (p₁.bind fun x ↦ p₂.map fun y ↦ ((x.1, y.1), (x.2, y.2))) =
      mutualInfo p₁ + mutualInfo p₂ := by
  let prod12 : PMF ((α₁ × β₁) × (α₂ × β₂)) := p₁.bind fun x ↦ p₂.map (x, ·)
  let e : (α₁ × β₁) × (α₂ × β₂) ≃ (α₁ × α₂) × (β₁ × β₂) :=
    { toFun := fun t ↦ ((t.1.1, t.2.1), (t.1.2, t.2.2))
      invFun := fun t ↦ ((t.1.1, t.2.1), (t.1.2, t.2.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlaw : (p₁.bind fun x ↦ p₂.map fun y ↦ ((x.1, y.1), (x.2, y.2))) = prod12.map e := by
    simp only [prod12, PMF.map_bind, PMF.map_comp]; rfl
  have hfst : (prod12.map e).map Prod.fst =
      (p₁.map Prod.fst).bind fun a₁ ↦ (p₂.map Prod.fst).map (a₁, ·) := by
    simp only [prod12, PMF.map_comp, PMF.map_bind, PMF.bind_map]; rfl
  have hsnd : (prod12.map e).map Prod.snd =
      (p₁.map Prod.snd).bind fun b₁ ↦ (p₂.map Prod.snd).map (b₁, ·) := by
    simp only [prod12, PMF.map_comp, PMF.map_bind, PMF.bind_map]; rfl
  rw [hlaw, mutualInfo_eq_entropy_add_sub, mutualInfo_eq_entropy_add_sub,
    mutualInfo_eq_entropy_add_sub, hfst, hsnd, entropy_prod, entropy_prod,
    entropy_map_of_injective prod12 e.injective, entropy_prod]
  ring

end InfoTheory

/-! ### Consistent Local Distributions and Global Correlation Reduction -/

section RaghavendraTan

/-- A marginal-consistent collection of finite local probability distributions over subsets of size
at most `d`. -/
structure ConsistentLocalDist (ι Ω : Type*) [DecidableEq ι] [Fintype Ω] (d : ℕ) where
  /-- Local distribution on assignments `S → Ω` for every subset `S` with `|S| ≤ d`. -/
  law : ∀ S : Finset ι, S.card ≤ d → PMF (S → Ω)
  /-- Marginal consistency: restricting `law T` to `S ⊆ T` recovers `law S`. -/
  consistent : ∀ {S T : Finset ι} (hST : S ⊆ T) (hT : T.card ≤ d),
    (law T hT).map (fun (y : T → Ω) (u : S) ↦ y ⟨u.1, hST u.2⟩) =
      law S ((Finset.card_le_card hST).trans hT)


/-- Conditional mutual information `I(Y_i; Y_j | Y_S)` evaluated under a `ConsistentLocalDist`. -/
@[expose] noncomputable def localCondMutualInfo {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] {d : ℕ}
    (L : ConsistentLocalDist ι Ω d) (S : Finset ι) (i j : ι)
    (hS : (S ∪ {i, j}).card ≤ d) : ℝ :=
  condMutualInfo ((L.law (S ∪ {i, j}) hS).map fun y ↦
    (fun u : S ↦ y ⟨u.1, Finset.mem_union_left _ u.2⟩,
     y ⟨i, Finset.mem_union_right _ (by simp)⟩,
     y ⟨j, Finset.mem_union_right _ (by simp)⟩))

/-- Conditional entropy `H(Y_i | Y_S) = H(Y_S, Y_i) - H(Y_S)` under a `ConsistentLocalDist`. -/
noncomputable def localCondEntropy {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] {d : ℕ}
    (L : ConsistentLocalDist ι Ω d) (S : Finset ι) (i : ι)
    (hS : (insert i S).card ≤ d) : ℝ :=
  entropy ((L.law (insert i S) hS).map fun y ↦
    (fun u : S ↦ y ⟨u.1, Finset.mem_insert_of_mem u.2⟩, y ⟨i, Finset.mem_insert_self i S⟩)) -
    entropy (L.law S ((Finset.card_le_card (Finset.subset_insert i S)).trans hS))

/-- Cardinality bound `|S ∪ {i, j}| ≤ |S| + 2`. -/
theorem card_union_pair_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (i j : ι) :
    (S ∪ {i, j}).card ≤ S.card + 2 := by
  calc (S ∪ {i, j}).card
      ≤ S.card + ({i, j} : Finset ι).card := Finset.card_union_le S {i, j}
    _ ≤ S.card + 2 := Nat.add_le_add_left (Finset.card_le_two) _

private lemma localCondEntropy_nonneg {ι Ω : Type*} [DecidableEq ι] [Fintype Ω] {d : ℕ}
    (L : ConsistentLocalDist ι Ω d) (S : Finset ι) (i : ι) (hS : (insert i S).card ≤ d) :
    0 ≤ localCondEntropy L S i hS := by
  unfold localCondEntropy
  have hfst : ((L.law (insert i S) hS).map fun y ↦
      (fun u : S ↦ y ⟨u.1, Finset.mem_insert_of_mem u.2⟩, y ⟨i, Finset.mem_insert_self i S⟩)).map
      Prod.fst = L.law S ((Finset.card_le_card (Finset.subset_insert i S)).trans hS) := by
    rw [PMF.map_comp]
    exact L.consistent (Finset.subset_insert i S) hS
  have hle := entropy_map_le ((L.law (insert i S) hS).map fun y ↦
    (fun u : S ↦ y ⟨u.1, Finset.mem_insert_of_mem u.2⟩, y ⟨i, Finset.mem_insert_self i S⟩)) Prod.fst
  rw [hfst] at hle
  linarith

private lemma localCondEntropy_sub_eq_condMutualInfo {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]
    {d : ℕ} (L : ConsistentLocalDist ι Ω d) (S : Finset ι) (i j : ι)
    (hS : (S ∪ {i, j}).card ≤ d) :
    have h1 : (insert i S).card ≤ d :=
      (Finset.card_le_card (Finset.insert_subset (Finset.mem_union_right _ (by simp))
        Finset.subset_union_left)).trans hS
    have h2 : (insert i (insert j S)).card ≤ d :=
      (Finset.card_le_card (Finset.insert_subset (Finset.mem_union_right _ (by simp))
        (Finset.insert_subset (Finset.mem_union_right _ (by simp))
          Finset.subset_union_left))).trans hS
    localCondEntropy L S i h1 - localCondEntropy L (insert j S) i h2 =
      localCondMutualInfo L S i j hS := by
  intro h1 h2
  let T := S ∪ {i, j}
  have hST : S ⊆ T := Finset.subset_union_left
  have hiT : i ∈ T := Finset.mem_union_right _ (by simp)
  have hjT : j ∈ T := Finset.mem_union_right _ (by simp)
  have hiS_T : insert i S ⊆ T := Finset.insert_subset hiT hST
  have hjS_T : insert j S ⊆ T := Finset.insert_subset hjT hST
  have hijS_T : insert i (insert j S) ⊆ T := Finset.insert_subset hiT hjS_T
  let ν := L.law T hS
  -- Express every entropy as an entropy of a map of `ν` via marginal consistency.
  have hE_S : entropy (L.law S ((Finset.card_le_card (Finset.subset_insert i S)).trans h1)) =
      entropy (ν.map fun y (u : S) ↦ y ⟨u.1, hST u.2⟩) := by
    rw [L.consistent hST hS]
  have hE_Si : entropy ((L.law (insert i S) h1).map fun y ↦
        (fun u : S ↦ y ⟨u.1, Finset.mem_insert_of_mem u.2⟩, y ⟨i, Finset.mem_insert_self i S⟩)) =
      entropy (ν.map fun y ↦ (fun u : S ↦ y ⟨u.1, hST u.2⟩, y ⟨i, hiT⟩)) := by
    rw [← L.consistent hiS_T hS, PMF.map_comp]; rfl
  have hE_Sj : entropy (L.law (insert j S)
        ((Finset.card_le_card (Finset.subset_insert i (insert j S))).trans h2)) =
      entropy (ν.map fun y ↦ (fun u : S ↦ y ⟨u.1, hST u.2⟩, y ⟨j, hjT⟩)) := by
    rw [← L.consistent hjS_T hS]
    -- `y |_{insert j S}` and `(y |_S, y j)` are injective re-encodings of each other on support!
    let e : (↥(insert j S) → Ω) → (S → Ω) × Ω :=
      fun z ↦ (fun u : S ↦ z ⟨u.1, Finset.mem_insert_of_mem u.2⟩, z ⟨j, Finset.mem_insert_self j S⟩)
    have he : Function.Injective e := by
      intro z₁ z₂ h
      have h1' := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      ext ⟨u, hu⟩
      rcases Finset.mem_insert.1 hu with rfl | huS
      · exact h2'
      · exact congrFun h1' ⟨u, huS⟩
    symm
    exact entropy_map_eq_of_comp ν
      (F := fun y (u : ↥(insert j S)) ↦ y ⟨u.1, hjS_T u.2⟩) (e := e) he fun _ _ ↦ rfl
  have hE_Sji : entropy ((L.law (insert i (insert j S)) h2).map fun y ↦
        (fun u : ↥(insert j S) ↦ y ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
          y ⟨i, Finset.mem_insert_self i _⟩)) =
      entropy (ν.map fun y ↦ (fun u : S ↦ y ⟨u.1, hST u.2⟩, y ⟨i, hiT⟩, y ⟨j, hjT⟩)) := by
    rw [← L.consistent hijS_T hS, PMF.map_comp]
    let e : ((↥(insert j S) → Ω) × Ω) → ((S → Ω) × Ω × Ω) :=
      fun p ↦ (fun u : S ↦ p.1 ⟨u.1, Finset.mem_insert_of_mem u.2⟩, p.2,
        p.1 ⟨j, Finset.mem_insert_self j S⟩)
    have he : Function.Injective e := by
      intro ⟨z₁, a₁⟩ ⟨z₂, a₂⟩ h
      simp only [e, Prod.mk.injEq] at h
      refine Prod.ext ?_ h.2.1
      ext ⟨u, hu⟩
      rcases Finset.mem_insert.1 hu with rfl | huS
      · exact h.2.2
      · exact congrFun h.1 ⟨u, huS⟩
    symm
    exact entropy_map_eq_of_comp ν (e := e) he fun _ _ ↦ rfl
  rw [localCondEntropy, localCondEntropy, localCondMutualInfo, condMutualInfo_map,
    hE_S, hE_Si, hE_Sj, hE_Sji]
  ring

/-- Global correlation reduction (Raghavendra–Tan): for any consistent family `L` of local
distributions over a finite nonempty index set `ι` with alphabet `Ω` of order `r + 1`
(`r ≥ 1`), there exists `t < r` such that the average conditional mutual information after
conditioning on `t` random coordinates is at most `log₂ |Ω| / r`. -/
theorem raghavendra_tan_correlation_reduction {ι Ω : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] [Fintype Ω] {r : ℕ} (hr : 1 ≤ r)
    (L : ConsistentLocalDist ι Ω (r + 1)) :
    ∃ t : Fin r,
      (Fintype.card ι : ℝ)⁻¹ ^ (t : ℕ) *
        ∑ a : Fin t → ι,
          (Fintype.card ι : ℝ)⁻¹ ^ 2 *
            ∑ i : ι, ∑ j : ι,
              localCondMutualInfo L (Finset.univ.image a) i j
                ((card_union_pair_le _ i j).trans (by
                  have hcard : (Finset.univ.image a).card ≤ t :=
                    (Finset.card_image_le).trans (by simp)
                  omega)) ≤
        Real.logb 2 (Fintype.card Ω) / r := by
  have hM_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  -- Average conditional entropy `H_k = E_{a : Fin k → ι} E_{i : ι}[H(Y_i | Y_{image a})]`.
  let H : ∀ k : ℕ, k ≤ r → ℝ := fun k hk ↦
    (Fintype.card ι : ℝ)⁻¹ ^ k *
      ∑ a : Fin k → ι,
        (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι,
            localCondEntropy L (Finset.univ.image a) i (by
              have h1 : (insert i (Finset.univ.image a)).card ≤ (Finset.univ.image a).card + 1 :=
                Finset.card_insert_le _ _
              have h2 : (Finset.univ.image a).card ≤ k := Finset.card_image_le.trans (by simp)
              omega)
  -- Telescoping step `H k - H (k + 1) = avg condMutualInfo at level k`.
  have hstep : ∀ k (hk : k < r),
      H k hk.le - H (k + 1) hk =
        (Fintype.card ι : ℝ)⁻¹ ^ k *
          ∑ a : Fin k → ι,
            (Fintype.card ι : ℝ)⁻¹ ^ 2 *
              ∑ i : ι, ∑ j : ι,
                localCondMutualInfo L (Finset.univ.image a) i j
                  ((card_union_pair_le _ i j).trans (by
                    have hcard : (Finset.univ.image a).card ≤ k :=
                      Finset.card_image_le.trans (by simp)
                    omega)) := by
    intro k hk
    -- Rewrite `H (k + 1)` by splitting `a' : Fin (k + 1) → ι` into `(Fin.init a', a' last)`.
    let splitEquiv : (Fin (k + 1) → ι) ≃ (Fin k → ι) × ι :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last k))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨a, j⟩ ↦ by simp }
    have himg_snoc : ∀ (a : Fin k → ι) (j : ι),
        Finset.univ.image (Fin.snoc a j) = insert j (Finset.univ.image a) := by
      intro a j
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨m, rfl⟩
        refine Fin.lastCases ?_ (fun m' ↦ Or.inr ⟨m', by simp⟩) m
        exact Or.inl (by simp)
      · rintro (rfl | ⟨m', rfl⟩)
        · exact ⟨Fin.last k, by simp⟩
        · exact ⟨m'.castSucc, by simp⟩
    have hH_succ : H (k + 1) hk =
        (Fintype.card ι : ℝ)⁻¹ ^ k *
          ∑ a : Fin k → ι,
            (Fintype.card ι : ℝ)⁻¹ ^ 2 *
              ∑ i : ι, ∑ j : ι,
                localCondEntropy L (insert j (Finset.univ.image a)) i (by
                  have h1 : (insert i (insert j (Finset.univ.image a))).card ≤
                      (Finset.univ.image a).card + 2 :=
                    (Finset.card_insert_le _ _).trans
                      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
                  have h2 : (Finset.univ.image a).card ≤ k := Finset.card_image_le.trans (by simp)
                  omega) := by
      dsimp only [H]
      rw [Fintype.sum_equiv splitEquiv _
        (fun p : (Fin k → ι) × ι ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          localCondEntropy L (insert p.2 (Finset.univ.image p.1)) i (by
            have h1 : (insert i (insert p.2 (Finset.univ.image p.1))).card ≤
                (Finset.univ.image p.1).card + 2 :=
              (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            have h2 : (Finset.univ.image p.1).card ≤ k := Finset.card_image_le.trans (by simp)
            omega))]
      · rw [Fintype.sum_prod_type, pow_succ, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, ← sq, Finset.sum_comm]
      · intro f
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hEq : Finset.univ.image f =
            insert (f (Fin.last k)) (Finset.univ.image (Fin.init f)) := by
          rw [← himg_snoc (Fin.init f) (f (Fin.last k)), Fin.snoc_init_self]
        simp only [splitEquiv, Equiv.coe_fn_mk]
        congr 1
    have hH_k : H k hk.le =
        (Fintype.card ι : ℝ)⁻¹ ^ k *
          ∑ a : Fin k → ι,
            (Fintype.card ι : ℝ)⁻¹ ^ 2 *
              ∑ i : ι, ∑ _j : ι,
                localCondEntropy L (Finset.univ.image a) i (by
                  have h1 : (insert i (Finset.univ.image a)).card ≤
                      (Finset.univ.image a).card + 1 :=
                    Finset.card_insert_le _ _
                  have h2 : (Finset.univ.image a).card ≤ k := Finset.card_image_le.trans (by simp)
                  omega) := by
      dsimp only [H]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hM_pos.ne']
    rw [hH_k, hH_succ, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact localCondEntropy_sub_eq_condMutualInfo L (Finset.univ.image a) i j _
  -- Sum the telescoping differences over `k ∈ range r`.
  have hsum_tele : ∑ t : Fin r,
      (Fintype.card ι : ℝ)⁻¹ ^ (t : ℕ) *
        ∑ a : Fin t → ι,
          (Fintype.card ι : ℝ)⁻¹ ^ 2 *
            ∑ i : ι, ∑ j : ι,
              localCondMutualInfo L (Finset.univ.image a) i j
                ((card_union_pair_le _ i j).trans (by
                  have hcard : (Finset.univ.image a).card ≤ t :=
                    Finset.card_image_le.trans (by simp)
                  omega)) =
      H 0 (Nat.zero_le r) - H r le_rfl := by
    have htele : ∀ n (hn : n ≤ r),
        ∑ t : Fin n, (H t (lt_of_lt_of_le t.2 hn).le - H (t + 1) (lt_of_lt_of_le t.2 hn)) =
          H 0 (Nat.zero_le r) - H n hn := by
      intro n hn
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hn)]
        ring
    calc ∑ t : Fin r, _
        = ∑ t : Fin r, (H t t.2.le - H (t + 1) t.2) :=
          Finset.sum_congr rfl fun t _ ↦ (hstep t t.2).symm
      _ = H 0 (Nat.zero_le r) - H r le_rfl := htele r le_rfl
  -- Bound `H 0 ≤ log₂ |Ω|` and `0 ≤ H r`.
  have hH0 : H 0 (Nat.zero_le r) ≤ Real.logb 2 (Fintype.card Ω) := by
    dsimp only [H]
    rw [pow_zero, one_mul]
    have hcard0 : (Finset.univ : Finset (Fin 0 → ι)).card = 1 := by simp
    have hterm : ∀ (a : Fin 0 → ι) (i : ι),
        localCondEntropy L (Finset.univ.image a) i (by simp) ≤
          Real.logb 2 (Fintype.card Ω) := by
      intro a i
      have himg : Finset.univ.image a = ∅ := by simp
      unfold localCondEntropy
      have h0 : 0 ≤ entropy (L.law (Finset.univ.image a) (by simp)) := entropy_nonneg _
      have hins : (insert i (Finset.univ.image a)).card ≤ r + 1 := by simp
      have htop : entropy ((L.law (insert i (Finset.univ.image a)) hins).map fun y ↦
          (fun u : Finset.univ.image a ↦ y ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
            y ⟨i, Finset.mem_insert_self i _⟩)) ≤ Real.logb 2 (Fintype.card Ω) := by
        let emptyFn : (Finset.univ.image a) → Ω := fun u ↦ False.elim (by simpa [himg] using u.2)
        have hinj : Function.Injective (fun x : Ω ↦ (emptyFn, x)) :=
          fun _ _ h ↦ congrArg Prod.snd h
        have hcomp : entropy ((L.law (insert i (Finset.univ.image a)) hins).map fun y ↦
            (fun u : Finset.univ.image a ↦ y ⟨u.1, Finset.mem_insert_of_mem u.2⟩,
              y ⟨i, Finset.mem_insert_self i _⟩)) =
            entropy ((L.law (insert i (Finset.univ.image a)) hins).map
              fun y ↦ y ⟨i, Finset.mem_insert_self i _⟩) := by
          refine entropy_map_eq_of_comp _ (e := fun x : Ω ↦ (emptyFn, x)) hinj fun y _ ↦ ?_
          apply Prod.ext
          · ext u; exact False.elim (by simpa [himg] using u.2)
          · rfl
        rw [hcomp]
        have hle := entropy_le_logb_card_of_support_subset
          ((L.law (insert i (Finset.univ.image a)) hins).map
            fun y ↦ y ⟨i, Finset.mem_insert_self i _⟩)
          (s := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
        simpa using hle
      linarith
    have hsum1 : ∑ a : Fin 0 → ι, (Fintype.card ι : ℝ)⁻¹ *
        ∑ i : ι, localCondEntropy L (Finset.univ.image a) i (by simp) ≤
        ∑ _a : Fin 0 → ι, (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, Real.logb 2 (Fintype.card Ω) :=
      Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm a i) (by positivity)
    refine hsum1.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard0, Nat.cast_one, one_mul]
    field_simp [hM_pos.ne']
  have hHr : 0 ≤ H r le_rfl := by
    dsimp only [H]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ localCondEntropy_nonneg L _ i _))
  -- Pigeonhole / averaging over `t : Fin r`.
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.2 hr
  by_contra hcontra
  push Not at hcontra
  have hgt : Real.logb 2 (Fintype.card Ω) <
      ∑ t : Fin r,
        (Fintype.card ι : ℝ)⁻¹ ^ (t : ℕ) *
          ∑ a : Fin t → ι,
            (Fintype.card ι : ℝ)⁻¹ ^ 2 *
              ∑ i : ι, ∑ j : ι,
                localCondMutualInfo L (Finset.univ.image a) i j
                  ((card_union_pair_le _ i j).trans (by
                    have hcard : (Finset.univ.image a).card ≤ t :=
                      Finset.card_image_le.trans (by simp)
                    omega)) := by
    have hlt := Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset (Fin r)))
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun t _ ↦ hcontra t)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hcancel : (r : ℝ) * (Real.logb 2 (Fintype.card Ω) / r) = Real.logb 2 (Fintype.card Ω) := by
      field_simp [hr_pos.ne']
    linarith
  linarith

end RaghavendraTan

end CslibFrontier.Probability.Conditioning
