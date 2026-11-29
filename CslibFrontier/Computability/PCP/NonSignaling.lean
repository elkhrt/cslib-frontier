module
-- upstream: candidate

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Signaling Functions and Linear Non-Signaling Functions

This module defines `k`-non-signaling functions and linear `k`-non-signaling functions
(quasi-distributions over linear Boolean functions) together with their core probability API:

## Main definitions

* `CslibFrontier.Computability.PCP.pmfProb`: real-valued probability of a decidable predicate
  under a finite `PMF`.
* `CslibFrontier.Computability.PCP.NonSignalingFn`: a `k`-non-signaling function on domain `D`
  assigning consistent distributions to all query subsets `S ⊆ D` of size at most `k`.
* `CslibFrontier.Computability.PCP.NonSignalingFn.evalTuple`: evaluates a `k`-non-signaling
  function on an indexed tuple of queries `q : ι → D` with `|image q| ≤ k`.
* `CslibFrontier.Computability.PCP.LinearNonSignalingFn`: a `k`-non-signaling function on
  `ι → Bool` whose `k`-local marginals are induced by a real-valued quasi-distribution over
  linear functions (`Cslib.BitString.hadamardCode`).

## Main results

* `CslibFrontier.Computability.PCP.NonSignalingFn.evalTuple_map_comp`,
  `CslibFrontier.Computability.PCP.NonSignalingFn.card_image_le`: non-signaling marginal
  consistency and query-image cardinality bounds for tuple pullbacks.
* `CslibFrontier.Computability.PCP.LinearNonSignalingFn.ofWeight`: builds a linear
  `k`-non-signaling function from a normalized quasi-distribution with nonnegative `k`-local
  marginals.
* `CslibFrontier.Computability.PCP.LinearNonSignalingFn.comapAdjoint`: pullback along an adjoint
  linear map preserves linear non-signaling functions.
* `CslibFrontier.Computability.PCP.LinearNonSignalingFn.condOnRandomEvent`: conditioning a linear
  `k`-non-signaling function on a small-query random event yields a linear `(k - r)`-non-signaling
  function.
-/

public section

namespace CslibFrontier.Computability.PCP

open Finset Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Real-valued probabilities on finite `PMF`s -/

/-- The real-valued probability of a decidable predicate under a `PMF` on a finite type. -/
noncomputable def pmfProb {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop)
    [DecidablePred P] : ℝ :=
  ∑ a : α, if P a then (p a).toReal else 0

lemma pmfProb_eq {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb p P = ∑ a : α, if P a then (p a).toReal else 0 := by
  unfold pmfProb; rfl

lemma pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_one, ← p.tsum_coe, tsum_fintype,
    ENNReal.toReal_sum fun a _ => p.apply_ne_top a]

lemma pmfProb_nonneg {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    0 ≤ pmfProb p P := by
  unfold pmfProb
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

lemma pmfProb_le_one {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb p P ≤ 1 := by
  calc pmfProb p P
      ≤ ∑ a : α, (p a).toReal := Finset.sum_le_sum fun a _ => by
        split_ifs
        · exact le_rfl
        · positivity
    _ = 1 := pmf_sum_toReal p

lemma pmfProb_mono {α : Type*} [Fintype α] (p : PMF α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a → Q a) :
    pmfProb p P ≤ pmfProb p Q := by
  unfold pmfProb
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : P a
  · simp [hp, h a hp]
  · simp only [hp, ↓reduceIte]
    split_ifs <;> positivity

lemma pmfProb_mono_support {α : Type*} [Fintype α] (p : PMF α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a ∈ p.support, P a → Q a) :
    pmfProb p P ≤ pmfProb p Q := by
  unfold pmfProb
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ p.support
  · by_cases hp : P a
    · simp [hp, h a ha hp]
    · simp only [hp, ↓reduceIte]
      split_ifs <;> positivity
  · have h0 : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

lemma pmfProb_congr {α : Type*} [Fintype α] (p : PMF α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) :
    pmfProb p P = pmfProb p Q := by
  unfold pmfProb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [h a]

lemma pmfProb_congr_support {α : Type*} [Fintype α] (p : PMF α) {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a ∈ p.support, P a ↔ Q a) :
    pmfProb p P = pmfProb p Q :=
  le_antisymm (pmfProb_mono_support p fun a ha hp => (h a ha).mp hp)
    (pmfProb_mono_support p fun a ha hq => (h a ha).mpr hq)

lemma pmfProb_not {α : Type*} [Fintype α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    pmfProb p (fun a => ¬P a) = 1 - pmfProb p P := by
  have hsum : pmfProb p P + pmfProb p (fun a => ¬P a) = 1 := by
    unfold pmfProb
    rw [← Finset.sum_add_distrib]
    calc ∑ a : α, ((if P a then (p a).toReal else 0) +
            (if ¬P a then (p a).toReal else 0))
        = ∑ a : α, (p a).toReal :=
            Finset.sum_congr rfl fun a _ => by by_cases hp : P a <;> simp [hp]
      _ = 1 := pmf_sum_toReal p
  linarith

lemma pmfProb_or_le {α : Type*} [Fintype α] (p : PMF α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    pmfProb p (fun a => P a ∨ Q a) ≤ pmfProb p P + pmfProb p Q := by
  unfold pmfProb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

lemma pmfProb_exists_le {α ι : Type*} [Fintype α] [Fintype ι] (p : PMF α)
    (P : ι → α → Prop) [∀ i, DecidablePred (P i)] :
    pmfProb p (fun a => ∃ i : ι, P i a) ≤ ∑ i : ι, pmfProb p (P i) := by
  unfold pmfProb
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases h : ∃ i : ι, P i a
  · rcases h with ⟨i₀, hi₀⟩
    simp only [show ∃ i, P i a from ⟨i₀, hi₀⟩, ↓reduceIte]
    have hle : (if P i₀ a then (p a).toReal else 0) ≤
        ∑ i : ι, if P i a then (p a).toReal else 0 :=
      Finset.single_le_sum (f := fun i => if P i a then (p a).toReal else 0)
        (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀)
    simpa [hi₀] using hle
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

lemma pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (b : β) :
    ((p.map f) b).toReal = ∑ a : α, if f a = b then (p a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => by
      split_ifs
      · exact p.apply_ne_top a
      · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : b = f a
  · subst h; simp
  · have h' : f a ≠ b := fun he => h he.symm
    simp [h, h']

lemma pmf_sum_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ b : β, ((p.map f) b).toReal * g b = ∑ a : α, (p a).toReal * g (f a) := by
  classical
  calc ∑ b : β, ((p.map f) b).toReal * g b
      = ∑ b : β, (∑ a : α, if f a = b then (p a).toReal else 0) * g b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [pmf_map_apply_toReal]
    _ = ∑ b : β, ∑ a : α, if f a = b then (p a).toReal * g b else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    _ = ∑ a : α, ∑ b : β, if f a = b then (p a).toReal * g b else 0 := Finset.sum_comm
    _ = ∑ a : α, (p a).toReal * g (f a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp

lemma pmfProb_map {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) (P : β → Prop) [DecidablePred P] :
    pmfProb (p.map f) P = pmfProb p (fun a => P (f a)) := by
  have h := pmf_sum_map_mul p f (fun b => if P b then (1 : ℝ) else 0)
  simpa [pmfProb, mul_ite] using h

lemma pmf_bind_apply_toReal {α β : Type*} [Fintype α]
    (p : PMF α) (f : α → PMF β) (b : β) :
    ((p.bind f) b).toReal = ∑ a : α, (p a).toReal * (f a b).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a)
      ((f a).apply_ne_top b))]
  refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul

lemma pmfProb_bind {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → PMF β) (P : β → Prop) [DecidablePred P] :
    pmfProb (p.bind f) P = ∑ a : α, (p a).toReal * pmfProb (f a) P := by
  unfold pmfProb
  calc ∑ b : β, (if P b then ((p.bind f) b).toReal else 0)
      = ∑ b : β, ∑ a : α, if P b then (p a).toReal * (f a b).toReal else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : P b
        · simp only [hb, ↓reduceIte, pmf_bind_apply_toReal]
        · simp [hb]
    _ = ∑ a : α, ∑ b : β, if P b then (p a).toReal * (f a b).toReal else 0 := Finset.sum_comm
    _ = ∑ a : α, (p a).toReal * ∑ b : β, if P b then (f a b).toReal else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring

lemma pmfProb_uniformOfFintype_bind {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (f : α → PMF β) (P : β → Prop) [DecidablePred P] :
    pmfProb ((uniformOfFintype α).bind f) P =
      (∑ a : α, pmfProb (f a) P) / Fintype.card α := by
  rw [pmfProb_bind, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]

lemma pmfProb_pure {α : Type*} [Fintype α] (a : α) (P : α → Prop) [DecidablePred P] :
    pmfProb (PMF.pure a) P = if P a then 1 else 0 := by
  classical
  unfold pmfProb
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma abs_pmfProb_sub_le_dist {α : Type*} [Fintype α] (p q : PMF α)
    (P : α → Prop) [DecidablePred P] :
    |pmfProb p P - pmfProb q P| ≤ dist p q := by
  have h1 : pmfProb p P - pmfProb q P =
      ∑ a : α, if P a then (p a).toReal - (q a).toReal else 0 := by
    unfold pmfProb
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have h2 : pmfProb p (fun a => ¬P a) - pmfProb q (fun a => ¬P a) =
      -(pmfProb p P - pmfProb q P) := by
    rw [pmfProb_not, pmfProb_not]; ring
  have h3 : |pmfProb p P - pmfProb q P| ≤
      ∑ a : α, if P a then |(p a).toReal - (q a).toReal| else 0 := by
    rw [h1]
    calc |∑ a : α, if P a then (p a).toReal - (q a).toReal else 0|
        ≤ ∑ a : α, |if P a then (p a).toReal - (q a).toReal else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, if P a then |(p a).toReal - (q a).toReal| else 0 :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have h4 : |pmfProb p P - pmfProb q P| ≤
      ∑ a : α, if ¬P a then |(p a).toReal - (q a).toReal| else 0 := by
    have hnot : |pmfProb p (fun a => ¬P a) - pmfProb q (fun a => ¬P a)| =
        |pmfProb p P - pmfProb q P| := by rw [h2, abs_neg]
    rw [← hnot]
    have h1' : pmfProb p (fun a => ¬P a) - pmfProb q (fun a => ¬P a) =
        ∑ a : α, if ¬P a then (p a).toReal - (q a).toReal else 0 := by
      unfold pmfProb
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    rw [h1']
    calc |∑ a : α, if ¬P a then (p a).toReal - (q a).toReal else 0|
        ≤ ∑ a : α, |if ¬P a then (p a).toReal - (q a).toReal else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, if ¬P a then |(p a).toReal - (q a).toReal| else 0 :=
          Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have hsum : (∑ a : α, if P a then |(p a).toReal - (q a).toReal| else 0) +
      (∑ a : α, if ¬P a then |(p a).toReal - (q a).toReal| else 0) =
      ∑ a : α, |(p a).toReal - (q a).toReal| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases hp : P a <;> simp [hp]
  rw [Cslib.Probability.PMF.dist_eq]
  linarith

/-- Constructing a `PMF` on a finite type from nonnegative real weights summing to `1`. -/
noncomputable def pmfOfWeights {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hw_nonneg a), hw_sum, ENNReal.ofReal_one])

lemma pmfOfWeights_apply_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1) (a : α) :
    (pmfOfWeights w hw_nonneg hw_sum a).toReal = w a := by
  simp [pmfOfWeights, ENNReal.toReal_ofReal (hw_nonneg a)]

lemma pmf_ext_toReal {α : Type*} {p q : PMF α}
    (h : ∀ a, (p a).toReal = (q a).toReal) : p = q := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp (h a)

/-! ### `k`-Non-Signaling Functions -/

/-- A `k`-non-signaling function on domain `D` with Boolean outputs assigns a probability
distribution over `{0, 1}^S` to every subset `S ⊆ D` of size at most `k`, such that the
marginal on any `T ⊆ S` agrees with the distribution on `T`. -/
structure NonSignalingFn (D : Type*) [DecidableEq D] (k : ℕ) where
  /-- The distribution of answers on a query subset `S` of size at most `k`. -/
  dist : (S : Finset D) → S.card ≤ k → PMF (S → Bool)
  /-- Non-signaling marginal consistency: restricting from `S` to `T ⊆ S` recovers `dist T`. -/
  consistent : ∀ {T S : Finset D} (hTS : T ⊆ S) (hS : S.card ≤ k),
    (dist S hS).map (fun b (x : T) => b ⟨x.1, hTS x.2⟩) =
      dist T ((Finset.card_le_card hTS).trans hS)

namespace NonSignalingFn

variable {D : Type*} [DecidableEq D]

/-- Non-signaling consistency for intersections `S₁ ∩ S₂` (equivalent intersection formulation). -/
theorem consistent_inter {k : ℕ} (F : NonSignalingFn D k)
    {S₁ S₂ : Finset D} (h₁ : S₁.card ≤ k) (h₂ : S₂.card ≤ k) :
    (F.dist S₁ h₁).map (fun b (x : ↑(S₁ ∩ S₂)) => b ⟨x.1, (Finset.mem_inter.mp x.2).1⟩) =
      (F.dist S₂ h₂).map (fun b (x : ↑(S₁ ∩ S₂)) => b ⟨x.1, (Finset.mem_inter.mp x.2).2⟩) := by
  rw [F.consistent Finset.inter_subset_left h₁, F.consistent Finset.inter_subset_right h₂]

/-- Any `k`-non-signaling function is also `k'`-non-signaling for `k' ≤ k`. -/
def restrictLocality {k k' : ℕ} (F : NonSignalingFn D k) (h : k' ≤ k) :
    NonSignalingFn D k' where
  dist S hS := F.dist S (hS.trans h)
  consistent hTS hS := F.consistent hTS (hS.trans h)

/-- A classical function `f : D → Bool` induces a `k`-non-signaling function for every `k`. -/
noncomputable def ofClassical (k : ℕ) (f : D → Bool) : NonSignalingFn D k where
  dist S _ := PMF.pure (fun x : S => f x.1)
  consistent _ _ := by
    ext b
    simp [PMF.pure_apply]

/-- Evaluate a `k`-non-signaling function on an indexed tuple of queries `q : ι → D` whose
image has cardinality at most `k`. Repeated queries receive identical answers. -/
noncomputable def evalTuple {k : ℕ} (F : NonSignalingFn D k) {ι : Type*} [Fintype ι]
    (q : ι → D) (hq : (Finset.univ.image q).card ≤ k) : PMF (ι → Bool) :=
  (F.dist (Finset.univ.image q) hq).map
    (fun b i => b ⟨q i, Finset.mem_image_of_mem q (Finset.mem_univ i)⟩)

/-- Evaluating `F` on `q` agrees with reading `q` from any larger subset `S` of size `≤ k`. -/
theorem evalTuple_eq_map_dist {k : ℕ} (F : NonSignalingFn D k) {ι : Type*} [Fintype ι]
    (q : ι → D) {S : Finset D} (hS : S.card ≤ k) (hqS : ∀ i, q i ∈ S) :
    F.evalTuple q ((Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hqS i)).trans hS) =
      (F.dist S hS).map (fun b i => b ⟨q i, hqS i⟩) := by
  have hsub : Finset.univ.image q ⊆ S := Finset.image_subset_iff.mpr fun i _ => hqS i
  have hcons := F.consistent hsub hS
  unfold evalTuple
  rw [← hcons, PMF.map_comp]
  rfl

/-- Marginal consistency for arbitrary tuple pullbacks `q ∘ f`. -/
theorem evalTuple_map_comp {k : ℕ} (F : NonSignalingFn D k) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : ι → D) (hq : (Finset.univ.image q).card ≤ k) (f : κ → ι) :
    (F.evalTuple q hq).map (fun a j => a (f j)) =
      F.evalTuple (q ∘ f)
        ((Finset.card_le_card (Finset.image_subset_iff.mpr fun j _ =>
          Finset.mem_image_of_mem q (Finset.mem_univ (f j)))).trans hq) := by
  unfold evalTuple
  rw [PMF.map_comp]
  have hsub : Finset.univ.image (q ∘ f) ⊆ Finset.univ.image q :=
    Finset.image_subset_iff.mpr fun j _ => Finset.mem_image_of_mem q (Finset.mem_univ (f j))
  rw [← F.consistent hsub hq, PMF.map_comp]
  rfl

/-- Cardinality helper: `|image q| ≤ Fintype.card ι`. -/
lemma card_image_le {ι : Type*} [Fintype ι] (q : ι → D) :
    (Finset.univ.image q).card ≤ Fintype.card ι :=
  Finset.card_image_le.trans (by simp)

/-- Classical functions evaluate on tuples as a point mass `PMF.pure (f ∘ q)`. -/
theorem evalTuple_ofClassical {k : ℕ} (f : D → Bool) {ι : Type*} [Fintype ι]
    (q : ι → D) (hq : (Finset.univ.image q).card ≤ k) :
    (ofClassical k f).evalTuple q hq = PMF.pure (fun i => f (q i)) := by
  ext a
  simp [evalTuple, ofClassical, PMF.pure_apply]

/-- Repeated entries in `q` receive identical values in the support of `F.evalTuple q hq`. -/
theorem eq_of_mem_support_evalTuple {k : ℕ} (F : NonSignalingFn D k) {ι : Type*} [Fintype ι]
    (q : ι → D) (hq : (Finset.univ.image q).card ≤ k) {a : ι → Bool}
    (ha : a ∈ (F.evalTuple q hq).support) {i j : ι} (hij : q i = q j) :
    a i = a j := by
  rw [evalTuple, PMF.mem_support_map_iff] at ha
  rcases ha with ⟨b, _, rfl⟩
  exact congrArg b (Subtype.ext hij)

/-- Pulling back a `k`-non-signaling function along any map `g : D' → D` preserves
`k`-non-signalingness. -/
noncomputable def comap {D' : Type*} [DecidableEq D'] {k : ℕ}
    (F : NonSignalingFn D k) (g : D' → D) : NonSignalingFn D' k where
  dist S hS :=
    (F.dist (S.image g) (Finset.card_image_le.trans hS)).map
      (fun b (x : S) => b ⟨g x.1, Finset.mem_image_of_mem g x.2⟩)
  consistent {T S} hTS hS := by
    rw [PMF.map_comp]
    have hsub : T.image g ⊆ S.image g := Finset.image_subset_image hTS
    rw [← F.consistent hsub (Finset.card_image_le.trans hS), PMF.map_comp]
    rfl

end NonSignalingFn

/-! ### Linear Non-Signaling Functions -/

/-- A linear `k`-non-signaling function on `ι → Bool` is a `k`-non-signaling function
whose `k`-local marginals are induced by a real-valued quasi-distribution over linear functions
(Hadamard codewords `hadamardCode a`). -/
structure LinearNonSignalingFn (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) where
  /-- The underlying `k`-non-signaling function. -/
  toNS : NonSignalingFn (ι → Bool) k
  /-- Real-valued quasi-distribution weights on linear functions `hadamardCode a`. -/
  weight : (ι → Bool) → ℝ
  /-- The quasi-distribution weights sum to `1`. -/
  sum_weight : ∑ a : ι → Bool, weight a = 1
  /-- Every `k`-local marginal probability equals the sum of weights of consistent linear
  functions. -/
  prob_eq : ∀ (S : Finset (ι → Bool)) (hS : S.card ≤ k) (b : S → Bool),
    ((toNS.dist S hS) b).toReal =
      ∑ a : ι → Bool, if (∀ x : S, hadamardCode a x.1 = b x) then weight a else 0

namespace LinearNonSignalingFn

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Construct a linear `k`-non-signaling function from a normalized quasi-distribution whose
`k`-local marginals are all nonnegative. -/
noncomputable def ofWeight (k : ℕ) (w : (ι → Bool) → ℝ)
    (hsum : ∑ a : ι → Bool, w a = 1)
    (hnonneg : ∀ (S : Finset (ι → Bool)), S.card ≤ k → ∀ b : S → Bool,
      0 ≤ ∑ a : ι → Bool, if (∀ x : S, hadamardCode a x.1 = b x) then w a else 0) :
    LinearNonSignalingFn ι k where
  toNS :=
    { dist := fun S hS =>
        pmfOfWeights
          (fun b : S → Bool =>
            ∑ a : ι → Bool, if (∀ x : S, hadamardCode a x.1 = b x) then w a else 0)
          (hnonneg S hS)
          (by
            rw [Finset.sum_comm]
            calc ∑ a : ι → Bool, ∑ b : S → Bool,
                    (if (∀ x : S, hadamardCode a x.1 = b x) then w a else 0)
                = ∑ a : ι → Bool, w a := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_eq_single (fun x : S => hadamardCode a x.1)]
                  · simp only [implies_true, ↓reduceIte]
                  · intro b _ hb
                    have hne : ¬∀ x : S, hadamardCode a x.1 = b x := fun hall =>
                      hb (funext fun x => (hall x).symm)
                    simp only [hne, ↓reduceIte]
                  · intro h; exact absurd (Finset.mem_univ _) h
              _ = 1 := hsum)
      consistent := fun {T S} hTS hS => by
        apply pmf_ext_toReal
        intro c
        rw [pmf_map_apply_toReal, pmfOfWeights_apply_toReal]
        calc ∑ b : S → Bool,
              (if (fun x : T => b ⟨x.1, hTS x.2⟩) = c then
                (pmfOfWeights _ (hnonneg S hS) _ b).toReal else 0)
            = ∑ b : S → Bool, ∑ a : ι → Bool,
                if (fun x : T => b ⟨x.1, hTS x.2⟩) = c ∧ ∀ x : S, hadamardCode a x.1 = b x
                then w a else 0 := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [pmfOfWeights_apply_toReal]
              by_cases hbc : (fun x : T => b ⟨x.1, hTS x.2⟩) = c
              · simp only [hbc, true_and, ↓reduceIte]
              · simp only [hbc, false_and, ↓reduceIte, Finset.sum_const_zero]
          _ = ∑ a : ι → Bool, ∑ b : S → Bool,
                if (fun x : T => b ⟨x.1, hTS x.2⟩) = c ∧ ∀ x : S, hadamardCode a x.1 = b x
                then w a else 0 := Finset.sum_comm
          _ = ∑ a : ι → Bool, if (∀ x : T, hadamardCode a x.1 = c x) then w a else 0 := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : ∀ x : T, hadamardCode a x.1 = c x
              · simp only [ha, implies_true, ↓reduceIte]
                rw [Finset.sum_eq_single (fun x : S => hadamardCode a x.1)]
                · have hrest : (fun x : T => hadamardCode a x.1) = c := funext ha
                  simp only [hrest, implies_true, and_self, ↓reduceIte]
                · intro b _ hb
                  have hne : ¬∀ x : S, hadamardCode a x.1 = b x := fun hall =>
                    hb (funext fun x => (hall x).symm)
                  simp only [hne, and_false, ↓reduceIte]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp only [ha, ↓reduceIte]
                refine Finset.sum_eq_zero fun b _ => ?_
                have hnot : ¬((fun x : T => b ⟨x.1, hTS x.2⟩) = c ∧
                    ∀ x : S, hadamardCode a x.1 = b x) := fun hcond =>
                  ha fun x => (hcond.2 ⟨x.1, hTS x.2⟩).trans (congrFun hcond.1 x)
                simp only [hnot, ↓reduceIte] }
  weight := w
  sum_weight := hsum
  prob_eq S hS b := by dsimp only; exact pmfOfWeights_apply_toReal _ _ _ b

@[simp] lemma ofWeight_weight (k : ℕ) (w : (ι → Bool) → ℝ) (hsum : ∑ a : ι → Bool, w a = 1)
    (hnonneg : ∀ (S : Finset (ι → Bool)), S.card ≤ k → ∀ b : S → Bool,
      0 ≤ ∑ a : ι → Bool, if ∀ x : S, hadamardCode a x.1 = b x then w a else 0) :
    (ofWeight k w hsum hnonneg).weight = w := by
  unfold ofWeight; rfl

/-- Restrict the locality parameter of a linear `k`-non-signaling function. -/
def restrictLocality {k k' : ℕ} (L : LinearNonSignalingFn ι k) (h : k' ≤ k) :
    LinearNonSignalingFn ι k' where
  toNS := L.toNS.restrictLocality h
  weight := L.weight
  sum_weight := L.sum_weight
  prob_eq S hS b := L.prob_eq S (hS.trans h) b

/-- A classical linear function `hadamardCode v` induces a linear `k`-non-signaling function. -/
noncomputable def ofHadamard (k : ℕ) (v : ι → Bool) : LinearNonSignalingFn ι k where
  toNS := NonSignalingFn.ofClassical k (hadamardCode v)
  weight a := if a = v then 1 else 0
  sum_weight := by simp
  prob_eq S _ b := by
    rw [Finset.sum_eq_single v]
    · by_cases hb : ∀ x : S, hadamardCode v x.1 = b x
      · have heq : b = fun x : S => hadamardCode v x.1 := funext fun x => (hb x).symm
        simp only [hb, implies_true, ↓reduceIte]
        simp [NonSignalingFn.ofClassical, heq, PMF.pure_apply]
      · have hne : b ≠ fun x : S => hadamardCode v x.1 := fun heq =>
          hb fun x => (congrFun heq x).symm
        simp only [hb, ↓reduceIte]
        change (PMF.pure (fun x : S => hadamardCode v x.1) b).toReal = 0
        simp only [PMF.pure_apply, hne, ↓reduceIte, ENNReal.toReal_zero]
    · intro a _ ha
      simp only [ha, ↓reduceIte, ite_self]
    · intro h; exact absurd (Finset.mem_univ v) h

/-- Every assignment in the support of `L.toNS.dist S hS` is the restriction of a linear
function (Hadamard codeword). -/
theorem exists_hadamard_of_mem_support_dist {k : ℕ} (L : LinearNonSignalingFn ι k)
    {S : Finset (ι → Bool)} (hS : S.card ≤ k) {b : S → Bool}
    (hb : b ∈ (L.toNS.dist S hS).support) :
    ∃ v : ι → Bool, ∀ x : S, hadamardCode v x.1 = b x := by
  by_contra hnone
  push Not at hnone
  have hzero : ((L.toNS.dist S hS) b).toReal = 0 := by
    rw [L.prob_eq S hS b]
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases hnone a with ⟨x, hx⟩
    have hnot : ¬∀ y : S, hadamardCode a y.1 = b y := fun hall => hx (hall x)
    simp only [hnot, ↓reduceIte]
  have hne0 : (L.toNS.dist S hS) b ≠ 0 := (PMF.mem_support_iff _ _).mp hb
  have hpos : 0 < ((L.toNS.dist S hS) b).toReal :=
    ENNReal.toReal_pos hne0 ((L.toNS.dist S hS).apply_ne_top b)
  linarith

/-- Every answer tuple in the support of `L.toNS.evalTuple q hq` is the evaluation of some
linear function `hadamardCode v` on `q`. -/
theorem exists_hadamard_of_mem_support_evalTuple {k : ℕ} (L : LinearNonSignalingFn ι k)
    {κ : Type*} [Fintype κ] (q : κ → ι → Bool) (hq : (Finset.univ.image q).card ≤ k)
    {a : κ → Bool} (ha : a ∈ (L.toNS.evalTuple q hq).support) :
    ∃ v : ι → Bool, ∀ j : κ, a j = hadamardCode v (q j) := by
  rw [NonSignalingFn.evalTuple, PMF.mem_support_map_iff] at ha
  rcases ha with ⟨b, hb, rfl⟩
  rcases L.exists_hadamard_of_mem_support_dist hq hb with ⟨v, hv⟩
  exact ⟨v, fun j => (hv ⟨q j, Finset.mem_image_of_mem q (Finset.mem_univ j)⟩).symm⟩

/-- In any linear `k`-non-signaling function, linear combinations of queried vectors receive
the corresponding XOR of answers on the support. -/
theorem evalTuple_add_of_mem_support {k : ℕ} (L : LinearNonSignalingFn ι k)
    {κ : Type*} [Fintype κ] (q : κ → ι → Bool) (hq : (Finset.univ.image q).card ≤ k)
    {a : κ → Bool} (ha : a ∈ (L.toNS.evalTuple q hq).support) {i₁ i₂ i₃ : κ}
    (hsum : q i₃ = q i₁ + q i₂) :
    a i₃ = (a i₁ ^^ a i₂) := by
  rcases L.exists_hadamard_of_mem_support_evalTuple q hq ha with ⟨v, hv⟩
  rw [hv i₃, hv i₁, hv i₂, hsum, hadamardCode_add]

/-- In any linear `k`-non-signaling function, querying `0` always yields `false`. -/
theorem evalTuple_zero_of_mem_support {k : ℕ} (L : LinearNonSignalingFn ι k)
    {κ : Type*} [Fintype κ] (q : κ → ι → Bool) (hq : (Finset.univ.image q).card ≤ k)
    {a : κ → Bool} (ha : a ∈ (L.toNS.evalTuple q hq).support) {i : κ}
    (hzero : q i = 0) :
    a i = false := by
  rcases L.exists_hadamard_of_mem_support_evalTuple q hq ha with ⟨v, hv⟩
  rw [hv i, hzero, hadamardCode_apply, dotProduct_zero]
  rfl

/-- Pulling back a linear `k`-non-signaling function along an adjoint pair of maps
`g : (κ → Bool) → (ι → Bool)` and `gT : (ι → Bool) → (κ → Bool)` satisfying
`hadamardCode a (g x) = hadamardCode (gT a) x` yields a linear `k`-non-signaling function. -/
noncomputable def comapAdjoint {κ : Type*} [Fintype κ] [DecidableEq κ] {k : ℕ}
    (L : LinearNonSignalingFn ι k)
    (g : (κ → Bool) → (ι → Bool)) (gT : (ι → Bool) → (κ → Bool))
    (hadj : ∀ a x, hadamardCode a (g x) = hadamardCode (gT a) x) :
    LinearNonSignalingFn κ k where
  toNS := L.toNS.comap g
  weight b := ∑ a : ι → Bool, if gT a = b then L.weight a else 0
  sum_weight := by
    rw [Finset.sum_comm]
    calc ∑ a : ι → Bool, ∑ b : κ → Bool, (if gT a = b then L.weight a else 0)
        = ∑ a : ι → Bool, L.weight a := Finset.sum_congr rfl fun a _ => by simp
      _ = 1 := L.sum_weight
  prob_eq S hS c := by
    change (((L.toNS.dist (S.image g) (Finset.card_image_le.trans hS)).map
      (fun b (x : S) => b ⟨g x.1, Finset.mem_image_of_mem g x.2⟩)) c).toReal = _
    rw [pmf_map_apply_toReal]
    have hL : ∑ b : ↑(S.image g) → Bool,
        (if (fun x : S => b ⟨g x.1, Finset.mem_image_of_mem g x.2⟩) = c then
          ((L.toNS.dist (S.image g) (Finset.card_image_le.trans hS)) b).toReal else 0) =
        ∑ b : ↑(S.image g) → Bool, ∑ a : ι → Bool,
          if (fun x : S => b ⟨g x.1, Finset.mem_image_of_mem g x.2⟩) = c ∧
              ∀ y : ↑(S.image g), hadamardCode a y.1 = b y
          then L.weight a else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [L.prob_eq]
      by_cases hbc : (fun x : S => b ⟨g x.1, Finset.mem_image_of_mem g x.2⟩) = c
      · simp only [hbc, true_and, ↓reduceIte]
      · simp only [hbc, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hL, Finset.sum_comm]
    have hLHS : ∑ a : ι → Bool, ∑ b : ↑(S.image g) → Bool,
        (if (fun x : S => b ⟨g x.1, Finset.mem_image_of_mem g x.2⟩) = c ∧
            ∀ y : ↑(S.image g), hadamardCode a y.1 = b y
        then L.weight a else 0) =
        ∑ a : ι → Bool, if (∀ x : S, hadamardCode (gT a) x.1 = c x) then L.weight a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : ∀ x : S, hadamardCode (gT a) x.1 = c x
      · simp only [ha, implies_true, ↓reduceIte]
        rw [Finset.sum_eq_single (fun y : ↑(S.image g) => hadamardCode a y.1)]
        · have hrest : (fun x : S => hadamardCode a (g x.1)) = c :=
            funext fun x => (hadj a x.1).trans (ha x)
          simp only [hrest, implies_true, and_self, ↓reduceIte]
        · intro b _ hb
          have hne : ¬∀ y : ↑(S.image g), hadamardCode a y.1 = b y := fun hall =>
            hb (funext fun y => (hall y).symm)
          simp only [hne, and_false, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [ha, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬((fun x : S => b ⟨g x.1, Finset.mem_image_of_mem g x.2⟩) = c ∧
            ∀ y : ↑(S.image g), hadamardCode a y.1 = b y) := fun hcond =>
          ha fun x => (hadj a x.1).symm.trans
            ((hcond.2 ⟨g x.1, Finset.mem_image_of_mem g x.2⟩).trans (congrFun hcond.1 x))
        simp only [hnot, ↓reduceIte]
    rw [hLHS]
    symm
    calc ∑ b : κ → Bool, (if (∀ x : S, hadamardCode b x.1 = c x) then
            ∑ a : ι → Bool, (if gT a = b then L.weight a else 0) else 0)
        = ∑ b : κ → Bool, ∑ a : ι → Bool,
            if (∀ x : S, hadamardCode b x.1 = c x) ∧ gT a = b then L.weight a else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : ∀ x : S, hadamardCode b x.1 = c x
          · simp only [hb, implies_true, true_and, ↓reduceIte]
          · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
      _ = ∑ a : ι → Bool, ∑ b : κ → Bool,
            if (∀ x : S, hadamardCode b x.1 = c x) ∧ gT a = b then L.weight a else 0 :=
          Finset.sum_comm
      _ = ∑ a : ι → Bool, if (∀ x : S, hadamardCode (gT a) x.1 = c x) then L.weight a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (gT a)]
          · simp only [and_true]
          · intro b _ hb
            have hne : gT a ≠ b := Ne.symm hb
            simp only [hne, and_false, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Conditioning a linear `k`-non-signaling function `L` on a random test event `E` that makes
at most `r` queries (with positive acceptance probability) produces a linear
`(k - r)`-non-signaling function. -/
noncomputable def condOnRandomEvent {R : Type*} [Fintype R]
    {k r : ℕ} (L : LinearNonSignalingFn ι k)
    (Q : R → Fin r → (ι → Bool))
    (E : R → (Fin r → Bool) → Prop) [∀ ρ, DecidablePred (E ρ)]
    (hrk : r ≤ k)
    (hpos : 0 < (∑ ρ : R, pmfProb (L.toNS.evalTuple (Q ρ)
      ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ)) /
      Fintype.card R) :
    LinearNonSignalingFn ι (k - r) :=
  ofWeight (k - r)
    (fun a =>
      (L.weight a * (∑ ρ : R, if E ρ (fun j => hadamardCode a (Q ρ j)) then (1 : ℝ) else 0) /
        Fintype.card R) /
      ((∑ ρ : R, pmfProb (L.toNS.evalTuple (Q ρ)
        ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ)) /
        Fintype.card R))
    (by
      let pE : ℝ :=
        (∑ ρ : R, pmfProb (L.toNS.evalTuple (Q ρ)
          ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ)) /
          Fintype.card R
      have hpE_pos : 0 < pE := hpos
      have hprob_eq : ∀ ρ : R,
          pmfProb (L.toNS.evalTuple (Q ρ)
            ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ) =
          ∑ a : ι → Bool, if E ρ (fun j => hadamardCode a (Q ρ j)) then L.weight a else 0 := by
        intro ρ
        rw [NonSignalingFn.evalTuple, pmfProb_map]
        unfold pmfProb
        have hrew : ∑ b : ↑(Finset.univ.image (Q ρ)) → Bool,
            (if E ρ (fun j => b ⟨Q ρ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) then
              ((L.toNS.dist (Finset.univ.image (Q ρ))
                ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) b).toReal
            else 0) =
            ∑ b : ↑(Finset.univ.image (Q ρ)) → Bool, ∑ a : ι → Bool,
              if E ρ (fun j => b ⟨Q ρ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) ∧
                  ∀ y : ↑(Finset.univ.image (Q ρ)), hadamardCode a y.1 = b y
              then L.weight a else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [L.prob_eq]
          by_cases hb : E ρ (fun j => b ⟨Q ρ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
          · simp only [hb, true_and, ↓reduceIte]
          · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : E ρ (fun j => hadamardCode a (Q ρ j))
        · simp only [ha, ↓reduceIte]
          rw [Finset.sum_eq_single (fun y : ↑(Finset.univ.image (Q ρ)) => hadamardCode a y.1)]
          · simp only [ha, true_and, implies_true, ↓reduceIte]
          · intro b _ hb
            have hne : ¬∀ y : ↑(Finset.univ.image (Q ρ)), hadamardCode a y.1 = b y := fun hall =>
              hb (funext fun y => (hall y).symm)
            simp only [hne, and_false, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnot : ¬(E ρ (fun j => b ⟨Q ρ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) ∧
              ∀ y : ↑(Finset.univ.image (Q ρ)), hadamardCode a y.1 = b y) := fun hcond => ha (by
            have heq : (fun j => hadamardCode a (Q ρ j)) =
                (fun j => b ⟨Q ρ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) :=
              funext fun j => hcond.2 ⟨Q ρ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
            rw [heq]; exact hcond.1)
          simp only [hnot, ↓reduceIte]
      have hpE_eq : pE = ∑ a : ι → Bool,
          L.weight a * (∑ ρ : R, if E ρ (fun j => hadamardCode a (Q ρ j)) then (1 : ℝ) else 0) /
            Fintype.card R := by
        dsimp only [pE]
        simp_rw [hprob_eq]
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
      rw [← Finset.sum_div]
      change (∑ a : ι → Bool,
        L.weight a * (∑ ρ : R, if E ρ (fun j => hadamardCode a (Q ρ j)) then (1 : ℝ) else 0) /
          Fintype.card R) / pE = 1
      rw [← hpE_eq, div_self (ne_of_gt hpE_pos)])
    (by
      intro S hS b
      let pE : ℝ :=
        (∑ ρ : R, pmfProb (L.toNS.evalTuple (Q ρ)
          ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ)) /
          Fintype.card R
      have hpE_pos : 0 < pE := hpos
      have hjoint : ∀ ρ : R,
          let U := S ∪ Finset.univ.image (Q ρ)
          have hU : U.card ≤ k :=
            (Finset.card_union_le _ _).trans (by
              have h1 := NonSignalingFn.card_image_le (Q ρ)
              simp only [Fintype.card_fin] at h1
              omega)
          pmfProb (L.toNS.dist U hU) (fun f =>
            (∀ x : S, f ⟨x.1, Finset.mem_union_left _ x.2⟩ = b x) ∧
            E ρ (fun j => f ⟨Q ρ j, Finset.mem_union_right _
              (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)) =
          ∑ a : ι → Bool,
            if (∀ x : S, hadamardCode a x.1 = b x) ∧ E ρ (fun j => hadamardCode a (Q ρ j))
            then L.weight a else 0 := by
        intro ρ U hU
        unfold pmfProb
        have hrew : ∑ f : U → Bool,
            (if (∀ x : S, f ⟨x.1, Finset.mem_union_left _ x.2⟩ = b x) ∧
                E ρ (fun j => f ⟨Q ρ j, Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
             then ((L.toNS.dist U hU) f).toReal else 0) =
            ∑ f : U → Bool, ∑ a : ι → Bool,
              if ((∀ x : S, f ⟨x.1, Finset.mem_union_left _ x.2⟩ = b x) ∧
                  E ρ (fun j => f ⟨Q ρ j, Finset.mem_union_right _
                    (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)) ∧
                  (∀ y : U, hadamardCode a y.1 = f y)
              then L.weight a else 0 := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [L.prob_eq U hU f]
          by_cases hf : (∀ x : S, f ⟨x.1, Finset.mem_union_left _ x.2⟩ = b x) ∧
              E ρ (fun j => f ⟨Q ρ j, Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)
          · simp only [hf.1, hf.2, implies_true, and_self, true_and, ↓reduceIte]
          · simp only [hf, false_and, ↓reduceIte, Finset.sum_const_zero]
        rw [hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : (∀ x : S, hadamardCode a x.1 = b x) ∧
            E ρ (fun j => hadamardCode a (Q ρ j))
        · simp only [ha.1, ha.2, implies_true, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (fun y : U => hadamardCode a y.1)]
          · simp only [ha.1, ha.2, implies_true, and_self, ↓reduceIte]
          · intro f _ hf
            have hne : ¬∀ y : U, hadamardCode a y.1 = f y := fun hall =>
              hf (funext fun y => (hall y).symm)
            simp only [hne, and_false, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [ha, ↓reduceIte]
          refine Finset.sum_eq_zero fun f _ => ?_
          have hnot : ¬(((∀ x : S, f ⟨x.1, Finset.mem_union_left _ x.2⟩ = b x) ∧
              E ρ (fun j => f ⟨Q ρ j, Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩)) ∧
              (∀ y : U, hadamardCode a y.1 = f y)) := fun hcond => ha ⟨fun x =>
            (hcond.2 ⟨x.1, Finset.mem_union_left _ x.2⟩).trans (hcond.1.1 x), by
            have heq : (fun j => hadamardCode a (Q ρ j)) =
                (fun j => f ⟨Q ρ j, Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩) :=
              funext fun j => hcond.2 ⟨Q ρ j, Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
            rw [heq]; exact hcond.1.2⟩
          simp only [hnot, ↓reduceIte]
      have hsum_eq : ∑ a : ι → Bool,
          (if (∀ x : S, hadamardCode a x.1 = b x) then
            (L.weight a * (∑ ρ : R, if E ρ (fun j => hadamardCode a (Q ρ j)) then (1 : ℝ) else 0) /
              Fintype.card R) / pE else 0) =
          (∑ ρ : R, pmfProb (L.toNS.dist (S ∪ Finset.univ.image (Q ρ))
            ((Finset.card_union_le _ _).trans (by
              have h1 := NonSignalingFn.card_image_le (Q ρ)
              simp only [Fintype.card_fin] at h1
              omega)))
            (fun f =>
              (∀ x : S, f ⟨x.1, Finset.mem_union_left _ x.2⟩ = b x) ∧
              E ρ (fun j => f ⟨Q ρ j, Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩))) /
            Fintype.card R / pE := by
        simp_rw [hjoint]
        rw [Finset.sum_comm, Finset.sum_div, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : ∀ x : S, hadamardCode a x.1 = b x
        · simp only [ha, implies_true, true_and, ↓reduceIte]
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
        · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero, zero_div]
      change 0 ≤ ∑ a : ι → Bool,
        (if (∀ x : S, hadamardCode a x.1 = b x) then
          (L.weight a * (∑ ρ : R, if E ρ (fun j => hadamardCode a (Q ρ j)) then (1 : ℝ) else 0) /
            Fintype.card R) / pE else 0)
      rw [hsum_eq]
      exact div_nonneg (div_nonneg (Finset.sum_nonneg fun ρ _ => pmfProb_nonneg _ _)
        (Nat.cast_nonneg _)) (le_of_lt hpE_pos))

/-- Probability formula for `condOnRandomEvent`: the probability of an event `P` on `T`
under the conditioned linear non-signaling function equals the average joint probability
divided by the probability of `E`. -/
theorem condOnRandomEvent_prob {R : Type*} [Fintype R]
    {k r : ℕ} (L : LinearNonSignalingFn ι k)
    (Q : R → Fin r → (ι → Bool))
    (E : R → (Fin r → Bool) → Prop) [∀ ρ, DecidablePred (E ρ)]
    (hrk : r ≤ k)
    (hpos : 0 < (∑ ρ : R, pmfProb (L.toNS.evalTuple (Q ρ)
      ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ)) /
      Fintype.card R)
    {q : ℕ} (T : Fin q → (ι → Bool)) (hq : q ≤ k - r)
    (P : (Fin q → Bool) → Prop) [DecidablePred P] :
    pmfProb ((L.condOnRandomEvent Q E hrk hpos).toNS.evalTuple T
      ((NonSignalingFn.card_image_le T).trans (by simpa using hq))) P =
      ((∑ ρ : R, pmfProb (L.toNS.evalTuple (Sum.elim T (Q ρ))
        ((NonSignalingFn.card_image_le _).trans (by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega)))
        (fun a => P (a ∘ Sum.inl) ∧ E ρ (a ∘ Sum.inr))) / Fintype.card R) /
      ((∑ ρ : R, pmfProb (L.toNS.evalTuple (Q ρ)
        ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ)) /
        Fintype.card R) := by
  have hLHS : pmfProb ((L.condOnRandomEvent Q E hrk hpos).toNS.evalTuple T
      ((NonSignalingFn.card_image_le T).trans (by simpa using hq))) P =
      ∑ a : ι → Bool,
        if P (fun j => hadamardCode a (T j)) then
          (L.condOnRandomEvent Q E hrk hpos).weight a else 0 := by
    rw [NonSignalingFn.evalTuple, pmfProb_map]
    unfold pmfProb
    have hrew : ∑ b : ↑(Finset.univ.image T) → Bool,
        (if P (fun i => b ⟨T i, Finset.mem_image_of_mem T (Finset.mem_univ i)⟩) then
          (((L.condOnRandomEvent Q E hrk hpos).toNS.dist (Finset.univ.image T)
            ((NonSignalingFn.card_image_le T).trans (by simpa using hq))) b).toReal else 0) =
        ∑ b : ↑(Finset.univ.image T) → Bool, ∑ a : ι → Bool,
          if P (fun i => b ⟨T i, Finset.mem_image_of_mem T (Finset.mem_univ i)⟩) ∧
              ∀ x : ↑(Finset.univ.image T), hadamardCode a x.1 = b x
          then (L.condOnRandomEvent Q E hrk hpos).weight a else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [(L.condOnRandomEvent Q E hrk hpos).prob_eq]
      by_cases hb : P (fun i => b ⟨T i, Finset.mem_image_of_mem T (Finset.mem_univ i)⟩)
      · simp only [hb, true_and, ↓reduceIte]
      · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : P (fun j => hadamardCode a (T j))
    · simp only [ha, ↓reduceIte]
      rw [Finset.sum_eq_single (fun x : ↑(Finset.univ.image T) => hadamardCode a x.1)]
      · simp only [ha, implies_true, and_self, ↓reduceIte]
      · intro b _ hb
        have hne : ¬∀ x : ↑(Finset.univ.image T), hadamardCode a x.1 = b x := fun hall =>
          hb (funext fun x => (hall x).symm)
        simp only [hne, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬(P (fun i => b ⟨T i, Finset.mem_image_of_mem T (Finset.mem_univ i)⟩) ∧
          ∀ x : ↑(Finset.univ.image T), hadamardCode a x.1 = b x) := fun hcond => ha (by
        have heq : (fun j => hadamardCode a (T j)) =
            (fun i => b ⟨T i, Finset.mem_image_of_mem T (Finset.mem_univ i)⟩) :=
          funext fun j => hcond.2 ⟨T j, Finset.mem_image_of_mem T (Finset.mem_univ j)⟩
        rw [heq]; exact hcond.1)
      simp only [hnot, ↓reduceIte]
  have hRHS_term : ∀ ρ : R,
      pmfProb (L.toNS.evalTuple (Sum.elim T (Q ρ))
        ((NonSignalingFn.card_image_le _).trans (by
          simp only [Fintype.card_sum, Fintype.card_fin]; omega)))
        (fun a => P (a ∘ Sum.inl) ∧ E ρ (a ∘ Sum.inr)) =
      ∑ a : ι → Bool,
        if P (fun j => hadamardCode a (T j)) ∧ E ρ (fun j => hadamardCode a (Q ρ j))
        then L.weight a else 0 := by
    intro ρ
    rw [NonSignalingFn.evalTuple, pmfProb_map]
    unfold pmfProb
    have hrew : ∑ b : ↑(Finset.univ.image (Sum.elim T (Q ρ))) → Bool,
        (if P ((fun i => b ⟨Sum.elim T (Q ρ) i,
              Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inl) ∧
            E ρ ((fun i => b ⟨Sum.elim T (Q ρ) i,
              Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inr) then
          ((L.toNS.dist (Finset.univ.image (Sum.elim T (Q ρ)))
            ((NonSignalingFn.card_image_le _).trans (by
              simp only [Fintype.card_sum, Fintype.card_fin]; omega))) b).toReal else 0) =
        ∑ b : ↑(Finset.univ.image (Sum.elim T (Q ρ))) → Bool, ∑ a : ι → Bool,
          if (P ((fun i => b ⟨Sum.elim T (Q ρ) i,
                Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inl) ∧
              E ρ ((fun i => b ⟨Sum.elim T (Q ρ) i,
                Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inr)) ∧
              ∀ x : ↑(Finset.univ.image (Sum.elim T (Q ρ))), hadamardCode a x.1 = b x
          then L.weight a else 0 := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [L.prob_eq]
      by_cases hb : P ((fun i => b ⟨Sum.elim T (Q ρ) i,
            Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inl) ∧
          E ρ ((fun i => b ⟨Sum.elim T (Q ρ) i,
            Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inr)
      · simp only [hb, true_and, ↓reduceIte]
      · simp only [hb, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : P (fun j => hadamardCode a (T j)) ∧ E ρ (fun j => hadamardCode a (Q ρ j))
    · simp only [ha.1, ha.2, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (fun x : ↑(Finset.univ.image (Sum.elim T (Q ρ))) =>
        hadamardCode a x.1)]
      · have h1 : ((fun i => hadamardCode a (Sum.elim T (Q ρ) i)) ∘ Sum.inl) =
            (fun j => hadamardCode a (T j)) := rfl
        have h2 : ((fun i => hadamardCode a (Sum.elim T (Q ρ) i)) ∘ Sum.inr) =
            (fun j => hadamardCode a (Q ρ j)) := rfl
        rw [h1, h2]
        simp only [ha.1, ha.2, implies_true, and_self, ↓reduceIte]
      · intro b _ hb
        have hne : ¬∀ x : ↑(Finset.univ.image (Sum.elim T (Q ρ))), hadamardCode a x.1 = b x :=
          fun hall => hb (funext fun x => (hall x).symm)
        simp only [hne, and_false, ↓reduceIte]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [ha, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬((P ((fun i => b ⟨Sum.elim T (Q ρ) i,
              Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inl) ∧
            E ρ ((fun i => b ⟨Sum.elim T (Q ρ) i,
              Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) ∘ Sum.inr)) ∧
            ∀ x : ↑(Finset.univ.image (Sum.elim T (Q ρ))), hadamardCode a x.1 = b x) :=
        fun hcond => ha ⟨by
          have heq : (fun j => hadamardCode a (T j)) =
              (fun j => b ⟨T j, Finset.mem_image_of_mem (Sum.elim T (Q ρ))
                (Finset.mem_univ (Sum.inl j))⟩) :=
            funext fun j => hcond.2 ⟨T j, Finset.mem_image_of_mem (Sum.elim T (Q ρ))
              (Finset.mem_univ (Sum.inl j))⟩
          rw [heq]; exact hcond.1.1, by
          have heq : (fun j => hadamardCode a (Q ρ j)) =
              (fun j => b ⟨Q ρ j, Finset.mem_image_of_mem (Sum.elim T (Q ρ))
                (Finset.mem_univ (Sum.inr j))⟩) :=
            funext fun j => hcond.2 ⟨Q ρ j, Finset.mem_image_of_mem (Sum.elim T (Q ρ))
              (Finset.mem_univ (Sum.inr j))⟩
          rw [heq]; exact hcond.1.2⟩
      simp only [hnot, ↓reduceIte]
  rw [hLHS]
  simp_rw [hRHS_term]
  rw [Finset.sum_comm, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hw : (L.condOnRandomEvent Q E hrk hpos).weight a =
      (L.weight a * (∑ ρ : R, if E ρ (fun j => hadamardCode a (Q ρ j)) then (1 : ℝ) else 0) /
        Fintype.card R) /
      ((∑ ρ : R, pmfProb (L.toNS.evalTuple (Q ρ)
        ((NonSignalingFn.card_image_le (Q ρ)).trans (by simpa using hrk))) (E ρ)) /
        Fintype.card R) := by
    simp only [condOnRandomEvent, ofWeight]
  rw [hw]
  by_cases ha : P (fun j => hadamardCode a (T j))
  · simp only [ha, true_and, ↓reduceIte]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
  · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero, zero_div]

end LinearNonSignalingFn

end CslibFrontier.Computability.PCP
