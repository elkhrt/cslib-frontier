module

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.MeasureTheory.Constructions.Pi
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Information-Theoretic Salting and Joint-Leakage Bounds

This module formalizes the joint-leakage statistical-distance inequality for i.i.d. product
distributions: given at most `r` bits of leakage `L(X_1, ..., X_g)` from `g` independent copies
drawn from a distribution, the marginal of a uniformly random coordinate `X_i` jointly with the
leakage is within statistical distance `√(r / (2 * g))` of an independent fresh sample.

## Main definitions

* `CslibFrontier.Probability.Salting.iidPMF`: product `PMF` of `g` i.i.d. finite draws.

## Main results

* `CslibFrontier.Probability.Salting.sum_mutualInfo_le_of_map_fst_eq_iidPMF`: subadditivity of
  mutual information across independent coordinates.
* `CslibFrontier.Probability.Salting.salting_pmf`: finite `PMF` joint-leakage statistical-distance
  bound `≤ √(r / (2 * g))`.
* `CslibFrontier.Probability.Salting.integral_mul_log_marginals_le`,
  `CslibFrontier.Probability.Salting.integral_mul_log_pi_marginals_le`: superadditivity of
  relative entropy `∫ f log f` under product probability measures.
* `CslibFrontier.Probability.Salting.density_pinsker_sq`: density form of Pinsker's inequality.
* `CslibFrontier.Probability.Salting.salting_measure`: general measure-theoretic joint-leakage
  bound for arbitrary measurable spaces.
-/

public section

namespace CslibFrontier.Probability.Salting

open Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Cslib.Probability.PMF

/-! ### Finite `PMF` joint-leakage bound -/

/-- Product distribution of `g` i.i.d. draws from a finite distribution `D: PMF α`. -/
noncomputable def iidPMF {α : Type*} [Fintype α] (D : PMF α) (g : ℕ) : PMF (Fin g → α) :=
  match g with
  | 0 => PMF.pure Fin.elim0
  | g + 1 =>
    D.bind fun a => (iidPMF D g).map fun rest => Fin.cons a rest

/-- Base case `g = 0` of `iidPMF`. -/
@[simp] theorem iidPMF_zero {α : Type*} [Fintype α] (D : PMF α) :
    iidPMF D 0 = PMF.pure Fin.elim0 := by
  rfl

/-- Inductive step `g + 1` of `iidPMF`. -/
@[simp] theorem iidPMF_succ {α : Type*} [Fintype α] (D : PMF α) (g : ℕ) :
    iidPMF D (g + 1) = D.bind fun a => (iidPMF D g).map fun rest => Fin.cons a rest := by
  rfl

/-- Marginal of `iidPMF D g` at coordinate `i` is `D`. -/
theorem iidPMF_map_eval {α : Type*} [Fintype α] (D : PMF α) :
    ∀ {g : ℕ} (i : Fin g), (iidPMF D g).map (fun x => x i) = D
  | 0, i => Fin.elim0 i
  | g + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [iidPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_zero]
      have hconst : ∀ a : α, (iidPMF D g).map (fun _ => a) = PMF.pure a := fun a => by
        ext b
        simp only [PMF.map_apply, PMF.pure_apply]
        split_ifs with hba
        · subst hba
          simpa using PMF.tsum_coe (iidPMF D g)
        · simp
      simp_rw [hconst]
      exact PMF.bind_pure D
    · simp only [iidPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_succ]
      rw [PMF.bind_const, iidPMF_map_eval D j]

/-- Coordinate `0` and the tail `(x 1,..., x_g)` of `iidPMF D (g + 1)` are independent. -/
theorem iidPMF_succ_map_head_tail {α : Type*} [Fintype α] (D : PMF α) (g : ℕ) :
    (iidPMF D (g + 1)).map (fun x => (x 0, fun j : Fin g => x j.succ)) =
      D.bind fun a => (iidPMF D g).map (a, ·) := by
  simp only [iidPMF, PMF.map_bind, PMF.map_comp, Function.comp_def, Fin.cons_zero, Fin.cons_succ]

/-- Symmetry of mutual information: `I(B; A) = I(A; B)`. -/
private theorem mutualInfo_swap {α β : Type*} [Finite α] [Finite β] (p : PMF (α × β)) :
    Cslib.Probability.PMF.mutualInfo (p.map Prod.swap) =
      Cslib.Probability.PMF.mutualInfo p := by
  have hL : p.map Prod.swap = p.map fun z => (z.2, z.1) := rfl
  have hR : p = p.map fun z => (z.1, z.2) := (PMF.map_id p).symm
  rw [hL, Cslib.Probability.PMF.mutualInfo_map]
  conv_rhs => rw [hR, Cslib.Probability.PMF.mutualInfo_map]
  have h1 : Cslib.Probability.PMF.entropy (p.map fun z => (z.2, z.1)) =
      Cslib.Probability.PMF.entropy (p.map fun z => (z.1, z.2)) := by
    rw [← hL, ← hR]
    exact Cslib.Probability.PMF.entropy_map_of_injective p Prod.swap_injective
  rw [h1]
  ring

/-- Subadditivity of mutual information for any joint law `(X, W)` whose `X`-marginal is
`g` i.i.d. draws from `D`: `∑ i, I(W; X_i) ≤ I(W; X)`. -/
theorem sum_mutualInfo_le_of_map_fst_eq_iidPMF {α β : Type*} [Fintype α] [Finite β]
    (D : PMF α) :
    ∀ {g : ℕ} (ν : PMF ((Fin g → α) × β)), ν.map Prod.fst = iidPMF D g →
      ∑ i : Fin g, Cslib.Probability.PMF.mutualInfo (ν.map fun z => (z.2, z.1 i)) ≤
        Cslib.Probability.PMF.mutualInfo (ν.map fun z => (z.2, z.1))
  | 0, ν, _ => by
    simp [Cslib.Probability.PMF.mutualInfo_nonneg]
  | g + 1, ν, hfst => by
    let head : (Fin (g + 1) → α) × β → α := fun z => z.1 0
    let tail : (Fin (g + 1) → α) × β → (Fin g → α) := fun z j => z.1 j.succ
    let W : (Fin (g + 1) → α) × β → β := Prod.snd
    have hmain_eq : Cslib.Probability.PMF.mutualInfo (ν.map fun z => (W z, z.1)) =
        Cslib.Probability.PMF.mutualInfo (ν.map fun z => ((tail z, head z), W z)) := by
      have he : Function.Injective (fun x : Fin (g + 1) → α =>
          ((fun j : Fin g => x j.succ), x 0)) := by
        intro x y h
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact congrArg Prod.snd h
        · exact congrFun (congrArg Prod.fst h) j
      have h1 := Cslib.Probability.PMF.mutualInfo_map_congr ν W
        (T := Prod.fst) (T' := fun z => (tail z, head z)) he (fun _ _ => rfl)
      rw [← h1]
      have hs := mutualInfo_swap (ν.map fun z => (W z, (tail z, head z)))
      simpa only [PMF.map_comp, Function.comp_def, Prod.swap_prod_mk] using hs.symm
    have hchain := Cslib.Probability.PMF.mutualInfo_map_prodMk_eq_add ν tail head W
    have hindep : Cslib.Probability.PMF.mutualInfo (ν.map fun z => (tail z, head z)) = 0 := by
      have hht : ν.map (fun z => (head z, tail z)) =
          D.bind fun a => (iidPMF D g).map (a, ·) := by
        have hcomp : ν.map (fun z => (head z, tail z)) =
            (ν.map Prod.fst).map (fun x => (x 0, fun j : Fin g => x j.succ)) := by
          rw [PMF.map_comp]; rfl
        rw [hcomp, hfst, iidPMF_succ_map_head_tail]
      have h0 : Cslib.Probability.PMF.mutualInfo (ν.map fun z => (head z, tail z)) = 0 := by
        rw [hht]; exact Cslib.Probability.PMF.mutualInfo_bind_map_prodMk D (iidPMF D g)
      have hs := mutualInfo_swap (ν.map fun z => (head z, tail z))
      simpa only [PMF.map_comp, Function.comp_def, Prod.swap_prod_mk] using hs.trans h0
    have hcond_symm :
        Cslib.Probability.PMF.condMutualInfo (ν.map fun z => (tail z, head z, W z)) =
        Cslib.Probability.PMF.condMutualInfo (ν.map fun z => (tail z, W z, head z)) := by
      simp only [Cslib.Probability.PMF.condMutualInfo_map]
      have h1 : Cslib.Probability.PMF.entropy (ν.map fun z => (tail z, head z, W z)) =
          Cslib.Probability.PMF.entropy (ν.map fun z => (tail z, W z, head z)) :=
        Cslib.Probability.PMF.entropy_map_eq_of_comp ν
          (e := fun t : (Fin g → α) × β × α => (t.1, t.2.2, t.2.1))
          (fun _ _ h => by
            have h1 := congrArg Prod.fst h
            have h2 := congrArg (fun p => p.2.1) h
            have h3 := congrArg (fun p => p.2.2) h
            exact Prod.ext h1 (Prod.ext h3 h2))
          (fun _ _ => rfl)
      rw [h1]; ring
    have hhead_le : Cslib.Probability.PMF.mutualInfo (ν.map fun z => (W z, head z)) ≤
        Cslib.Probability.PMF.condMutualInfo (ν.map fun z => (tail z, head z, W z)) := by
      have hA := Cslib.Probability.PMF.mutualInfo_map_prodMk_eq_add ν tail W head
      have hB := Cslib.Probability.PMF.mutualInfo_map_prodMk_eq_add ν W tail head
      have hS := Cslib.Probability.PMF.mutualInfo_map_swap_left ν tail W head
      have hnn := Cslib.Probability.PMF.condMutualInfo_nonneg
        (ν.map fun z => (W z, tail z, head z))
      rw [hcond_symm]
      linarith
 -- Induction hypothesis on the tail marginal `ν' = ν.map (fun z => (tail z, W z))`.
    let ν' : PMF ((Fin g → α) × β) := ν.map fun z => (tail z, W z)
    have hfst' : ν'.map Prod.fst = iidPMF D g := by
      have h1 : ν'.map Prod.fst =
          ((ν.map Prod.fst).map (fun x => (x 0, fun j : Fin g => x j.succ))).map Prod.snd := by
        simp only [ν', PMF.map_comp]; rfl
      rw [h1, hfst, iidPMF_succ_map_head_tail]
      have hid : (iidPMF D g).map (fun x => x) = iidPMF D g := PMF.map_id _
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hid, PMF.bind_const]
    have hih := sum_mutualInfo_le_of_map_fst_eq_iidPMF D ν' hfst'
    have hih_eq :
        Cslib.Probability.PMF.mutualInfo (ν'.map fun z => (z.2, z.1)) =
        Cslib.Probability.PMF.mutualInfo (ν.map fun z => (tail z, W z)) := by
      have h1 : (ν'.map fun z => (z.2, z.1)) = (ν.map fun z => (tail z, W z)).map Prod.swap := by
        simp only [ν', PMF.map_comp]; rfl
      rw [h1, mutualInfo_swap]
    have hsum_tail :
        (∑ j : Fin g, Cslib.Probability.PMF.mutualInfo (ν.map fun z => (W z, z.1 j.succ))) =
        ∑ j : Fin g, Cslib.Probability.PMF.mutualInfo (ν'.map fun z => (z.2, z.1 j)) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [ν', PMF.map_comp]; rfl
    rw [Fin.sum_univ_succ, hsum_tail, hmain_eq, hchain, ← hih_eq]
    linarith

/-- **Salting inequality (finite `PMF` form)**:
for `g ≥ 1` i.i.d. random variables `X_1, ..., X_g` from `D`, an independent `Y ~ D`,
a leakage function `L` with codomain of size at most `2 ^ r`, and `i` uniform on `Fin g`,
`Δ((i, X_i, L(X)), (i, Y, L(X))) ≤ √(r / (2 * g))`. -/
theorem salting_pmf {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (D : PMF α) {g r : ℕ} (hg : 0 < g) (hr : Fintype.card β ≤ 2 ^ r)
    (L : (Fin g → α) → β) :
    have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
    let μX := iidPMF D g
    let pReal : PMF (Fin g × α × β) :=
      (Cslib.Probability.PMF.uniformOfFintype (Fin g)).bind fun i => μX.map fun x => (i, x i, L x)
    let pIdeal : PMF (Fin g × α × β) :=
      (Cslib.Probability.PMF.uniformOfFintype (Fin g)).bind fun i =>
        D.bind fun y => (μX.map L).map fun b => (i, y, b)
    dist pReal pIdeal ≤ Real.sqrt ((r : ℝ) / (2 * (g : ℝ))) := by
  intro _ μX pReal pIdeal
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  let ν : PMF ((Fin g → α) × β) := μX.map fun x => (x, L x)
  have hfst : ν.map Prod.fst = μX := by
    rw [PMF.map_comp]
    exact PMF.map_id μX
 -- Step 1: `∑_i I(L(X); X_i) ≤ I(L(X); X) ≤ H(L(X)) ≤ r`.
  have hmi_sum : ∑ i : Fin g,
      Cslib.Probability.PMF.mutualInfo (μX.map fun x => (L x, x i)) ≤ (r : ℝ) := by
    have h1 := sum_mutualInfo_le_of_map_fst_eq_iidPMF D ν hfst
    have h1' : (∑ i : Fin g, Cslib.Probability.PMF.mutualInfo (μX.map fun x => (L x, x i))) =
        ∑ i : Fin g, Cslib.Probability.PMF.mutualInfo (ν.map fun z => (z.2, z.1 i)) := by
      refine sum_congr rfl fun i _ => ?_; simp [ν, PMF.map_comp]; rfl
    have h2 : Cslib.Probability.PMF.mutualInfo (ν.map fun z => (z.2, z.1)) ≤
        Cslib.Probability.PMF.entropy (μX.map L) := by
      have hle := Cslib.Probability.PMF.mutualInfo_le_entropy_map_snd
        (ν.map fun z => (z.1, z.2))
      have hs : (ν.map fun z => (z.1, z.2)).map Prod.snd = μX.map L := by
        simp [ν, PMF.map_comp]; rfl
      rw [hs, ← mutualInfo_swap] at hle
      simpa only [PMF.map_comp, Function.comp_def, Prod.swap_prod_mk] using hle
    have h3 : Cslib.Probability.PMF.entropy (μX.map L) ≤ (r : ℝ) := by
      calc Cslib.Probability.PMF.entropy (μX.map L)
          ≤ Real.logb 2 (univ : Finset β).card :=
            Cslib.Probability.PMF.entropy_le_logb_card_of_support_subset _ (fun _ _ => mem_univ _)
        _ = Real.logb 2 (Fintype.card β : ℝ) := by simp
        _ ≤ Real.logb 2 ((2 ^ r : ℕ) : ℝ) := by
            refine Real.logb_le_logb_of_le (by norm_num) ?_ (by exact_mod_cast hr)
            exact_mod_cast Fintype.card_pos
        _ = (r : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one
            (by norm_num), mul_one]
    linarith
 -- Step 2: Pinsker on each coordinate: `2 * δ_i² ≤ (ln 2) * I(L(X); X_i) ≤ I(L(X); X_i)`.
  let f : Fin g → PMF (α × β) := fun i => μX.map fun x => (x i, L x)
  let h : Fin g → PMF (α × β) := fun _ => D.bind fun y => (μX.map L).map (y, ·)
  have hpinsker : ∀ i : Fin g,
      2 * dist (f i) (h i) ^ 2 ≤
        Cslib.Probability.PMF.mutualInfo (μX.map fun x => (L x, x i)) := by
    intro i
    classical
    let : MeasurableSpace α := ⊤
    let : MeasurableSpace β := ⊤
    let : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
    let : MeasurableSingletonClass β := ⟨fun _ => trivial⟩
    let joint : PMF (β × α) := μX.map fun x => (L x, x i)
    have hmarg1 : joint.map Prod.fst = μX.map L := by simp [joint, PMF.map_comp]; rfl
    have hmarg2 : joint.map Prod.snd = D := by
      have : joint.map Prod.snd = μX.map (fun x => x i) := by simp [joint, PMF.map_comp]; rfl
      rw [this, iidPMF_map_eval D i]
    have hkl := Cslib.Probability.PMF.entropy_map_fst_add_entropy_map_snd_sub_entropy joint
    have hmi_def : Cslib.Probability.PMF.mutualInfo joint =
        Cslib.Probability.PMF.entropy (joint.map Prod.fst) +
          Cslib.Probability.PMF.entropy (joint.map Prod.snd) -
          Cslib.Probability.PMF.entropy joint := by
      have hm := Cslib.Probability.PMF.mutualInfo_map joint Prod.fst Prod.snd
      have hid : (joint.map fun z => (z.1, z.2)) = joint := PMF.map_id joint
      rwa [hid] at hm
    rw [← hmi_def] at hkl
    have hprod_eq :
        ((joint.map Prod.fst).bind fun b => (joint.map Prod.snd).map (b, ·)) =
          (h i).map Prod.swap := by
      rw [hmarg1, hmarg2]
      simp only [h, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.swap_prod_mk]
      ext ⟨b, y⟩
      simp only [PMF.bind_apply, PMF.map_apply]
      rw [tsum_eq_single b]
      · rw [tsum_eq_single y]
        · simp only [↓reduceIte, mul_comm]
          rw [tsum_eq_single y]
          · simp only [Prod.mk.injEq, and_true]
          · intro a ha
            exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun x => by simp [ha.symm])
        · intro a₁ ha₁; simp [ha₁.symm]
      · intro a ha
        exact mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun a₁ => by simp [ha.symm])
    have hdist_eq : dist (f i) (h i) =
        dist joint ((joint.map Prod.fst).bind fun b => (joint.map Prod.snd).map (b, ·)) := by
      rw [hprod_eq]
      have hf_eq : f i = joint.map Prod.swap := by
        simp [f, joint, PMF.map_comp]; rfl
      rw [hf_eq]
      simp only [Cslib.Probability.PMF.dist_eq]
      congr 1
      have hswap_apply : ∀ (q : PMF (β × α)) (z : β × α), (q.map Prod.swap) (Prod.swap z) =
        q z := by
        intro q z
        rw [PMF.map_apply, tsum_eq_single z]
        · simp
        · intro w hw
          have hne : Prod.swap z ≠ Prod.swap w := fun heq => hw (Prod.swap_injective heq).symm
          simp [hne]
      calc ∑ z : α × β, |((joint.map Prod.swap) z).toReal - (h i z).toReal|
          = ∑ z : β × α, |((joint.map Prod.swap) (Prod.swap z)).toReal -
              (h i (Prod.swap z)).toReal| :=
            ((Equiv.prodComm β α).sum_comp _).symm
        _ = ∑ z : β × α, |(joint z).toReal - (((h i).map Prod.swap) z).toReal| := by
            refine sum_congr rfl fun z _ => ?_
            rw [hswap_apply]
            have h2 : ((h i).map Prod.swap) z = h i (Prod.swap z) := by
              rw [PMF.map_apply, tsum_eq_single (Prod.swap z)]
              · simp
              · intro w hw
                have hne : z ≠ Prod.swap w := fun heq => by
                  apply hw
                  simpa using congrArg Prod.swap heq.symm
                simp [hne]
            rw [h2]
    have hsupp := Cslib.Probability.PMF.support_subset_bind_map_prodMk joint
    have hpi := Cslib.Probability.PMF.dist_le_sqrt_toReal_klDiv_div_two hsupp
    have hkl_toReal :
        (klDiv joint.toMeasure
          ((joint.map Prod.fst).bind fun b => (joint.map Prod.snd).map (b, ·)).toMeasure).toReal =
        Real.log 2 * Cslib.Probability.PMF.mutualInfo joint := by
      rw [hkl, ← Cslib.Probability.PMF.toMeasure_bind_pair]
      have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog]
    have hsq_le : dist (f i) (h i) ^ 2 ≤
        Real.log 2 * Cslib.Probability.PMF.mutualInfo joint / 2 := by
      rw [hdist_eq]
      have h1 : dist joint ((joint.map Prod.fst).bind fun b =>
          (joint.map Prod.snd).map (b, ·)) ≤
          Real.sqrt (Real.log 2 * Cslib.Probability.PMF.mutualInfo joint / 2) := by
        rw [← hkl_toReal]
        exact hpi
      have h2 := pow_le_pow_left₀ dist_nonneg h1 2
      have hnn : 0 ≤ Real.log 2 * Cslib.Probability.PMF.mutualInfo joint / 2 :=
        div_nonneg (mul_nonneg (Real.log_nonneg (by norm_num))
          (Cslib.Probability.PMF.mutualInfo_nonneg _)) (by norm_num)
      rwa [Real.sq_sqrt hnn] at h2
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hmi_nn := Cslib.Probability.PMF.mutualInfo_nonneg joint
    nlinarith
 -- Step 3: Jensen's inequality via `dist_bind_pair_sq_le`.
  have hreal_eq : pReal =
    (Cslib.Probability.PMF.uniformOfFintype (Fin g)).bind fun i => (f i).map (i, ·) := by
    refine congrArg (PMF.bind (Cslib.Probability.PMF.uniformOfFintype (Fin g))) (funext fun i => ?_)
    simp [f, PMF.map_comp]; rfl
  have hideal_eq : pIdeal =
    (Cslib.Probability.PMF.uniformOfFintype (Fin g)).bind fun i => (h i).map (i, ·) := by
    refine congrArg (PMF.bind (Cslib.Probability.PMF.uniformOfFintype (Fin g))) (funext fun i => ?_)
    simp [h, PMF.map_bind, PMF.map_comp]; rfl
  have hjensen :=
    Cslib.Probability.PMF.dist_bind_pair_sq_le (Cslib.Probability.PMF.uniformOfFintype (Fin g)) f h
  rw [← hreal_eq, ← hideal_eq] at hjensen
  have hsum_dist :
      (∑ i : Fin g,
        ((Cslib.Probability.PMF.uniformOfFintype (Fin g)) i).toReal * dist (f i) (h i) ^ 2) ≤
        (r : ℝ) / (2 * (g : ℝ)) := by
    have hunif : ∀ i : Fin g, ((Cslib.Probability.PMF.uniformOfFintype (Fin g)) i).toReal =
      (g : ℝ)⁻¹ := fun i => by
      simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
    simp_rw [hunif, ← mul_sum]
    have hsum_le : ∑ i : Fin g, dist (f i) (h i) ^ 2 ≤ (r : ℝ) / 2 := by
      have := Finset.sum_le_sum fun i (_ : i ∈ univ) => hpinsker i
      rw [← mul_sum] at this
      linarith
    calc (g : ℝ)⁻¹ * ∑ i : Fin g, dist (f i) (h i) ^ 2
        ≤ (g : ℝ)⁻¹ * ((r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg g))
      _ = (r : ℝ) / (2 * (g : ℝ)) := by ring
  exact Real.le_sqrt_of_sq_le (hjensen.trans hsum_dist)

/-! ### General probability-measure joint-leakage bound -/

/-- Two-factor density superadditivity of `∫ f log f`: for any bounded measurable density `f ≥ 0`
on `(α × γ, μ × η)` with `∫ f = 1`, the marginal densities `f₁, f₂` satisfy
`∫ f₁ log f₁ dμ + ∫ f₂ log f₂ dη ≤ ∫ f log f d(μ × η)`. -/
theorem integral_mul_log_marginals_le {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ : Measure α) (η : Measure γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {f : α × γ → ℝ} {B : ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_le : ∀ z, f z ≤ B) (hf_int : ∫ z, f z ∂(μ.prod η) = 1) :
    let f₁ : α → ℝ := fun a => ∫ c, f (a, c) ∂η
    let f₂ : γ → ℝ := fun c => ∫ a, f (a, c) ∂μ
    (∫ a, f₁ a * Real.log (f₁ a) ∂μ) + (∫ c, f₂ c * Real.log (f₂ c) ∂η) ≤
      ∫ z, f z * Real.log (f z) ∂(μ.prod η) := by
  intro f₁ f₂
  have hB : 0 ≤ B := (hf_nonneg (Classical.choice (by
    by_contra h
    have hemp : IsEmpty (α × γ) := not_nonempty_iff.mp h
    have : ∫ z, f z ∂(μ.prod η) = 0 := by rw [Measure.eq_zero_of_isEmpty (μ.prod η)]; simp
    linarith))).trans (hf_le _)
 -- Helper: `x ↦ x * log x` is bounded on `[0, B]` by `max 1 (B * |log B| + 1)`.
  have hmul_log_bound : ∀ x : ℝ, 0 ≤ x → x ≤ B →
      ‖x * Real.log x‖ ≤ max 1 (B * |Real.log B| + 1) := by
    intro x hx0 hxB
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0]
    by_cases hx1 : x ≤ 1
    · have h1 : x * |Real.log x| ≤ 1 := by
        by_cases hx0' : x = 0
        · simp [hx0']
        · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
          rw [abs_of_nonpos (Real.log_nonpos hx0 hx1)]
          have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
          rw [Real.log_inv] at h
          have hm := mul_le_mul_of_nonneg_left h hx0
          have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0'
          nlinarith
      exact h1.trans (le_max_left _ _)
    · push Not at hx1
      have hlog_pos : 0 ≤ Real.log x := Real.log_nonneg hx1.le
      rw [abs_of_nonneg hlog_pos]
      have hle : Real.log x ≤ Real.log B := Real.log_le_log (by linarith) hxB
      have hle2 : Real.log B ≤ |Real.log B| := le_abs_self _
      have : x * Real.log x ≤ B * |Real.log B| :=
        mul_le_mul hxB (hle.trans hle2) hlog_pos hB
      linarith [le_max_right (1 : ℝ) (B * |Real.log B| + 1)]
  have hfi : Integrable f (μ.prod η) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf_nonneg z)]; exact hf_le z)
  have hf₁_meas : StronglyMeasurable f₁ :=
    StronglyMeasurable.integral_prod_right (f := fun a c => f (a, c)) hf_meas.stronglyMeasurable
  have hf₂_meas : StronglyMeasurable f₂ :=
    StronglyMeasurable.integral_prod_left (f := fun a c => f (a, c)) hf_meas.stronglyMeasurable
  have hf₁_nonneg : ∀ a, 0 ≤ f₁ a := fun a => integral_nonneg fun c => hf_nonneg (a, c)
  have hf₂_nonneg : ∀ c, 0 ≤ f₂ c := fun c => integral_nonneg fun a => hf_nonneg (a, c)
  have hf₁_le' : ∀ a, f₁ a ≤ B := fun a => by
    have hint : Integrable (fun c => f (a, c)) η :=
      Integrable.of_bound (hf_meas.comp (measurable_prodMk_left)).aestronglyMeasurable B
        (ae_of_all _ fun c => by rw [Real.norm_of_nonneg (hf_nonneg _)]; exact hf_le _)
    calc ∫ c, f (a, c) ∂η ≤ ∫ _, B ∂η := integral_mono hint (integrable_const B) (fun c => hf_le _)
      _ = B := by simp
  have hf₂_le' : ∀ c, f₂ c ≤ B := fun c => by
    have hint : Integrable (fun a => f (a, c)) μ :=
      Integrable.of_bound (hf_meas.comp (measurable_prodMk_right)).aestronglyMeasurable B
        (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hf_nonneg _)]; exact hf_le _)
    calc ∫ a, f (a, c) ∂μ ≤ ∫ _, B ∂μ := integral_mono hint (integrable_const B) (fun a => hf_le _)
      _ = B := by simp
  have hint_f₁ : ∫ a, f₁ a ∂μ = 1 := by rw [← hf_int, integral_prod _ hfi]
  have hint_f₂ : ∫ c, f₂ c ∂η = 1 := by rw [← hf_int, integral_prod_symm _ hfi]
  have hflf_int : Integrable (fun z => f z * Real.log (f z)) (μ.prod η) :=
    Integrable.of_bound (hf_meas.mul (hf_meas.log)).aestronglyMeasurable
      (max 1 (B * |Real.log B| + 1))
      (ae_of_all _ fun z => hmul_log_bound (f z) (hf_nonneg z) (hf_le z))
  have hf₁lf₁_int : Integrable (fun a => f₁ a * Real.log (f₁ a)) μ :=
    Integrable.of_bound
      (hf₁_meas.mul hf₁_meas.measurable.log.stronglyMeasurable).aestronglyMeasurable
      (max 1 (B * |Real.log B| + 1))
      (ae_of_all _ fun a => hmul_log_bound (f₁ a) (hf₁_nonneg a) (hf₁_le' a))
  have hf₂lf₂_int : Integrable (fun c => f₂ c * Real.log (f₂ c)) η :=
    Integrable.of_bound
      (hf₂_meas.mul hf₂_meas.measurable.log.stronglyMeasurable).aestronglyMeasurable
      (max 1 (B * |Real.log B| + 1))
      (ae_of_all _ fun c => hmul_log_bound (f₂ c) (hf₂_nonneg c) (hf₂_le' c))
 -- Apply the `δ`-regularization trick for every `δ > 0`.
  suffices hdelta : ∀ δ : ℝ, 0 < δ →
      (∫ a, f₁ a * Real.log (f₁ a) ∂μ) + (∫ c, f₂ c * Real.log (f₂ c) ∂η) -
        (∫ z, f z * Real.log (f z) ∂(μ.prod η)) ≤ 2 * δ + δ ^ 2 by
    by_contra hgt
    push Not at hgt
    set gap := (∫ a, f₁ a * Real.log (f₁ a) ∂μ) + (∫ c, f₂ c * Real.log (f₂ c) ∂η) -
      (∫ z, f z * Real.log (f z) ∂(μ.prod η))
    have hgap : 0 < gap := sub_pos.mpr hgt
    let δ := min 1 (gap / 4)
    have hδpos : 0 < δ := lt_min one_pos (by linarith)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδg : δ ≤ gap / 4 := min_le_right _ _
    have h := hdelta δ hδpos
    nlinarith
  intro δ hδ
  let g₁ : α → ℝ := fun a => max (f₁ a) δ
  let g₂ : γ → ℝ := fun c => max (f₂ c) δ
  have hg₁_pos : ∀ a, 0 < g₁ a := fun a => lt_of_lt_of_le hδ (le_max_right _ _)
  have hg₂_pos : ∀ c, 0 < g₂ c := fun c => lt_of_lt_of_le hδ (le_max_right _ _)
  have hg₁_le : ∀ a, g₁ a ≤ B + δ := fun a => max_le ((hf₁_le' a).trans (by linarith)) (by linarith)
  have hg₂_le : ∀ c, g₂ c ≤ B + δ := fun c => max_le ((hf₂_le' c).trans (by linarith)) (by linarith)
  have hlog_bound : ∀ u : ℝ, δ ≤ u → u ≤ B + δ →
      |Real.log u| ≤ max |Real.log δ| |Real.log (B + δ)| := by
    intro u hdu huB
    have h1 : Real.log δ ≤ Real.log u := Real.log_le_log hδ hdu
    have h2 : Real.log u ≤ Real.log (B + δ) := Real.log_le_log (lt_of_lt_of_le hδ hdu) huB
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log δ), le_max_left |Real.log δ| |Real.log (B + δ)|]
    · linarith [le_abs_self (Real.log (B + δ)), le_max_right |Real.log δ| |Real.log (B + δ)|]
  set M := max |Real.log δ| |Real.log (B + δ)|
  have hint_fg₁ : Integrable (fun z : α × γ => f z * Real.log (g₁ z.1)) (μ.prod η) :=
    Integrable.of_bound
      (hf_meas.mul
        ((hf₁_meas.measurable.max measurable_const).log.comp measurable_fst)).aestronglyMeasurable
      (B * M)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg z)]
        exact mul_le_mul (hf_le z) (hlog_bound (g₁ z.1) (le_max_right _ _) (hg₁_le z.1))
          (abs_nonneg _) hB)
  have hint_fg₂ : Integrable (fun z : α × γ => f z * Real.log (g₂ z.2)) (μ.prod η) :=
    Integrable.of_bound
      (hf_meas.mul
        ((hf₂_meas.measurable.max measurable_const).log.comp measurable_snd)).aestronglyMeasurable
      (B * M)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg z)]
        exact mul_le_mul (hf_le z) (hlog_bound (g₂ z.2) (le_max_right _ _) (hg₂_le z.2))
          (abs_nonneg _) hB)
  have hint_g₁g₂ : Integrable (fun z : α × γ => g₁ z.1 * g₂ z.2) (μ.prod η) :=
    Integrable.of_bound
      (((hf₁_meas.measurable.max measurable_const).comp measurable_fst).mul
       ((hf₂_meas.measurable.max measurable_const).comp measurable_snd)).aestronglyMeasurable
      ((B + δ) * (B + δ))
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (mul_nonneg (hg₁_pos z.1).le (hg₂_pos z.2).le)]
        exact mul_le_mul (hg₁_le z.1) (hg₂_le z.2) (hg₂_pos z.2).le (by linarith))
 -- Pointwise bound: `f(z) log(g₁ z.1) + f(z) log(g₂ z.2) - f(z) log(f z) ≤ g₁ z.1 g₂ z.2 - f z`.
  have hpt : ∀ z : α × γ,
      f z * Real.log (g₁ z.1) + f z * Real.log (g₂ z.2) - f z * Real.log (f z) ≤
        g₁ z.1 * g₂ z.2 - f z := by
    intro z
    by_cases hfz : f z = 0
    · simp only [hfz, zero_mul, add_zero, sub_zero]
      exact mul_nonneg (hg₁_pos z.1).le (hg₂_pos z.2).le
    · have hfpos : 0 < f z := lt_of_le_of_ne (hf_nonneg z) (Ne.symm hfz)
      have hu : 0 < g₁ z.1 * g₂ z.2 / f z :=
        div_pos (mul_pos (hg₁_pos z.1) (hg₂_pos z.2)) hfpos
      have hlog := Real.log_le_sub_one_of_pos hu
      rw [Real.log_div (mul_pos (hg₁_pos z.1) (hg₂_pos z.2)).ne' hfpos.ne',
        Real.log_mul (hg₁_pos z.1).ne' (hg₂_pos z.2).ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hfpos.le
      have hcancel : f z * (g₁ z.1 * g₂ z.2 / f z - 1) = g₁ z.1 * g₂ z.2 - f z := by
        field_simp [hfpos.ne']
      linarith
  have hint_lhs : ∫ z, (f z * Real.log (g₁ z.1) + f z * Real.log (g₂ z.2) - f z * Real.log (f z))
      ∂(μ.prod η) ≤ ∫ z, (g₁ z.1 * g₂ z.2 - f z) ∂(μ.prod η) :=
    integral_mono ((hint_fg₁.add hint_fg₂).sub hflf_int) (hint_g₁g₂.sub hfi) hpt
  have hsub1 : ∫ z, (f z * Real.log (g₁ z.1) + f z * Real.log (g₂ z.2) - f z * Real.log (f z))
      ∂(μ.prod η) = (∫ z, f z * Real.log (g₁ z.1) ∂(μ.prod η)) +
        (∫ z, f z * Real.log (g₂ z.2) ∂(μ.prod η)) - ∫ z, f z * Real.log (f z) ∂(μ.prod η) := by
    have ha := integral_add hint_fg₁ hint_fg₂
    have hs := integral_sub (hint_fg₁.add hint_fg₂) hflf_int
    dsimp [Pi.add_apply, Pi.sub_apply] at ha hs
    linarith
  have hsub2 : ∫ z, (g₁ z.1 * g₂ z.2 - f z) ∂(μ.prod η) =
      (∫ z, g₁ z.1 * g₂ z.2 ∂(μ.prod η)) - 1 := by
    have hs := integral_sub hint_g₁g₂ hfi
    linarith
  rw [hsub1, hsub2] at hint_lhs
  have h1_eq : ∫ z, f z * Real.log (g₁ z.1) ∂(μ.prod η) = ∫ a, f₁ a * Real.log (g₁ a) ∂μ := by
    rw [integral_prod _ hint_fg₁]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    change ∫ c, f (a, c) * Real.log (g₁ a) ∂η = (∫ c, f (a, c) ∂η) * Real.log (g₁ a)
    rw [integral_mul_const]
  have h2_eq : ∫ z, f z * Real.log (g₂ z.2) ∂(μ.prod η) = ∫ c, f₂ c * Real.log (g₂ c) ∂η := by
    rw [integral_prod_symm _ hint_fg₂]
    refine integral_congr_ae (ae_of_all _ fun c => ?_)
    change ∫ a, f (a, c) * Real.log (g₂ c) ∂μ = (∫ a, f (a, c) ∂μ) * Real.log (g₂ c)
    rw [integral_mul_const]
  have h1_le : ∫ a, f₁ a * Real.log (f₁ a) ∂μ ≤ ∫ a, f₁ a * Real.log (g₁ a) ∂μ := by
    have hg₁_int : Integrable (fun a => f₁ a * Real.log (g₁ a)) μ :=
      Integrable.of_bound
        (hf₁_meas.mul
          (hf₁_meas.measurable.max measurable_const).log.stronglyMeasurable).aestronglyMeasurable
        (B * M)
        (ae_of_all _ fun a => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₁_nonneg a)]
          exact mul_le_mul (hf₁_le' a) (hlog_bound (g₁ a) (le_max_right _ _) (hg₁_le a))
            (abs_nonneg _) hB)
    refine integral_mono hf₁lf₁_int hg₁_int fun a => ?_
    by_cases ha : f₁ a = 0
    · simp [ha]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (lt_of_le_of_ne (hf₁_nonneg a) (Ne.symm ha)) (le_max_left _ _))
        (hf₁_nonneg a)
  have h2_le : ∫ c, f₂ c * Real.log (f₂ c) ∂η ≤ ∫ c, f₂ c * Real.log (g₂ c) ∂η := by
    have hg₂_int : Integrable (fun c => f₂ c * Real.log (g₂ c)) η :=
      Integrable.of_bound
        (hf₂_meas.mul
          (hf₂_meas.measurable.max measurable_const).log.stronglyMeasurable).aestronglyMeasurable
        (B * M)
        (ae_of_all _ fun c => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf₂_nonneg c)]
          exact mul_le_mul (hf₂_le' c) (hlog_bound (g₂ c) (le_max_right _ _) (hg₂_le c))
            (abs_nonneg _) hB)
    refine integral_mono hf₂lf₂_int hg₂_int fun c => ?_
    by_cases hc : f₂ c = 0
    · simp [hc]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (lt_of_le_of_ne (hf₂_nonneg c) (Ne.symm hc)) (le_max_left _ _))
        (hf₂_nonneg c)
  have hprod_le : ∫ z, g₁ z.1 * g₂ z.2 ∂(μ.prod η) ≤ (1 + δ) * (1 + δ) := by
    rw [integral_prod_mul g₁ g₂]
    have hg₁_i : Integrable g₁ μ :=
      Integrable.of_bound (hf₁_meas.measurable.max measurable_const).aestronglyMeasurable (B + δ)
        (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hg₁_pos a).le]; exact hg₁_le a)
    have hg₂_i : Integrable g₂ η :=
      Integrable.of_bound (hf₂_meas.measurable.max measurable_const).aestronglyMeasurable (B + δ)
        (ae_of_all _ fun c => by rw [Real.norm_of_nonneg (hg₂_pos c).le]; exact hg₂_le c)
    have h1 : ∫ a, g₁ a ∂μ ≤ 1 + δ := by
      have hf₁_i : Integrable f₁ μ :=
        Integrable.of_bound hf₁_meas.aestronglyMeasurable B
          (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hf₁_nonneg a)]; exact hf₁_le' a)
      calc ∫ a, g₁ a ∂μ ≤ ∫ a, (f₁ a + δ) ∂μ :=
            integral_mono hg₁_i (hf₁_i.add (integrable_const δ)) fun a =>
              max_le (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_left (hf₁_nonneg a))
        _ = 1 + δ := by rw [integral_add hf₁_i (integrable_const δ), hint_f₁]; simp
    have h2 : ∫ c, g₂ c ∂η ≤ 1 + δ := by
      have hf₂_i : Integrable f₂ η :=
        Integrable.of_bound hf₂_meas.aestronglyMeasurable B
          (ae_of_all _ fun c => by rw [Real.norm_of_nonneg (hf₂_nonneg c)]; exact hf₂_le' c)
      calc ∫ c, g₂ c ∂η ≤ ∫ c, (f₂ c + δ) ∂η :=
            integral_mono hg₂_i (hf₂_i.add (integrable_const δ)) fun c =>
              max_le (le_add_of_nonneg_right hδ.le) (le_add_of_nonneg_left (hf₂_nonneg c))
        _ = 1 + δ := by rw [integral_add hf₂_i (integrable_const δ), hint_f₂]; simp
    exact mul_le_mul h1 h2 (integral_nonneg fun c => (hg₂_pos c).le) (by linarith)
  rw [h1_eq, h2_eq] at hint_lhs
  linarith

/-- Elementary density Pinsker inequality: for any `x ≥ 0`,
`3 * (x - 1)² ≤ (2 * x + 4) * (x * log x - x + 1)`. -/
private theorem three_mul_sq_sub_one_le (x : ℝ) (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 ≤ (2 * x + 4) * (x * Real.log x - x + 1) := by
  by_cases hx0 : x = 0
  · subst hx0; norm_num
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
 -- Define `g t = (2t + 4) * (t * log t - t + 1) - 3 * (t - 1)²` and show `g' t` has sign `t - 1`.
 -- We prove `log t ≥ 2 * (t - 1) / (t + 1)` for `t ≥ 1` and `≤` for `0 < t ≤ 1`.
  have hlog_ineq : ∀ t : ℝ, 0 < t →
      (1 ≤ t → 2 * (t - 1) / (t + 1) ≤ Real.log t) ∧
      (t ≤ 1 → Real.log t ≤ 2 * (t - 1) / (t + 1)) := by
    intro t ht
    let h : ℝ → ℝ := fun u => Real.log u - 2 * (u - 1) / (u + 1)
    have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt h ((u - 1) ^ 2 / (u * (u + 1) ^ 2)) u := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt hu
      have hu1 : u + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hu]
      have hd1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0
      have hd2 : HasDerivAt (fun u => 2 * (u - 1) / (u + 1)) (4 / (u + 1) ^ 2) u := by
        have hnum : HasDerivAt (fun u => 2 * (u - 1)) 2 u := by
          simpa using (hasDerivAt_id u |>.sub_const 1).const_mul 2
        have hden : HasDerivAt (fun u => u + 1) 1 u := by
          simpa using (hasDerivAt_id u).add_const 1
        convert hnum.div hden hu1 using 1
        field_simp [hu1]; ring
      convert hd1.sub hd2 using 1
      field_simp [hu0, hu1]; ring
    have hmono : MonotoneOn h (Set.Ioi (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
      · exact ContinuousOn.sub (Real.continuousOn_log.mono (fun u hu => ne_of_gt hu))
          (ContinuousOn.div (by fun_prop) (by fun_prop)
            (fun u hu => by linarith [Set.mem_Ioi.mp hu]))
      · intro u hu
        rw [interior_Ioi] at hu
        exact (hderiv u hu).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ioi] at hu
        rw [(hderiv u hu).deriv]
        have : 0 < u := hu
        positivity
    constructor
    · intro ht1
      have h1 : h 1 ≤ h t := hmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr ht) ht1
      simp only [h, Real.log_one, sub_self, mul_zero, zero_div] at h1
      linarith
    · intro ht1
      have h1 : h t ≤ h 1 := hmono (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr one_pos) ht1
      simp only [h, Real.log_one, sub_self, mul_zero, zero_div] at h1
      linarith
 -- Now `g'(t) = 4 * (t + 1) * (log t - 2 * (t - 1) / (t + 1))` has the same sign as `t - 1`!
  let g : ℝ → ℝ := fun t => (2 * t + 4) * (t * Real.log t - t + 1) - 3 * (t - 1) ^ 2
  have hgderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (4 * (t + 1) * (Real.log t - 2 * (t - 1) / (t + 1))) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hd_tlog : HasDerivAt (fun u => u * Real.log u - u + 1) (Real.log t) t := by
      have h1 : HasDerivAt (fun u => u * Real.log u) (1 * Real.log t + t * t⁻¹) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
      have h2 : HasDerivAt (fun u => u * Real.log u - u + 1) (1 * Real.log t + t * t⁻¹ - 1) t :=
        (h1.sub (hasDerivAt_id t)).add_const 1
      convert h2 using 1
      rw [one_mul, mul_inv_cancel₀ ht0]; ring
    have hd_2t4 : HasDerivAt (fun u => 2 * u + 4) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).add_const 4
    have hd_sq : HasDerivAt (fun u => 3 * (u - 1) ^ 2) (6 * (t - 1)) t := by
      have h1 : HasDerivAt (fun u => (u - 1) * (u - 1)) (1 * (t - 1) + (t - 1) * 1) t :=
        ((hasDerivAt_id t).sub_const 1).mul ((hasDerivAt_id t).sub_const 1)
      have h1' : HasDerivAt (fun u => (u - 1) ^ 2) (2 * (t - 1)) t := by
        have heq : (fun u : ℝ => (u - 1) ^ 2) = fun u => (u - 1) * (u - 1) := by ext u; ring
        rw [heq]; convert h1 using 1; ring
      convert h1'.const_mul 3 using 1; ring
    convert (hd_2t4.mul hd_tlog).sub hd_sq using 1
    field_simp [ht1]; ring
  have hg_nonneg : 0 ≤ g x := by
    rcases le_total 1 x with hx1 | hx1
    · have hmono : MonotoneOn g (Set.Ici (1 : ℝ)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · exact ContinuousOn.sub
            (ContinuousOn.mul (by fun_prop)
              (((continuousOn_id.mul (Real.continuousOn_log.mono
                (fun u hu => by
                  have h1 : (1 : ℝ) ≤ u := hu
                  exact ne_of_gt (by linarith)))).sub continuousOn_id).add
                continuousOn_const))
            (by fun_prop)
        · intro u hu
          rw [interior_Ici] at hu
          have hu1 : (1 : ℝ) < u := hu
          exact (hgderiv u (Set.mem_Ioi.mpr (by linarith))).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          have hu1 : (1 : ℝ) < u := hu
          have hu0 : 0 < u := by linarith
          rw [(hgderiv u hu0).deriv]
          have hli := (hlog_ineq u hu0).1 (le_of_lt hu1)
          have : 0 ≤ 4 * (u + 1) := by linarith
          nlinarith
      have h1 := hmono (Set.self_mem_Ici) hx1 hx1
      have hg1 : g 1 = 0 := by simp [g]
      linarith
    · have hanti : AntitoneOn g (Set.Ioc (0 : ℝ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · exact ContinuousOn.sub
            (ContinuousOn.mul (by fun_prop)
              (((continuousOn_id.mul (Real.continuousOn_log.mono
                (fun u hu => ne_of_gt (Set.mem_Ioc.mp hu).1))).sub continuousOn_id).add
                continuousOn_const))
            (by fun_prop)
        · intro u hu
          rw [interior_Ioc] at hu
          exact (hgderiv u hu.1).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          rw [(hgderiv u hu.1).deriv]
          have hli := (hlog_ineq u hu.1).2 (le_of_lt hu.2)
          have : 0 ≤ 4 * (u + 1) := by linarith [hu.1]
          nlinarith
      have h1 := hanti ⟨hxpos, hx1⟩ (Set.right_mem_Ioc.mpr one_pos) hx1
      have hg1 : g 1 = 0 := by simp [g]
      linarith
  simp only [g] at hg_nonneg
  linarith

/-- Pinsker inequality for a bounded measurable density `f ≥ 0` with `∫ f dμ = 1`:
`(∫ |f - 1| dμ)² ≤ 2 * ∫ f log f dμ`. -/
theorem density_pinsker_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ} {B : ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ a, 0 ≤ f a) (hf_le : ∀ a, f a ≤ B)
    (hf_int : ∫ a, f a ∂μ = 1) :
    (∫ a, |f a - 1| ∂μ) ^ 2 ≤ 2 * ∫ a, f a * Real.log (f a) ∂μ := by
  have hB : 0 ≤ B := (hf_nonneg (Classical.choice (by
    by_contra h
    have hemp : IsEmpty α := not_nonempty_iff.mp h
    have : ∫ a, f a ∂μ = 0 := by simp [Measure.eq_zero_of_isEmpty]
    linarith))).trans (hf_le _)
  have hfi : Integrable f μ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable B
      (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hf_nonneg a)]; exact hf_le a)
  have hu_pos : ∀ a, 0 < 2 * f a + 4 := fun a => by linarith [hf_nonneg a]
  have h1 : Integrable (fun a => (f a - 1) ^ 2 / (2 * f a + 4)) μ :=
    Integrable.of_bound ((hf_meas.sub measurable_const).pow_const 2 |>.div
      ((hf_meas.const_mul 2).add measurable_const)).aestronglyMeasurable ((B + 1) ^ 2 / 4)
      (ae_of_all _ fun a => by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hu_pos a).le)]
        refine div_le_div₀ (by positivity) ?_ (by norm_num) (by linarith [hf_nonneg a])
        have h1 : |f a - 1| ≤ B + 1 := by
          rw [abs_le]; constructor <;> linarith [hf_nonneg a, hf_le a]
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2)
  have h2 : Integrable (fun a => 2 * f a + 4) μ :=
    (hfi.const_mul 2).add (integrable_const 4)
 -- Cauchy-Schwarz via `0 ≤ ∫ (t * A - B)² dμ` for `A = √(2f+4)`, `B = |f-1|/√(2f+4)`.
  have hcs : (∫ a, |f a - 1| ∂μ) ^ 2 ≤
      (∫ a, (f a - 1) ^ 2 / (2 * f a + 4) ∂μ) * (∫ a, (2 * f a + 4) ∂μ) := by
    set X := ∫ a, (2 * f a + 4) ∂μ
    set Y := ∫ a, (f a - 1) ^ 2 / (2 * f a + 4) ∂μ
    set Z := ∫ a, |f a - 1| ∂μ
    have hX_pos : 0 < X := by
      have : X = 6 := by
        simp only [X]
        rw [integral_add (hfi.const_mul 2) (integrable_const 4), integral_const_mul, hf_int]
        simp; norm_num
      linarith
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * X - 2 * t * Z + Y := by
      intro t
      have hint_abs : Integrable (fun a => |f a - 1|) μ := (hfi.sub (integrable_const 1)).abs
      have hcomb : Integrable (fun a =>
          t ^ 2 * (2 * f a + 4) - 2 * t * |f a - 1| + (f a - 1) ^ 2 / (2 * f a + 4)) μ :=
        ((h2.const_mul (t ^ 2)).sub (hint_abs.const_mul (2 * t))).add h1
      have hnn : 0 ≤ ∫ a, (t ^ 2 * (2 * f a + 4) - 2 * t * |f a - 1| +
          (f a - 1) ^ 2 / (2 * f a + 4)) ∂μ := by
        refine integral_nonneg fun a => ?_
        dsimp only
        have hpos := hu_pos a
        have hsq : 0 ≤ (t * Real.sqrt (2 * f a + 4) - |f a - 1| / Real.sqrt (2 * f a + 4)) ^ 2 :=
          sq_nonneg _
        have hsr : Real.sqrt (2 * f a + 4) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hexp : (t * Real.sqrt (2 * f a + 4) - |f a - 1| / Real.sqrt (2 * f a + 4)) ^ 2 =
            t ^ 2 * (2 * f a + 4) - 2 * t * |f a - 1| + (f a - 1) ^ 2 / (2 * f a + 4) := by
          rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt hpos.le, sq_abs]
          field_simp [hsr]
        rw [← hexp]
        exact hsq
      have ha1 := integral_add ((h2.const_mul (t ^ 2)).sub (hint_abs.const_mul (2 * t))) h1
      have hs1 := integral_sub (h2.const_mul (t ^ 2)) (hint_abs.const_mul (2 * t))
      have hc1 := integral_const_mul (t ^ 2) (fun a => 2 * f a + 4) (μ := μ)
      have hc2 := integral_const_mul (2 * t) (fun a => |f a - 1|) (μ := μ)
      dsimp [Pi.add_apply, Pi.sub_apply] at ha1 hs1
      linarith
    have hq := hquad (Z / X)
    have hcancel : (Z / X) ^ 2 * X - 2 * (Z / X) * Z + Y = Y - Z ^ 2 / X := by
      field_simp [hX_pos.ne']; ring
    rw [hcancel] at hq
    have hle : Z ^ 2 / X ≤ Y := sub_nonneg.mp hq
    exact (div_le_iff₀ hX_pos).mp hle
  have hX6 : ∫ a, (2 * f a + 4) ∂μ = 6 := by
    rw [integral_add (hfi.const_mul 2) (integrable_const 4), integral_const_mul, hf_int]
    simp; norm_num
  have hflf : Integrable (fun a => f a * Real.log (f a)) μ := by
    refine Integrable.of_bound (hf_meas.mul hf_meas.log).aestronglyMeasurable
      (max 1 (B * |Real.log B| + 1)) (ae_of_all _ fun a => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg a)]
    by_cases h1' : f a ≤ 1
    · refine le_trans ?_ (le_max_left _ _)
      by_cases h0 : f a = 0
      · simp [h0]
      · have hpos : 0 < f a := lt_of_le_of_ne (hf_nonneg a) (Ne.symm h0)
        rw [abs_of_nonpos (Real.log_nonpos (hf_nonneg a) h1')]
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
        rw [Real.log_inv] at h
        have hm := mul_le_mul_of_nonneg_left h (hf_nonneg a)
        have hxinv : f a * (f a)⁻¹ = 1 := mul_inv_cancel₀ h0
        nlinarith
    · push Not at h1'
      have hlp : 0 ≤ Real.log (f a) := Real.log_nonneg h1'.le
      rw [abs_of_nonneg hlp]
      have : f a * Real.log (f a) ≤ B * |Real.log B| :=
        mul_le_mul (hf_le a) ((Real.log_le_log (by linarith) (hf_le a)).trans (le_abs_self _))
          hlp hB
      linarith [le_max_right (1 : ℝ) (B * |Real.log B| + 1)]
  have hY : ∫ a, (f a - 1) ^ 2 / (2 * f a + 4) ∂μ ≤ (1 / 3 : ℝ) * ∫ a, f a * Real.log (f a) ∂μ := by
    have hpt : ∀ a,
        (f a - 1) ^ 2 / (2 * f a + 4) ≤ (1 / 3 : ℝ) * (f a * Real.log (f a) - f a + 1) := by
      intro a
      rw [div_le_iff₀ (hu_pos a)]
      have h3 := three_mul_sq_sub_one_le (f a) (hf_nonneg a)
      linarith
    have hle := integral_mono h1 (((hflf.sub hfi).add (integrable_const 1)).const_mul (1 / 3)) hpt
    have ha1 := integral_add (hflf.sub hfi) (integrable_const (1 : ℝ))
    have hs1 := integral_sub hflf hfi
    have hc1 := integral_const_mul (1 / 3 : ℝ) (fun a => f a * Real.log (f a) - f a + 1) (μ := μ)
    dsimp [Pi.add_apply, Pi.sub_apply] at ha1 hs1 hle
    have hconst1 : ∫ _ : α, (1 : ℝ) ∂μ = 1 := by simp
    linarith
  rw [hX6] at hcs
  linarith

/-- Helper: updating a single coordinate of a measurable `Fin n`-indexed family is measurable. -/
private theorem measurable_fun_update {γ α : Type*} [MeasurableSpace γ] [MeasurableSpace α]
    {n : ℕ} {f : γ → Fin n → α} {g : γ → α} (hf : Measurable f) (i : Fin n) (hg : Measurable g) :
    Measurable (fun c => Function.update (f c) i (g c)) := by
  refine measurable_pi_iff.mpr fun j => ?_
  by_cases hji : j = i
  · subst hji; simpa using hg
  · simp only [Function.update_of_ne hji]
    exact (measurable_pi_apply j).comp hf

/-- `g`-coordinate density superadditivity of `∫ f log f` on `Measure.pi`:
for any bounded measurable density `f ≥ 0` on `Fin g → α` with `∫ f = 1`, its coordinate
marginals `f_i a := ∫ x, f (Function.update x i a) dν` satisfy
`∑ i : Fin g, ∫ a, f_i a * log (f_i a) dμ ≤ ∫ x, f x * log (f x) dν`. -/
theorem integral_mul_log_pi_marginals_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ {g : ℕ} {f : (Fin g → α) → ℝ} {B : ℝ},
      Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ B) →
      (∫ x, f x ∂(Measure.pi fun _ : Fin g => μ) = 1) →
      ∑ i : Fin g,
        (∫ a, (∫ x, f (Function.update x i a) ∂(Measure.pi fun _ : Fin g => μ)) *
          Real.log (∫ x, f (Function.update x i a) ∂(Measure.pi fun _ : Fin g => μ)) ∂μ) ≤
        ∫ x, f x * Real.log (f x) ∂(Measure.pi fun _ : Fin g => μ)
  | 0, f, B, _, _, _, hf_int => by
 -- On `Fin 0 → α`, `f` is constant `1`!
    have hf1 : ∀ x : Fin 0 → α, f x = 1 := by
      intro x
      have hconst : ∀ y : Fin 0 → α, f y = f x := fun y => congrArg f (Subsingleton.elim y x)
      simp_rw [hconst] at hf_int
      simpa using hf_int
    simp [hf1]
  | g + 1, f, B, hf_meas, hf_nn, hf_le, hf_int => by
    let ν := Measure.pi (fun _ : Fin (g + 1) => μ)
    let νg := Measure.pi (fun _ : Fin g => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g + 1) => α) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (g + 1) => μ) 0
    let f' : α × (Fin g → α) → ℝ := fun z => f (e.symm z)
    have hf'_meas : Measurable f' := hf_meas.comp e.symm.measurable
    have hf'_nn : ∀ z, 0 ≤ f' z := fun z => hf_nn (e.symm z)
    have hf'_le : ∀ z, f' z ≤ B := fun z => hf_le (e.symm z)
    have hf'_int : ∫ z, f' z ∂(μ.prod νg) = 1 := by
      rw [← hmp.map_eq, integral_map e.measurable.aemeasurable hf'_meas.aestronglyMeasurable]
      simpa [f', e] using hf_int
    have htwo := integral_mul_log_marginals_le μ νg hf'_meas hf'_nn hf'_le hf'_int
    have hflf_eq : ∫ z, f' z * Real.log (f' z) ∂(μ.prod νg) = ∫ x, f x * Real.log (f x) ∂ν := by
      have hm := integral_map (μ := ν) e.measurable.aemeasurable
        (f := fun z => f' z * Real.log (f' z)) (hf'_meas.mul hf'_meas.log).aestronglyMeasurable
      change ∫ z, f' z * Real.log (f' z) ∂(μ.prod (Measure.pi fun _ : Fin g => μ)) = _
      rw [← hmp.map_eq, hm]
      simp [f', e]
 -- Identify `f₁ a = ∫ y, f (Fin.cons a y) dνg = ∫ x, f (Function.update x 0 a) dν`.
    have hf1_eq : ∀ a : α, (∫ y, f' (a, y) ∂νg) = ∫ x, f (Function.update x 0 a) ∂ν := fun a => by
      have hupd : ∀ z : α × (Fin g → α), Function.update (e.symm z) 0 a = e.symm (a, z.2) := by
        intro ⟨a', y⟩; ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [e]
        · simp [e, Fin.succ_ne_zero]
      have hfi : Integrable (fun z : α × (Fin g → α) => f (e.symm (a, z.2))) (μ.prod νg) :=
        Integrable.of_bound
          (hf_meas.comp
            (e.symm.measurable.comp (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
          B (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf_nn _)]; exact hf_le _)
      have hm := integral_map (μ := ν) e.measurable.aemeasurable
        (f := fun z => f (Function.update (e.symm z) 0 a))
        (hf_meas.comp
          (measurable_fun_update e.symm.measurable 0 measurable_const)).aestronglyMeasurable
      have hmap : Measure.map e ν = μ.prod νg := hmp.map_eq
      rw [hmap] at hm
      have hstep : ∫ x, f (Function.update x 0 a) ∂ν =
          ∫ z : α × (Fin g → α), f (Function.update (e.symm z) 0 a) ∂(μ.prod νg) := by
        simpa [e] using hm.symm
      rw [hstep]
      simp_rw [hupd]
      rw [integral_prod _ hfi]
      simp [f']
 -- Identify `f₂ y = ∫ a, f' (a, y) dμ` and its `j`-th marginal with `j.succ` of `f`.
    let f₂ : (Fin g → α) → ℝ := fun y => ∫ a, f' (a, y) ∂μ
    have hf₂_meas : Measurable f₂ :=
      (StronglyMeasurable.integral_prod_left (f := fun a y => f' (a, y))
        hf'_meas.stronglyMeasurable).measurable
    have hf₂_nn : ∀ y, 0 ≤ f₂ y := fun y => integral_nonneg fun a => hf'_nn (a, y)
    have hf₂_le : ∀ y, f₂ y ≤ B := fun y => by
      have hint : Integrable (fun a => f' (a, y)) μ :=
        Integrable.of_bound (hf'_meas.comp measurable_prodMk_right).aestronglyMeasurable B
          (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hf'_nn _)]; exact hf'_le _)
      calc ∫ a, f' (a, y) ∂μ ≤ ∫ _, B ∂μ :=
            integral_mono hint (integrable_const B) (fun a => hf'_le _)
        _ = B := by simp
    have hf₂_int : ∫ y, f₂ y ∂νg = 1 := by
      have hfi : Integrable f' (μ.prod νg) :=
        Integrable.of_bound hf'_meas.aestronglyMeasurable B
          (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf'_nn z)]; exact hf'_le z)
      rw [← hf'_int, integral_prod_symm _ hfi]
    have hih := integral_mul_log_pi_marginals_le μ hf₂_meas hf₂_nn hf₂_le hf₂_int
    have hf2_marg : ∀ (j : Fin g) (b : α),
        (∫ y, f₂ (Function.update y j b) ∂νg) = ∫ x, f (Function.update x j.succ b) ∂ν := by
      intro j b
      have hupd : ∀ z : α × (Fin g → α),
          Function.update (e.symm z) j.succ b = e.symm (z.1, Function.update z.2 j b) := by
        intro ⟨a, y⟩; ext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [e, (Fin.succ_ne_zero j).symm]
        · by_cases hkj : k = j
          · subst hkj; simp [e]
          · simp [e, hkj]
      have hfi : Integrable (fun z : α × (Fin g → α) => f' (z.1, Function.update z.2 j b))
          (μ.prod νg) :=
        Integrable.of_bound
          (hf'_meas.comp (measurable_fst.prodMk
            (measurable_fun_update measurable_snd j measurable_const))).aestronglyMeasurable
          B (ae_of_all _ fun z => by rw [Real.norm_of_nonneg (hf'_nn _)]; exact hf'_le _)
      have hm := integral_map (μ := ν) e.measurable.aemeasurable
        (f := fun z => f (Function.update (e.symm z) j.succ b))
        (hf_meas.comp
          (measurable_fun_update e.symm.measurable j.succ measurable_const)).aestronglyMeasurable
      have hmap : Measure.map e ν = μ.prod νg := hmp.map_eq
      rw [hmap] at hm
      have hstep : ∫ x, f (Function.update x j.succ b) ∂ν =
          ∫ z : α × (Fin g → α), f (Function.update (e.symm z) j.succ b) ∂(μ.prod νg) := by
        simpa [e] using hm.symm
      rw [hstep]
      simp_rw [hupd]
      change (∫ y, (∫ a, f' (a, Function.update y j b) ∂μ) ∂νg) =
        ∫ z, f' (z.1, Function.update z.2 j b) ∂(μ.prod νg)
      exact (integral_prod_symm _ hfi).symm
    rw [Fin.sum_univ_succ]
    have hsum_eq :
        (∫ a, (∫ x, f (Function.update x 0 a) ∂ν) *
          Real.log (∫ x, f (Function.update x 0 a) ∂ν) ∂μ) +
        ∑ j : Fin g, ∫ a, (∫ x, f (Function.update x j.succ a) ∂ν) *
          Real.log (∫ x, f (Function.update x j.succ a) ∂ν) ∂μ =
        (∫ a, (∫ y, f' (a, y) ∂νg) * Real.log (∫ y, f' (a, y) ∂νg) ∂μ) +
        ∑ j : Fin g, ∫ a, (∫ y, f₂ (Function.update y j a) ∂νg) *
          Real.log (∫ y, f₂ (Function.update y j a) ∂νg) ∂μ := by
      congr 1
      · exact integral_congr_ae (ae_of_all _ fun a => by dsimp only; rw [← hf1_eq a])
      · refine sum_congr rfl fun j _ =>
          integral_congr_ae (ae_of_all _ fun a => by dsimp only; rw [← hf2_marg j a])
    change _ + ∑ j : Fin g, _ ≤ ∫ x, f x * Real.log (f x) ∂ν
    rw [hsum_eq, ← hflf_eq]
    dsimp only [f₂] at htwo hih
    linarith

/-- **Salting inequality (general `Measure` form)**:
for any probability measure `μ` on a measurable space `α` (including Haar random quantum states),
`g ≥ 1` i.i.d. draws `X ~ μ^g`, a measurable leakage function `L : (Fin g → α) → β` into a
finite type `β` with `Fintype.card β ≤ 2 ^ r`, and any bounded measurable test score
`h : Fin g → α → β → [0, 1]`,
`|(1 / g) ∑_i E_X[h i (X i) (L X)] - (1 / g) ∑_i E_{X, Y}[h i Y (L X)]| ≤ √(r / (2 * g))`. -/
theorem salting_measure {α β : Type*} [MeasurableSpace α] [Fintype β] [Nonempty β]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) [IsProbabilityMeasure μ] {g r : ℕ} (hg : 0 < g)
    (hr : Fintype.card β ≤ 2 ^ r) (L : (Fin g → α) → β) (hL : Measurable L)
    (score : Fin g → α → β → ℝ) (hscore_meas : ∀ i b, Measurable (fun a => score i a b))
    (hscore_bound : ∀ i a b, 0 ≤ score i a b ∧ score i a b ≤ 1) :
    let ν := Measure.pi (fun _ : Fin g => μ)
    |((g : ℝ)⁻¹ * ∑ i : Fin g, ∫ x, score i (x i) (L x) ∂ν) -
     ((g : ℝ)⁻¹ * ∑ i : Fin g, ∫ x, (∫ y, score i y (L x) ∂μ) ∂ν)| ≤
      Real.sqrt ((r : ℝ) / (2 * (g : ℝ))) := by
  classical
  intro ν
  let p : β → ℝ := fun b => (ν (L ⁻¹' {b})).toReal
  have hp_nn : ∀ b, 0 ≤ p b := fun b => ENNReal.toReal_nonneg
  have hp_sum : ∑ b : β, p b = 1 := by
    have hdisj : Pairwise fun b₁ b₂ : β => Disjoint (L ⁻¹' {b₁}) (L ⁻¹' {b₂}) := by
      intro b₁ b₂ hne
      rw [Set.disjoint_iff]
      intro x ⟨h1, h2⟩
      exact hne ((Set.mem_singleton_iff.mp h1).symm.trans (Set.mem_singleton_iff.mp h2))
    have hunion : (⋃ b : β, L ⁻¹' {b}) = Set.univ := by
      ext x; simp
    have hsum_e : ∑ b : β, ν (L ⁻¹' {b}) = 1 := by
      rw [← measure_biUnion_finset (fun b₁ _ b₂ _ h => hdisj h)
        (fun b _ => hL (measurableSet_singleton b))]
      have hEq : (⋃ b ∈ (univ : Finset β), L ⁻¹' {b}) = Set.univ := by ext x; simp
      rw [hEq, measure_univ]
    rw [← ENNReal.toReal_sum (fun b _ => measure_ne_top ν _), hsum_e, ENNReal.toReal_one]
 -- For each `(i, b)` with `p b > 0`, define the conditional density `f_{b, i}` and apply Pinsker.
  let fb : β → (Fin g → α) → ℝ := fun b x => if L x = b then (p b)⁻¹ else 0
  let fbi : β → Fin g → α → ℝ := fun b i a => ∫ x, fb b (Function.update x i a) ∂ν
 -- Express both LHS and RHS sums in terms of `(i, b)` and `fbi`.
  have hreal_split : ∀ i : Fin g,
      ∫ x, score i (x i) (L x) ∂ν = ∑ b : β, p b * ∫ a, score i a b * fbi b i a ∂μ := by
    intro i
    have hrew : ∀ x : Fin g → α,
        score i (x i) (L x) = ∑ b : β, (if L x = b then score i (x i) b else 0) := fun x => by
      rw [sum_eq_single (L x)]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hrew]
    have hint_term : ∀ b : β, Integrable (fun x => if L x = b then score i (x i) b else 0) ν := by
      intro b
      refine Integrable.of_bound
        (Measurable.ite (hL (measurableSet_singleton b))
          ((hscore_meas i b).comp (measurable_pi_apply i)) measurable_const).aestronglyMeasurable
        1 (ae_of_all _ fun x => ?_)
      split_ifs
      · rw [Real.norm_of_nonneg (hscore_bound i (x i) b).1]; exact (hscore_bound i (x i) b).2
      · simp
    rw [MeasureTheory.integral_finsetSum univ fun b _ => hint_term b]
    refine sum_congr rfl fun b _ => ?_
    by_cases hpb : p b = 0
    · rw [hpb, zero_mul]
      have hν0 : ν (L ⁻¹' {b}) = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hpb |>.resolve_right (measure_ne_top ν _)
      refine integral_eq_zero_of_ae ?_
      have hae : ∀ᵐ x ∂ν, x ∉ L ⁻¹' {b} := by
        rw [ae_iff]; convert hν0 using 2; ext x; simp
      exact hae.mono fun x hx => by simp [Set.mem_preimage, Set.mem_singleton_iff] at hx; simp [hx]
    · have hppos : 0 < p b := lt_of_le_of_ne (hp_nn b) (Ne.symm hpb)
      obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g' + 1) => α) i
      have hmp' := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (g' + 1) => μ) i
      let νg' := Measure.pi (fun _ : Fin g' => μ)
      have hleft : ∫ x, (if L x = b then score i (x i) b else 0) ∂ν =
          p b * ∫ z : α × (Fin g' → α), score i z.1 b * fb b (e'.symm z) ∂(μ.prod νg') := by
        rw [← hmp'.map_eq, integral_map e'.measurable.aemeasurable]
        · rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          have h1 : e'.symm (e' x) = x := e'.symm_apply_apply x
          have h2 : (e' x).1 = x i := by simp [e']
          rw [h1, h2]
          simp only [fb]
          split_ifs
          · field_simp [hpb]
          · simp
        · exact (((hscore_meas i b).comp measurable_fst).mul
            ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const
              measurable_const).comp e'.symm.measurable)).aestronglyMeasurable
      have hright : ∫ z : α × (Fin g' → α), score i z.1 b * fb b (e'.symm z) ∂(μ.prod νg') =
          ∫ a, score i a b * fbi b i a ∂μ := by
        have hfi : Integrable (fun z : α × (Fin g' → α) => score i z.1 b * fb b (e'.symm z))
            (μ.prod νg') :=
          Integrable.of_bound
            (((hscore_meas i b).comp measurable_fst).mul
              ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const
                measurable_const).comp e'.symm.measurable)).aestronglyMeasurable
            (p b)⁻¹ (ae_of_all _ fun z => by
              rw [Real.norm_of_nonneg (mul_nonneg (hscore_bound i z.1 b).1
                (by simp only [fb]; split_ifs <;> positivity))]
              calc score i z.1 b * fb b (e'.symm z)
                  ≤ 1 * (p b)⁻¹ := mul_le_mul (hscore_bound i z.1 b).2
                      (by simp only [fb]; split_ifs
                          · exact le_rfl
                          · exact inv_nonneg.mpr hppos.le)
                      (by simp only [fb]; split_ifs <;> positivity) zero_le_one
                _ = (p b)⁻¹ := one_mul _)
        rw [integral_prod _ hfi]
        refine integral_congr_ae (ae_of_all _ fun a => ?_)
        dsimp only
        rw [integral_const_mul]
        congr 1
        simp only [fbi]
        have hm := integral_map (μ := ν) e'.measurable.aemeasurable
          (f := fun z => fb b (Function.update (e'.symm z) i a))
          ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const
            measurable_const).comp
            (measurable_fun_update e'.symm.measurable i measurable_const)).aestronglyMeasurable
        have hmap' : Measure.map e' ν = μ.prod νg' := hmp'.map_eq
        rw [hmap'] at hm
        have hstep : ∫ x, fb b (Function.update x i a) ∂ν =
            ∫ z : α × (Fin g' → α), fb b (Function.update (e'.symm z) i a) ∂(μ.prod νg') := by
          simpa [e'] using hm.symm
        rw [hstep]
        have hupd : ∀ z : α × (Fin g' → α), Function.update (e'.symm z) i a = e'.symm (a, z.2) := by
          intro ⟨a', y⟩; ext k
          by_cases hki : k = i
          · subst hki; simp [e']
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
            simp [e', hki]
        have hfi2 : Integrable (fun z : α × (Fin g' → α) => fb b (e'.symm (a, z.2))) (μ.prod νg') :=
          Integrable.of_bound
            ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const
              measurable_const).comp
              (e'.symm.measurable.comp
                (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
            (p b)⁻¹ (ae_of_all _ fun z => by
              simp only [fb]
              split_ifs
              · rw [Real.norm_of_nonneg (inv_nonneg.mpr hppos.le)]
              · rw [norm_zero]; exact inv_nonneg.mpr hppos.le)
        simp_rw [hupd]
        rw [integral_prod _ hfi2]
        simp
      rw [hleft, hright]
  have hideal_split : ∀ i : Fin g,
      ∫ x, (∫ y, score i y (L x) ∂μ) ∂ν = ∑ b : β, p b * ∫ a, score i a b ∂μ := by
    intro i
    have hrew : ∀ x : Fin g → α,
        (∫ y, score i y (L x) ∂μ) = ∑ b : β, (if L x = b then ∫ a, score i a b ∂μ else 0) :=
      fun x => by
        rw [sum_eq_single (L x)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (mem_univ _) h
    simp_rw [hrew]
    have hint_b : ∀ b : β, Integrable (fun x => if L x = b then ∫ a, score i a b ∂μ else 0) ν :=
      fun b => Integrable.of_bound
        (Measurable.ite (hL (measurableSet_singleton b)) measurable_const
          measurable_const).aestronglyMeasurable |∫ a, score i a b ∂μ|
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs]
          split_ifs
          · exact le_rfl
          · simp)
    rw [MeasureTheory.integral_finsetSum univ fun b _ => hint_b b]
    refine sum_congr rfl fun b _ => ?_
    have hind : (fun x => if L x = b then ∫ a, score i a b ∂μ else 0) =
        (L ⁻¹' {b}).indicator (fun _ => ∫ a, score i a b ∂μ) := by
      ext x; simp [Set.indicator]
    rw [hind, integral_indicator_const _ (hL (measurableSet_singleton b)), smul_eq_mul,
      Measure.real_def]
 -- Shared properties of the conditional marginal density `fbi b i`.
  have hfbi_props : ∀ (i : Fin g) (b : β), p b ≠ 0 →
      Measurable (fbi b i) ∧ (∀ a, 0 ≤ fbi b i a) ∧ (∀ a, fbi b i a ≤ (p b)⁻¹) ∧
      ∫ a, fbi b i a ∂μ = 1 := by
    intro i b hpb
    have hppos : 0 < p b := lt_of_le_of_ne (hp_nn b) (Ne.symm hpb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hm : Measurable (fun q : α × (Fin g → α) => fb b (Function.update q.2 i q.1)) :=
        (Measurable.ite (hL (measurableSet_singleton b)) measurable_const measurable_const).comp
          (measurable_fun_update measurable_snd i measurable_fst)
      exact (StronglyMeasurable.integral_prod_right
        (f := fun a x => fb b (Function.update x i a)) hm.stronglyMeasurable).measurable
    · exact fun a => integral_nonneg fun x => by dsimp only [fb]; split_ifs <;> positivity
    · intro a
      have hint : Integrable (fun x => fb b (Function.update x i a)) ν :=
        Integrable.of_bound ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const
          measurable_const).comp
          (measurable_fun_update measurable_id i measurable_const)).aestronglyMeasurable
          (p b)⁻¹ (ae_of_all _ fun x => by
            simp only [fb]
            split_ifs
            · rw [Real.norm_of_nonneg (inv_nonneg.mpr hppos.le)]
            · rw [norm_zero]; exact inv_nonneg.mpr hppos.le)
      calc ∫ x, fb b (Function.update x i a) ∂ν ≤ ∫ _, (p b)⁻¹ ∂ν :=
            integral_mono hint (integrable_const _) fun x => by
              simp only [fb]; split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr hppos.le]
        _ = (p b)⁻¹ := by simp
    · obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
      let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (g' + 1) => α) i
      have hmp' := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (g' + 1) => μ) i
      let νg' := Measure.pi (fun _ : Fin g' => μ)
      have hfb_int : ∫ x, fb b x ∂ν = 1 := by
        have hind : fb b = (L ⁻¹' {b}).indicator (fun _ => (p b)⁻¹) := by
          ext x; simp [fb, Set.indicator]
        rw [hind, integral_indicator_const _ (hL (measurableSet_singleton b)), smul_eq_mul,
          Measure.real_def]
        exact mul_inv_cancel₀ hpb
      have hm0 := integral_map (μ := ν) e'.measurable.aemeasurable (f := fun z => fb b (e'.symm z))
        ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const measurable_const).comp
          e'.symm.measurable).aestronglyMeasurable
      have hmap' : Measure.map e' ν = μ.prod νg' := hmp'.map_eq
      rw [hmap'] at hm0
      have hfi : Integrable (fun z : α × (Fin g' → α) => fb b (e'.symm z)) (μ.prod νg') :=
        Integrable.of_bound
          ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const measurable_const).comp
            e'.symm.measurable).aestronglyMeasurable (p b)⁻¹
          (ae_of_all _ fun z => by
            simp only [fb]
            split_ifs
            · rw [Real.norm_of_nonneg (inv_nonneg.mpr hppos.le)]
            · rw [norm_zero]; exact inv_nonneg.mpr hppos.le)
      have hstep0 : ∫ z : α × (Fin g' → α), fb b (e'.symm z) ∂(μ.prod νg') = 1 := by
        simpa [e', hfb_int] using hm0
      rw [← hstep0, integral_prod _ hfi]
      refine integral_congr_ae (ae_of_all _ fun a => ?_)
      simp only [fbi]
      have hupd : ∀ z : α × (Fin g' → α), Function.update (e'.symm z) i a = e'.symm (a, z.2) := by
        intro ⟨a', y⟩; ext k
        by_cases hki : k = i
        · subst hki; simp [e']
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
          simp [e', hki]
      have hfi2 : Integrable (fun z : α × (Fin g' → α) => fb b (e'.symm (a, z.2))) (μ.prod νg') :=
        Integrable.of_bound
          ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const measurable_const).comp
            (e'.symm.measurable.comp (measurable_const.prodMk measurable_snd))).aestronglyMeasurable
          (p b)⁻¹ (ae_of_all _ fun z => by
            simp only [fb]
            split_ifs
            · rw [Real.norm_of_nonneg (inv_nonneg.mpr hppos.le)]
            · rw [norm_zero]; exact inv_nonneg.mpr hppos.le)
      have hm1 := integral_map (μ := ν) e'.measurable.aemeasurable
        (f := fun z => fb b (Function.update (e'.symm z) i a))
        ((Measurable.ite (hL (measurableSet_singleton b)) measurable_const measurable_const).comp
          (measurable_fun_update e'.symm.measurable i measurable_const)).aestronglyMeasurable
      rw [hmap'] at hm1
      have hstep1 : ∫ x, fb b (Function.update x i a) ∂ν =
          ∫ z : α × (Fin g' → α), fb b (Function.update (e'.symm z) i a) ∂(μ.prod νg') := by
        simpa [e'] using hm1.symm
      rw [hstep1]
      simp_rw [hupd]
      rw [integral_prod _ hfi2]
      simp
 -- Now bound `|∑ i, ∑ b, p b * (∫ score * fbi - ∫ score)|` using Pinsker +
 -- `integral_mul_log_pi_marginals_le`!
  have hdiff_le : ∀ (i : Fin g) (b : β), p b ≠ 0 →
      |∫ a, score i a b * fbi b i a ∂μ - ∫ a, score i a b ∂μ| ≤
        (1 / 2 : ℝ) * ∫ a, |fbi b i a - 1| ∂μ := by
    intro i b hpb
    have hppos : 0 < p b := lt_of_le_of_ne (hp_nn b) (Ne.symm hpb)
    obtain ⟨hfbi_meas, hfbi_nn, hfbi_le, hfbi_int⟩ := hfbi_props i b hpb
    have hsi : Integrable (fun a => score i a b) μ :=
      Integrable.of_bound (hscore_meas i b).aestronglyMeasurable 1
        (ae_of_all _ fun a => by
          rw [Real.norm_of_nonneg (hscore_bound i a b).1]; exact (hscore_bound i a b).2)
    have hfbi_i : Integrable (fbi b i) μ :=
      Integrable.of_bound hfbi_meas.aestronglyMeasurable (p b)⁻¹
        (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (hfbi_nn a)]; exact hfbi_le a)
    have hsfi : Integrable (fun a => score i a b * fbi b i a) μ :=
      Integrable.of_bound ((hscore_meas i b).mul hfbi_meas).aestronglyMeasurable (p b)⁻¹
        (ae_of_all _ fun a => by
          rw [Real.norm_of_nonneg (mul_nonneg (hscore_bound i a b).1 (hfbi_nn a))]
          calc score i a b * fbi b i a ≤ 1 * (p b)⁻¹ :=
                mul_le_mul (hscore_bound i a b).2 (hfbi_le a) (hfbi_nn a) zero_le_one
            _ = (p b)⁻¹ := one_mul _)
    have hrewrite : ∫ a, score i a b * fbi b i a ∂μ - ∫ a, score i a b ∂μ =
        ∫ a, (score i a b - 1 / 2) * (fbi b i a - 1) ∂μ := by
      have hzero : ∫ a, (1 / 2 : ℝ) * (fbi b i a - 1) ∂μ = 0 := by
        rw [integral_const_mul, integral_sub hfbi_i (integrable_const 1), hfbi_int]
        simp
      have heq : (fun a => (score i a b - 1 / 2) * (fbi b i a - 1)) =
          fun a => (score i a b * fbi b i a - score i a b) - (1 / 2) * (fbi b i a - 1) := by
        ext a; ring
      have hsub1 := integral_sub (hsfi.sub hsi)
        ((hfbi_i.sub (integrable_const 1)).const_mul (1 / 2))
      have hsub2 := integral_sub hsfi hsi
      dsimp [Pi.sub_apply] at hsub1 hsub2
      rw [heq]
      linarith
    rw [hrewrite]
    have hprod_int : Integrable (fun a => |(score i a b - 1 / 2) * (fbi b i a - 1)|) μ :=
      Integrable.of_bound
        (continuous_abs.measurable.comp (((hscore_meas i b).sub measurable_const).mul
          (hfbi_meas.sub measurable_const))).aestronglyMeasurable
        ((1 / 2 : ℝ) * ((p b)⁻¹ + 1)) (ae_of_all _ fun a => by
          rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
          refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
          · rw [abs_le]; constructor <;> linarith [(hscore_bound i a b).1, (hscore_bound i a b).2]
          · rw [abs_le]; constructor <;> linarith [hfbi_nn a, hfbi_le a, inv_nonneg.mpr hppos.le])
    calc |∫ a, (score i a b - 1 / 2) * (fbi b i a - 1) ∂μ|
        ≤ ∫ a, |(score i a b - 1 / 2) * (fbi b i a - 1)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ a, (1 / 2 : ℝ) * |fbi b i a - 1| ∂μ := by
          refine integral_mono hprod_int ((hfbi_i.sub (integrable_const 1)).abs.const_mul (1 / 2))
            fun a => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith [(hscore_bound i a b).1, (hscore_bound i a b).2]
      _ = (1 / 2 : ℝ) * ∫ a, |fbi b i a - 1| ∂μ := integral_const_mul _ _
 -- Put everything together with Cauchy-Schwarz over `(i, b)` and `∑_b p_b (-log p_b) ≤ r * ln 2 ≤
 -- r`.
  have hmain_sq :
      (((g : ℝ)⁻¹ * ∑ i : Fin g, ∫ x, score i (x i) (L x) ∂ν) -
       ((g : ℝ)⁻¹ * ∑ i : Fin g, ∫ x, (∫ y, score i y (L x) ∂μ) ∂ν)) ^ 2 ≤
      (r : ℝ) / (2 * (g : ℝ)) := by
    let δ : Fin g → β → ℝ := fun i b =>
 if p b = 0 then 0 else (1 / 2: ℝ) * ∫ a, |fbi b i a - 1| ∂μ
    have hstep1 :
        |((g : ℝ)⁻¹ * ∑ i : Fin g, ∫ x, score i (x i) (L x) ∂ν) -
         ((g : ℝ)⁻¹ * ∑ i : Fin g, ∫ x, (∫ y, score i y (L x) ∂μ) ∂ν)| ≤
        (g : ℝ)⁻¹ * ∑ i : Fin g, ∑ b : β, p b * δ i b := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg g))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg g))
      rw [← Finset.sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [hreal_split i, hideal_split i, ← Finset.sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp_nn b)]
      by_cases hpb : p b = 0
      · simp only [δ, hpb, ↓reduceIte, mul_zero, zero_mul, le_refl]
      · simp only [δ, hpb, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hdiff_le i b hpb) (hp_nn b)
 -- Cauchy-Schwarz with probability weights `w(i, b) = g⁻¹ * p b`:
 -- `(∑_{i, b} w(i, b) * δ(i, b))² ≤ ∑_{i, b} w(i, b) * δ(i, b)²`!
    have hcs_ib : ((g : ℝ)⁻¹ * ∑ i : Fin g, ∑ b : β, p b * δ i b) ^ 2 ≤
        (g : ℝ)⁻¹ * ∑ i : Fin g, ∑ b : β, p b * (δ i b) ^ 2 := by
      have hw_sum : ∑ z : Fin g × β, (g : ℝ)⁻¹ * p z.2 = 1 := by
        rw [Fintype.sum_prod_type]
        have h1 : (∑ b : β, (g : ℝ)⁻¹ * p b) = (g : ℝ)⁻¹ := by
          rw [← Finset.mul_sum, hp_sum, mul_one]
        simp only [h1]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ (by exact_mod_cast hg.ne' : (g : ℝ) ≠ 0)]
 -- Weighted Cauchy-Schwarz: `(∑_z w_z d_z)² ≤ (∑_z w_z) (∑_z w_z d_z²)`.
      have hcs_gen : (∑ z : Fin g × β, ((g : ℝ)⁻¹ * p z.2) * δ z.1 z.2) ^ 2 ≤
          (∑ z : Fin g × β, (g : ℝ)⁻¹ * p z.2) *
            ∑ z : Fin g × β, ((g : ℝ)⁻¹ * p z.2) * (δ z.1 z.2) ^ 2 := by
        let m := ∑ z : Fin g × β, ((g : ℝ)⁻¹ * p z.2) * δ z.1 z.2
        have hnn : 0 ≤ ∑ z : Fin g × β, ((g : ℝ)⁻¹ * p z.2) * (δ z.1 z.2 - m) ^ 2 :=
          sum_nonneg fun z _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg g))
            (hp_nn z.2)) (sq_nonneg _)
        have hexp : ∑ z : Fin g × β, ((g : ℝ)⁻¹ * p z.2) * (δ z.1 z.2 - m) ^ 2 =
            (∑ z : Fin g × β, ((g : ℝ)⁻¹ * p z.2) * (δ z.1 z.2) ^ 2) - m ^ 2 := by
          have : ∀ z : Fin g × β, ((g : ℝ)⁻¹ * p z.2) * (δ z.1 z.2 - m) ^ 2 =
              ((g : ℝ)⁻¹ * p z.2) * (δ z.1 z.2) ^ 2 -
              2 * m * (((g : ℝ)⁻¹ * p z.2) * δ z.1 z.2) +
              m ^ 2 * ((g : ℝ)⁻¹ * p z.2) := fun z => by ring
          simp_rw [this]
          rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw_sum]
          change _ - 2 * m * m + m ^ 2 * 1 = _
          ring
        rw [hexp] at hnn
        rw [hw_sum, one_mul]
        linarith
      rw [hw_sum, one_mul, Fintype.sum_prod_type, Fintype.sum_prod_type] at hcs_gen
      have h1 : (∑ i : Fin g, ∑ b : β, (g : ℝ)⁻¹ * p b * δ i b) =
          (g : ℝ)⁻¹ * ∑ i : Fin g, ∑ b : β, p b * δ i b := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun b _ => by ring
      have h2 : (∑ i : Fin g, ∑ b : β, (g : ℝ)⁻¹ * p b * (δ i b) ^ 2) =
          (g : ℝ)⁻¹ * ∑ i : Fin g, ∑ b : β, p b * (δ i b) ^ 2 := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine sum_congr rfl fun b _ => by ring
      rwa [h1, h2] at hcs_gen
 -- Apply `density_pinsker_sq` + `integral_mul_log_pi_marginals_le` for each `b` with `p b ≠ 0`!
    have hkl_sum : ∑ b : β, p b * (∑ i : Fin g, (δ i b) ^ 2) ≤ (r : ℝ) / 2 := by
      have hper_b : ∀ b : β, p b * (∑ i : Fin g, (δ i b) ^ 2) ≤
          (1 / 2 : ℝ) * (if p b = 0 then 0 else p b * (-Real.log (p b))) := by
        intro b
        by_cases hpb : p b = 0
        · simp [hpb]
        · simp only [hpb, ↓reduceIte]
          have hppos : 0 < p b := lt_of_le_of_ne (hp_nn b) (Ne.symm hpb)
          have hsum_i : ∑ i : Fin g, (δ i b) ^ 2 ≤ (1 / 2 : ℝ) * (-Real.log (p b)) := by
            have hpin : ∀ i : Fin g, (δ i b) ^ 2 ≤
              (1 / 2 : ℝ) * ∫ a, fbi b i a * Real.log (fbi b i a) ∂μ := by
              intro i
              simp only [δ, hpb, ↓reduceIte, mul_pow]
              obtain ⟨hfbi_meas, hfbi_nn, hfbi_le, hfbi_int⟩ := hfbi_props i b hpb
              have hdp := density_pinsker_sq μ hfbi_meas hfbi_nn hfbi_le hfbi_int
              linarith
            have hsup := integral_mul_log_pi_marginals_le μ
              (f := fb b) (B := (p b)⁻¹)
              (Measurable.ite (hL (measurableSet_singleton b)) measurable_const measurable_const)
              (fun x => by simp only [fb]; split_ifs <;> positivity)
              (fun x => by
                simp only [fb]; split_ifs
                · exact le_rfl
                · exact inv_nonneg.mpr hppos.le)
              (by
                have hind : fb b = (L ⁻¹' {b}).indicator (fun _ => (p b)⁻¹) := by
                  ext x; simp [fb, Set.indicator]
                rw [hind, integral_indicator_const _ (hL (measurableSet_singleton b)), smul_eq_mul,
                  Measure.real_def]
                exact mul_inv_cancel₀ hpb)
            have hfb_log : ∫ x, fb b x * Real.log (fb b x) ∂ν = -Real.log (p b) := by
              have hrew : (fun x => fb b x * Real.log (fb b x)) =
                  (L ⁻¹' {b}).indicator (fun _ => -(Real.log (p b)) / p b) := by
                ext x
                simp only [fb, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
                split_ifs
                · rw [Real.log_inv]; ring
                · simp
              rw [hrew, integral_indicator_const _ (hL (measurableSet_singleton b)), smul_eq_mul,
                Measure.real_def]
              change p b * (-(Real.log (p b)) / p b) = -Real.log (p b)
              field_simp [hpb]
            calc ∑ i : Fin g, (δ i b) ^ 2
                ≤ ∑ i : Fin g, (1 / 2 : ℝ) * ∫ a, fbi b i a * Real.log (fbi b i a) ∂μ :=
                  sum_le_sum fun i _ => hpin i
              _ = (1 / 2 : ℝ) * ∑ i : Fin g, ∫ a, fbi b i a * Real.log (fbi b i a) ∂μ := by
                  rw [Finset.mul_sum]
              _ ≤ (1 / 2 : ℝ) * (-Real.log (p b)) := by
                  rw [← hfb_log]
                  exact mul_le_mul_of_nonneg_left hsup (by norm_num)
          have := mul_le_mul_of_nonneg_left hsum_i hppos.le
          linarith
 -- Bound `∑_b p_b (-log p_b) ≤ log |β| ≤ r * log 2 ≤ r` via `log u ≤ u - 1`!
      have hent_le : ∑ b : β, (if p b = 0 then 0 else p b * (-Real.log (p b))) ≤ (r : ℝ) := by
        have h1 : ∑ b : β, (if p b = 0 then 0 else p b * (-Real.log (p b))) ≤
            Real.log (Fintype.card β : ℝ) := by
          have hsub : (∑ b : β, (if p b = 0 then 0 else p b * (-Real.log (p b)))) -
              Real.log (Fintype.card β : ℝ) ≤ 0 := by
            have hcard_pos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
            have hlog_eq : Real.log (Fintype.card β : ℝ) =
                ∑ b : β, p b * Real.log (Fintype.card β : ℝ) := by
              rw [← Finset.sum_mul, hp_sum, one_mul]
            rw [hlog_eq, ← Finset.sum_sub_distrib]
            calc ∑ b : β, ((if p b = 0 then 0 else p b * (-Real.log (p b))) -
                    p b * Real.log (Fintype.card β : ℝ))
                ≤ ∑ b : β, ((Fintype.card β : ℝ)⁻¹ - p b) := by
                  refine sum_le_sum fun b _ => ?_
                  by_cases hpb : p b = 0
                  · simp only [hpb, ↓reduceIte, zero_mul, sub_zero]
                    positivity
                  · simp only [hpb, ↓reduceIte]
                    have hppos : 0 < p b := lt_of_le_of_ne (hp_nn b) (Ne.symm hpb)
                    have hu : 0 < ((Fintype.card β : ℝ) * p b)⁻¹ := by positivity
                    have hl := Real.log_le_sub_one_of_pos hu
                    rw [Real.log_inv, Real.log_mul hcard_pos.ne' hppos.ne'] at hl
                    have hm := mul_le_mul_of_nonneg_left hl hppos.le
                    have hc : p b * (((Fintype.card β : ℝ) * p b)⁻¹ - 1) =
                        (Fintype.card β : ℝ)⁻¹ - p b := by
                      field_simp [hcard_pos.ne', hpb]
                    linarith
              _ = (Fintype.card β : ℝ) * (Fintype.card β : ℝ)⁻¹ - 1 := by
                  rw [Finset.sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hp_sum]
              _ = 0 := by rw [mul_inv_cancel₀ hcard_pos.ne', sub_self]
          linarith
        have h2 : Real.log (Fintype.card β : ℝ) ≤ (r : ℝ) * Real.log 2 := by
          have hcard_pos : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
          calc Real.log (Fintype.card β : ℝ)
              ≤ Real.log ((2 ^ r : ℕ) : ℝ) := Real.log_le_log hcard_pos (by exact_mod_cast hr)
            _ = (r : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
        nlinarith
      calc ∑ b : β, p b * (∑ i : Fin g, (δ i b) ^ 2)
          ≤ ∑ b : β, (1 / 2 : ℝ) * (if p b = 0 then 0 else p b * (-Real.log (p b))) :=
            sum_le_sum fun b _ => hper_b b
        _ = (1 / 2 : ℝ) * ∑ b : β, (if p b = 0 then 0 else p b * (-Real.log (p b))) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_left hent_le (by norm_num)
        _ = (r : ℝ) / 2 := by ring
    have hsq_step := pow_le_pow_left₀ (abs_nonneg _) hstep1 2
    rw [sq_abs] at hsq_step
    refine hsq_step.trans (hcs_ib.trans ?_)
    have hcomm : ∑ i : Fin g, ∑ b : β, p b * (δ i b) ^ 2 =
        ∑ b : β, p b * ∑ i : Fin g, (δ i b) ^ 2 := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hcomm]
    calc (g : ℝ)⁻¹ * ∑ b : β, p b * ∑ i : Fin g, (δ i b) ^ 2
        ≤ (g : ℝ)⁻¹ * ((r : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hkl_sum (inv_nonneg.mpr (Nat.cast_nonneg g))
      _ = (r : ℝ) / (2 * (g : ℝ)) := by ring
  rw [← sq_abs] at hmain_sq
  exact Real.le_sqrt_of_sq_le hmain_sq

end CslibFrontier.Probability.Salting
