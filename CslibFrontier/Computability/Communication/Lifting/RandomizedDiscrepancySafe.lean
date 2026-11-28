module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.Lifting.Dangerous
public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Computability.QueryComplexity.AverageCase
public import CslibFrontier.Computability.Communication.Lifting.RandomizedCommon
import CslibFrontier.Computability.Communication.Lifting.RareDanger
import CslibFrontier.Computability.Communication.Lifting.RatioCounting
import CslibFrontier.Computability.Communication.Lifting.RatioProbability
import CslibFrontier.Computability.Communication.Lifting.RatioWitness
import CslibFrontier.Computability.Communication.Lifting.SafeParities
import CslibFrontier.Foundations.Combinatorics.Subsets.Geometric
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.SmallBias.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safe-Balanced Density Lemma and Alternating Simulator for Low-Discrepancy Lifting

This module strengthens safety with pointwise `(1 ± η)`-uniformity of all gadget output fibers
(`IsSafeBalanced`), proves that at most a `δ`-fraction of a dense speaker set fails
`IsSafeBalanced` (`card_not_isSafeBalanced_le`), and defines the zero-abort alternating
randomized decision-tree simulator (`simDiscProtocol`) together with its invariant (`DiscInv`)
and symmetric entropy potential (`discPotential`).

## Main definitions

* `IsSafeBalanced`: safety plus pointwise fiber uniformity over all subsets of free coordinates.
* `gadgetVec`: coordinatewise application of a two-party Boolean gadget.
* `DiscSimParams`, `DiscInv`, `discPotential`: numerical parameter bundle, simulation invariant,
  and symmetric entropy potential.
* `simDiscProtocol`: zero-abort alternating randomized decision-tree simulator.

## Main results

* `card_not_isSafeBalanced_le`: concentration bound for `IsSafeBalanced` under low discrepancy.
* `DiscInv.alice_child`, `DiscInv.bob_child`: invariant preservation across partition pieces.
-/

public section
namespace CslibFrontier.Computability.Communication.Lifting

open CslibFrontier.Computability.QueryComplexity

open Cslib Cslib.BitString Cslib.Communication Cslib.Communication.Lifting
open Convexity Finset Probability
open scoped BigOperators NNReal

/-! ### Part 1: `(1 - δ)`-Safe and `η`-Balanced Lemma via `ParityTest` -/

section SafeBalanced

variable {n m : ℕ}

/-- A speaker input `x` is `(σ, η)`-safe-balanced for listener set `Y` on free coordinates `F`
if `IsSafe g σ F Y x` holds and every subset `I ⊆ F` and output pattern `β` matches between
`(1 - η) 2^{-|I|}` and `(1 + η) 2^{-|I|}` of `Y`. -/
@[expose] def IsSafeBalanced (g : Fin m → Fin m → Bool) (σ η : ℝ) (F : Finset (Fin n))
    (Y : Finset (Fin n → Fin m)) (x : Fin n → Fin m) : Prop :=
  IsSafe g σ F Y x ∧
  ∀ I ⊆ F, ∀ β : Fin n → Bool,
    |((2 : ℝ) ^ #I) * ((#(gadgetFiber g Y I x β) : ℝ) / (#Y : ℝ)) - 1| ≤ η

/-- Lower and upper fiber cardinality bounds from `IsSafeBalanced`. -/
theorem IsSafeBalanced.card_fiber_bounds {g : Fin m → Fin m → Bool} {σ η : ℝ}
    {F I : Finset (Fin n)} {Y : Finset (Fin n → Fin m)} {x : Fin n → Fin m}
    (h : IsSafeBalanced g σ η F Y x) (hYne : Y.Nonempty) (hI : I ⊆ F) (β : Fin n → Bool) :
    (1 - η) * (#Y : ℝ) ≤ (2 : ℝ) ^ #I * #(gadgetFiber g Y I x β) ∧
    (2 : ℝ) ^ #I * #(gadgetFiber g Y I x β) ≤ (1 + η) * (#Y : ℝ) := by
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast hYne.card_pos
  have habs := abs_le.mp (h.2 I hI β)
  have h1 : (1 - η) ≤ (2 : ℝ) ^ #I * (#(gadgetFiber g Y I x β) : ℝ) / #Y := by
    rw [mul_div_assoc]; linarith
  have h2 : (2 : ℝ) ^ #I * (#(gadgetFiber g Y I x β) : ℝ) / #Y ≤ 1 + η := by
    rw [mul_div_assoc]; linarith
  exact ⟨(le_div_iff₀ hYpos).mp h1, (div_le_iff₀ hYpos).mp h2⟩

/-- Any failure of `IsSafeBalanced` yields a ratio-eligible canonical `ParityTest` with bias
exceeding `η · (1 / (2n))^|S|`. -/
private theorem exists_ratio_parityTest_of_not_isSafeBalanced [NeZero m]
    (g : Fin m → Fin m → Bool) (τY σ η : ℝ) (F : Finset (Fin n))
    (Y : Finset (Fin n → Fin m)) (hYne : Y.Nonempty) (hn : 2 ≤ n) (hσ : 0 < σ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hY : IsDense τY F Y) (hgap : 16 * (n : ℝ) ^ 2 ≤ τY / σ)
    (x : Fin n → Fin m) (hbad : ¬ IsSafeBalanced g σ η F Y x) :
    ∃ w : {w : ParityTest F Y // w.IsRatioEligible σ},
      η * (1 / (2 * (n : ℝ))) ^ w.val.parity.card < w.val.bias g x := by
  classical
  by_cases hsafe : IsSafe g σ F Y x
  · have hnb : ¬ ∀ I ⊆ F, ∀ β : Fin n → Bool,
        |((2 : ℝ) ^ #I) * ((#(gadgetFiber g Y I x β) : ℝ) / (#Y : ℝ)) - 1| ≤ η :=
      fun hb => hbad ⟨hsafe, hb⟩
    push Not at hnb
    obtain ⟨I, hI, β, hlt⟩ := hnb
    have hfail : ∃ S : Finset I, S.Nonempty ∧
        η * (1 / (2 * (n : ℝ))) ^ #S < |BitString.bias (gadgetOutputLaw g Y hYne I x) S| := by
      by_contra hall
      push Not at hall
      have hsum : ∑ S : Finset I with S.Nonempty,
          |BitString.bias (gadgetOutputLaw g Y hYne I x) S| ≤ η := by
        calc ∑ S : Finset I with S.Nonempty,
              |BitString.bias (gadgetOutputLaw g Y hYne I x) S|
            ≤ ∑ S : Finset I with S.Nonempty, η * (1 / (2 * (n : ℝ))) ^ #S :=
              Finset.sum_le_sum fun S hS => hall S (Finset.mem_filter.mp hS).2
          _ = η * ∑ S : Finset I with S.Nonempty, (1 / (2 * (n : ℝ))) ^ #S := by
              rw [Finset.mul_sum]
          _ ≤ η * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hη0.le
              have hcardI : (Fintype.card I : ℝ) ≤ n := by
                rw [Fintype.card_coe]
                exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
              have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
              have hhalf : (Fintype.card I : ℝ) * (1 / (2 * (n : ℝ))) ≤ 1 / 2 := by
                rw [mul_one_div, div_le_iff₀ (by positivity)]
                linarith
              have hqnn : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
              have hq1 : 1 / (2 * (n : ℝ)) ≤ 1 := by
                have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
                rw [div_le_one (by positivity)]; linarith
              have hsum1 := Finset.sum_nonempty_powerset_pow_card_le_one
                (Finset.univ : Finset I) hqnn hq1 (by simpa [Finset.card_univ] using hhalf)
              have hpow_eq : (Finset.univ : Finset I).powerset = Finset.univ := Finset.powerset_univ
              rw [hpow_eq] at hsum1
              exact hsum1
          _ = η := mul_one _
      have hpw := BitString.abs_mul_mass_sub_one_le_sum_abs_bias
        (gadgetOutputLaw g Y hYne I x) (I.restrict β)
      rw [Fintype.card_coe, gadgetOutputLaw_apply] at hpw
      linarith
    obtain ⟨S, hSne, hSbias⟩ := hfail
    let emb : I ↪ Fin n := Function.Embedding.subtype (· ∈ I)
    let S' : Finset (Fin n) := S.map emb
    have hS'_sub : S' ⊆ F := fun i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact hI j.2
    have hS'_card : S'.card = S.card := Finset.card_map emb
    have hS'_ne : S'.Nonempty := Finset.Nonempty.map (f := emb) hSne
    have hsupp : (agreeOn Y ∅ (ParityTest.extendAssignment ∅
        (fun i : (∅ : Finset (Fin n)) => absurd i.2 (Finset.notMem_empty _)))).Nonempty := by
      simpa [agreeOn] using hYne
    let w : ParityTest F Y := ParityTest.ofPartial S' ∅
      (fun i => absurd i.2 (Finset.notMem_empty _)) hS'_sub (Finset.empty_subset F)
      (Finset.disjoint_empty_left S') hsupp
    have hcan : w.IsCanonical := ParityTest.ofPartial_isCanonical _ _ _ _ _ _ _
    have helig : w.IsRatioEligible σ := ⟨hcan, hS'_ne, Or.inl rfl⟩
    refine ⟨⟨w, helig⟩, ?_⟩
    have hbias_eq : w.bias g x = |BitString.bias (gadgetOutputLaw g Y hYne I x) S| := by
      have ha : agreeOn Y w.conditioned w.assignment = agreeOn Y ∅ (fun _ => 0) := by
        simp [w, ParityTest.ofPartial, agreeOn]
      have h := w.bias_eq_outputLaw g x S (fun _ => 0) (by simpa [agreeOn] using hYne) rfl ha
      have hlaw : agreeOn Y ∅ (fun _ : Fin n => (0 : Fin m)) = Y := by simp [agreeOn]
      simpa only [hlaw] using h
    rw [hbias_eq]
    simpa [w, ParityTest.ofPartial, hS'_card] using hSbias
  · obtain ⟨w, hcan, hne, hratio, hb⟩ :=
      exists_ratio_parityTest_of_isDense_not_isSafe g τY σ F Y hYne hn hσ hY hgap x hsafe
    refine ⟨⟨w, hcan, hne, hratio⟩, lt_of_le_of_lt ?_ hb⟩
    exact mul_le_mul_of_nonneg_right hη1 (by positivity)

/-- Generalized fourth-power tail budget for arbitrary threshold `η` and sampling budget `δ`. -/
private theorem tailCost_le_scaled_geometric_budget [NeZero m]
    {F : Finset (Fin n)} {Y : Finset (Fin n → Fin m)}
    (w : ParityTest F Y) (g : Fin m → Fin m → Bool) {τX τY σ η δ q : ℝ}
    (hτX : 0 < τX) (hτY : 0 < τY) (hσ : 0 ≤ σ) (hστ : σ ≤ τY)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hq : 0 < q)
    (hn : 1 ≤ n) (hS : w.parity.Nonempty)
    (hratio : (#Y : ℝ) ≤ (n : ℝ) ^ (2 * w.parity.card) * σ ^ w.conditioned.card *
      #(agreeOn Y w.conditioned w.assignment))
    (hdisc : 64 * ((m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (τX * τY)) ^ 4 *
      discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (η * δ * q / (2 * n)) ^ 4) :
    w.tailCost g τX τY ≤
      (η * (1 / (2 * (n : ℝ))) ^ w.parity.card) * (δ * q ^ w.parity.card) := by
  set D : ℝ := ((m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (τX * τY)) ^ 4 *
    (4 * discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g)
  have hd : 0 ≤ discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g := discrepancy_nonneg
  have hD : 0 ≤ D := by positivity
  have hs1 : 1 ≤ w.parity.card := Finset.card_pos.mpr hS
  have h16D : 16 * D ≤ (η * δ) ^ 4 * (q / (2 * (n : ℝ))) ^ 4 := by
    have hmul : (η * δ * q / (2 * (n : ℝ))) ^ 4 = (η * δ) ^ 4 * (q / (2 * (n : ℝ))) ^ 4 := by
      ring
    rw [← hmul]
    have hD16 : 16 * D = 64 * ((m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (τX * τY)) ^ 4 *
        discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g := by
      dsimp only [D]; ring
    linarith
  have hp : 16 ^ w.parity.card * D ^ w.parity.card ≤
      ((η * δ) ^ 4) ^ w.parity.card * ((q / (2 * (n : ℝ))) ^ 4) ^ w.parity.card := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 16 * D) h16D w.parity.card
  have h16le : (16 : ℝ) ≤ 16 ^ w.parity.card := le_self_pow₀ (by norm_num) (by omega)
  have hηδ_le1 : (η * δ) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  have hηδ_pow : ((η * δ) ^ 4) ^ w.parity.card ≤ (η * δ) ^ 4 :=
    pow_le_of_le_one (by positivity) hηδ_le1 (by omega)
  have hfour := w.tailCost_fourth_pow_le_of_ratio g hτX hτY hσ hστ hratio
  have hnn : 0 ≤ (η * (1 / (2 * (n : ℝ))) ^ w.parity.card) * (δ * q ^ w.parity.card) := by
    positivity
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hnn ?_
  calc w.tailCost g τX τY ^ 4
      ≤ 16 * D ^ w.parity.card := hfour
    _ ≤ 16 ^ w.parity.card * D ^ w.parity.card :=
        mul_le_mul_of_nonneg_right h16le (pow_nonneg hD _)
    _ ≤ ((η * δ) ^ 4) ^ w.parity.card * ((q / (2 * (n : ℝ))) ^ 4) ^ w.parity.card := hp
    _ ≤ (η * δ) ^ 4 * ((q / (2 * (n : ℝ))) ^ 4) ^ w.parity.card :=
        mul_le_mul_of_nonneg_right hηδ_pow (by positivity)
    _ = ((η * (1 / (2 * (n : ℝ))) ^ w.parity.card) * (δ * q ^ w.parity.card)) ^ 4 := by
        simp only [div_eq_mul_inv, mul_pow, ← pow_mul, Nat.mul_comm w.parity.card 4]; ring

/-- **Pointwise-Good-Speaker Lemma for Low-Discrepancy Gadgets**: under explicit density,
counting, and discrepancy bounds, at least `(1 - δ) · #X` elements of `X` satisfy
`IsSafeBalanced g σ η F Y`. -/
theorem card_not_isSafeBalanced_le [NeZero m]
    {F : Finset (Fin n)} {X Y : Finset (Fin n → Fin m)}
    (g : Fin m → Fin m → Bool) {τX τY σ η δ u q : ℝ} {r : ℕ}
    (hX : IsDense τX F X) (hY : IsDense τY F Y)
    (hτX : 0 < τX) (hτY : 0 < τY) (hσ : 0 < σ)
    (hXne : X.Nonempty) (hYne : Y.Nonempty) (hn : 2 ≤ n) (hr : 0 < r)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hgap : 16 * (n : ℝ) ^ 2 ≤ τY / σ) (hratio : (n : ℝ) ^ (2 * r) ≤ τY / σ)
    (hu : 1 ≤ u) (hsize : ((n * m : ℕ) : ℝ) ≤ u ^ r) (hq : 0 < q)
    (hweight : n * (((n + 1 : ℕ) : ℝ) * u * q) ≤ 1 / 2)
    (hdisc : 64 * ((m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (τX * τY)) ^ 4 *
      discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (η * δ * q / (2 * n)) ^ 4) :
    (1 - δ) * (#X : ℝ) ≤
      #(@Finset.filter _ (IsSafeBalanced g σ η F Y) (Classical.decPred _) X) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hστ : σ ≤ τY := by
    simpa only [one_mul] using
      (le_div_iff₀ hσ).mp (by nlinarith [sq_nonneg (n : ℝ)] : 1 ≤ τY / σ)
  let P := fun w : ParityTest F Y => w.IsRatioEligible σ
  have hratioW (w : ParityTest F Y) (hw : P w) :
      (#Y : ℝ) ≤ (n : ℝ) ^ (2 * w.parity.card) * σ ^ w.conditioned.card *
        #(agreeOn Y w.conditioned w.assignment) :=
    hw.ratio.elim (w.ratio_card_le_of_conditioned_eq_empty hn1 σ) id
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * u * q := by positivity
  have hsum := sum_parityTest_pow_le_one P (fun _ hw => hw.canonical) (fun _ hw => hw.nonempty)
    (fun S => S.card / r)
    (fun w hw => conditioningSize_le_div_of_ratio hn hr hratio
      (w.density_ratio_pow_le hY hσ (hratioW w hw)))
    (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (NeZero.ne m)))
    (by linarith) hq.le (fun S _ => pow_div_le_pow_of_le_pow (s := S.card) hu hsize)
    (by nlinarith [mul_le_mul_of_nonneg_right hnR hnonneg])
    hweight
  have hprob := probability_exists_parityTest_le
    (fun w : {w : ParityTest F Y // P w} => w.val) g hX hY hτX hτY hXne
    (fun w => η * (1 / (2 * (n : ℝ))) ^ w.val.parity.card)
    (fun w => δ * q ^ w.val.parity.card)
    (fun _ => by positivity) (fun _ => by positivity)
    (fun w => tailCost_le_scaled_geometric_budget w.val g hτX hτY hσ.le hστ hη0 (by linarith)
      hδ0 (by linarith) hq hn1 w.property.nonempty (hratioW w.val w.property) hdisc)
  have hsum_δ : ∑ w : {w : ParityTest F Y // P w}, δ * q ^ w.val.parity.card ≤ δ := by
    rw [← Finset.mul_sum]
    nlinarith [hsum]
  have hbad_le : (#(X.filter fun x => ¬ IsSafeBalanced g σ η F Y x) : ℝ) ≤ δ * (#X : ℝ) := by
    let p := PMF.uniformOfFinset X hXne
    have hsub : {x : Fin n → Fin m | x ∈ X ∧ ¬ IsSafeBalanced g σ η F Y x} ⊆
        {x : Fin n → Fin m | ∃ w : {w : ParityTest F Y // P w},
          η * (1 / (2 * (n : ℝ))) ^ w.val.parity.card < w.val.bias g x} := by
      intro x hx
      exact exists_ratio_parityTest_of_not_isSafeBalanced g τY σ η F Y hYne hn hσ hη0 hη1
        hY hgap x hx.2
    have hne_top : p.toOuterMeasure {x : Fin n → Fin m | ∃ w : {w : ParityTest F Y // P w},
        η * (1 / (2 * (n : ℝ))) ^ w.val.parity.card < w.val.bias g x} ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply]
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∑' x, _ ≤ ∑' x, p x := tsum_le_tsum fun x => Set.indicator_le_self _ _ _
        _ = 1 := p.tsum_coe
    have hmono : (p.toOuterMeasure {x | x ∈ X ∧ ¬ IsSafeBalanced g σ η F Y x}).toReal ≤
        (p.toOuterMeasure {x | ∃ w : {w : ParityTest F Y // P w},
          η * (1 / (2 * (n : ℝ))) ^ w.val.parity.card < w.val.bias g x}).toReal :=
      ENNReal.toReal_mono hne_top (p.toOuterMeasure.mono hsub)
    have hmeas : (p.toOuterMeasure {x | x ∈ X ∧ ¬ IsSafeBalanced g σ η F Y x}).toReal =
        (#(X.filter fun x => ¬ IsSafeBalanced g σ η F Y x) : ℝ) / (#X : ℝ) := by
      rw [PMF.toOuterMeasure_uniformOfFinset_toReal]
      have hfilt : (X.filter fun x => x ∈ {x | x ∈ X ∧ ¬ IsSafeBalanced g σ η F Y x}) =
          X.filter fun x => ¬ IsSafeBalanced g σ η F Y x := by
        ext x; simp
      rw [hfilt]
    have hXpos : (0 : ℝ) < #X := by exact_mod_cast hXne.card_pos
    have hdiv : (#(X.filter fun x => ¬ IsSafeBalanced g σ η F Y x) : ℝ) / (#X : ℝ) ≤ δ := by
      rw [← hmeas]
      exact hmono.trans (hprob.trans hsum_δ)
    exact (div_le_iff₀ hXpos).mp hdiv
  have hpart : #(X.filter (IsSafeBalanced g σ η F Y)) +
      #(X.filter fun x => ¬ IsSafeBalanced g σ η F Y x) = #X :=
    Finset.card_filter_add_card_filter_not _
  have hpartR : (#(X.filter (IsSafeBalanced g σ η F Y)) : ℝ) +
      (#(X.filter fun x => ¬ IsSafeBalanced g σ η F Y x) : ℝ) = #X := by exact_mod_cast hpart
  linarith

end SafeBalanced

/-! ### Part 2: Simulation Invariant, Branch Helper, and Alternating Simulator -/

section AlternatingSetup

variable {n m : ℕ} {O : Type*}

/-- Componentwise gadget application `g^n(x, y)_i = g(x_i, y_i)`. -/
@[expose] def gadgetVec (g : Fin m → Fin m → Bool) (x y : Fin n → Fin m) : Fin n → Bool :=
  fun i => g (x i) (y i)

/-- Coordinatewise evaluation of `gadgetVec g x y`. -/
theorem gadgetVec_apply (g : Fin m → Fin m → Bool) (x y : Fin n → Fin m) (i : Fin n) :
    gadgetVec g x y i = g (x i) (y i) := rfl

/-- Helper: dividing a list sum by a constant. -/
theorem sum_map_div_const {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) :
    (L.map fun a => f a / c).sum = (L.map f).sum / c := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, add_div]

/-- Query all coordinates in `I` and then sample a continuation tree from `ν (z|_I)`. -/
noncomputable def queryFinsetRandDisc (I : Finset (Fin n))
    (ν : (I → Bool) → RandomizedDecisionTree (Fin n) O) : RandomizedDecisionTree (Fin n) O :=
  (simplexPiFintype ν).map fun ts => queryFinset I fun β => ts fun i => β i.1

/-- Evaluation expectation under `queryFinsetRandDisc`. -/
theorem sum_queryFinsetRandDisc_eval (I : Finset (Fin n))
    (ν : (I → Bool) → RandomizedDecisionTree (Fin n) O) (z : Fin n → Bool) (h : O → ℝ) :
    ((queryFinsetRandDisc I ν).weights.sum fun t w => w * h (t.eval z)) =
      (ν fun i => z i.1).weights.sum fun t w => w * h (t.eval z) := by
  rw [queryFinsetRandDisc, sum_simplexMap]
  have hev : ∀ ts : (I → Bool) → DecisionTree (Fin n) O,
      h ((queryFinset I fun β => ts fun i => β i.1).eval z) = h ((ts fun i => z i.1).eval z) := by
    intro ts
    rw [eval_queryFinset]
    congr 3
    funext i
    simp [i.2]
  simp_rw [hev]
  exact sum_simplexPiFintype_eval ν (fun i => z i.1) (fun t => h (t.eval z))

/-- Expected query cost under `queryFinsetRandDisc`. -/
theorem expectedCost_queryFinsetRandDisc (I : Finset (Fin n))
    (ν : (I → Bool) → RandomizedDecisionTree (Fin n) O) (z : Fin n → Bool) :
    (queryFinsetRandDisc I ν).expectedCost z = (#I : ℝ) + (ν fun i => z i.1).expectedCost z := by
  rw [queryFinsetRandDisc, RandomizedDecisionTree.expectedCost_map]
  have hcost : ∀ ts : (I → Bool) → DecisionTree (Fin n) O,
      (((queryFinset I fun β => ts fun i => β i.1).cost z : ℕ) : ℝ) =
        (#I : ℝ) + ((ts fun i => z i.1).cost z : ℝ) := by
    intro ts
    rw [cost_queryFinset, Nat.cast_add]
    congr 1
    exact_mod_cast congrArg (fun t => DecisionTree.cost t z)
      (congrArg ts (funext fun i => by simp [i.2]))
  simp_rw [hcost]
  have hmarg := sum_simplexPiFintype_eval ν (fun i => z i.1)
    (fun t => (#I : ℝ) + (t.cost z : ℝ))
  rw [hmarg]
  simp_rw [mul_add]
  rw [Finsupp.sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ t ∈ (ν fun i => z i.1).weights.support, (ν fun i => z i.1).weights t = 1 from
      (ν fun i => z i.1).total, one_mul, RandomizedDecisionTree.expectedCost_eq_sum]
  rfl

/-- Explicit numerical parameter package for low-discrepancy randomized lifting on `n` blocks. -/
structure DiscSimParams (n : ℕ) [NeZero m] (g : Fin m → Fin m → Bool)
    (τ_hi σ η δ u q : ℝ) (r : ℕ) : Prop where
  hn : 2 ≤ n
  hr : 0 < r
  hτ_hi0 : 0 < τ_hi
  hτ_hi_lt : τ_hi < m
  hlog_gt : 1 < Real.logb 2 ((m : ℝ) / τ_hi)
  hσ0 : 0 < σ
  hστ : σ ≤ τ_hi
  hη0 : 0 < η
  hη1 : η ≤ 1 / 2
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1 / 2
  hgap : 16 * (n : ℝ) ^ 2 ≤ τ_hi / σ
  hratio : (n : ℝ) ^ (2 * r) ≤ τ_hi / σ
  hu : 1 ≤ u
  hsize : ((n * m : ℕ) : ℝ) ≤ u ^ r
  hq : 0 < q
  hweight : n * (((n + 1 : ℕ) : ℝ) * u * q) ≤ 1 / 2
  hdisc : 64 * ((m : ℝ) ^ 2 * (n : ℝ) ^ 2 / (σ * τ_hi)) ^ 4 *
    discrepancy (PMF.uniformOfFintype (Fin m × Fin m)) g ≤ (η * δ * q / (2 * n)) ^ 4

/-- Simulation invariant maintained along every node of an alternating protocol. -/
structure DiscInv (g : Fin m → Fin m → Bool) (τ_hi σ : ℝ) (turn : Bool)
    (F FA FB : Finset (Fin n)) (X Y : Finset (Fin n → Fin m)) (z : Fin n → Bool) : Prop where
  X_nonempty : X.Nonempty
  Y_nonempty : Y.Nonempty
  X_dense : IsDense (if turn then σ else τ_hi) F X
  Y_dense : IsDense (if turn then τ_hi else σ) F Y
  disj_AB : Disjoint FA FB
  part_compl : FA ∪ FB = Fᶜ
  X_fixed : ∀ x ∈ X, ∀ x' ∈ X, ∀ i ∈ FA, x i = x' i
  Y_fixed : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ i ∈ FB, y i = y' i
  agree : ∀ x ∈ X, ∀ y ∈ Y, ∀ i ∉ F, g (x i) (y i) = z i

/-- Symmetric entropy potential `Φ(F, X, Y) = (n + #F) log₂ m - log₂(#X) - log₂(#Y)`. -/
@[expose] noncomputable def discPotential (m : ℕ) (F : Finset (Fin n))
    (X Y : Finset (Fin n → Fin m)) : ℝ :=
  ((n + #F : ℕ) : ℝ) * Real.logb 2 m - Real.logb 2 (#X : ℝ) - Real.logb 2 (#Y : ℝ)

/-- Potential at the root (`F = univ, X = univ, Y = univ`) vanishes. -/
theorem discPotential_univ (m : ℕ) :
    discPotential (n := n) m Finset.univ Finset.univ Finset.univ = 0 := by
  unfold discPotential
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow,
    Nat.cast_add]
  ring

/-- Difference of `discPotential` when removing `I ⊆ F` from the free coordinates. -/
theorem discPotential_sdiff_sub {m : ℕ} {F I : Finset (Fin n)} (hI : I ⊆ F)
    (X Y X' Y' : Finset (Fin n → Fin m)) :
    discPotential m (F \ I) X' Y' - discPotential m F X Y =
      (Real.logb 2 (#X : ℝ) - Real.logb 2 (#X' : ℝ)) +
      (Real.logb 2 (#Y : ℝ) - Real.logb 2 (#Y' : ℝ)) -
      (#I : ℝ) * Real.logb 2 m := by
  have hcard : ((n + #(F \ I) : ℕ) : ℝ) = ((n + #F : ℕ) : ℝ) - (#I : ℝ) := by
    have h1 : #(F \ I) = #F - #I := Finset.card_sdiff_of_subset hI
    have h2 : #I ≤ #F := Finset.card_le_card hI
    have hnat : n + (#F - #I) + #I = n + #F := by omega
    have hR : ((n + (#F - #I) : ℕ) : ℝ) + (#I : ℝ) = ((n + #F : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [h1]; linarith
  unfold discPotential
  rw [hcard]
  ring

/-- Under `DiscInv`, `#X * #Y ≤ m ^ (n + #F)`, so `discPotential ≥ 0`. -/
theorem discPotential_nonneg {g : Fin m → Fin m → Bool} {τ_hi σ : ℝ} {turn : Bool}
    {F FA FB : Finset (Fin n)} {X Y : Finset (Fin n → Fin m)} {z : Fin n → Bool}
    (hI : DiscInv g τ_hi σ turn F FA FB X Y z) :
    0 ≤ discPotential m F X Y := by
  have hXcard : #X ≤ m ^ #(FAᶜ : Finset (Fin n)) :=
    card_le_pow_of_fixed (J := FA) (X := X) hI.X_fixed
  have hYcard : #Y ≤ m ^ #(FBᶜ : Finset (Fin n)) :=
    card_le_pow_of_fixed (J := FB) (X := Y) hI.Y_fixed
  have hXcardR : (#X : ℝ) ≤ (m : ℝ) ^ #(FAᶜ : Finset (Fin n)) := by exact_mod_cast hXcard
  have hYcardR : (#Y : ℝ) ≤ (m : ℝ) ^ #(FBᶜ : Finset (Fin n)) := by exact_mod_cast hYcard
  have hsum_exp : #(FAᶜ : Finset (Fin n)) + #(FBᶜ : Finset (Fin n)) = n + #F := by
    have hAB : #(FA ∪ FB) = #FA + #FB := Finset.card_union_of_disjoint hI.disj_AB
    rw [hI.part_compl, Finset.card_compl, Fintype.card_fin] at hAB
    have hFA : #(FAᶜ : Finset (Fin n)) = n - #FA := by simp [Finset.card_compl]
    have hFB : #(FBᶜ : Finset (Fin n)) = n - #FB := by simp [Finset.card_compl]
    have hFle : #F ≤ n := (Finset.card_le_univ F).trans_eq (Fintype.card_fin n)
    omega
  have hXpos : (0 : ℝ) < #X := by exact_mod_cast hI.X_nonempty.card_pos
  have hYpos : (0 : ℝ) < #Y := by exact_mod_cast hI.Y_nonempty.card_pos
  have hlogX : Real.logb 2 (#X : ℝ) ≤ (#(FAᶜ : Finset (Fin n)) : ℝ) * Real.logb 2 m := by
    have h := Real.logb_le_logb_of_le one_lt_two hXpos hXcardR
    rwa [Real.logb_pow] at h
  have hlogY : Real.logb 2 (#Y : ℝ) ≤ (#(FBᶜ : Finset (Fin n)) : ℝ) * Real.logb 2 m := by
    have h := Real.logb_le_logb_of_le one_lt_two hYpos hYcardR
    rwa [Real.logb_pow] at h
  have hsumR : (#(FAᶜ : Finset (Fin n)) : ℝ) + (#(FBᶜ : Finset (Fin n)) : ℝ) =
      ((n + #F : ℕ) : ℝ) := by exact_mod_cast hsum_exp
  have hmul : (#(FAᶜ : Finset (Fin n)) : ℝ) * Real.logb 2 m +
      (#(FBᶜ : Finset (Fin n)) : ℝ) * Real.logb 2 m = ((n + #F : ℕ) : ℝ) * Real.logb 2 m := by
    rw [← add_mul, hsumR]
  unfold discPotential
  linarith

/-- Single branch of the alternating simulator: partition `S` into `τ_hi`-dense pieces, sample a
piece proportionally to `#q.P / #S`, query `q.I`, and invoke `cont`. -/
noncomputable def simDiscBranch [Inhabited O]
    (τ_hi : ℝ) (hτ : 0 < τ_hi) (F : Finset (Fin n)) (S : Finset (Fin n → Fin m))
    (cont : Piece n m → (Fin n → Bool) → RandomizedDecisionTree (Fin n) O) :
    RandomizedDecisionTree (Fin n) O := by
  classical
  exact if hS : S.Nonempty then
    let hpart := exists_fullPartition hτ F S
    let L := hpart.choose
    have hL : FullPartition τ_hi F S L := hpart.choose_spec
    have hSpos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
    have hwsum : (L.map fun q => (#q.P : ℝ) / #S).sum = 1 := by
      rw [sum_map_div_const, hL.sum_card, div_self hSpos.ne']
    simplexBind (simplexOfList L (fun q => (#q.P : ℝ) / #S)
        (fun _ _ => by positivity) hwsum) fun q =>
      queryFinsetRandDisc q.I fun β =>
        cont q (fun i => if hi : i ∈ q.I then β ⟨i, hi⟩ else false)
  else
    StdSimplex.single (.leaf default)

/-- Exact error-probability decomposition for `simDiscBranch`. -/
theorem simDiscBranch_errorProb [Inhabited O]
    (τ_hi : ℝ) (hτ : 0 < τ_hi) (F : Finset (Fin n)) (S : Finset (Fin n → Fin m))
    (hS : S.Nonempty)
    (cont : Piece n m → (Fin n → Bool) → RandomizedDecisionTree (Fin n) O)
    (f : (Fin n → Bool) → O) (z : Fin n → Bool)
    (hcongr : ∀ pc : Piece n m,
      cont pc (fun i => if i ∈ pc.I then z i else false) = cont pc z) :
    (#S : ℝ) * (simDiscBranch τ_hi hτ F S cont).errorProb f z =
      ((exists_fullPartition hτ F S).choose.map fun pc =>
        (#pc.P : ℝ) * (cont pc z).errorProb f z).sum := by
  classical
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  unfold simDiscBranch
  simp only [hS, ↓reduceDIte, RandomizedDecisionTree.errorProb_eq_sum,
    sum_simplexBind, sum_simplexOfList]
  have hqerr : ∀ pc : Piece n m,
      ((queryFinsetRandDisc pc.I fun β =>
          cont pc (fun i => if hi : i ∈ pc.I then β ⟨i, hi⟩ else false)).weights.sum
        fun t w => w * if t.eval z = f z then (0 : ℝ) else 1) =
        (cont pc z).errorProb f z := fun pc => by
    rw [sum_queryFinsetRandDisc_eval pc.I _ z (fun o => if o = f z then (0 : ℝ) else 1),
      RandomizedDecisionTree.errorProb_eq_sum]
    simpa only [dite_eq_ite] using congrArg
      (fun μ => μ.weights.sum fun t w => w * if t.eval z = f z then (0 : ℝ) else 1)
      (hcongr pc)
  simp_rw [hqerr]
  let L := (exists_fullPartition hτ F S).choose
  change (#S : ℝ) * (L.map fun pc => (#pc.P : ℝ) / #S * (cont pc z).errorProb f z).sum =
    (L.map fun pc => (#pc.P : ℝ) * (cont pc z).errorProb f z).sum
  induction L with
  | nil => simp
  | cons pc L' ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, ih]
    congr 1; field_simp

/-- Exact expected-cost decomposition for `simDiscBranch`. -/
theorem simDiscBranch_expectedCost [Inhabited O]
    (τ_hi : ℝ) (hτ : 0 < τ_hi) (F : Finset (Fin n)) (S : Finset (Fin n → Fin m))
    (hS : S.Nonempty)
    (cont : Piece n m → (Fin n → Bool) → RandomizedDecisionTree (Fin n) O)
    (z : Fin n → Bool)
    (hcongr : ∀ pc : Piece n m,
      cont pc (fun i => if i ∈ pc.I then z i else false) = cont pc z) :
    (#S : ℝ) * (simDiscBranch τ_hi hτ F S cont).expectedCost z =
      ((exists_fullPartition hτ F S).choose.map fun pc =>
        (#pc.P : ℝ) * ((#pc.I : ℝ) + (cont pc z).expectedCost z)).sum := by
  classical
  have hSpos : (0 : ℝ) < #S := by exact_mod_cast hS.card_pos
  conv_lhs =>
    rw [simDiscBranch]
    simp only [hS, ↓reduceDIte, RandomizedDecisionTree.expectedCost_eq_sum,
      sum_simplexBind, sum_simplexOfList]
  have hqcost : ∀ pc : Piece n m,
      ((queryFinsetRandDisc pc.I fun β =>
          cont pc (fun i => if hi : i ∈ pc.I then β ⟨i, hi⟩ else false)).weights.sum
        fun t w => w * (t.cost z : ℝ)) =
        (#pc.I : ℝ) + (cont pc z).expectedCost z := fun pc => by
    rw [← RandomizedDecisionTree.expectedCost_eq_sum, expectedCost_queryFinsetRandDisc]
    simpa only [dite_eq_ite] using congrArg
      (fun μ => (#pc.I : ℝ) + μ.expectedCost z) (hcongr pc)
  simp_rw [hqcost]
  let L := (exists_fullPartition hτ F S).choose
  change (#S : ℝ) *
      (L.map fun pc => (#pc.P : ℝ) / #S * ((#pc.I : ℝ) + (cont pc z).expectedCost z)).sum =
    (L.map fun pc => (#pc.P : ℝ) * ((#pc.I : ℝ) + (cont pc z).expectedCost z)).sum
  induction L with
  | nil => simp
  | cons pc L' ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add, ih]
    congr 1; field_simp

/-- Alternating randomized decision-tree simulator for a symmetric low-discrepancy gadget `g`
(returns `O` directly with zero aborts). Structural recursion is on the protocol `p`. -/
noncomputable def simDiscProtocol [Inhabited O]
    (g : Fin m → Fin m → Bool) (τ_hi σ η : ℝ) (hτ : 0 < τ_hi) :
    Protocol (Fin n → Fin m) (Fin n → Fin m) O → Bool →
    Finset (Fin n) → Finset (Fin n → Fin m) → Finset (Fin n → Fin m) →
    RandomizedDecisionTree (Fin n) O
  | .output o, _, _, _, _ => StdSimplex.single (.leaf o)
  | .alice send p₀ p₁, true, F, X, Y => by
    classical
    let Xg := X.filter (IsSafeBalanced g σ η F Y)
    exact if hXg : Xg.Nonempty then
      let X₀ := Xg.filter fun x => send x = false
      let X₁ := Xg.filter fun x => send x = true
      have hXgpos : (0 : ℝ) < #Xg := by exact_mod_cast hXg.card_pos
      have hsum : (#X₀ : ℝ) / #Xg + (#X₁ : ℝ) / #Xg = 1 := by
        have hpart : #X₀ + #X₁ = #Xg := by
          have := Finset.card_filter_add_card_filter_not (s := Xg) (fun x => send x = false)
          simpa [X₀, X₁, Bool.not_eq_false] using this
        have hpartR : (#X₀ : ℝ) + #X₁ = #Xg := by exact_mod_cast hpart
        rw [← add_div, hpartR, div_self hXgpos.ne']
      mixSimplex ((#X₀ : ℝ) / #Xg) ((#X₁ : ℝ) / #Xg) (by positivity) (by positivity) hsum
        (simDiscBranch τ_hi hτ F X₀ fun q β =>
          simDiscProtocol g τ_hi σ η hτ p₀ false (F \ q.I) q.P (gadgetFiber g Y q.I q.α β))
        (simDiscBranch τ_hi hτ F X₁ fun q β =>
          simDiscProtocol g τ_hi σ η hτ p₁ false (F \ q.I) q.P (gadgetFiber g Y q.I q.α β))
    else
      StdSimplex.single (.leaf default)
  | .bob send p₀ p₁, false, F, X, Y => by
    classical
    let Yg := Y.filter (IsSafeBalanced g σ η F X)
    exact if hYg : Yg.Nonempty then
      let Y₀ := Yg.filter fun y => send y = false
      let Y₁ := Yg.filter fun y => send y = true
      have hYgpos : (0 : ℝ) < #Yg := by exact_mod_cast hYg.card_pos
      have hsum : (#Y₀ : ℝ) / #Yg + (#Y₁ : ℝ) / #Yg = 1 := by
        have hpart : #Y₀ + #Y₁ = #Yg := by
          have := Finset.card_filter_add_card_filter_not (s := Yg) (fun y => send y = false)
          simpa [Y₀, Y₁, Bool.not_eq_false] using this
        have hpartR : (#Y₀ : ℝ) + #Y₁ = #Yg := by exact_mod_cast hpart
        rw [← add_div, hpartR, div_self hYgpos.ne']
      mixSimplex ((#Y₀ : ℝ) / #Yg) ((#Y₁ : ℝ) / #Yg) (by positivity) (by positivity) hsum
        (simDiscBranch τ_hi hτ F Y₀ fun q β =>
          simDiscProtocol g τ_hi σ η hτ p₀ true (F \ q.I) (gadgetFiber g X q.I q.α β) q.P)
        (simDiscBranch τ_hi hτ F Y₁ fun q β =>
          simDiscProtocol g τ_hi σ η hτ p₁ true (F \ q.I) (gadgetFiber g X q.I q.α β) q.P)
    else
      StdSimplex.single (.leaf default)
  | _, _, _, _, _ => StdSimplex.single (.leaf default)

/-- Equation lemma for `simDiscProtocol` at `.output`. -/
theorem simDiscProtocol_output [Inhabited O]
    (g : Fin m → Fin m → Bool) (τ_hi σ η : ℝ) (hτ : 0 < τ_hi)
    (o : O) (turn : Bool) (F : Finset (Fin n)) (X Y : Finset (Fin n → Fin m)) :
    simDiscProtocol g τ_hi σ η hτ (.output o) turn F X Y = StdSimplex.single (.leaf o) := by
  rfl

/-- Error-probability equation for `simDiscProtocol` at an Alice node (`turn = true`). -/
theorem simDiscProtocol_errorProb_alice [Inhabited O]
    (g : Fin m → Fin m → Bool) (τ_hi σ η : ℝ) (hτ : 0 < τ_hi)
    (send : (Fin n → Fin m) → Bool) (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (F : Finset (Fin n)) (X Y : Finset (Fin n → Fin m))
    (hXg_ne : (@Finset.filter _ (IsSafeBalanced g σ η F Y) (Classical.decPred _) X).Nonempty)
    (f : (Fin n → Bool) → O) (z : Fin n → Bool) :
    let Xg := @Finset.filter _ (IsSafeBalanced g σ η F Y) (Classical.decPred _) X
    let X₀ := Xg.filter fun x => send x = false
    let X₁ := Xg.filter fun x => send x = true
    (#Xg : ℝ) * (simDiscProtocol g τ_hi σ η hτ (.alice send p₀ p₁) true F X Y).errorProb f z =
      (#X₀ : ℝ) * (simDiscBranch τ_hi hτ F X₀ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₀ false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)).errorProb f z +
      (#X₁ : ℝ) * (simDiscBranch τ_hi hτ F X₁ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₁ false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)).errorProb f z := by
  classical
  have hXg_pos : (0 : ℝ) < #(X.filter (IsSafeBalanced g σ η F Y)) := by
    exact_mod_cast hXg_ne.card_pos
  dsimp only
  rw [simDiscProtocol]
  simp only [hXg_ne, ↓reduceDIte, RandomizedDecisionTree.errorProb_eq_sum, sum_mixSimplex]
  simp only [← RandomizedDecisionTree.errorProb_eq_sum]
  field_simp

/-- Error-probability equation for `simDiscProtocol` at a Bob node (`turn = false`). -/
theorem simDiscProtocol_errorProb_bob [Inhabited O]
    (g : Fin m → Fin m → Bool) (τ_hi σ η : ℝ) (hτ : 0 < τ_hi)
    (send : (Fin n → Fin m) → Bool) (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (F : Finset (Fin n)) (X Y : Finset (Fin n → Fin m))
    (hYg_ne : (@Finset.filter _ (IsSafeBalanced g σ η F X) (Classical.decPred _) Y).Nonempty)
    (f : (Fin n → Bool) → O) (z : Fin n → Bool) :
    let Yg := @Finset.filter _ (IsSafeBalanced g σ η F X) (Classical.decPred _) Y
    let Y₀ := Yg.filter fun y => send y = false
    let Y₁ := Yg.filter fun y => send y = true
    (#Yg : ℝ) * (simDiscProtocol g τ_hi σ η hτ (.bob send p₀ p₁) false F X Y).errorProb f z =
      (#Y₀ : ℝ) * (simDiscBranch τ_hi hτ F Y₀ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₀ true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P).errorProb f z +
      (#Y₁ : ℝ) * (simDiscBranch τ_hi hτ F Y₁ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₁ true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P).errorProb f z := by
  classical
  have hYg_pos : (0 : ℝ) < #(Y.filter (IsSafeBalanced g σ η F X)) := by
    exact_mod_cast hYg_ne.card_pos
  dsimp only
  rw [simDiscProtocol]
  simp only [hYg_ne, ↓reduceDIte, RandomizedDecisionTree.errorProb_eq_sum, sum_mixSimplex]
  simp only [← RandomizedDecisionTree.errorProb_eq_sum]
  field_simp

/-- Expected-cost equation for `simDiscProtocol` at an Alice node (`turn = true`). -/
theorem simDiscProtocol_expectedCost_alice [Inhabited O]
    (g : Fin m → Fin m → Bool) (τ_hi σ η : ℝ) (hτ : 0 < τ_hi)
    (send : (Fin n → Fin m) → Bool) (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (F : Finset (Fin n)) (X Y : Finset (Fin n → Fin m))
    (hXg_ne : (@Finset.filter _ (IsSafeBalanced g σ η F Y) (Classical.decPred _) X).Nonempty)
    (z : Fin n → Bool) :
    let Xg := @Finset.filter _ (IsSafeBalanced g σ η F Y) (Classical.decPred _) X
    let X₀ := Xg.filter fun x => send x = false
    let X₁ := Xg.filter fun x => send x = true
    (simDiscProtocol g τ_hi σ η hτ (.alice send p₀ p₁) true F X Y).expectedCost z =
      (#X₀ : ℝ) / #Xg * (simDiscBranch τ_hi hτ F X₀ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₀ false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)).expectedCost z +
      (#X₁ : ℝ) / #Xg * (simDiscBranch τ_hi hτ F X₁ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₁ false (F \ q.I) q.P
          (gadgetFiber g Y q.I q.α β)).expectedCost z := by
  classical
  dsimp only
  conv_lhs =>
    rw [simDiscProtocol]
    simp only [hXg_ne, ↓reduceDIte, RandomizedDecisionTree.expectedCost_eq_sum, sum_mixSimplex]
    simp only [← RandomizedDecisionTree.expectedCost_eq_sum]

/-- Expected-cost equation for `simDiscProtocol` at a Bob node (`turn = false`). -/
theorem simDiscProtocol_expectedCost_bob [Inhabited O]
    (g : Fin m → Fin m → Bool) (τ_hi σ η : ℝ) (hτ : 0 < τ_hi)
    (send : (Fin n → Fin m) → Bool) (p₀ p₁ : Protocol (Fin n → Fin m) (Fin n → Fin m) O)
    (F : Finset (Fin n)) (X Y : Finset (Fin n → Fin m))
    (hYg_ne : (@Finset.filter _ (IsSafeBalanced g σ η F X) (Classical.decPred _) Y).Nonempty)
    (z : Fin n → Bool) :
    let Yg := @Finset.filter _ (IsSafeBalanced g σ η F X) (Classical.decPred _) Y
    let Y₀ := Yg.filter fun y => send y = false
    let Y₁ := Yg.filter fun y => send y = true
    (simDiscProtocol g τ_hi σ η hτ (.bob send p₀ p₁) false F X Y).expectedCost z =
      (#Y₀ : ℝ) / #Yg * (simDiscBranch τ_hi hτ F Y₀ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₀ true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P).expectedCost z +
      (#Y₁ : ℝ) / #Yg * (simDiscBranch τ_hi hτ F Y₁ fun q β =>
        simDiscProtocol g τ_hi σ η hτ p₁ true (F \ q.I)
          (gadgetFiber g X q.I q.α β) q.P).expectedCost z := by
  classical
  dsimp only
  conv_lhs =>
    rw [simDiscProtocol]
    simp only [hYg_ne, ↓reduceDIte, RandomizedDecisionTree.expectedCost_eq_sum, sum_mixSimplex]
    simp only [← RandomizedDecisionTree.expectedCost_eq_sum]

/-- Helper: child invariant and fiber bounds after an Alice piece step (`turn = true → false`). -/
theorem DiscInv.alice_child {g : Fin m → Fin m → Bool}
    {τ_hi σ η : ℝ} {F FA FB : Finset (Fin n)} {X Y Xb : Finset (Fin n → Fin m)} {z : Fin n → Bool}
    (hI : DiscInv g τ_hi σ true F FA FB X Y z)
    (hXb : Xb ⊆ @Finset.filter _ (IsSafeBalanced g σ η F Y) (Classical.decPred _) X)
    {L : List (Piece n m)} (hL : FullPartition τ_hi F Xb L)
    {pc : Piece n m} (hpc : pc ∈ L) :
    let Y' := gadgetFiber g Y pc.I pc.α z
    DiscInv g τ_hi σ false (F \ pc.I) (FA ∪ pc.I) FB pc.P Y' z ∧
    (1 - η) * (#Y : ℝ) ≤ (2 : ℝ) ^ #pc.I * (#Y' : ℝ) := by
  classical
  have hPne := hL.nonempty pc hpc
  have hPsub := hL.subset pc hpc
  have hIsub := hL.I_subset pc hpc
  have hPfix := hL.fixed pc hpc
  have hPdense := hL.dense pc hpc
  have ⟨x₀, hx₀⟩ := hPne
  have hx₀g : IsSafeBalanced g σ η F Y x₀ := (Finset.mem_filter.mp (hXb (hPsub hx₀))).2
  have hfib_eq : gadgetFiber g Y pc.I pc.α z = gadgetFiber g Y pc.I x₀ z :=
    gadgetFiber_congr_left g Y pc.I (fun i hi => (hPfix x₀ hx₀ i hi).symm) z
  have hbounds := hx₀g.card_fiber_bounds hI.Y_nonempty hIsub z
  rw [← hfib_eq] at hbounds
  have hY'ne : (gadgetFiber g Y pc.I pc.α z).Nonempty := by
    rw [hfib_eq]
    exact hx₀g.1.fiber_nonempty hI.Y_nonempty hIsub z
  have hPsubX : pc.P ⊆ X := fun x hx => (Finset.mem_filter.mp (hXb (hPsub hx))).1
  have hdisj : Disjoint (FA ∪ pc.I) FB := by
    rw [Finset.disjoint_union_left]
    refine ⟨hI.disj_AB, Finset.disjoint_left.mpr fun i hiI hiFB => ?_⟩
    have hiF : i ∈ F := hIsub hiI
    have hiFc : i ∈ Fᶜ := by rw [← hI.part_compl]; exact Finset.mem_union_right FA hiFB
    exact (Finset.mem_compl.mp hiFc) hiF
  have hpart : (FA ∪ pc.I) ∪ FB = (F \ pc.I)ᶜ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff, not_and, not_not]
    have hFc : i ∈ FA ∨ i ∈ FB ↔ i ∉ F := by
      have := Finset.ext_iff.mp hI.part_compl i
      simpa [Finset.mem_union, Finset.mem_compl] using this
    tauto
  refine ⟨⟨hPne, hY'ne, hPdense, hfib_eq ▸ hx₀g.1.dense pc.I hIsub z, hdisj, hpart, ?_, ?_, ?_⟩,
    hbounds.1⟩
  · intro x hx x' hx' i hi
    rcases Finset.mem_union.mp hi with hiFA | hiI
    · exact hI.X_fixed x (hPsubX hx) x' (hPsubX hx') i hiFA
    · exact (hPfix x hx i hiI).trans (hPfix x' hx' i hiI).symm
  · intro y hy y' hy' i hiFB
    exact hI.Y_fixed y (gadgetFiber_subset _ _ _ _ _ hy) y' (gadgetFiber_subset _ _ _ _ _ hy') i
      hiFB
  · intro x hx y hy i hi
    by_cases hiF : i ∈ F
    · have hiI : i ∈ pc.I := by
        by_contra hni; exact hi (Finset.mem_sdiff.mpr ⟨hiF, hni⟩)
      rw [hPfix x hx i hiI]
      exact (mem_gadgetFiber.mp hy).2 i hiI
    · exact hI.agree x (hPsubX hx) y (gadgetFiber_subset _ _ _ _ _ hy) i hiF

/-- Helper: child invariant and fiber bounds after a Bob piece step (`turn = false → true`). -/
theorem DiscInv.bob_child {g : Fin m → Fin m → Bool} (hg : ∀ a c, g a c = g c a)
    {τ_hi σ η : ℝ} {F FA FB : Finset (Fin n)} {X Y Yb : Finset (Fin n → Fin m)} {z : Fin n → Bool}
    (hI : DiscInv g τ_hi σ false F FA FB X Y z)
    (hYb : Yb ⊆ @Finset.filter _ (IsSafeBalanced g σ η F X) (Classical.decPred _) Y)
    {L : List (Piece n m)} (hL : FullPartition τ_hi F Yb L)
    {pc : Piece n m} (hpc : pc ∈ L) :
    let X' := gadgetFiber g X pc.I pc.α z
    DiscInv g τ_hi σ true (F \ pc.I) FA (FB ∪ pc.I) X' pc.P z ∧
    (1 - η) * (#X : ℝ) ≤ (2 : ℝ) ^ #pc.I * (#X' : ℝ) := by
  classical
  have hPne := hL.nonempty pc hpc
  have hPsub := hL.subset pc hpc
  have hIsub := hL.I_subset pc hpc
  have hPfix := hL.fixed pc hpc
  have hPdense := hL.dense pc hpc
  have ⟨y₀, hy₀⟩ := hPne
  have hy₀g : IsSafeBalanced g σ η F X y₀ := (Finset.mem_filter.mp (hYb (hPsub hy₀))).2
  have hfib_eq : gadgetFiber g X pc.I pc.α z = gadgetFiber g X pc.I y₀ z :=
    gadgetFiber_congr_left g X pc.I (fun i hi => (hPfix y₀ hy₀ i hi).symm) z
  have hbounds := hy₀g.card_fiber_bounds hI.X_nonempty hIsub z
  rw [← hfib_eq] at hbounds
  have hX'ne : (gadgetFiber g X pc.I pc.α z).Nonempty := by
    rw [hfib_eq]
    exact hy₀g.1.fiber_nonempty hI.X_nonempty hIsub z
  have hPsubY : pc.P ⊆ Y := fun y hy => (Finset.mem_filter.mp (hYb (hPsub hy))).1
  have hdisj : Disjoint FA (FB ∪ pc.I) := by
    rw [Finset.disjoint_union_right]
    refine ⟨hI.disj_AB, Finset.disjoint_right.mpr fun i hiI hiFA => ?_⟩
    have hiF : i ∈ F := hIsub hiI
    have hiFc : i ∈ Fᶜ := by rw [← hI.part_compl]; exact Finset.mem_union_left FB hiFA
    exact (Finset.mem_compl.mp hiFc) hiF
  have hpart : FA ∪ (FB ∪ pc.I) = (F \ pc.I)ᶜ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_sdiff, not_and, not_not]
    have hFc : i ∈ FA ∨ i ∈ FB ↔ i ∉ F := by
      have := Finset.ext_iff.mp hI.part_compl i
      simpa [Finset.mem_union, Finset.mem_compl] using this
    tauto
  refine ⟨⟨hX'ne, hPne, hfib_eq ▸ hy₀g.1.dense pc.I hIsub z, hPdense, hdisj, hpart, ?_, ?_, ?_⟩,
    hbounds.1⟩
  · intro x hx x' hx' i hiFA
    exact hI.X_fixed x (gadgetFiber_subset _ _ _ _ _ hx) x' (gadgetFiber_subset _ _ _ _ _ hx') i
      hiFA
  · intro y hy y' hy' i hi
    rcases Finset.mem_union.mp hi with hiFB | hiI
    · exact hI.Y_fixed y (hPsubY hy) y' (hPsubY hy') i hiFB
    · exact (hPfix y hy i hiI).trans (hPfix y' hy' i hiI).symm
  · intro x hx y hy i hi
    by_cases hiF : i ∈ F
    · have hiI : i ∈ pc.I := by
        by_contra hni; exact hi (Finset.mem_sdiff.mpr ⟨hiF, hni⟩)
      rw [hPfix y hy i hiI, hg]
      exact (mem_gadgetFiber.mp hx).2 i hiI
    · exact hI.agree x (gadgetFiber_subset _ _ _ _ _ hx) y (hPsubY hy) i hiF

/-- Number of pairs `(x, y) ∈ X × Y` with `gadgetVec g x y = z` on which `p` errs against `f z`. -/
@[expose] noncomputable def badDiscPairs (g : Fin m → Fin m → Bool)
    (p : Protocol (Fin n → Fin m) (Fin n → Fin m) O) (f : (Fin n → Bool) → O)
    (X Y : Finset (Fin n → Fin m)) (z : Fin n → Bool) : ℕ := by
  classical
  exact ((X ×ˢ Y).filter fun xy => gadgetVec g xy.1 xy.2 = z ∧ p.run xy.1 xy.2 ≠ f z).card

/-- `badDiscPairs` depends on the protocol only through its `run` function. -/
theorem badDiscPairs_congr_run {g : Fin m → Fin m → Bool}
    {p q : Protocol (Fin n → Fin m) (Fin n → Fin m) O} (hpq : ∀ x y, p.run x y = q.run x y)
    (f : (Fin n → Bool) → O) (X Y : Finset (Fin n → Fin m)) (z : Fin n → Bool) :
    badDiscPairs g p f X Y z = badDiscPairs g q f X Y z := by
  classical
  unfold badDiscPairs
  congr 1; ext xy; simp [hpq]

/-- Express `badDiscPairs` on `univ × univ` as an indicator sum over the gadget preimage. -/
theorem badDiscPairs_univ_eq_sum {g : Fin m → Fin m → Bool}
    (p : Protocol (Fin n → Fin m) (Fin n → Fin m) O) (f : (Fin n → Bool) → O)
    (z : Fin n → Bool) :
    (badDiscPairs g p f Finset.univ Finset.univ z : ℝ) =
      ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Fin m) × (Fin n → Fin m) =>
        gadgetVec g xy.1 xy.2 = z),
        @ite _ (p.run xy.1 xy.2 ≠ f z) (Classical.propDecidable _) (1 : ℝ) 0 := by
  classical
  unfold badDiscPairs
  have hsum : (∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Fin m) × (Fin n → Fin m) =>
        gadgetVec g xy.1 xy.2 = z),
        @ite _ (p.run xy.1 xy.2 ≠ f z) (Classical.propDecidable _) (1 : ℝ) 0) =
      ((Finset.univ.filter (fun xy : (Fin n → Fin m) × (Fin n → Fin m) =>
        gadgetVec g xy.1 xy.2 = z)).filter (fun xy => p.run xy.1 xy.2 ≠ f z)).card := by
    trans (∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Fin m) × (Fin n → Fin m) =>
        gadgetVec g xy.1 xy.2 = z), if p.run xy.1 xy.2 ≠ f z then (1 : ℝ) else 0)
    · exact Finset.sum_congr rfl fun _ _ => ite_congr rfl (fun _ => rfl) (fun _ => rfl)
    · rw [Finset.sum_boole]
  rw [hsum]
  congr 2; ext xy; simp [Finset.mem_filter]

/-- `gadgetFiber` depends on the target bit vector only on coordinates in `I`. -/
theorem gadgetFiber_congr_beta (g : Fin m → Fin m → Bool)
    (Y : Finset (Fin n → Fin m)) (I : Finset (Fin n)) (α : Fin n → Fin m)
    {β₁ β₂ : Fin n → Bool} (hβ : ∀ i ∈ I, β₁ i = β₂ i) :
    gadgetFiber g Y I α β₁ = gadgetFiber g Y I α β₂ := by
  ext y
  simp only [mem_gadgetFiber]
  exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [hβ i hi]

end AlternatingSetup

end CslibFrontier.Computability.Communication.Lifting
