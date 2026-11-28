module

public import CslibFrontier.Computability.Circuit.Boolean.AC0PRG.Restriction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Ajtai–Wigderson Pseudorandom Generator Framework

This module formalizes the `ℓ`-round Ajtai–Wigderson hybrid pseudorandom generator construction
from a pseudorandom subset/restriction distribution and a base pseudorandom distribution, together
with its unbounded-fan-in (`AC⁰`) circuit complexity.

## Main definitions

* `CslibFrontier.Circuit.awCombineWith`: the `ℓ`-round Ajtai–Wigderson combiner with a fallback
string.
* `CslibFrontier.Circuit.awCombine`: the `ℓ`-round Ajtai–Wigderson combiner with all-`false`
fallback.
* `CslibFrontier.Circuit.iidPMF`: `ℓ`-fold independent product of a probability mass function.
* `CslibFrontier.Circuit.awDist`: output distribution of the `ℓ`-round Ajtai–Wigderson generator.

## Main results

* `CslibFrontier.Circuit.awCombine_eq_true_iff`: explicit first-unrestricted-round disjunction
formula
  for `awCombine`.
* `CslibFrontier.Circuit.ajtai_wigderson_fools`: `ℓ` independent pseudorandom restriction rounds
  strictly `((ℓ + 1) * ε*)`-fool any restriction-closed class of Boolean functions.
* `CslibFrontier.Circuit.exists_awCombine_circuit`: if each round's bit function and subset
indicator
  belong to `ac0SizeFunctions n d s`, then `awCombine` has AND/OR depth at most `d + 2`, AND/OR
  cost at most `2 * ℓ * s + ℓ + 1`, and size at most `2 * ℓ * s + 2 * ℓ + 1`.

-/

public section

namespace CslibFrontier.Circuit

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-- The `ℓ`-round Ajtai–Wigderson combiner with fallback `tail`: coordinate `u` takes `X i u` at
the first round `i` where `u ∉ W i`, or `tail u` if `u ∈ W i` for all `i < ℓ`. -/
def awCombineWith {ι : Type*} [DecidableEq ι] :
    {ℓ : ℕ} → (Fin ℓ → Finset ι) → (Fin ℓ → ι → Bool) → (ι → Bool) → (ι → Bool)
  | 0, _, _, tail => tail
  | _ + 1, W, X, tail => fun u =>
    if u ∈ W 0 then
      awCombineWith (fun i => W i.succ) (fun i => X i.succ) tail u
    else
      X 0 u

/-- The `ℓ`-round Ajtai–Wigderson combiner with all-`false` fallback (`0^N`). -/
def awCombine {ι : Type*} [DecidableEq ι] {ℓ : ℕ}
    (W : Fin ℓ → Finset ι) (X : Fin ℓ → ι → Bool) : ι → Bool :=
  awCombineWith W X (fun _ => false)

/-- Explicit disjunction characterization of `awCombine`: `awCombine W X u = true` iff for some
round `i : Fin ℓ`, `X i u = true`, `u ∉ W i`, and `u ∈ W j` for all earlier rounds `j < i`. -/
theorem awCombine_eq_true_iff {ι : Type*} [DecidableEq ι] {ℓ : ℕ}
    (W : Fin ℓ → Finset ι) (X : Fin ℓ → ι → Bool) (u : ι) :
    awCombine W X u = true ↔
      ∃ i : Fin ℓ, X i u = true ∧ u ∉ W i ∧ ∀ j : Fin ℓ, j < i → u ∈ W j := by
  unfold awCombine
  induction ℓ with
  | zero =>
    simp [awCombineWith]
  | succ ℓ ih =>
    simp only [awCombineWith]
    by_cases hu0 : u ∈ W 0
    · rw [ite_eq_left hu0, ih]
      constructor
      · rintro ⟨i, hXi, hni, hall⟩
        refine ⟨i.succ, hXi, hni, fun j hj => ?_⟩
        refine Fin.cases (fun _ => hu0) (fun j' hj' => hall j' (Fin.succ_lt_succ_iff.1 hj')) j hj
      · rintro ⟨i, hXi, hni, hall⟩
        cases i using Fin.cases with
        | zero => exact absurd hu0 hni
        | succ i' =>
          exact ⟨i', hXi, hni, fun j hj => hall j.succ (Fin.succ_lt_succ_iff.2 hj)⟩
    · rw [ite_eq_right hu0]
      constructor
      · intro hX0
        exact ⟨0, hX0, hu0, fun j hj => absurd hj (Fin.not_lt_zero j)⟩
      · rintro ⟨i, hXi, hni, hall⟩
        cases i using Fin.cases with
        | zero => exact hXi
        | succ i' => exact absurd (hall 0 (Fin.succ_pos i')) hu0

private theorem awCombine_eq_awCombineWith_of_not_forall {ι : Type*} [DecidableEq ι]
    {ℓ : ℕ} (W : Fin ℓ → Finset ι) (X : Fin ℓ → ι → Bool) (y : ι → Bool)
    (hcovW : ¬ ∃ u : ι, ∀ i : Fin ℓ, u ∈ W i) :
    awCombine W X = awCombineWith W X y := by
  funext u
  have hall : ¬ ∀ i : Fin ℓ, u ∈ W i := fun hu => hcovW ⟨u, hu⟩
  clear hcovW
  unfold awCombine
  induction ℓ with
  | zero => exact absurd (fun i => i.elim0) hall
  | succ m ihm =>
    simp only [awCombineWith]
    by_cases hu0 : u ∈ W 0
    · rw [ite_eq_left hu0, ite_eq_left hu0]
      exact ihm (fun i => W i.succ) (fun i => X i.succ) fun hsucc =>
        hall (Fin.cases hu0 hsucc)
    · rw [ite_eq_right hu0, ite_eq_right hu0]

/-- Independent product of `ℓ` copies of a probability mass function `μ`. -/
noncomputable def iidPMF {α : Type*} (μ : PMF α) : (ℓ : ℕ) → PMF (Fin ℓ → α)
  | 0 => PMF.pure Fin.elim0
  | ℓ + 1 => μ.bind fun a₀ => (iidPMF μ ℓ).map fun as => Fin.cons a₀ as

/-- Zero-round `iidPMF` is the Dirac mass at `Fin.elim0`. -/
@[simp] theorem iidPMF_zero {α : Type*} (μ : PMF α) :
    iidPMF μ 0 = PMF.pure Fin.elim0 := by rfl

/-- Step equation for `iidPMF`. -/
theorem iidPMF_succ {α : Type*} (μ : PMF α) (ℓ : ℕ) :
    iidPMF μ (ℓ + 1) = μ.bind fun a₀ => (iidPMF μ ℓ).map fun as => Fin.cons a₀ as := by rfl

/-- The `ℓ`-round Ajtai–Wigderson output distribution from a subset distribution `μW` and a
base distribution `μX`. -/
noncomputable def awDist {ι : Type*} [DecidableEq ι] (ℓ : ℕ)
    (μW : PMF (Finset ι)) (μX : PMF (ι → Bool)) : PMF (ι → Bool) :=
  (iidPMF μW ℓ).bind fun W => (iidPMF μX ℓ).map fun X => awCombine W X

/-- Every component of a tuple in `(iidPMF μ ℓ).support` belongs to `μ.support`. -/
theorem mem_support_iidPMF {α : Type*} {μ : PMF α} :
    ∀ {ℓ : ℕ} {as : Fin ℓ → α}, as ∈ (iidPMF μ ℓ).support → ∀ i : Fin ℓ, as i ∈ μ.support
  | 0, _, _, i => i.elim0
  | ℓ + 1, as, has, i => by
    rw [iidPMF_succ, PMF.mem_support_bind_iff] at has
    rcases has with ⟨a₀, ha₀, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨tl, htl, rfl⟩
    exact Fin.cases ha₀ (fun j => mem_support_iidPMF htl j) i

/-- Every bit string in `(awDist ℓ μW μX).support` is `awCombine W X` for some `W` and `X` whose
components lie in `μW.support` and `μX.support`. -/
theorem mem_support_awDist {ι : Type*} [DecidableEq ι] {ℓ : ℕ}
    {μW : PMF (Finset ι)} {μX : PMF (ι → Bool)} {z : ι → Bool}
    (hz : z ∈ (awDist ℓ μW μX).support) :
    ∃ (W : Fin ℓ → Finset ι) (X : Fin ℓ → ι → Bool),
      (∀ i : Fin ℓ, W i ∈ μW.support) ∧ (∀ i : Fin ℓ, X i ∈ μX.support) ∧ awCombine W X = z := by
  rw [awDist, PMF.mem_support_bind_iff] at hz
  rcases hz with ⟨W, hW, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨X, hX, rfl⟩
  exact ⟨W, X, mem_support_iidPMF hW, mem_support_iidPMF hX, rfl⟩

private noncomputable def awHybridDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μW : PMF (Finset ι)) (μX : PMF (ι → Bool)) : ℕ → PMF (ι → Bool)
  | 0 => Cslib.Probability.PMF.uniformOfFintype (ι → Bool)
  | r + 1 =>
    μW.bind fun W₀ =>
      μX.bind fun X₀ =>
        (awHybridDist μW μX r).map fun Z => W₀.piecewise Z X₀

private theorem awHybridDist_eq_bind {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μW : PMF (Finset ι)) (μX : PMF (ι → Bool)) (ℓ : ℕ) :
    awHybridDist μW μX ℓ =
      (iidPMF μW ℓ).bind fun W =>
        (iidPMF μX ℓ).bind fun X =>
          (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)).map fun U => awCombineWith W X U := by
  induction ℓ with
  | zero =>
    ext z
    simp [awHybridDist, iidPMF, awCombineWith]
  | succ ℓ ih =>
    rw [awHybridDist, ih]
    simp only [iidPMF, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp]
    congr 1 with W₀
    rw [PMF.bind_comm]
    congr 1 with Ws

private theorem piecewise_uniform_uniform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Finset ι) (f : (ι → Bool) → ℝ) :
    (∑ U₁ : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) U₁).toReal *
      ∑ U₂ : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) U₂).toReal *
        f (W.piecewise U₁ U₂)) = 𝔼 z : ι → Bool, f z := by
  set U := Cslib.Probability.PMF.uniformOfFintype (ι → Bool)
  let swapPair : (ι → Bool) × (ι → Bool) ≃ (ι → Bool) × (ι → Bool) :=
    { toFun := fun p => (W.piecewise p.1 p.2, W.piecewise p.2 p.1)
      invFun := fun q => (W.piecewise q.1 q.2, W.piecewise q.2 q.1)
      left_inv := fun ⟨p₁, p₂⟩ => by
        ext u <;> by_cases hu : u ∈ W <;> simp [Finset.piecewise, hu]
      right_inv := fun ⟨q₁, q₂⟩ => by
        ext u <;> by_cases hu : u ∈ W <;> simp [Finset.piecewise, hu] }
  have hU (z : ι → Bool) : (U z).toReal = (Fintype.card (ι → Bool) : ℝ)⁻¹ := by
    simp [U, Cslib.Probability.PMF.uniformOfFintype_apply]
  simp_rw [hU, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type (f := fun p : (ι → Bool) × (ι → Bool) => f (W.piecewise p.1 p.2)),
    ← swapPair.sum_comp]
  have hpw (x y : ι → Bool) : W.piecewise (W.piecewise x y) (W.piecewise y x) = x := by
    funext u; by_cases hu : u ∈ W <;> simp [Finset.piecewise, hu]
  simp only [swapPair, Equiv.coe_fn_mk, Fintype.sum_prod_type, hpw, Finset.sum_const, card_univ,
    nsmul_eq_mul, Fintype.expect_eq_sum_div_card]
  have hpos : (0 : ℝ) < Fintype.card (ι → Bool) := by positivity
  field_simp
  rw [← Finset.mul_sum]

private theorem iidPMF_prob_forall_mem_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μW : PMF (Finset ι)) {q : ℝ} (hq0 : 0 ≤ q) (u : ι)
    (hu : ∑ W : Finset ι, (μW W).toReal * (if u ∈ W then 1 else 0) ≤ q) (ℓ : ℕ) :
    ∑ W : Fin ℓ → Finset ι, ((iidPMF μW ℓ) W).toReal *
      (if ∀ i : Fin ℓ, u ∈ W i then 1 else 0) ≤ q ^ ℓ := by
  induction ℓ with
  | zero =>
    simp only [iidPMF, PMF.pure_apply, Subsingleton.elim _ Fin.elim0]
    simp
  | succ ℓ ih =>
    have hcons :
        ∑ W : Fin (ℓ + 1) → Finset ι, ((iidPMF μW (ℓ + 1)) W).toReal *
            (if ∀ i : Fin (ℓ + 1), u ∈ W i then 1 else 0) =
          (∑ W₀ : Finset ι, (μW W₀).toReal * (if u ∈ W₀ then 1 else 0)) *
            (∑ Ws : Fin ℓ → Finset ι, ((iidPMF μW ℓ) Ws).toReal *
              (if ∀ i : Fin ℓ, u ∈ Ws i then 1 else 0)) := by
      let e : Finset ι × (Fin ℓ → Finset ι) ≃ (Fin (ℓ + 1) → Finset ι) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun W => (W 0, Fin.tail W)
          left_inv := fun ⟨W₀, Ws⟩ => by simp
          right_inv := fun W => Fin.cons_self_tail W }
      rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun W₀ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Ws _ => ?_
      have happ : ((iidPMF μW (ℓ + 1)) (e (W₀, Ws))).toReal =
          (μW W₀).toReal * ((iidPMF μW ℓ) Ws).toReal := by
        simp only [iidPMF, Cslib.Probability.PMF.bind_apply_toReal]
        rw [Finset.sum_eq_single W₀]
        · congr 1
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single Ws]
          · simp [e]
          · intro Ws' _ hne
            have hne' : e (W₀, Ws) ≠ e (W₀, Ws') := fun h =>
              hne (Prod.ext_iff.1 (e.injective h)).2.symm
            exact ite_eq_right hne'
          · simp
        · intro W₀' _ hne
          have hz : (((iidPMF μW ℓ).map (Fin.cons W₀')) (e (W₀, Ws))).toReal = 0 := by
            rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
            · simp
            · intro Ws' _
              have hne' : e (W₀, Ws) ≠ e (W₀', Ws') := fun h =>
                hne (Prod.ext_iff.1 (e.injective h)).1.symm
              exact ite_eq_right hne'
          rw [hz, mul_zero]
        · simp
      rw [happ]
      have hall_iff : (∀ i : Fin (ℓ + 1), u ∈ e (W₀, Ws) i) ↔
          (u ∈ W₀ ∧ ∀ i : Fin ℓ, u ∈ Ws i) := by
        simp [e, Fin.forall_fin_succ]
      by_cases h0 : u ∈ W₀ <;> by_cases hs : ∀ i : Fin ℓ, u ∈ Ws i <;>
        simp [hall_iff, h0, hs]
    rw [hcons, pow_succ']
    have hnonneg : 0 ≤ ∑ Ws : Fin ℓ → Finset ι, ((iidPMF μW ℓ) Ws).toReal *
        (if ∀ i : Fin ℓ, u ∈ Ws i then 1 else 0) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    exact mul_le_mul hu ih hnonneg hq0

/-- **The Ajtai–Wigderson Framework**:
Let `C` be a restriction-closed class of Boolean functions on a nonempty finite coordinate set `ι`,
and let `C'` be a class of Boolean functions perfectly fooled (`0`-error) by `μX`. Suppose `μW` is
a distribution on subsets `W ⊆ ι` such that:
1. For every coordinate `u ∈ ι`, `Pr_{W ~ μW}[u ∈ W] ≤ 1 - p`, where `0 < p ≤ 1`;
2. For every `f ∈ C`, `Pr_{W ~ μW, Y ~ Unif}[(x ↦ f (W.piecewise Y x)) ∉ C'] ≤ ε*`, where `0 < ε*`.
Then for every `ℓ ≥ 1` satisfying `(1 / p) * Real.log (Fintype.card ι / ε*) ≤ ℓ`, the `ℓ`-round
Ajtai–Wigderson distribution `awDist ℓ μW μX` strictly `((ℓ + 1) * ε*)`-fools every `f ∈ C`. -/
theorem ajtai_wigderson_fools {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {C C' : Set ((ι → Bool) → Bool)} [DecidablePred (· ∈ C')]
    (hclosed : ∀ f ∈ C, ∀ (W : Finset ι) (Y : ι → Bool),
      (fun x => f (W.piecewise Y x)) ∈ C)
    {μW : PMF (Finset ι)} {μX : PMF (ι → Bool)}
    (hfools' : ∀ g ∈ C', acceptProb μX g = unifAcceptProb g)
    {p εs : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hεs : 0 < εs)
    (hcov : ∀ u : ι, ∑ W : Finset ι, (μW W).toReal * (if u ∈ W then 1 else 0) ≤ 1 - p)
    (hsimp : ∀ f ∈ C,
      ∑ W : Finset ι, (μW W).toReal *
        ∑ Y : ι → Bool, ((Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) Y).toReal *
          (if (fun x => f (W.piecewise Y x)) ∈ C' then 0 else 1) ≤ εs)
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓ : (1 / p) * Real.log ((Fintype.card ι : ℝ) / εs) ≤ ℓ) :
    ∀ f ∈ C, FoolsDist (awDist ℓ μW μX) ((ℓ + 1 : ℝ) * εs) f := by
  have hone_step : ∀ r : ℕ, ∀ f ∈ C,
      |acceptProb (awHybridDist μW μX (r + 1)) f - acceptProb (awHybridDist μW μX r) f| ≤ εs := by
    intro r
    induction r with
    | zero =>
      intro f hf
      set U := Cslib.Probability.PMF.uniformOfFintype (ι → Bool)
      have hH1_exact : acceptProb (awHybridDist μW μX 1) f =
          ∑ W : Finset ι, (μW W).toReal *
            ∑ Y : ι → Bool, (U Y).toReal *
              acceptProb μX (fun x => f (W.piecewise Y x)) := by
        rw [acceptProb_eq_sum]
        unfold awHybridDist
        simp_rw [acceptProb_eq_sum]
        simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun W _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        simp_rw [show ∀ b, (∑ a, ((awHybridDist μW μX 0 |>.map fun Z => W.piecewise Z b) a).toReal *
            bitVal ℝ (f a)) =
          acceptProb (U.map fun Z => W.piecewise Z b) f from fun _ => rfl, acceptProb_map,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun b _ => by ring
      have hH0_exact : acceptProb (awHybridDist μW μX 0) f =
          ∑ W : Finset ι, (μW W).toReal *
            ∑ Y : ι → Bool, (U Y).toReal *
              unifAcceptProb (fun x => f (W.piecewise Y x)) := by
        unfold awHybridDist
        simp_rw [acceptProb_eq_sum, unifAcceptProb_eq_expect]
        rw [sum_uniformOfFintype_mul]
        have h1 := Cslib.Probability.PMF.sum_toReal μW
        conv_lhs => rw [← one_mul (𝔼 x, bitVal ℝ (f x)), ← h1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun W _ => ?_
        congr 1
        simp_rw [← sum_uniformOfFintype_mul (F := fun x => bitVal ℝ (f (W.piecewise _ x)))]
        exact (piecewise_uniform_uniform W (fun z => bitVal ℝ (f z))).symm
      rw [hH1_exact, hH0_exact, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
      calc |∑ W, (μW W).toReal * ∑ Y, (U Y).toReal *
              (acceptProb μX (fun x => f (W.piecewise Y x)) -
                unifAcceptProb (fun x => f (W.piecewise Y x)))|
          ≤ ∑ W, (μW W).toReal * ∑ Y, (U Y).toReal *
              |acceptProb μX (fun x => f (W.piecewise Y x)) -
                unifAcceptProb (fun x => f (W.piecewise Y x))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W _ => ?_)
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun Y _ => ?_)
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ W, (μW W).toReal * ∑ Y, (U Y).toReal *
              (if (fun x => f (W.piecewise Y x)) ∈ C' then 0 else 1) := by
            refine Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg
            split_ifs with hmem
            · rw [hfools' _ hmem, sub_self, abs_zero]
            · have hb1 : 0 ≤ acceptProb μX (fun x => f (W.piecewise Y x)) ∧
                  acceptProb μX (fun x => f (W.piecewise Y x)) ≤ 1 := by
                rw [acceptProb_eq_sum]
                constructor
                · exact Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
                    (by simp only [bitVal]; split_ifs <;> norm_num)
                · calc ∑ x, (μX x).toReal * bitVal ℝ (f (W.piecewise Y x))
                      ≤ ∑ x, (μX x).toReal * 1 := Finset.sum_le_sum fun x _ =>
                        mul_le_mul_of_nonneg_left (by simp only [bitVal]; split_ifs <;> norm_num)
                          ENNReal.toReal_nonneg
                    _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
              have hb2 : 0 ≤ unifAcceptProb (fun x => f (W.piecewise Y x)) ∧
                  unifAcceptProb (fun x => f (W.piecewise Y x)) ≤ 1 := by
                rw [unifAcceptProb_eq_expect, ← sum_uniformOfFintype_mul]
                constructor
                · exact Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
                    (by simp only [bitVal]; split_ifs <;> norm_num)
                · calc ∑ x, (U x).toReal * bitVal ℝ (f (W.piecewise Y x))
                      ≤ ∑ x, (U x).toReal * 1 := Finset.sum_le_sum fun x _ =>
                        mul_le_mul_of_nonneg_left (by simp only [bitVal]; split_ifs <;> norm_num)
                          ENNReal.toReal_nonneg
                    _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
              rw [abs_le]
              constructor <;> linarith
        _ ≤ εs := hsimp f hf
    | succ r ih =>
      intro f hf
      have hbind (m : ℕ) : acceptProb (awHybridDist μW μX (m + 1)) f =
          ∑ W₀, (μW W₀).toReal * ∑ X₀, (μX X₀).toReal *
            acceptProb (awHybridDist μW μX m) (fun Z => f (W₀.piecewise Z X₀)) := by
        conv_lhs => rw [awHybridDist]
        rw [acceptProb_eq_sum]
        simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun W₀ _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X₀ _ => ?_
        simp_rw [mul_assoc, ← Finset.mul_sum]
        congr 1
        exact acceptProb_map (awHybridDist μW μX m) (fun Z => W₀.piecewise Z X₀) f
      rw [hbind (r + 1), hbind r, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub]
      calc |∑ W₀, (μW W₀).toReal * ∑ X₀, (μX X₀).toReal *
              (acceptProb (awHybridDist μW μX (r + 1)) (fun Z => f (W₀.piecewise Z X₀)) -
                acceptProb (awHybridDist μW μX r) (fun Z => f (W₀.piecewise Z X₀)))|
          ≤ ∑ W₀, (μW W₀).toReal * ∑ X₀, (μX X₀).toReal *
              |acceptProb (awHybridDist μW μX (r + 1)) (fun Z => f (W₀.piecewise Z X₀)) -
                acceptProb (awHybridDist μW μX r) (fun Z => f (W₀.piecewise Z X₀))| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W₀ _ => ?_)
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X₀ _ => ?_)
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        _ ≤ ∑ W₀, (μW W₀).toReal * ∑ X₀, (μX X₀).toReal * εs := by
            refine Finset.sum_le_sum fun W₀ _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun X₀ _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg
            have hmem : (fun Z => f (W₀.piecewise Z X₀)) ∈ C := by
              have hswap : (fun Z => f (W₀.piecewise Z X₀)) =
                  fun Z => f (W₀ᶜ.piecewise X₀ Z) := by
                funext Z
                congr 1
                funext u
                by_cases hu : u ∈ W₀ <;> simp [Finset.piecewise, hu]
              rw [hswap]
              exact hclosed f hf W₀ᶜ X₀
            exact ih _ hmem
        _ = εs := by
            simp_rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  have htele : ∀ r : ℕ, ∀ f ∈ C,
      |acceptProb (awHybridDist μW μX r) f - unifAcceptProb f| ≤ (r : ℝ) * εs := by
    intro r
    induction r with
    | zero =>
      intro f _
      unfold awHybridDist
      rw [acceptProb_eq_sum, unifAcceptProb_eq_expect]
      rw [sum_uniformOfFintype_mul, sub_self, abs_zero]
      simp
    | succ r ih =>
      intro f hf
      calc |acceptProb (awHybridDist μW μX (r + 1)) f - unifAcceptProb f|
          = |(acceptProb (awHybridDist μW μX (r + 1)) f - acceptProb (awHybridDist μW μX r) f) +
              (acceptProb (awHybridDist μW μX r) f - unifAcceptProb f)| := by congr 1; ring
        _ ≤ |acceptProb (awHybridDist μW μX (r + 1)) f - acceptProb (awHybridDist μW μX r) f| +
              |acceptProb (awHybridDist μW μX r) f - unifAcceptProb f| := abs_add_le _ _
        _ ≤ εs + (r : ℝ) * εs := add_le_add (hone_step r f hf) (ih f hf)
        _ = ((r + 1 : ℕ) : ℝ) * εs := by push_cast; ring
  have htail : ∀ f : (ι → Bool) → Bool,
      |acceptProb (awDist ℓ μW μX) f - acceptProb (awHybridDist μW μX ℓ) f| < εs := by
    intro f
    set U := Cslib.Probability.PMF.uniformOfFintype (ι → Bool)
    have haw : acceptProb (awDist ℓ μW μX) f =
        ∑ W, ((iidPMF μW ℓ) W).toReal * ∑ X, ((iidPMF μX ℓ) X).toReal *
          ∑ y, (U y).toReal * bitVal ℝ (f (awCombine W X)) := by
      unfold awDist
      rw [acceptProb_eq_sum]
      simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      have hm := acceptProb_map (iidPMF μX ℓ) (fun X => awCombine W X) f
      rw [acceptProb_eq_sum] at hm
      rw [hm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal U, one_mul]
    have hhyb : acceptProb (awHybridDist μW μX ℓ) f =
        ∑ W, ((iidPMF μW ℓ) W).toReal * ∑ X, ((iidPMF μX ℓ) X).toReal *
          ∑ y, (U y).toReal * bitVal ℝ (f (awCombineWith W X y)) := by
      rw [awHybridDist_eq_bind, acceptProb_eq_sum]
      simp_rw [Cslib.Probability.PMF.bind_apply_toReal, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      exact acceptProb_map U (fun y => awCombineWith W X y) f
    have hsub_eq : acceptProb (awDist ℓ μW μX) f - acceptProb (awHybridDist μW μX ℓ) f =
        ∑ W, ((iidPMF μW ℓ) W).toReal * ∑ X, ((iidPMF μX ℓ) X).toReal *
          ∑ y, (U y).toReal *
            (bitVal ℝ (f (awCombine W X)) - bitVal ℝ (f (awCombineWith W X y))) := by
      rw [haw, hhyb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← mul_sub]
    rw [hsub_eq]
    have hdiff_le :
        |∑ W, ((iidPMF μW ℓ) W).toReal * ∑ X, ((iidPMF μX ℓ) X).toReal *
            ∑ y, (U y).toReal *
              (bitVal ℝ (f (awCombine W X)) - bitVal ℝ (f (awCombineWith W X y)))| ≤
          ∑ W : Fin ℓ → Finset ι, ((iidPMF μW ℓ) W).toReal *
            (if ∃ u : ι, ∀ i : Fin ℓ, u ∈ W i then 1 else 0) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun W _ => ?_)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hbad : ∃ u : ι, ∀ i : Fin ℓ, u ∈ W i
      · rw [ite_eq_left hbad]
        calc |∑ X, ((iidPMF μX ℓ) X).toReal * ∑ y, (U y).toReal *
                (bitVal ℝ (f (awCombine W X)) - bitVal ℝ (f (awCombineWith W X y)))|
            ≤ ∑ X, ((iidPMF μX ℓ) X).toReal * ∑ y, (U y).toReal * 1 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              cases f (awCombine W X) <;> cases f (awCombineWith W X y) <;> norm_num
          _ = 1 := by simp [Cslib.Probability.PMF.sum_toReal]
      · rw [ite_eq_right hbad]
        have hzero : ∑ X, ((iidPMF μX ℓ) X).toReal * ∑ y, (U y).toReal *
            (bitVal ℝ (f (awCombine W X)) - bitVal ℝ (f (awCombineWith W X y))) = 0 := by
          refine Finset.sum_eq_zero fun X _ => mul_eq_zero_of_right _
            (Finset.sum_eq_zero fun y _ => ?_)
          rw [awCombine_eq_awCombineWith_of_not_forall W X y hbad, sub_self, mul_zero]
        rw [hzero, abs_zero]
    have hunion :
        ∑ W : Fin ℓ → Finset ι, ((iidPMF μW ℓ) W).toReal *
            (if ∃ u : ι, ∀ i : Fin ℓ, u ∈ W i then 1 else 0) ≤
          (Fintype.card ι : ℝ) * (1 - p) ^ ℓ := by
      have hind (W : Fin ℓ → Finset ι) :
          (if ∃ u : ι, ∀ i : Fin ℓ, u ∈ W i then (1 : ℝ) else 0) ≤
            ∑ u : ι, if ∀ i : Fin ℓ, u ∈ W i then (1 : ℝ) else 0 := by
        split_ifs with hex
        · obtain ⟨u₀, hu₀⟩ := hex
          exact single_le_sum (f := fun u : ι => if ∀ i : Fin ℓ, u ∈ W i then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (mem_univ u₀) |>.trans_eq' (by simp [hu₀])
        · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      calc ∑ W, ((iidPMF μW ℓ) W).toReal * (if ∃ u : ι, ∀ i : Fin ℓ, u ∈ W i then 1 else 0)
          ≤ ∑ W, ((iidPMF μW ℓ) W).toReal *
              ∑ u : ι, if ∀ i : Fin ℓ, u ∈ W i then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun W _ => mul_le_mul_of_nonneg_left (hind W) ENNReal.toReal_nonneg
        _ = ∑ u : ι, ∑ W, ((iidPMF μW ℓ) W).toReal *
              (if ∀ i : Fin ℓ, u ∈ W i then (1 : ℝ) else 0) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ _u : ι, (1 - p) ^ ℓ := Finset.sum_le_sum fun u _ =>
            iidPMF_prob_forall_mem_le μW (by linarith) u (hcov u) ℓ
        _ = (Fintype.card ι : ℝ) * (1 - p) ^ ℓ := by simp
    have hpow_lt : (Fintype.card ι : ℝ) * (1 - p) ^ ℓ < εs := by
      have hcard_pos : (0 : ℝ) < Fintype.card ι := by positivity
      have h1p_lt : 1 - p < Real.exp (-p) := by
        have h := Real.add_one_lt_exp (show -p ≠ 0 by linarith)
        linarith
      have hpow_exp : (1 - p) ^ ℓ < Real.exp (-p * ℓ) := by
        calc (1 - p) ^ ℓ < Real.exp (-p) ^ ℓ :=
              pow_lt_pow_left₀ h1p_lt (by linarith) (by omega)
          _ = Real.exp (-p * ℓ) := by
              rw [← Real.exp_nat_mul]
              ring_nf
      have hexp_le : Real.exp (-p * ℓ) ≤ εs / Fintype.card ι := by
        have hpℓ : Real.log ((Fintype.card ι : ℝ) / εs) ≤ p * ℓ := by
          have := mul_le_mul_of_nonneg_left hℓ hp0.le
          field_simp [hp0.ne'] at this
          linarith
        have hneg : -p * ℓ ≤ Real.log (εs / Fintype.card ι) := by
          rw [Real.log_div hεs.ne' hcard_pos.ne', Real.log_div hcard_pos.ne' hεs.ne'] at *
          linarith
        exact (Real.exp_le_exp.2 hneg).trans_eq (Real.exp_log (by positivity))
      calc (Fintype.card ι : ℝ) * (1 - p) ^ ℓ
          < (Fintype.card ι : ℝ) * Real.exp (-p * ℓ) :=
            mul_lt_mul_of_pos_left hpow_exp hcard_pos
        _ ≤ (Fintype.card ι : ℝ) * (εs / Fintype.card ι) :=
            mul_le_mul_of_nonneg_left hexp_le hcard_pos.le
        _ = εs := mul_div_cancel₀ _ hcard_pos.ne'
    exact (hdiff_le.trans hunion).trans_lt hpow_lt
  intro f hf
  rw [foolsDist_iff]
  calc |acceptProb (awDist ℓ μW μX) f - unifAcceptProb f|
      = |(acceptProb (awDist ℓ μW μX) f - acceptProb (awHybridDist μW μX ℓ) f) +
          (acceptProb (awHybridDist μW μX ℓ) f - unifAcceptProb f)| := by congr 1; ring
    _ ≤ |acceptProb (awDist ℓ μW μX) f - acceptProb (awHybridDist μW μX ℓ) f| +
          |acceptProb (awHybridDist μW μX ℓ) f - unifAcceptProb f| := abs_add_le _ _
    _ < εs + (ℓ : ℝ) * εs := add_lt_add_of_lt_of_le (htail f) (htele ℓ f hf)
    _ = (ℓ + 1 : ℝ) * εs := by ring

/-- **Ajtai–Wigderson Combiner Circuit**: if each `u ↦ X i u` and each indicator
`u ↦ decide (u ∈ W i)` on `BitString n` is computed by a circuit of AND/OR depth at most `d` and
size at most `s`, then `u ↦ awCombine W X u` is computed by an unbounded-fan-in circuit of AND/OR
depth at most `d + 2`, AND/OR gate count at most `2 * ℓ * s + ℓ + 1`, and total gate count at most
`2 * ℓ * s + 2 * ℓ + 1`. -/
theorem exists_awCombine_circuit {n ℓ d s : ℕ}
    (W : Fin ℓ → Finset (BitString n)) (X : Fin ℓ → BitString n → Bool)
    (hX : ∀ i : Fin ℓ, (X i) ∈ ac0SizeFunctions n d s)
    (hW : ∀ i : Fin ℓ, (fun u : BitString n => decide (u ∈ W i)) ∈ ac0SizeFunctions n d s) :
    ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (awCombine W X)) ∧
      C.depthWith Unbounded.andOrCost ≤ d + 2 ∧
      C.program.cost Unbounded.andOrCost ≤ 2 * ℓ * s + ℓ + 1 ∧
      C.size ≤ 2 * ℓ * s + 2 * ℓ + 1 := by
  simp only [mem_ac0SizeFunctions_iff] at hX hW
  choose cX hcX hcXd hcXs using hX
  choose cW hcW hcWd hcWs using hW
  let negLayer : Circuit Unbounded.signature ℓ ℓ :=
    Circuit.pi fun i : Fin ℓ => Circuit.oneGate (σ :=
      Unbounded.signature) Unbounded.Op.not (fun _ => i)
  let bothW : Circuit Unbounded.signature n (ℓ + ℓ) :=
    ((Circuit.id Unbounded.signature ℓ).append negLayer).comp (Circuit.pi cW)
  let base : Circuit Unbounded.signature n (ℓ + (ℓ + ℓ)) :=
    (Circuit.pi cX).append bothW
  let sel (i : Fin ℓ) : Fin (i.val + 2) → Fin (ℓ + (ℓ + ℓ)) := fun a =>
    if a.val = 0 then
      Fin.castAdd (ℓ + ℓ) i
    else if a.val = 1 then
      Fin.natAdd ℓ (Fin.natAdd ℓ i)
    else
      Fin.natAdd ℓ (Fin.castAdd ℓ ⟨a.val - 2, by omega⟩)
  let midGates : Fin ℓ → Circuit Unbounded.signature (ℓ + (ℓ + ℓ)) 1 :=
    fun i => Circuit.oneGate (σ := Unbounded.signature) (.and (i.val + 2)) (sel i)
  let topOr : Circuit Unbounded.signature ℓ 1 := Circuit.oneGate (σ :=
    Unbounded.signature) (.or ℓ) id
  let C : Circuit Unbounded.signature n 1 := topOr.comp ((Circuit.pi midGates).comp base)
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro u
    funext o
    rw [Subsingleton.elim o 0]
    simp only [C, topOr, midGates, Circuit.eval_comp, Circuit.eval_oneGate,
      Circuit.eval_pi, single, Unbounded.interpretation_or,
      Unbounded.interpretation_and, id_eq]
    have hbase_X (i : Fin ℓ) :
        base.eval Unbounded.interpretation u (Fin.castAdd (ℓ + ℓ) i) = X i u := by
      simp [base, congrFun (hcX i u) 0]
    have hbase_W (j : Fin ℓ) :
        base.eval Unbounded.interpretation u (Fin.natAdd ℓ (Fin.castAdd ℓ j)) =
          decide (u ∈ W j) := by
      simp [base, bothW, Circuit.id, congrFun (hcW j u) 0]
    have hbase_notW (i : Fin ℓ) :
        base.eval Unbounded.interpretation u (Fin.natAdd ℓ (Fin.natAdd ℓ i)) =
          !decide (u ∈ W i) := by
      simp only [base, bothW, negLayer, Circuit.eval_append, Circuit.eval_comp, Circuit.eval_pi,
        Circuit.eval_oneGate, Unbounded.interpretation_not, Fin.append_right]
      exact congrArg Bool.not (congrFun (hcW i u) 0)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, awCombine_eq_true_iff]
    refine exists_congr fun i => ?_
    rw [decide_eq_true_iff]
    constructor
    · intro hall
      have h0 := hall ⟨0, by omega⟩
      have h1 := hall ⟨1, by omega⟩
      simp only [sel, ↓reduceIte, Nat.one_ne_zero, hbase_X, hbase_notW,
        Bool.not_eq_true', decide_eq_false_iff_not] at h0 h1
      refine ⟨h0, h1, fun j hj => ?_⟩
      have hj2 := hall ⟨j.val + 2, by omega⟩
      have hj0 : j.val + 2 ≠ 0 := by omega
      have hj1 : j.val + 2 ≠ 1 := by omega
      simp only [sel, hj0, hj1, ↓reduceIte, Nat.add_sub_cancel, Fin.eta, hbase_W,
        decide_eq_true_iff] at hj2
      exact hj2
    · rintro ⟨hXi, hni, hall⟩ a
      by_cases ha0 : a.val = 0
      · simp only [sel, ha0, ↓reduceIte, hbase_X, hXi]
      · by_cases ha1 : a.val = 1
        · simp only [sel, ha1, Nat.one_ne_zero, ↓reduceIte, hbase_notW, Bool.not_eq_true',
            decide_eq_false_iff_not]
          exact hni
        · simp only [sel, ha0, ha1, ↓reduceIte, hbase_W, decide_eq_true_iff]
          exact hall ⟨a.val - 2, by omega⟩ (by change a.val - 2 < i.val; omega)
  · have hd_id : (Circuit.id Unbounded.signature ℓ).depthWith Unbounded.andOrCost ≤ 0 := by
      exact (Circuit.depthWith_le_depth Unbounded.andOrCost_le_one _).trans (by simp [Circuit.id])
    have hd_neg : negLayer.depthWith Unbounded.andOrCost ≤ 0 :=
      Circuit.depthWith_pi_le _ _ fun i => by simp
    have hd_bothW : bothW.depthWith Unbounded.andOrCost ≤ d := by
      calc bothW.depthWith Unbounded.andOrCost
          ≤ ((Circuit.id Unbounded.signature ℓ).append negLayer).depthWith Unbounded.andOrCost +
              (Circuit.pi cW).depthWith Unbounded.andOrCost :=
            Circuit.depthWith_comp_le _ _ _
        _ ≤ max ((Circuit.id Unbounded.signature ℓ).depthWith Unbounded.andOrCost)
              (negLayer.depthWith Unbounded.andOrCost) + d :=
            Nat.add_le_add (Circuit.depthWith_append_le _ _ _)
              (Circuit.depthWith_pi_le _ _ hcWd)
        _ ≤ d := by omega
    have hd_base : base.depthWith Unbounded.andOrCost ≤ d :=
      (Circuit.depthWith_append_le _ _ _).trans (max_le (Circuit.depthWith_pi_le _ _ hcXd) hd_bothW)
    have hd_mid : (Circuit.pi midGates).depthWith Unbounded.andOrCost ≤ 1 :=
      Circuit.depthWith_pi_le _ _ fun i => by simp [midGates]
    calc C.depthWith Unbounded.andOrCost
        ≤ topOr.depthWith Unbounded.andOrCost +
            ((Circuit.pi midGates).depthWith Unbounded.andOrCost +
              base.depthWith Unbounded.andOrCost) :=
          (Circuit.depthWith_comp_le _ _ _).trans
            (Nat.add_le_add_left (Circuit.depthWith_comp_le _ _ _) _)
      _ ≤ 1 + (1 + d) := by
          have htop : topOr.depthWith Unbounded.andOrCost = 1 := by simp [topOr]
          omega
      _ = d + 2 := by omega
  · have hc_X : ∀ i, (cX i).program.cost Unbounded.andOrCost ≤ s := fun i => by
      have := (cX i).program.cost_le_mul Unbounded.andOrCost_le_one
      have := hcXs i
      omega
    have hc_W : ∀ i, (cW i).program.cost Unbounded.andOrCost ≤ s := fun i => by
      have := (cW i).program.cost_le_mul Unbounded.andOrCost_le_one
      have := hcWs i
      omega
    simp only [C, topOr, midGates, base, bothW, negLayer, Circuit.id, Circuit.cost_program_comp,
      Circuit.cost_program_append, Circuit.cost_program_pi, Circuit.cost_program_oneGate,
      Circuit.cost_program_wiring, Unbounded.andOrCost_or, Unbounded.andOrCost_and,
      Unbounded.andOrCost_not, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    have hsumX : ∑ i : Fin ℓ, (cX i).program.cost Unbounded.andOrCost ≤ ℓ * s :=
      (Finset.sum_le_sum fun i _ => hc_X i).trans_eq (by simp)
    have hsumW : ∑ i : Fin ℓ, (cW i).program.cost Unbounded.andOrCost ≤ ℓ * s :=
      (Finset.sum_le_sum fun i _ => hc_W i).trans_eq (by simp)
    have h2 : 2 * ℓ * s = ℓ * s + ℓ * s := by ring
    omega
  · simp only [C, topOr, midGates, base, bothW, negLayer, Circuit.id, Circuit.size_comp,
      Circuit.size_append, Circuit.size_pi, Circuit.size_oneGate, Circuit.size_wiring,
      Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add]
    have hsumX : ∑ i : Fin ℓ, (cX i).size ≤ ℓ * s :=
      (Finset.sum_le_sum fun i _ => hcXs i).trans_eq (by simp)
    have hsumW : ∑ i : Fin ℓ, (cW i).size ≤ ℓ * s :=
      (Finset.sum_le_sum fun i _ => hcWs i).trans_eq (by simp)
    have h2 : 2 * ℓ * s = ℓ * s + ℓ * s := by ring
    omega

-- Private non-vacuity check on a concrete 2-bit Ajtai–Wigderson combiner instance
example : ∃ C : Circuit Unbounded.signature 2 1,
    C.Computes Unbounded.interpretation
      (single (awCombine (ℓ := 1) (fun _ => ∅) (fun _ x => x 0))) ∧
    C.depthWith Unbounded.andOrCost ≤ 3 ∧ C.size ≤ 5 := by
  obtain ⟨C, hcomp, hd, _, hs⟩ := exists_awCombine_circuit (n := 2) (ℓ := 1) (d := 1) (s := 1)
    (fun _ => ∅) (fun _ x => x 0)
    (fun _ => proj_mem_ac0SizeFunctions 2 1 1 0)
    (fun _ => by simpa using const_mem_ac0SizeFunctions (n := 2) le_rfl le_rfl false)
  exact ⟨C, hcomp, hd, hs⟩

end CslibFrontier.Circuit
