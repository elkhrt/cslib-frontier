module

public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Computability.PropertyTesting.Tolerant.Boolean

import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Probabilistically Checkable Proofs of Proximity

Defines one-sided PCP constraint families for Boolean promise problems and Probabilistically
Checkable Proofs of Proximity (PCPPs) for Boolean properties, together with auxiliary-variable
padding, expander-walk soundness amplification, conversion to `Cslib.PCP.LocalTest`, and
elementary completeness, soundness, and impossibility results.

## Main definitions

* `CslibFrontier.PCP.Proximity.PcpConstraints`: finite family of bounded-arity Boolean constraints
  over `n` input variables and `auxVars` auxiliary witness variables.
* `CslibFrontier.PCP.Proximity.PcpConstraints.satisfiesConstraint`,
  `CslibFrontier.PCP.Proximity.PcpConstraints.satisfiesAll`,
  `CslibFrontier.PCP.Proximity.PcpConstraints.satCount`: satisfaction semantics.
* `CslibFrontier.PCP.Proximity.PcpConstraints.IsPcpWitnessFor` and
  `CslibFrontier.PCP.Proximity.PcpConstraints.IsPcpOfProximity`: completeness and proximity
  soundness predicates.
* `CslibFrontier.PCP.Proximity.PcpConstraints.padAuxVars`,
  `CslibFrontier.PCP.Proximity.PcpConstraints.amplifyExpander`, and
  `CslibFrontier.PCP.Proximity.PcpConstraints.toLocalTest`: witness padding, expander-walk
  soundness amplification, and local-test view.

## Main results

* `CslibFrontier.PCP.Proximity.PcpConstraints.isPcpOfProximity_padAuxVars` and
  `CslibFrontier.PCP.Proximity.PcpConstraints.isPcpOfProximity_amplifyExpander`.
* `CslibFrontier.PCP.Proximity.PcpConstraints.acceptProb_toLocalTest_eq_one_of_satisfiesAll` and
  `CslibFrontier.PCP.Proximity.PcpConstraints.acceptProb_toLocalTest_le_half_of_isFar`.
* `CslibFrontier.PCP.Proximity.exists_pcpOfProximity_allFalse`,
  `CslibFrontier.PCP.Proximity.not_isPcpOfProximity_constTrue`,
  `CslibFrontier.PCP.Proximity.not_isPcpOfProximity_arity_zero`, and
  `CslibFrontier.PCP.Proximity.not_isPcpOfProximity_zero_eps`.
-/

public section

namespace CslibFrontier.PCP.Proximity

open Cslib CslibFrontier.PropertyTesting.Tolerant Finset

/-- A 1-sided PCP constraint family over `n` Boolean input variables: `numConstraints` Boolean
functions, each depending on at most `arity` variables drawn from the `n` input variables and
`auxVars` auxiliary witness variables. -/
structure PcpConstraints (n : ℕ) where
  /-- Number of auxiliary Boolean witness variables `w₁, ..., w_m`. -/
  auxVars : ℕ
  /-- Number of local verification constraints `f₁, ..., f_l`. -/
  numConstraints : ℕ
  /-- Upper bound on the number of variables read by each constraint. -/
  arity : ℕ
  /-- Variables read by each constraint, indexed into input (`inl`) or witness (`inr`) bits. -/
  vars : Fin numConstraints → Fin arity → Fin n ⊕ Fin auxVars
  /-- Boolean predicate evaluated by each constraint on its read bits. -/
  pred : Fin numConstraints → (Fin arity → Bool) → Bool

namespace PcpConstraints

variable {n : ℕ}

/-- Evaluation of the `r`-th constraint of `W` on input `v` and witness `w`. -/
@[expose] def satisfiesConstraint (W : PcpConstraints n) (v : Fin n → Bool)
    (w : Fin W.auxVars → Bool) (r : Fin W.numConstraints) : Bool :=
  W.pred r (fun s ↦ Sum.elim v w (W.vars r s))

/-- Input `v` and witness `w` satisfy all constraints of `W`. -/
@[expose] def satisfiesAll (W : PcpConstraints n) (v : Fin n → Bool) (w : Fin W.auxVars → Bool) :
    Prop :=
  ∀ r : Fin W.numConstraints, W.satisfiesConstraint v w r = true

/-- Number of constraints of `W` satisfied by `(v, w)`. -/
def satCount (W : PcpConstraints n) (v : Fin n → Bool) (w : Fin W.auxVars → Bool) : ℕ :=
  #{r : Fin W.numConstraints | W.satisfiesConstraint v w r = true}

theorem satCount_eq_zero_of_pred_false {W : PcpConstraints n}
    (h : ∀ r a, W.pred r a = false) (v : Fin n → Bool) (w : Fin W.auxVars → Bool) :
    W.satCount v w = 0 := by
  simp [satCount, satisfiesConstraint, h]

theorem satisfiesAll_of_pred_true {W : PcpConstraints n}
    (h : ∀ r a, W.pred r a = true) (v : Fin n → Bool) (w : Fin W.auxVars → Bool) :
    W.satisfiesAll v w :=
  fun r ↦ h r _

/-- `W` is a 1-sided PCP witness for the promise problem `(Yes, No)` if `W` has at least one
constraint, every `Yes` input admits a witness satisfying all constraints, and for every `No`
input no witness satisfies more than half of the constraints. -/
structure IsPcpWitnessFor (W : PcpConstraints n) (Yes No : (Fin n → Bool) → Prop) : Prop where
  /-- There is at least one constraint. -/
  numConstraints_pos : 0 < W.numConstraints
  /-- Completeness: every `Yes` input has a fully satisfying witness. -/
  complete : ∀ v, Yes v → ∃ w : Fin W.auxVars → Bool, W.satisfiesAll v w
  /-- Soundness: for every `No` input, every witness satisfies at most `numConstraints / 2`
  constraints. -/
  sound : ∀ v, No v → ∀ w : Fin W.auxVars → Bool, 2 * W.satCount v w ≤ W.numConstraints

/-- `W` is a PCP of Proximity for a Boolean property `P` with distance parameter `ε` if `W` is a
1-sided PCP witness for accepting `P` and rejecting inputs `ε`-far from `P`. -/
@[expose] def IsPcpOfProximity (W : PcpConstraints n) (P : (Fin n → Bool) → Prop) (ε : ℝ) : Prop :=
  W.IsPcpWitnessFor P (IsFar P ε)

/-- Pad a PCP constraint family `W` with unused auxiliary variables up to `M ≥ W.auxVars`. -/
@[expose] def padAuxVars (W : PcpConstraints n) {M : ℕ} (hM : W.auxVars ≤ M) :
    PcpConstraints n where
  auxVars := M
  numConstraints := W.numConstraints
  arity := W.arity
  vars r s := Sum.map id (Fin.castLE hM) (W.vars r s)
  pred := W.pred

@[simp]
theorem padAuxVars_auxVars (W : PcpConstraints n) {M : ℕ} (hM : W.auxVars ≤ M) :
    (W.padAuxVars hM).auxVars = M := rfl

@[simp]
theorem padAuxVars_numConstraints (W : PcpConstraints n) {M : ℕ} (hM : W.auxVars ≤ M) :
    (W.padAuxVars hM).numConstraints = W.numConstraints := rfl

@[simp]
theorem padAuxVars_arity (W : PcpConstraints n) {M : ℕ} (hM : W.auxVars ≤ M) :
    (W.padAuxVars hM).arity = W.arity := rfl

theorem satisfiesConstraint_padAuxVars (W : PcpConstraints n) {M : ℕ} (hM : W.auxVars ≤ M)
    (v : Fin n → Bool) (w : Fin M → Bool) (r : Fin W.numConstraints) :
    (W.padAuxVars hM).satisfiesConstraint v w r =
      W.satisfiesConstraint v (fun j ↦ w (Fin.castLE hM j)) r := by
  unfold satisfiesConstraint padAuxVars
  congr 1
  funext s
  dsimp only
  cases W.vars r s <;> rfl

theorem satCount_padAuxVars (W : PcpConstraints n) {M : ℕ} (hM : W.auxVars ≤ M)
    (v : Fin n → Bool) (w : Fin M → Bool) :
    (W.padAuxVars hM).satCount v w = W.satCount v (fun j ↦ w (Fin.castLE hM j)) := by
  unfold satCount
  refine Finset.card_bij (fun (r : Fin (W.padAuxVars hM).numConstraints) _ ↦
      Fin.cast (padAuxVars_numConstraints W hM) r) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_univ _, (satisfiesConstraint_padAuxVars W hM v w r).symm.trans hr.2⟩
  · intro _ _ _ _ h
    exact Fin.ext (congrArg Fin.val h)
  · intro r hr
    rw [Finset.mem_filter] at hr
    refine ⟨Fin.cast (padAuxVars_numConstraints W hM).symm r,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (satisfiesConstraint_padAuxVars W hM v w r).trans hr.2⟩, by ext; rfl⟩

theorem isPcpOfProximity_padAuxVars {W : PcpConstraints n} {P : (Fin n → Bool) → Prop} {ε : ℝ}
    (hW : W.IsPcpOfProximity P ε) {M : ℕ} (hM : W.auxVars ≤ M) :
    (W.padAuxVars hM).IsPcpOfProximity P ε where
  numConstraints_pos := hW.numConstraints_pos
  complete v hv := by
    obtain ⟨w, hw⟩ := hW.complete v hv
    let w' : Fin M → Bool := fun j ↦ if hj : j.val < W.auxVars then w ⟨j.val, hj⟩ else false
    refine ⟨w', fun r ↦ ?_⟩
    have h1 := satisfiesConstraint_padAuxVars W hM v w' r
    have h2 : (fun j : Fin W.auxVars ↦ w' (Fin.castLE hM j)) = w := by
      funext j
      simp [w', Fin.castLE, j.isLt]
    exact h1.trans (h2 ▸ hw r)
  sound v hv w := by
    have h1 := satCount_padAuxVars W hM v w
    exact h1 ▸ hW.sound v hv (fun j ↦ w (Fin.castLE hM j))

/-- View a PCP constraint family `W` as a non-adaptive `Cslib.PCP.LocalTest` over
`Fin n ⊕ Fin W.auxVars` that picks a constraint uniformly at random and checks it. -/
def toLocalTest (W : PcpConstraints n) :
    PCP.LocalTest (Fin n ⊕ Fin W.auxVars) (Fin W.numConstraints) (Fin W.arity) Bool where
  query := W.vars
  Accepts r a := W.pred r a = true

instance instDecidableAcceptsToLocalTest (W : PcpConstraints n)
    (r : Fin W.numConstraints) (a : Fin W.arity → Bool) :
    Decidable ((W.toLocalTest).Accepts r a) :=
  inferInstanceAs (Decidable (W.pred r a = true))

theorem passes_toLocalTest_iff (W : PcpConstraints n) (v : Fin n → Bool) (w : Fin W.auxVars → Bool)
    (r : Fin W.numConstraints) :
    W.toLocalTest.Passes (Sum.elim v w) r ↔ W.satisfiesConstraint v w r = true :=
  Iff.rfl

theorem acceptProb_toLocalTest (W : PcpConstraints n) (v : Fin n → Bool)
    (w : Fin W.auxVars → Bool) :
    W.toLocalTest.acceptProb (Sum.elim v w) = (W.satCount v w : ℝ) / (W.numConstraints : ℝ) := by
  rw [PCP.LocalTest.acceptProb_eq_card_div, Fintype.card_fin]
  congr 1
  simp only [satCount, passes_toLocalTest_iff]

theorem acceptProb_toLocalTest_eq_one_of_satisfiesAll {W : PcpConstraints n}
    (hpos : 0 < W.numConstraints) {v : Fin n → Bool} {w : Fin W.auxVars → Bool}
    (hall : W.satisfiesAll v w) :
    W.toLocalTest.acceptProb (Sum.elim v w) = 1 := by
  have : Nonempty (Fin W.numConstraints) := ⟨⟨0, hpos⟩⟩
  rw [PCP.LocalTest.acceptProb_eq_one_iff]
  exact hall

theorem acceptProb_toLocalTest_le_half_of_isFar {W : PcpConstraints n} {P : (Fin n → Bool) → Prop}
    {ε : ℝ} (hW : W.IsPcpOfProximity P ε) {v : Fin n → Bool} (hfar : IsFar P ε v)
    (w : Fin W.auxVars → Bool) :
    W.toLocalTest.acceptProb (Sum.elim v w) ≤ 1 / 2 := by
  rw [acceptProb_toLocalTest]
  have hpos : (0 : ℝ) < (W.numConstraints : ℝ) := by exact_mod_cast hW.numConstraints_pos
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  have hsound : (2 * W.satCount v w : ℝ) ≤ (W.numConstraints : ℝ) := by
    exact_mod_cast hW.sound v hfar w
  linarith

/-! ### Expander-Walk Soundness Amplification -/

private theorem card_expanderWalkSpace (m L : ℕ) :
    Fintype.card (Fin m × (Fin L → Fin 120)) = m * 120 ^ L := by
  simp [Fintype.card_prod]

private noncomputable def expanderWalkEquiv (m L : ℕ) :
    Fin (m * 120 ^ L) ≃ Fin m × (Fin L → Fin 120) :=
  (Fintype.equivFinOfCardEq (card_expanderWalkSpace m L)).symm

/-- Expander-walk soundness amplification of a PCP constraint family `W`: each amplified constraint
indexes a length-`L` walk in the `120`-regular expander on `Fin W.numConstraints`, reads the
`(L + 1) * W.arity` variables along the `L + 1` visited vertices, and accepts iff every visited
base constraint is satisfied. -/
noncomputable def amplifyExpander (W : PcpConstraints n) (L : ℕ) : PcpConstraints n where
  auxVars := W.auxVars
  numConstraints := W.numConstraints * 120 ^ L
  arity := (L + 1) * W.arity
  vars r slot :=
    let p := expanderWalkEquiv W.numConstraints L r
    let ij := finProdFinEquiv.symm slot
    W.vars ((Cslib.RotationMap.expander (Fin W.numConstraints)).walkAt p ij.1.val) ij.2
  pred r a :=
    decide (∀ i : Fin (L + 1),
      W.pred ((Cslib.RotationMap.expander (Fin W.numConstraints)).walkAt
        (expanderWalkEquiv W.numConstraints L r) i.val)
        (fun s ↦ a (finProdFinEquiv (i, s))) = true)

@[simp]
theorem auxVars_amplifyExpander (W : PcpConstraints n) (L : ℕ) :
    (W.amplifyExpander L).auxVars = W.auxVars := by
  rfl

@[simp]
theorem numConstraints_amplifyExpander (W : PcpConstraints n) (L : ℕ) :
    (W.amplifyExpander L).numConstraints = W.numConstraints * 120 ^ L := by
  rfl

@[simp]
theorem arity_amplifyExpander (W : PcpConstraints n) (L : ℕ) :
    (W.amplifyExpander L).arity = (L + 1) * W.arity := by
  rfl

private theorem satisfiesConstraint_amplifyExpander_iff (W : PcpConstraints n) (L : ℕ)
    (v : Fin n → Bool) (w : Fin W.auxVars → Bool) (r : Fin (W.numConstraints * 120 ^ L)) :
    (W.amplifyExpander L).satisfiesConstraint v w r = true ↔
      ∀ i : Fin (L + 1),
        W.satisfiesConstraint v w
          ((Cslib.RotationMap.expander (Fin W.numConstraints)).walkAt
            (expanderWalkEquiv W.numConstraints L r) i.val) = true := by
  unfold satisfiesConstraint amplifyExpander
  simp only [decide_eq_true_eq, Equiv.symm_apply_apply]

private theorem satisfiesAll_amplifyExpander {W : PcpConstraints n} (L : ℕ) {v : Fin n → Bool}
    {w : Fin W.auxVars → Bool} (hall : W.satisfiesAll v w) :
    (W.amplifyExpander L).satisfiesAll v w := by
  intro r
  exact (satisfiesConstraint_amplifyExpander_iff W L v w r).mpr fun i ↦ hall _

private theorem two_mul_satCount_amplifyExpander_le {W : PcpConstraints n}
    (hpos : 0 < W.numConstraints) {L : ℕ} {ε : ℝ} (hε : 0 < ε) (hL : 360000 ≤ (L : ℝ) * ε)
    {v : Fin n → Bool} {w : Fin W.auxVars → Bool}
    (hviol : ε * (W.numConstraints : ℝ) ≤
      (#{c : Fin W.numConstraints | W.satisfiesConstraint v w c = false} : ℝ)) :
    2 * (W.amplifyExpander L).satCount v w ≤ (W.amplifyExpander L).numConstraints := by
  have : Nonempty (Fin W.numConstraints) := ⟨⟨0, hpos⟩⟩
  let G := Cslib.RotationMap.expander (Fin W.numConstraints)
  let A : Finset (Fin W.numConstraints) :=
    Finset.univ.filter fun c ↦ W.satisfiesConstraint v w c = false
  have hcard_eq : (W.amplifyExpander L).satCount v w =
      #{p : Fin W.numConstraints × (Fin L → Fin 120) | ∀ i ≤ L, G.walkAt p i ∉ A} := by
    unfold satCount
    refine Finset.card_bij (fun r _ ↦ expanderWalkEquiv W.numConstraints L r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hr' := (satisfiesConstraint_amplifyExpander_iff W L v w r).mp hr
      intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      have hsat := hr' ⟨i, Nat.lt_succ_of_le hi⟩
      rw [hsat]
      decide
    · intro r₁ _ r₂ _ heq
      exact (expanderWalkEquiv W.numConstraints L).injective heq
    · intro p hp
      refine ⟨(expanderWalkEquiv W.numConstraints L).symm p, ?_, Equiv.apply_symm_apply _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (satisfiesConstraint_amplifyExpander_iff W L v w _).mpr ?_⟩
      rw [Equiv.apply_symm_apply]
      intro i
      have hnot := hp i.val (Nat.lt_succ_iff.mp i.isLt)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases hval : W.satisfiesConstraint v w (G.walkAt p i.val)
      · exact False.elim (hnot hval)
      · rfl
  have hhit := G.dens_filter_forall_walkAt_notMem_le A L
  have hAdens_ge : ε ≤ (A.dens : ℝ) := by
    have hmul : (A.dens : ℝ) * (W.numConstraints : ℝ) = (#A : ℝ) := by
      have h := A.dens_mul_card
      have h' : (A.dens : ℝ) * (Fintype.card (Fin W.numConstraints) : ℝ) = (#A : ℝ) := by
        exact_mod_cast h
      simpa only [Fintype.card_fin] using h'
    have hpos_r : (0 : ℝ) < (W.numConstraints : ℝ) := by exact_mod_cast hpos
    nlinarith
  have hAdens_le1 : (A.dens : ℝ) ≤ 1 := by exact_mod_cast A.dens_le_one
  have hAdens_nn : (0 : ℝ) ≤ (A.dens : ℝ) := by positivity
  have hlam_le : G.spectralExpansion ≤ 1 - 1 / 360000 :=
    Cslib.RotationMap.spectralExpansion_expander_le (Fin W.numConstraints)
  have hlam_nn : 0 ≤ G.spectralExpansion := G.spectralExpansion_nonneg
  let δ : ℝ := (1 - G.spectralExpansion) * (A.dens : ℝ)
  have : 0 ≤ δ := mul_nonneg (by linarith) hAdens_nn
  have hδ_le1 : δ ≤ 1 := by
    have : 1 - G.spectralExpansion ≤ 1 := by linarith
    nlinarith
  have hδ_ge : ε / 360000 ≤ δ := by
    have : (1 : ℝ) / 360000 ≤ 1 - G.spectralExpansion := by linarith
    nlinarith
  have hLδ : (1 : ℝ) ≤ (L : ℝ) * δ := by
    have h1 : (L : ℝ) * (ε / 360000) ≤ (L : ℝ) * δ :=
      mul_le_mul_of_nonneg_left hδ_ge (Nat.cast_nonneg L)
    linarith
  have hpow_le : (1 - δ) ^ L ≤ 1 / 2 := by
    have hinv : 1 - δ ≤ (1 + δ)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 + δ)]
      nlinarith [sq_nonneg δ]
    have hpow1 : (1 - δ) ^ L ≤ ((1 + δ) ^ L)⁻¹ := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by linarith) hinv L
    have hbern : (2 : ℝ) ≤ (1 + δ) ^ L := by
      have hb := one_add_mul_le_pow (a := δ) (by linarith) L
      linarith
    have hpow2 : ((1 + δ) ^ L)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hbern
    exact hpow1.trans hpow2
  have hdens_le_half :
      (Finset.dens {p : Fin W.numConstraints × (Fin L → Fin 120) |
        ∀ i ≤ L, G.walkAt p i ∉ A} : ℝ) ≤ 1 / 2 := by
    have h1 : (1 - (A.dens : ℝ)) * (1 - δ) ^ L ≤ 1 * (1 / 2) :=
      mul_le_mul (by linarith) hpow_le (pow_nonneg (by linarith) L) zero_le_one
    linarith
  have hmul_walk :
      (Finset.dens {p : Fin W.numConstraints × (Fin L → Fin 120) |
        ∀ i ≤ L, G.walkAt p i ∉ A} : ℝ) * ((W.numConstraints * 120 ^ L : ℕ) : ℝ) =
      ((W.amplifyExpander L).satCount v w : ℝ) := by
    have h := (Finset.filter (fun p : Fin W.numConstraints × (Fin L → Fin 120) ↦
      ∀ i ≤ L, G.walkAt p i ∉ A) Finset.univ).dens_mul_card
    have h' : (Finset.dens {p : Fin W.numConstraints × (Fin L → Fin 120) |
        ∀ i ≤ L, G.walkAt p i ∉ A} : ℝ) *
        (Fintype.card (Fin W.numConstraints × (Fin L → Fin 120)) : ℝ) =
        (#{p : Fin W.numConstraints × (Fin L → Fin 120) | ∀ i ≤ L, G.walkAt p i ∉ A} : ℝ) := by
      exact_mod_cast h
    rw [card_expanderWalkSpace, ← hcard_eq] at h'
    exact h'
  have htot_nn : (0 : ℝ) ≤ ((W.numConstraints * 120 ^ L : ℕ) : ℝ) := by positivity
  have hreal : (2 * (W.amplifyExpander L).satCount v w : ℝ) ≤
      ((W.numConstraints * 120 ^ L : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hdens_le_half htot_nn
    rw [hmul_walk] at h1
    linarith
  change 2 * (W.amplifyExpander L).satCount v w ≤ W.numConstraints * 120 ^ L
  exact_mod_cast hreal

/-- If a base PCP constraint family `W` has perfect completeness for `P` and rejects at least an
`ε`-fraction of constraints on every `ε`-far input `v` and every witness `w`, then amplifying `W`
along expander walks of length `L` with `360000 ≤ L * ε` produces a valid PCP of Proximity for `P`
at distance `ε` with soundness error at most `1/2`. -/
theorem isPcpOfProximity_amplifyExpander {W : PcpConstraints n} (hpos : 0 < W.numConstraints)
    {P : (Fin n → Bool) → Prop} {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 360000 ≤ (L : ℝ) * ε)
    (hcomplete : ∀ v, P v → ∃ w : Fin W.auxVars → Bool, W.satisfiesAll v w)
    (hviol : ∀ v, IsFar P ε v → ∀ w : Fin W.auxVars → Bool,
      ε * (W.numConstraints : ℝ) ≤
        (#{c : Fin W.numConstraints | W.satisfiesConstraint v w c = false} : ℝ)) :
    (W.amplifyExpander L).IsPcpOfProximity P ε where
  numConstraints_pos := Nat.mul_pos hpos (by positivity)
  complete := fun v hv ↦ by
    obtain ⟨w, hw⟩ := hcomplete v hv
    exact ⟨w, satisfiesAll_amplifyExpander L hw⟩
  sound := fun v hfar w ↦ two_mul_satCount_amplifyExpander_le hpos hε hL (hviol v hfar w)

end PcpConstraints

/-! ### Unconditional positive and negative soundness examples -/

/-- Explicit 0-auxiliary-variable, 1-query PCP of Proximity for the singleton all-false property
on `Fin n → Bool` (`n ≥ 1`) at distance parameter `1/2`. -/
theorem exists_pcpOfProximity_allFalse {n : ℕ} (hn : 0 < n) :
    ∃ W : PcpConstraints n,
      W.IsPcpOfProximity (fun v ↦ v = fun _ ↦ false) (1 / 2) ∧
      W.auxVars = 0 ∧ W.numConstraints = n ∧ W.arity = 1 := by
  let W : PcpConstraints n :=
    { auxVars := 0
      numConstraints := n
      arity := 1
      vars := fun r _ ↦ .inl r
      pred := fun _ a ↦ !(a 0) }
  refine ⟨W, ⟨hn, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro v hv
    refine ⟨Fin.elim0, fun r ↦ ?_⟩
    simp [W, PcpConstraints.satisfiesConstraint, hv]
  · intro v hfar w
    have hdist := hfar (fun _ ↦ false) rfl
    rw [relHammingDist_eq_div, Fintype.card_fin] at hdist
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hge : (n : ℝ) ≤ 2 * (hammingDist v (fun _ ↦ false) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hn_pos] at hdist
      linarith
    have hge_nat : n ≤ 2 * hammingDist v (fun _ ↦ false) := by exact_mod_cast hge
    have hsat : W.satCount v w + hammingDist v (fun _ ↦ false) = n := by
      unfold PcpConstraints.satCount hammingDist
      have heq : #{r : Fin n | W.satisfiesConstraint v w r = true} =
          #{r : Fin n | v r = false} := by
        refine congrArg Finset.card (Finset.filter_congr fun r _ ↦ ?_)
        simp [W, PcpConstraints.satisfiesConstraint]
      rw [heq]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun r ↦ v r = false)
      simpa using hpart
    change 2 * W.satCount v w ≤ n
    omega

/-- Negative sharpness witness: a tautological constraint family (accepting all assignments) is
never a PCP of Proximity for `{0ⁿ}` at distance `1/2` when `n ≥ 1`. -/
theorem not_isPcpOfProximity_constTrue {n l a : ℕ} (hn : 0 < n) (hl : 0 < l)
    (vars : Fin l → Fin a → Fin n ⊕ Fin 0) :
    ¬ (PcpConstraints.mk 0 l a vars (fun _ _ ↦ true)).IsPcpOfProximity
        (fun v ↦ v = fun _ ↦ false) (1 / 2) := by
  intro hW
  have hfar : IsFar (fun v : Fin n → Bool ↦ v = fun _ ↦ false) (1 / 2) (fun _ ↦ true) := by
    intro y hy
    subst hy
    rw [relHammingDist_eq_div]
    unfold hammingDist
    have hcard : #{_i : Fin n | true ≠ false} = n := by simp
    rw [hcard, Fintype.card_fin, div_self (by exact_mod_cast hn.ne')]
    norm_num
  have hsound := hW.sound (fun _ ↦ true) hfar Fin.elim0
  have hsat : (PcpConstraints.mk 0 l a vars (fun _ _ ↦ true)).satCount (fun _ ↦ true) Fin.elim0 =
      l := by
    simp [PcpConstraints.satCount, PcpConstraints.satisfiesConstraint]
  rw [hsat] at hsound
  change 2 * l ≤ l at hsound
  omega

/-- Negative sharpness witness: no `0`-arity PCP constraint family can be a PCPP for `{0ⁿ}` at
`ε = 1/2` when `n ≥ 1`, because `0`-arity predicates cannot inspect any input bits. -/
theorem not_isPcpOfProximity_arity_zero {n : ℕ} (hn : 0 < n) (W : PcpConstraints n)
    (h0 : W.arity = 0) :
    ¬ W.IsPcpOfProximity (fun v ↦ v = fun _ ↦ false) (1 / 2) := by
  intro hW
  obtain ⟨w, hw⟩ := hW.complete (fun _ ↦ false) rfl
  have hfar : IsFar (fun v : Fin n → Bool ↦ v = fun _ ↦ false) (1 / 2) (fun _ ↦ true) := by
    intro y hy
    subst hy
    rw [relHammingDist_eq_div]
    unfold hammingDist
    have hcard : #{_i : Fin n | true ≠ false} = n := by simp
    rw [hcard, Fintype.card_fin, div_self (by exact_mod_cast hn.ne')]
    norm_num
  have hsound := hW.sound (fun _ ↦ true) hfar w
  have hall : ∀ r, W.satisfiesConstraint (fun _ ↦ true) w r = true := by
    intro r
    have hr := hw r
    unfold PcpConstraints.satisfiesConstraint at hr ⊢
    convert hr using 2
    funext s
    exact False.elim (Nat.not_lt_zero s.val (h0 ▸ s.isLt))
  have hsat : W.satCount (fun _ ↦ true) w = W.numConstraints := by
    simp [PcpConstraints.satCount, hall]
  rw [hsat] at hsound
  have hpos := hW.numConstraints_pos
  omega

/-- Negative sharpness witness: no nonempty property admits a PCPP at proximity parameter `ε = 0`,
since every satisfying input is vacuously `0`-far. -/
theorem not_isPcpOfProximity_zero_eps {n : ℕ} {P : (Fin n → Bool) → Prop} (hP : ∃ v, P v)
    (W : PcpConstraints n) : ¬ W.IsPcpOfProximity P 0 := by
  intro hW
  obtain ⟨v, hv⟩ := hP
  obtain ⟨w, hw⟩ := hW.complete v hv
  have hfar : IsFar P 0 v := fun y _ ↦ relHammingDist_nonneg v y
  have hsound := hW.sound v hfar w
  have hsat : W.satCount v w = W.numConstraints := by
    have hall : ∀ r, W.satisfiesConstraint v w r = true := hw
    simp [PcpConstraints.satCount, hall]
  rw [hsat] at hsound
  have hpos := hW.numConstraints_pos
  omega

end CslibFrontier.PCP.Proximity
