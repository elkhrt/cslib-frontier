module

public import CslibFrontier.Computability.Complexity.BlackBoxTFNP.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting Deterministic to Randomized Black-Box TFNP Separations

This module proves a general lifting theorem converting deterministic black-box TFNP
non-reducibility into randomized black-box non-reducibility, together with supporting
combinatorial tools:

* `cfilter`: classical `Finset` filter avoiding `DecidablePred` clutter in statements.
* `UniformExtension`: uniform marginal extension condition on structured partial assignments,
  with a double-counting regularity criterion and bad-input density lower bound.
* `no_randReducible_of_no_reducible`: general lifting theorem upgrading deterministic
  non-reducibility `(R, X) ≰ S` to randomized non-reducibility under refinement, restriction
  self-reducibility, uniform extension, and consistency-vs-extension tiling bounds.
* `reducibleFrom_iff_of_dense_subset`: equivalence of deterministic reducibility on dense
  input subsets.
* `good_graph_expansion`: neighborhood expansion inequality for biregularly stratified graphs.
* `consistentOn_iff_exists_extendsPA` and `tiling_optimality`: extending singleton consistency
  ratios to arbitrary subsets `T ⊆ P₁`.
-/

public section

namespace CslibFrontier.Computability.Complexity.BlackBoxTFNP

open Filter

/-! ### Classical Filter Helper -/

/-- Classical `Finset` filter on an arbitrary predicate `p : α → Prop`. -/
noncomputable def cfilter {α : Type*} (s : Finset α) (p : α → Prop) : Finset α := by
  classical
  exact s.filter p

@[simp] theorem mem_cfilter {α : Type*} {s : Finset α} {p : α → Prop} {a : α} :
    a ∈ cfilter s p ↔ a ∈ s ∧ p a := by
  classical
  simp [cfilter]

theorem cfilter_subset {α : Type*} (s : Finset α) (p : α → Prop) :
    cfilter s p ⊆ s := by
  intro a ha
  exact (mem_cfilter.mp ha).1

theorem cfilter_eq_filter {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    cfilter s p = s.filter p := by
  ext a
  simp

/-! ### Uniform Distribution and Condition (2c) -/

/-- Uniform finitely supported probability distribution on a nonempty finite set `S`. -/
noncomputable def uniformSimplex {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    Convexity.StdSimplex ℝ α where
  weights :=
    Finsupp.onFinset S (fun a ↦ if a ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) fun a ha ↦ by
      by_contra hnot
      exact ha (by simp [hnot])
  nonneg a := by
    simp only [Finsupp.onFinset_apply]
    split_ifs <;> positivity
  total := by
    have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    rw [Finsupp.sum_of_support_subset _ (s := S)
      (fun a ha ↦ by
        rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at ha
        by_contra hnot
        exact ha (by simp [hnot]))
      _ (fun _ _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply]
    have hcongr :
        ∑ a ∈ S, (if a ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
        ∑ _a ∈ S, (1 : ℝ) / (S.card : ℝ) :=
      Finset.sum_congr rfl fun a ha ↦ by simp [ha]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    field_simp [hpos]

private theorem uniformSimplex_support {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) :
    (uniformSimplex S hS).weights.support = S := by
  ext a
  simp only [uniformSimplex, Finsupp.mem_support_iff, Finsupp.onFinset_apply]
  by_cases ha : a ∈ S
  · simp [ha, hS.ne_empty]
  · simp [ha]

private theorem uniformSimplex_errorProb {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (Acc : α → Prop) :
    (uniformSimplex S hS).errorProb Acc =
      ((cfilter S fun a ↦ ¬ Acc a).card : ℝ) / (S.card : ℝ) := by
  classical
  rw [Convexity.StdSimplex.errorProb_eq_sum, Finsupp.sum, uniformSimplex_support S hS]
  simp only [uniformSimplex, Finsupp.onFinset_apply]
  have hrew :
      ∑ x ∈ S, (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) * (if Acc x then 0 else 1) =
      ∑ x ∈ S, ((1 : ℝ) / (S.card : ℝ)) * (if Acc x then 0 else 1) :=
    Finset.sum_congr rfl fun a ha ↦ by simp [ha]
  rw [hrew, ← Finset.mul_sum]
  have hsum :
      ∑ a ∈ S, (if Acc a then (0 : ℝ) else 1) = ((cfilter S fun a ↦ ¬ Acc a).card : ℝ) := by
    rw [cfilter_eq_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : Acc a <;> simp [h]
  rw [hsum, one_div, inv_mul_eq_div]

/-- Uniform marginal extension property: sampling `κ` uniformly from `P₂` and then
`x` uniformly from `{x ∈ X | x ⊐ κ}` produces the uniform distribution on `X`. -/
@[expose] def UniformExtension {R : SearchProblemInstance}
    (X : Set R.Input) (P₂ : Finset R.PA) : Prop :=
  X.Nonempty ∧ P₂.Nonempty ∧
  (∀ κ ∈ P₂, ∃ x ∈ X, PartialAssignment.Extends x κ) ∧
  ∀ x ∈ X,
    ((1 : ℝ) / (P₂.card : ℝ)) *
      ∑ κ ∈ cfilter P₂ (fun κ ↦ PartialAssignment.Extends x κ),
        ((1 : ℝ) / ((cfilter Finset.univ (fun y : R.Input ↦
          y ∈ X ∧ PartialAssignment.Extends y κ)).card : ℝ)) =
    (1 : ℝ) / ((cfilter Finset.univ (fun y : R.Input ↦ y ∈ X)).card : ℝ)

/-- Symmetry criterion for `UniformExtension`: if every `κ ∈ P₂` extends to the same positive
number `c₁` of inputs in `X` and every `x ∈ X` extends the same positive number `c₂` of elements
in `P₂`, then `UniformExtension X P₂` holds. -/
theorem uniformExtension_of_regular {R : SearchProblemInstance}
    {X : Set R.Input} {P₂ : Finset R.PA} {c₁ c₂ : ℕ}
    (hX : X.Nonempty) (hP₂ : P₂.Nonempty) (hc₁ : 0 < c₁)
    (h1 : ∀ κ ∈ P₂, (cfilter Finset.univ (fun x : R.Input ↦
        x ∈ X ∧ PartialAssignment.Extends x κ)).card = c₁)
    (h2 : ∀ x ∈ X, (cfilter P₂ (fun κ ↦ PartialAssignment.Extends x κ)).card = c₂) :
    UniformExtension X P₂ := by
  classical
  let Xf : Finset R.Input := cfilter Finset.univ (fun y : R.Input ↦ y ∈ X)
  have hXf_pos : 0 < Xf.card := by
    obtain ⟨x₀, hx₀⟩ := hX
    exact Finset.card_pos.mpr ⟨x₀, by simp [Xf, hx₀]⟩
  have hP₂_pos : 0 < P₂.card := Finset.card_pos.mpr hP₂
  have hdouble : P₂.card * c₁ = Xf.card * c₂ := by
    have hL :
        ∑ κ ∈ P₂, (Xf.filter fun x ↦ PartialAssignment.Extends x κ).card = P₂.card * c₁ := by
      have heq : ∀ κ ∈ P₂,
          (Xf.filter fun x ↦ PartialAssignment.Extends x κ).card = c₁ := by
        intro κ hκ
        have hf : Xf.filter (fun x ↦ PartialAssignment.Extends x κ) =
            cfilter Finset.univ (fun x : R.Input ↦ x ∈ X ∧ PartialAssignment.Extends x κ) := by
          ext x
          simp [Xf]
        rw [hf, h1 κ hκ]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
    have hR :
        ∑ x ∈ Xf, (P₂.filter fun κ ↦ PartialAssignment.Extends x κ).card = Xf.card * c₂ := by
      have heq : ∀ x ∈ Xf, (P₂.filter fun κ ↦ PartialAssignment.Extends x κ).card = c₂ := by
        intro x hx
        have hxX : x ∈ X := by simpa [Xf] using hx
        rw [← cfilter_eq_filter, h2 x hxX]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
    rw [← hL, ← hR]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  refine ⟨hX, hP₂, fun κ hκ ↦ ?_, fun x hx ↦ ?_⟩
  · have hpos : 0 < (cfilter Finset.univ (fun y : R.Input ↦
        y ∈ X ∧ PartialAssignment.Extends y κ)).card := by
      rw [h1 κ hκ]; exact hc₁
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [mem_cfilter] at hy
    exact ⟨y, hy.2.1, hy.2.2⟩
  · have hsum :
        ∑ κ ∈ cfilter P₂ (fun κ ↦ PartialAssignment.Extends x κ),
          ((1 : ℝ) / ((cfilter Finset.univ (fun y : R.Input ↦
            y ∈ X ∧ PartialAssignment.Extends y κ)).card : ℝ)) =
        (c₂ : ℝ) * ((1 : ℝ) / (c₁ : ℝ)) := by
      have hterm : ∀ κ ∈ cfilter P₂ (fun κ ↦ PartialAssignment.Extends x κ),
          ((1 : ℝ) / ((cfilter Finset.univ (fun y : R.Input ↦
            y ∈ X ∧ PartialAssignment.Extends y κ)).card : ℝ)) =
          (1 : ℝ) / (c₁ : ℝ) := by
        intro κ hκ
        have hκP₂ : κ ∈ P₂ := (mem_cfilter.mp hκ).1
        rw [h1 κ hκP₂]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, h2 x hx]
    rw [hsum]
    have hdoubleR : (P₂.card : ℝ) * (c₁ : ℝ) = (Xf.card : ℝ) * (c₂ : ℝ) := by
      exact_mod_cast hdouble
    have hP₂ne : (P₂.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP₂_pos)
    have hXfne : (Xf.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hXf_pos)
    have hc₁ne : (c₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc₁)
    change ((1 : ℝ) / (P₂.card : ℝ)) * ((c₂ : ℝ) * ((1 : ℝ) / (c₁ : ℝ))) =
      (1 : ℝ) / (Xf.card : ℝ)
    field_simp [hP₂ne, hXfne, hc₁ne]
    linarith [hdoubleR]

/-- Under `UniformExtension X P₂`, if every `x ∈ X` extending some `κ ∈ G ⊆ P₂` belongs to `Bad`,
then the fraction of `Bad` inputs in `X` is at least `|G| / |P₂|`. -/
theorem bad_density_ge_of_uniformExtension {R : SearchProblemInstance}
    {X : Set R.Input} {P₂ G : Finset R.PA} {Bad : R.Input → Prop}
    (hU : UniformExtension X P₂) (hG : G ⊆ P₂)
    (hbad : ∀ κ ∈ G, ∀ x ∈ X, PartialAssignment.Extends x κ → Bad x) :
    (G.card : ℝ) / (P₂.card : ℝ) ≤
      ((cfilter Finset.univ (fun x : R.Input ↦ x ∈ X ∧ Bad x)).card : ℝ) /
      ((cfilter Finset.univ (fun x : R.Input ↦ x ∈ X)).card : ℝ) := by
  classical
  let Xf : Finset R.Input := cfilter Finset.univ (fun y : R.Input ↦ y ∈ X)
  let Badf : Finset R.Input := cfilter Finset.univ (fun x : R.Input ↦ x ∈ X ∧ Bad x)
  let ext (κ : R.PA) : Finset R.Input :=
    cfilter Finset.univ (fun y : R.Input ↦ y ∈ X ∧ PartialAssignment.Extends y κ)
  have hL :
      ((Badf.card : ℝ) / (Xf.card : ℝ)) =
      ∑ x ∈ Badf, ((1 : ℝ) / (Xf.card : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hstep :
      ∑ x ∈ Badf, ((1 : ℝ) / (Xf.card : ℝ)) =
      ((1 : ℝ) / (P₂.card : ℝ)) *
        ∑ κ ∈ P₂,
          (((Badf.filter fun x ↦ PartialAssignment.Extends x κ).card : ℝ) /
            ((ext κ).card : ℝ)) := by
    have hrew :
        ∑ x ∈ Badf, ((1 : ℝ) / (Xf.card : ℝ)) =
        ∑ x ∈ Badf,
          ((1 : ℝ) / (P₂.card : ℝ)) *
            ∑ κ ∈ cfilter P₂ (fun κ ↦ PartialAssignment.Extends x κ),
              ((1 : ℝ) / ((ext κ).card : ℝ)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxX : x ∈ X := (mem_cfilter.mp hx).2.1
      exact (hU.2.2.2 x hxX).symm
    rw [hrew, ← Finset.mul_sum]
    congr 1
    have hinner :
        ∀ x ∈ Badf,
          ∑ κ ∈ cfilter P₂ (fun κ ↦ PartialAssignment.Extends x κ),
            ((1 : ℝ) / ((ext κ).card : ℝ)) =
          ∑ κ ∈ P₂,
            if PartialAssignment.Extends x κ then ((1 : ℝ) / ((ext κ).card : ℝ)) else 0 := by
      intro x _
      rw [cfilter_eq_filter, Finset.sum_filter]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hge :
      (G.card : ℝ) / (P₂.card : ℝ) ≤
      ((1 : ℝ) / (P₂.card : ℝ)) *
        ∑ κ ∈ P₂,
          (((Badf.filter fun x ↦ PartialAssignment.Extends x κ).card : ℝ) /
            ((ext κ).card : ℝ)) := by
    rw [div_eq_mul_inv, mul_comm, one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      (G.card : ℝ) = ∑ _κ ∈ G, (1 : ℝ) := by simp
      _ ≤ ∑ κ ∈ G,
            (((Badf.filter fun x ↦ PartialAssignment.Extends x κ).card : ℝ) /
              ((ext κ).card : ℝ)) := by
          refine Finset.sum_le_sum fun κ hκ ↦ ?_
          have hκP₂ : κ ∈ P₂ := hG hκ
          obtain ⟨x₀, hx₀X, hx₀ext⟩ := hU.2.2.1 κ hκP₂
          have hext_pos : (0 : ℝ) < ((ext κ).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, by simp [ext, hx₀X, hx₀ext]⟩)
          have hsub : ext κ ⊆ Badf.filter (fun x ↦ PartialAssignment.Extends x κ) := by
            intro x hx
            rw [mem_cfilter] at hx
            simp only [Badf, Finset.mem_filter, mem_cfilter, Finset.mem_univ, true_and]
            exact ⟨⟨hx.2.1, hbad κ hκ x hx.2.1 hx.2.2⟩, hx.2.2⟩
          have hcard : ((ext κ).card : ℝ) ≤
              ((Badf.filter fun x ↦ PartialAssignment.Extends x κ).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
          exact (one_le_div hext_pos).mpr hcard
      _ ≤ ∑ κ ∈ P₂,
            (((Badf.filter fun x ↦ PartialAssignment.Extends x κ).card : ℝ) /
              ((ext κ).card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hG fun _ _ _ ↦ by positivity
  exact hge.trans_eq (hstep.symm.trans hL.symm)

/-! ### Main Lifting Theorem -/

/-- Main lifting theorem: let `R, S ∈ TFNP` and `X = {X_N}`. If
`(R, X)` is not deterministically reducible to `S`, and for every `p = poly(log N)` and
sufficiently large `N` there exist partial-assignment families `P₁(N)` and `P₂(N)` satisfying
conditions (2a)–(2d), then `(R, X)` is not randomized-reducible to `S`. -/
theorem no_randReducible_of_no_reducible
    {R S : SearchProblem} {X : ∀ N, Set (R.inst N).Input}
    (hR : R.InTFNP) (hS : S.InTFNP)
    (hNoRed : ¬ ReducibleFrom R X S)
    (hCond :
      ∀ p : ℕ → ℕ, IsPolyLog p →
        ∃ (N₀ : ℕ) (P₁ P₂ : ∀ N, Finset (R.inst N).PA),
          (∀ N ≥ N₀, ∀ ρ : (R.inst N).PA,
            ¬ (R.inst N).IsWitnessing ρ → ρ.size ≤ p N →
            (∃ x ∈ X N, PartialAssignment.Extends x ρ) →
            ∃ A ⊆ P₁ N, ∀ x ∈ X N,
              PartialAssignment.Extends x ρ ↔ ∃ τ ∈ A, PartialAssignment.Extends x τ) ∧
          (∀ κ : ∀ N, (R.inst N).PA, (∀ N ≥ N₀, κ N ∈ P₂ N) →
            ReducibleOn R X (R.restrict κ)
              (fun N ↦ SearchProblemInstance.restrictDomain (X N) (κ N))) ∧
          (∀ N ≥ N₀, UniformExtension (X N) (P₂ N)) ∧
          (∃ (δ : ℝ) (η : ℕ → ℝ),
            0 < δ ∧
            Tendsto (fun N : ℕ ↦ η N * (N : ℝ) ^ δ) atTop (nhds 0) ∧
            ∀ N ≥ N₀, ∀ T ⊆ P₁ N,
              (1 - η N) *
                ((cfilter (P₂ N) fun κ ↦
                    ∃ τ ∈ T, PartialAssignment.ConsistentOn (X N) κ τ).card : ℝ) ≤
                ((cfilter (P₂ N) fun κ ↦
                    ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ))) :
    ¬ RandReducibleFrom R X S := by
  classical
  intro hRand
  obtain ⟨M, p₀, hp₀, hp₀pos, hD⟩ := hRand
  obtain ⟨hRtot, dR, hdR, hTR⟩ := hR
  obtain ⟨_, dS, hdS, hTS⟩ := hS
  have hlogM : ∀ N, Nat.log 2 (M N) ≤ p₀ N := by
    intro N
    obtain ⟨D, _, hc, _⟩ := hD N
    obtain ⟨pr₀, hpr₀⟩ := D.support_weights_nonempty
    exact (pr₀.log_le_complexity (M N)).trans
      ((RandPseudoReduction.complexity_le_iff.mp hc) pr₀ hpr₀)
  have hdS_comp : IsPolyLog (fun N ↦ dS (M N)) := hdS.comp_of_log_le hp₀ hlogM
  let p : ℕ → ℕ := fun N ↦ (p₀ N + dR N) + dS (M N) * (p₀ N + dR N)
  have hp : IsPolyLog p := (hp₀.add hdR).add (hdS_comp.mul (hp₀.add hdR))
  obtain ⟨N₀, P₁, P₂, h2a, h2b, h2c, δ, η, hδ, hη, h2d⟩ := hCond p hp
  -- Step 1: For `N ≥ N₀`, average over `U(X N)` to get `pr₀`, lift to honest & perceptive `pr`,
  -- and refine its bad-input set `B` into `T ⊆ P₁ N`.
  have hexists_hp :
      ∀ (N : ℕ) (hN : N ≥ N₀),
        ∃ (pr₀ : PseudoReduction (R.inst N) (S.inst (M N)))
          (pr : PseudoReduction (R.inst N).withBot (S.inst (M N)))
          (T : Finset (R.inst N).PA),
          pr₀.complexity (M N) ≤ p₀ N ∧
          (1 : ℝ) / (p₀ N : ℝ) ≤
            pr₀.distSuccessRate
              (uniformSimplex (cfilter Finset.univ fun x : (R.inst N).Input ↦ x ∈ X N)
                (by
                  obtain ⟨x₀, hx₀⟩ := (h2c N hN).1
                  exact ⟨x₀, by simp [hx₀]⟩)) ∧
          pr.depth ≤ p N ∧
          (∀ x, pr₀.SucceedsOn x → pr.SucceedsOn x) ∧
          T ⊆ P₁ N ∧
          (∀ x ∈ X N, pr.IsBadInput x ↔ ∃ τ ∈ T, PartialAssignment.Extends x τ) := by
    intro N hN
    obtain ⟨D, _, hc, hrate⟩ := hD N
    let Xf : Finset (R.inst N).Input := cfilter Finset.univ fun x ↦ x ∈ X N
    have hXf : Xf.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := (h2c N hN).1
      exact ⟨x₀, by simp [Xf, hx₀]⟩
    let ν := uniformSimplex Xf hXf
    have hbound : ∀ x ∈ X N,
        D.errorProb (fun pr ↦ pr.SucceedsOn x) ≤ 1 - (1 : ℝ) / (p₀ N : ℝ) := by
      intro x hx
      have hrx := hrate x hx
      rw [RandPseudoReduction.successRate_eq_one_sub_errorProb] at hrx
      linarith
    have hν_supp : ∀ x ∈ ν.weights.support, x ∈ X N := by
      intro x hx
      rw [uniformSimplex_support Xf hXf] at hx
      exact (mem_cfilter.mp hx).2
    have hex_pr₀ :
        ∃ pr₀ ∈ D.weights.support,
          ν.errorProb (fun x ↦ pr₀.SucceedsOn x) ≤ 1 - (1 : ℝ) / (p₀ N : ℝ) := by
      obtain ⟨pr₀, hpr₀, hle⟩ := Convexity.StdSimplex.exists_mem_support_le_sum_mul D
        (fun pr ↦ ν.errorProb fun x ↦ pr.SucceedsOn x)
      refine ⟨pr₀, hpr₀, hle.trans ?_⟩
      have hcomm :
          (D.weights.sum fun pr w ↦ w * ν.errorProb (fun x ↦ pr.SucceedsOn x)) =
          (ν.weights.sum fun x w ↦ w * D.errorProb (fun pr ↦ pr.SucceedsOn x)) := by
        simp only [Convexity.StdSimplex.errorProb_eq_sum, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_comm.trans <|
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
      rw [hcomm]
      exact Convexity.StdSimplex.sum_mul_le_of_forall_le fun x hx ↦
        hbound x (hν_supp x hx)
    obtain ⟨pr₀, hpr₀_supp, hpr₀_err⟩ := hex_pr₀
    have hpr₀_c : pr₀.complexity (M N) ≤ p₀ N :=
      (RandPseudoReduction.complexity_le_iff.mp hc) pr₀ hpr₀_supp
    have hpr₀_d : pr₀.depth ≤ p₀ N := (pr₀.depth_le_complexity (M N)).trans hpr₀_c
    obtain ⟨T_R, hT_R⟩ := hTR N
    obtain ⟨T_S, hT_S⟩ := hTS (M N)
    let pr₁ := pr₀.toHonest T_R
    let pr := pr₁.toPerceptive T_S
    have hpr₁_d : pr₁.depth ≤ p₀ N + dR N :=
      (pr₀.toHonest_depth_le T_R fun sol ↦ (hT_R sol).1).trans (Nat.add_le_add_right hpr₀_d _)
    have hpr_d : pr.depth ≤ p N :=
      (pr₁.toPerceptive_depth_le T_S fun o ↦ (hT_S o).1).trans
        (Nat.add_le_add hpr₁_d (Nat.mul_le_mul_left _ hpr₁_d))
    have hpr_H : pr.IsHonest none :=
      pr₁.toPerceptive_isHonest T_S (pr₀.toHonest_isHonest fun sol x ↦ (hT_R sol).2 x)
    have hpr_P : pr.IsPerceptive T_S := pr₁.toPerceptive_isPerceptive T_S
    have hpr_suc : ∀ x, pr₀.SucceedsOn x → pr.SucceedsOn x := fun x hx ↦
      pr₁.toPerceptive_succeedsOn T_S
        (pr₀.toHonest_succeedsOn (fun sol y ↦ (hT_R sol).2 y) hx)
    obtain ⟨B, hB_prop, hB_iff⟩ :=
      pr.exists_bad_pa_finset (fun o y ↦ (hT_S o).2 y) hpr_H hpr_P
    let B' : Finset (R.inst N).PA :=
      B.filter fun ρ ↦ ∃ x ∈ X N, PartialAssignment.Extends x ρ
    have hA : ∀ ρ ∈ B', ∃ A ⊆ P₁ N, ∀ x ∈ X N,
        PartialAssignment.Extends x ρ ↔ ∃ τ ∈ A, PartialAssignment.Extends x τ := by
      intro ρ hρ
      simp only [B', Finset.mem_filter] at hρ
      have hρ_prop := hB_prop ρ hρ.1
      have hnw : ¬ (R.inst N).IsWitnessing ρ := by
        rw [← SearchProblemInstance.withBot_isWitnessing_iff]
        exact hρ_prop.1
      exact h2a N hN ρ hnw (hρ_prop.2.trans hpr_d) hρ.2
    let T : Finset (R.inst N).PA :=
      B'.biUnion fun ρ ↦ if hρ : ρ ∈ B' then (hA ρ hρ).choose else ∅
    have hT_sub : T ⊆ P₁ N := by
      intro τ hτ
      simp only [T, Finset.mem_biUnion] at hτ
      obtain ⟨ρ, hρ, hτA⟩ := hτ
      simp only [hρ, ↓reduceDIte] at hτA
      exact (hA ρ hρ).choose_spec.1 hτA
    have hT_iff : ∀ x ∈ X N, pr.IsBadInput x ↔ ∃ τ ∈ T, PartialAssignment.Extends x τ := by
      intro x hx
      rw [hB_iff x]
      constructor
      · rintro ⟨ρ, hρB, hext⟩
        have hρB' : ρ ∈ B' := Finset.mem_filter.mpr ⟨hρB, x, hx, hext⟩
        obtain ⟨τ, hτA, hτext⟩ := ((hA ρ hρB').choose_spec.2 x hx).mp hext
        refine ⟨τ, ?_, hτext⟩
        simp only [T, Finset.mem_biUnion]
        exact ⟨ρ, hρB', by simp only [hρB', ↓reduceDIte]; exact hτA⟩
      · rintro ⟨τ, hτT, hτext⟩
        simp only [T, Finset.mem_biUnion] at hτT
        obtain ⟨ρ, hρB', hτA⟩ := hτT
        simp only [hρB', ↓reduceDIte] at hτA
        have hρB : ρ ∈ B := (Finset.mem_filter.mp hρB').1
        exact ⟨ρ, hρB, ((hA ρ hρB').choose_spec.2 x hx).mpr ⟨τ, hτA, hτext⟩⟩
    refine ⟨pr₀, pr, T, hpr₀_c, ?_, hpr_d, hpr_suc, hT_sub, hT_iff⟩
    rw [PseudoReduction.distSuccessRate_eq_one_sub_errorProb]
    linarith
  -- Step 2: For infinitely many `N ≥ N₀`, every `κ ∈ P₂ N` is consistent on `X N` with `T_N`.
  have hfreq : ∀ N₁ : ℕ, ∃ N ≥ max N₀ N₁,
      ∀ (pr₀ : PseudoReduction (R.inst N) (S.inst (M N)))
        (pr : PseudoReduction (R.inst N).withBot (S.inst (M N)))
        (T : Finset (R.inst N).PA),
        pr₀.complexity (M N) ≤ p₀ N →
        pr.depth ≤ p N →
        (∀ x ∈ X N, pr.IsBadInput x ↔ ∃ τ ∈ T, PartialAssignment.Extends x τ) →
        ∀ κ ∈ P₂ N, ∃ τ ∈ T, PartialAssignment.ConsistentOn (X N) κ τ := by
    intro N₁
    by_contra hall
    push Not at hall
    let Ncut := max N₀ N₁
    let κ : ∀ N, (R.inst N).PA := fun N ↦
      if hN : Ncut ≤ N then
        (hall N hN).choose_spec.choose_spec.choose_spec.2.2.2.choose
      else if hN₀ : N₀ ≤ N then
        (h2c N hN₀).2.1.choose
      else
        PartialAssignment.empty
    have hκ_mem : ∀ N ≥ N₀, κ N ∈ P₂ N := by
      intro N hN
      simp only [κ]
      split_ifs with h1
      · exact (hall N h1).choose_spec.choose_spec.choose_spec.2.2.2.choose_spec.1
      · exact (h2c N hN).2.1.choose_spec
    have hred_rest :
        ReducibleOn (R.restrict κ)
          (fun N ↦ SearchProblemInstance.restrictDomain (X N) (κ N))
          S (fun _ ↦ Set.univ) := by
      refine reducibleOn_of_eventually
        (fun N ↦ SearchProblemInstance.restrict_isTotal (hRtot N) (κ N))
        (N₀ := Ncut) (M := M) (p := fun N ↦ max (p N) (p₀ N)) (hp.max hp₀)
        ⟨fun _ ↦ Classical.arbitrary _, Set.mem_univ _⟩
        fun N hN ↦ ?_
      have hspec := (hall N hN).choose_spec.choose_spec.choose_spec
      let pr₀ := (hall N hN).choose
      let pr := (hall N hN).choose_spec.choose
      let T := (hall N hN).choose_spec.choose_spec.choose
      have hκ_eq : κ N = hspec.2.2.2.choose := by simp [κ, hN]
      have hκ_incons : ∀ τ ∈ T, ¬ PartialAssignment.ConsistentOn (X N) (κ N) τ := by
        rw [hκ_eq]
        exact hspec.2.2.2.choose_spec.2
      let o₀ : (R.inst N).Sol :=
        (hRtot N (fun _ ↦ Classical.arbitrary _)).choose
      let pr' : PseudoReduction ((R.inst N).restrict (κ N)) (S.inst (M N)) :=
        (pr.dropWithBot o₀).restrict (κ N)
      refine ⟨pr', fun _ _ ↦ Set.mem_univ _, fun x' hx' ↦ ?_, ?_⟩
      · by_contra hbad
        have hbad_drop : (pr.dropWithBot o₀).IsBadInput (PartialAssignment.subst (κ N) x') :=
          PseudoReduction.isBadInput_of_restrict hbad
        have hbad_pr : pr.IsBadInput (PartialAssignment.subst (κ N) x') := by
          intro hgood
          exact hbad_drop (pr.dropWithBot_succeedsOn hgood)
        have hxX : PartialAssignment.subst (κ N) x' ∈ X N := hx'
        obtain ⟨τ, hτT, hτext⟩ := (hspec.2.2.1 _ hxX).mp hbad_pr
        exact hκ_incons τ hτT
          (PartialAssignment.consistentOn_iff.mpr
            ⟨PartialAssignment.subst (κ N) x', hxX,
              PartialAssignment.extends_subst (κ N) x', hτext⟩)
      · rw [PseudoReduction.complexity_le_iff]
        refine ⟨?_, ?_⟩
        · refine (PseudoReduction.restrict_depth_le (pr.dropWithBot o₀) (κ N)).trans ?_
          rw [pr.dropWithBot_depth o₀]
          exact hspec.2.1.trans (le_max_left _ _)
        · exact ((pr₀.log_le_complexity (M N)).trans hspec.1).trans (le_max_right _ _)
    exact hNoRed (reducibleOn_trans (h2b κ hκ_mem) hred_rest)
  -- Step 3: Derive contradiction with `η(N) * p₀(N) → 0`.
  have hlim : Tendsto (fun N : ℕ ↦ η N * (p₀ N : ℝ)) atTop (nhds 0) :=
    hp₀.mul_tendsto_zero hδ hη
  have hev : ∀ᶠ N : ℕ in atTop, η N * (p₀ N : ℝ) < 1 :=
    hlim.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  obtain ⟨N, hNge, hNcons⟩ := hfreq N₁
  have hN0 : N₀ ≤ N := (le_max_left N₀ N₁).trans hNge
  have hN1 : N₁ ≤ N := (le_max_right N₀ N₁).trans hNge
  obtain ⟨pr₀, pr, T, hpr₀c, hpr₀rate, hprd, hprs, hTsub, hTiff⟩ := hexists_hp N hN0
  have hall_cons : ∀ κ ∈ P₂ N, ∃ τ ∈ T, PartialAssignment.ConsistentOn (X N) κ τ :=
    hNcons pr₀ pr T hpr₀c hprd hTiff
  let G : Finset (R.inst N).PA :=
    cfilter (P₂ N) fun κ ↦ ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ
  have hcons_eq :
      cfilter (P₂ N) (fun κ ↦ ∃ τ ∈ T, PartialAssignment.ConsistentOn (X N) κ τ) = P₂ N := by
    ext κ
    simp only [mem_cfilter, and_iff_left_iff_imp]
    exact hall_cons κ
  have hG_bound : (1 - η N) * ((P₂ N).card : ℝ) ≤ (G.card : ℝ) := by
    have h2dN := h2d N hN0 T hTsub
    rw [hcons_eq] at h2dN
    exact h2dN
  have hP₂pos : (0 : ℝ) < ((P₂ N).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (h2c N hN0).2.1)
  have hG_frac : 1 - η N ≤ (G.card : ℝ) / ((P₂ N).card : ℝ) :=
    (le_div_iff₀ hP₂pos).mpr hG_bound
  have hbad_dens :
      (G.card : ℝ) / ((P₂ N).card : ℝ) ≤
        ((cfilter Finset.univ (fun x : (R.inst N).Input ↦
            x ∈ X N ∧ pr₀.IsBadInput x)).card : ℝ) /
        ((cfilter Finset.univ (fun x : (R.inst N).Input ↦ x ∈ X N)).card : ℝ) := by
    refine bad_density_ge_of_uniformExtension (h2c N hN0) (cfilter_subset _ _)
      fun κ hκ x hx hxk ↦ ?_
    obtain ⟨τ, hτT, hκτ⟩ := (mem_cfilter.mp hκ).2
    have hpr_bad : pr.IsBadInput x :=
      (hTiff x hx).mpr ⟨τ, hτT, PartialAssignment.extends_of_extendsPA hxk hκτ⟩
    intro hgood₀
    exact hpr_bad (hprs x hgood₀)
  let Xf : Finset (R.inst N).Input := cfilter Finset.univ fun x ↦ x ∈ X N
  have hXf : Xf.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (h2c N hN0).1
    exact ⟨x₀, by simp [Xf, hx₀]⟩
  have herr_eq :
      (uniformSimplex Xf hXf).errorProb (fun x ↦ pr₀.SucceedsOn x) =
        ((cfilter Finset.univ (fun x : (R.inst N).Input ↦
            x ∈ X N ∧ pr₀.IsBadInput x)).card : ℝ) /
        ((cfilter Finset.univ (fun x : (R.inst N).Input ↦ x ∈ X N)).card : ℝ) := by
    rw [uniformSimplex_errorProb Xf hXf]
    have hcard :
        (cfilter Xf fun a ↦ ¬ pr₀.SucceedsOn a) =
        (cfilter Finset.univ fun x : (R.inst N).Input ↦ x ∈ X N ∧ pr₀.IsBadInput x) := by
      ext x
      simp [Xf, PseudoReduction.isBadInput_iff]
    rw [hcard]
  have herr_le :
      (uniformSimplex Xf hXf).errorProb (fun x ↦ pr₀.SucceedsOn x) ≤ 1 - (1 : ℝ) / (p₀ N : ℝ) := by
    rw [PseudoReduction.distSuccessRate_eq_one_sub_errorProb] at hpr₀rate
    linarith
  have hη_ge : (1 : ℝ) / (p₀ N : ℝ) ≤ η N := by
    linarith [hG_frac.trans hbad_dens, herr_eq, herr_le]
  have hp₀_pos : (0 : ℝ) < (p₀ N : ℝ) := Nat.cast_pos.mpr (hp₀pos N)
  have hcontra : (1 : ℝ) ≤ η N * (p₀ N : ℝ) := (div_le_iff₀ hp₀_pos).mp hη_ge
  linarith [hN₁ N hN1]

/-! ### Dense Input Subset Equivalence -/

/-- Dense input subset equivalence: if `X_N ⊆ X'_N` and for every
`p = poly(log N)` and sufficiently large `N`, every non-witnessing partial assignment of size at
most `p(N)` extendable to `X'_N` is also extendable to `X_N`, then `(R, X)` is reducible to `S`
if and only if `(R, X')` is reducible to `S`. -/
theorem reducibleFrom_iff_of_dense_subset
    {R S : SearchProblem} {X X' : ∀ N, Set (R.inst N).Input}
    (hR : R.InTFNP) (hS : S.InTFNP)
    (hsub : ∀ N, X N ⊆ X' N)
    (hdense :
      ∀ p : ℕ → ℕ, IsPolyLog p →
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ ρ : (R.inst N).PA,
          ¬ (R.inst N).IsWitnessing ρ → ρ.size ≤ p N →
          (∃ x' ∈ X' N, PartialAssignment.Extends x' ρ) →
          ∃ x ∈ X N, PartialAssignment.Extends x ρ) :
    ReducibleFrom R X S ↔ ReducibleFrom R X' S := by
  constructor
  · intro hredX
    by_contra hnoX'
    obtain ⟨M, p₀, hp₀, hred⟩ := hredX
    obtain ⟨hRtot, dR, hdR, hTR⟩ := hR
    obtain ⟨_, dS, hdS, hTS⟩ := hS
    have hlogM : ∀ N, Nat.log 2 (M N) ≤ p₀ N := fun N ↦
      let ⟨pr, _, _, hc⟩ := hred N
      (pr.log_le_complexity (M N)).trans hc
    have hdS_comp : IsPolyLog (fun N ↦ dS (M N)) := hdS.comp_of_log_le hp₀ hlogM
    let p : ℕ → ℕ := fun N ↦ (p₀ N + dR N) + dS (M N) * (p₀ N + dR N)
    have hp : IsPolyLog p := (hp₀.add hdR).add (hdS_comp.mul (hp₀.add hdR))
    obtain ⟨N₀, hN₀⟩ := hdense p hp
    have hhp : ∀ N,
        ∃ (pr : PseudoReduction (R.inst N).withBot (S.inst (M N)))
          (T_S : (S.inst (M N)).Sol →
            QueryTree (Fin (S.inst (M N)).inputLen) (S.inst (M N)).Alphabet Bool),
          (∀ o y, (S.inst (M N)).rel y o ↔ (T_S o).eval y = true) ∧
          pr.IsHonest none ∧ pr.IsPerceptive T_S ∧
          (∀ x ∈ X N, pr.SucceedsOn x) ∧
          pr.depth ≤ p N := by
      intro N
      obtain ⟨pr₀, _, hsuc, hc⟩ := hred N
      have hd₀ : pr₀.depth ≤ p₀ N := (pr₀.depth_le_complexity (M N)).trans hc
      obtain ⟨T_R, hT_R⟩ := hTR N
      obtain ⟨T_S, hT_S⟩ := hTS (M N)
      let pr₁ := pr₀.toHonest T_R
      let pr := pr₁.toPerceptive T_S
      have hpr₁_d : pr₁.depth ≤ p₀ N + dR N :=
        (pr₀.toHonest_depth_le T_R fun sol ↦ (hT_R sol).1).trans (Nat.add_le_add_right hd₀ _)
      have hpr_d : pr.depth ≤ p N :=
        (pr₁.toPerceptive_depth_le T_S fun o ↦ (hT_S o).1).trans
          (Nat.add_le_add hpr₁_d (Nat.mul_le_mul_left _ hpr₁_d))
      refine ⟨pr, T_S, fun o y ↦ (hT_S o).2 y,
        pr₁.toPerceptive_isHonest T_S (pr₀.toHonest_isHonest fun sol y ↦ (hT_R sol).2 y),
        pr₁.toPerceptive_isPerceptive T_S,
        fun x hx ↦ pr₁.toPerceptive_succeedsOn T_S
          (pr₀.toHonest_succeedsOn (fun sol y ↦ (hT_R sol).2 y) (hsuc x hx)),
        hpr_d⟩
    have hex_bad : ∃ N ≥ N₀,
        ∃ (pr : PseudoReduction (R.inst N).withBot (S.inst (M N)))
          (T_S : (S.inst (M N)).Sol →
            QueryTree (Fin (S.inst (M N)).inputLen) (S.inst (M N)).Alphabet Bool),
          (∀ o y, (S.inst (M N)).rel y o ↔ (T_S o).eval y = true) ∧
          pr.IsHonest none ∧ pr.IsPerceptive T_S ∧
          (∀ x ∈ X N, pr.SucceedsOn x) ∧
          pr.depth ≤ p N ∧
          ∃ x' ∈ X' N, pr.IsBadInput x' := by
      by_contra hall
      push Not at hall
      apply hnoX'
      refine reducibleOn_of_eventually hRtot (N₀ := N₀) (M := M)
        (p := fun N ↦ max (p N) (p₀ N)) (hp.max hp₀)
        ⟨fun _ ↦ Classical.arbitrary _, Set.mem_univ _⟩ fun N hN ↦ ?_
      obtain ⟨pr, T_S, hTS_ok, hH, hP, hsucX, hprd⟩ := hhp N
      let o₀ : (R.inst N).Sol := (hRtot N (fun _ ↦ Classical.arbitrary _)).choose
      refine ⟨pr.dropWithBot o₀, fun _ _ ↦ Set.mem_univ _, fun x' hx' ↦ ?_, ?_⟩
      · have hgood : pr.SucceedsOn x' :=
          not_not.mp (hall N hN pr T_S hTS_ok hH hP hsucX hprd x' hx')
        exact pr.dropWithBot_succeedsOn hgood
      · rw [PseudoReduction.complexity_le_iff]
        refine ⟨?_, (hlogM N).trans (le_max_right _ _)⟩
        rw [pr.dropWithBot_depth o₀]
        exact hprd.trans (le_max_left _ _)
    obtain ⟨N, hN, pr, T_S, hTS_ok, hH, hP, hsucX, hprd, x', hx', hbad'⟩ := hex_bad
    obtain ⟨ρ, hnw_bot, hsz, hext', hall_bad⟩ :=
      pr.exists_bad_pa_of_isBadInput hTS_ok hH hP hbad'
    have hnw : ¬ (R.inst N).IsWitnessing ρ := by
      rwa [← SearchProblemInstance.withBot_isWitnessing_iff]
    obtain ⟨x, hxX, hext⟩ := hN₀ N hN ρ hnw (hsz.trans hprd) ⟨x', hx', hext'⟩
    exact hall_bad x hext (hsucX x hxX)
  · exact reducibleOn_of_subset hsub

/-! ### Stratified Bipartite Graph Expansion -/

/-- Neighborhood `N(S)` of a vertex set `S` under a symmetric adjacency relation `Adj`. -/
def relNeighbors {V : Type*} [Fintype V] (Adj : V → V → Prop) [DecidableRel Adj]
    (S : Finset V) : Finset V :=
  Finset.univ.filter fun w ↦ ∃ v ∈ S, Adj v w

private theorem mem_relNeighbors {V : Type*} [Fintype V] {Adj : V → V → Prop} [DecidableRel Adj]
    {S : Finset V} {w : V} :
    w ∈ relNeighbors Adj S ↔ ∃ v ∈ S, Adj v w := by
  simp [relNeighbors]

/-- Stratified bipartite graph expansion: let `V₀, V₁, ..., V_n` be pairwise
disjoint vertex subsets such that every `v ∈ V₀` has `d₀(k)` neighbors in `V_k`, every `w ∈ V_k`
has `d₁(k) > 0` neighbors in `V₀`, and `N(V₀) ⊆ V₀ ∪ ⋃ k, V_k`. Then for every nonempty
`V' ⊆ V₀`, `|N(V') \ V₀| / |V'| ≥ |N(V₀) \ V₀| / |V₀|`. -/
theorem good_graph_expansion {V : Type*} [Fintype V] [DecidableEq V]
    (Adj : V → V → Prop) [DecidableRel Adj] (hsymm : ∀ u v, Adj u v → Adj v u)
    {n : ℕ} (V₀ : Finset V) (Vk : Fin n → Finset V)
    (hdisj₀ : ∀ k, Disjoint V₀ (Vk k))
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (Vk k₁) (Vk k₂))
    (d₀ d₁ : Fin n → ℕ) (hd₁ : ∀ k, 0 < d₁ k)
    (hdeg₀ : ∀ k, ∀ v ∈ V₀, ((Vk k).filter fun w ↦ Adj v w).card = d₀ k)
    (hdeg₁ : ∀ k, ∀ w ∈ Vk k, (V₀.filter fun v ↦ Adj w v).card = d₁ k)
    (hcov : relNeighbors Adj V₀ ⊆ V₀ ∪ Finset.univ.biUnion Vk)
    {V' : Finset V} (hV'ne : V'.Nonempty) (hV'sub : V' ⊆ V₀) :
    ((relNeighbors Adj V₀ \ V₀).card : ℝ) / (V₀.card : ℝ) ≤
      ((relNeighbors Adj V' \ V₀).card : ℝ) / (V'.card : ℝ) := by
  have hV₀ne : V₀.Nonempty := hV'ne.mono hV'sub
  have hV'pos : (0 : ℝ) < (V'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV'ne)
  have hV₀pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hV₀ne)
  have hdecomp : ∀ S ⊆ V₀,
      (relNeighbors Adj S \ V₀).card =
        ∑ k : Fin n, (relNeighbors Adj S ∩ Vk k).card := by
    intro S hS
    have hEq :
        relNeighbors Adj S \ V₀ =
          Finset.univ.biUnion fun k : Fin n ↦ relNeighbors Adj S ∩ Vk k := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      constructor
      · rintro ⟨hwN, hwnot⟩
        have hwN₀ : w ∈ relNeighbors Adj V₀ := by
          simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hwN ⊢
          obtain ⟨v, hvS, hadj⟩ := hwN
          exact ⟨v, hS hvS, hadj⟩
        have hwU := hcov hwN₀
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hwU
        rcases hwU with hwV₀ | ⟨k, hwk⟩
        · exact False.elim (hwnot hwV₀)
        · exact ⟨k, hwN, hwk⟩
      · rintro ⟨k, hwN, hwk⟩
        exact ⟨hwN, Finset.disjoint_right.mp (hdisj₀ k) hwk⟩
    rw [hEq, Finset.card_biUnion]
    intro k₁ _ k₂ _ hne
    exact (hdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hpart_le : ∀ k : Fin n,
      (V'.card : ℝ) * ((d₀ k : ℝ) / (d₁ k : ℝ)) ≤ ((relNeighbors Adj V' ∩ Vk k).card : ℝ) := by
    intro k
    have hd₁pos : (0 : ℝ) < (d₁ k : ℝ) := Nat.cast_pos.mpr (hd₁ k)
    rw [mul_div_assoc', div_le_iff₀ hd₁pos]
    have hnat : V'.card * d₀ k ≤ (relNeighbors Adj V' ∩ Vk k).card * d₁ k := by
      have hL :
          ∑ v ∈ V', ((Vk k).filter fun w ↦ Adj v w).card = V'.card * d₀ k := by
        rw [Finset.sum_congr rfl fun v hv ↦ hdeg₀ k v (hV'sub hv), Finset.sum_const, smul_eq_mul]
      rw [← hL]
      have hswap :
          ∑ v ∈ V', ((Vk k).filter fun w ↦ Adj v w).card =
          ∑ w ∈ relNeighbors Adj V' ∩ Vk k, (V'.filter fun v ↦ Adj v w).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        symm
        refine Finset.sum_subset Finset.inter_subset_right fun w hwk hwnot ↦ ?_
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hnot : ¬ Adj v w := fun hadj ↦
          hwnot (Finset.mem_inter.mpr ⟨mem_relNeighbors.mpr ⟨v, hv, hadj⟩, hwk⟩)
        simp [hnot]
      rw [hswap]
      calc
        ∑ w ∈ relNeighbors Adj V' ∩ Vk k, (V'.filter fun v ↦ Adj v w).card
            ≤ ∑ w ∈ relNeighbors Adj V' ∩ Vk k, (V₀.filter fun v ↦ Adj w v).card := by
              refine Finset.sum_le_sum fun w _ ↦ Finset.card_le_card fun v hv ↦ ?_
              simp only [Finset.mem_filter] at hv ⊢
              exact ⟨hV'sub hv.1, hsymm v w hv.2⟩
        _ = ∑ _w ∈ relNeighbors Adj V' ∩ Vk k, d₁ k :=
              Finset.sum_congr rfl fun w hw ↦ hdeg₁ k w (Finset.mem_inter.mp hw).2
        _ = (relNeighbors Adj V' ∩ Vk k).card * d₁ k := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hpart_eq : ∀ k : Fin n,
      ((relNeighbors Adj V₀ ∩ Vk k).card : ℝ) = (V₀.card : ℝ) * ((d₀ k : ℝ) / (d₁ k : ℝ)) := by
    intro k
    have hd₁pos : (0 : ℝ) < (d₁ k : ℝ) := Nat.cast_pos.mpr (hd₁ k)
    have hsub : Vk k ⊆ relNeighbors Adj V₀ := by
      intro w hwk
      have hpos : 0 < (V₀.filter fun v ↦ Adj w v).card := by
        rw [hdeg₁ k w hwk]
        exact hd₁ k
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter] at hv
      simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hv.1, hsymm w v hv.2⟩
    have hinter : relNeighbors Adj V₀ ∩ Vk k = Vk k := Finset.inter_eq_right.mpr hsub
    have hnat : (Vk k).card * d₁ k = V₀.card * d₀ k := by
      have hL : ∑ w ∈ Vk k, (V₀.filter fun v ↦ Adj w v).card = (Vk k).card * d₁ k := by
        rw [Finset.sum_congr rfl fun w hw ↦ hdeg₁ k w hw, Finset.sum_const, smul_eq_mul]
      have hR : ∑ v ∈ V₀, ((Vk k).filter fun w ↦ Adj v w).card = V₀.card * d₀ k := by
        rw [Finset.sum_congr rfl fun v hv ↦ hdeg₀ k v hv, Finset.sum_const, smul_eq_mul]
      rw [← hL, ← hR]
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h : Adj v w
      · simp [h, hsymm v w h]
      · have h' : ¬ Adj w v := fun h2 ↦ h (hsymm w v h2)
        simp [h, h']
    rw [hinter, mul_div_assoc', eq_div_iff hd₁pos.ne']
    exact_mod_cast hnat
  have hsum_V' :
      (V'.card : ℝ) * ∑ k : Fin n, ((d₀ k : ℝ) / (d₁ k : ℝ)) ≤
        ((relNeighbors Adj V' \ V₀).card : ℝ) := by
    rw [hdecomp V' hV'sub, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hpart_le k
  have hsum_V₀ :
      ((relNeighbors Adj V₀ \ V₀).card : ℝ) =
        (V₀.card : ℝ) * ∑ k : Fin n, ((d₀ k : ℝ) / (d₁ k : ℝ)) := by
    rw [hdecomp V₀ Finset.Subset.rfl, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hpart_eq k
  rw [hsum_V₀, mul_div_cancel_left₀ _ hV₀pos.ne', le_div_iff₀ hV'pos, mul_comm]
  exact hsum_V'

/-! ### Tiling Optimality -/

/-- Alternative characterization of consistency: under refinement into `P₂`, `κ` is consistent
with `τ` relative to `X` iff there exists `κ' ∈ P₂` extending `τ` and consistent with `κ`
relative to `X`. -/
theorem consistentOn_iff_exists_extendsPA {R : SearchProblemInstance}
    {X : Set R.Input} {P₂ : Finset R.PA} {τ : R.PA}
    (h1 : ∀ x ∈ X, PartialAssignment.Extends x τ →
      ∃ κ' ∈ P₂, PartialAssignment.ExtendsPA κ' τ ∧ PartialAssignment.Extends x κ')
    (κ : R.PA) :
    PartialAssignment.ConsistentOn X κ τ ↔
      ∃ κ' ∈ P₂, PartialAssignment.ExtendsPA κ' τ ∧ PartialAssignment.ConsistentOn X κ κ' := by
  simp only [PartialAssignment.consistentOn_iff]
  constructor
  · rintro ⟨x, hxX, hxk, hxt⟩
    obtain ⟨κ', hκ'P₂, hκ't, hxk'⟩ := h1 x hxX hxt
    exact ⟨κ', hκ'P₂, hκ't, x, hxX, hxk, hxk'⟩
  · rintro ⟨κ', _, hκ't, x, hxX, hxk, hxk'⟩
    exact ⟨x, hxX, hxk, PartialAssignment.extends_of_extendsPA hxk' hκ't⟩

/-- Tiling optimality: if every `τ ∈ P₁` satisfies the
extension covering condition (1), singleton consistency ratio `γ > 1` (2), and stratified
regularity of `V₀ = {κ ∈ P₂ | κ ⊐ τ}` in the consistency graph on `P₂` (3), then for every
subset `T ⊆ P₁`, `|{κ ∈ P₂ | ∃ τ ∈ T, κ ↑_X τ}| ≤ γ * |{κ ∈ P₂ | ∃ τ ∈ T, κ ⊐ τ}|`. -/
theorem tiling_optimality {R : SearchProblemInstance}
    {X : Set R.Input} {P₁ P₂ : Finset R.PA} {γ : ℝ} (hγ : 1 < γ)
    (h1 : ∀ τ ∈ P₁, ∀ x ∈ X, PartialAssignment.Extends x τ →
      ∃ κ ∈ P₂, PartialAssignment.ExtendsPA κ τ ∧ PartialAssignment.Extends x κ)
    (h2 : ∀ τ ∈ P₁,
      ((cfilter P₂ fun κ ↦ PartialAssignment.ConsistentOn X κ τ).card : ℝ) =
      γ * ((cfilter P₂ fun κ ↦ PartialAssignment.ExtendsPA κ τ).card : ℝ))
    (h3 : ∀ τ ∈ P₁,
      let V₀ : Finset {κ // κ ∈ P₂} :=
        cfilter Finset.univ fun κ ↦ PartialAssignment.ExtendsPA κ.val τ
      let Adj : {κ // κ ∈ P₂} → {κ // κ ∈ P₂} → Prop :=
        fun κ₁ κ₂ ↦ PartialAssignment.ConsistentOn X κ₁.val κ₂.val
      ∃ (n : ℕ) (Vk : Fin n → Finset {κ // κ ∈ P₂}) (d₀ d₁ : Fin n → ℕ),
        (∀ k, Disjoint V₀ (Vk k)) ∧
        (Pairwise fun k₁ k₂ ↦ Disjoint (Vk k₁) (Vk k₂)) ∧
        (∀ k, 0 < d₁ k) ∧
        (∀ k, ∀ v ∈ V₀, (cfilter (Vk k) fun w ↦ Adj v w).card = d₀ k) ∧
        (∀ k, ∀ w ∈ Vk k, (cfilter V₀ fun v ↦ Adj w v).card = d₁ k) ∧
        ∀ w : {κ // κ ∈ P₂}, (∃ v ∈ V₀, Adj v w) → w ∈ V₀ ∨ ∃ k, w ∈ Vk k)
    {T : Finset R.PA} (hT : T ⊆ P₁) :
    ((cfilter P₂ fun κ ↦ ∃ τ ∈ T, PartialAssignment.ConsistentOn X κ τ).card : ℝ) ≤
      γ * ((cfilter P₂ fun κ ↦ ∃ τ ∈ T, PartialAssignment.ExtendsPA κ τ).card : ℝ) := by
  classical
  let F (S : Finset R.PA) : Finset R.PA :=
    cfilter P₂ fun κ ↦ ∃ τ ∈ S, PartialAssignment.ExtendsPA κ τ
  let Fw (S : Finset R.PA) : Finset R.PA :=
    cfilter P₂ fun κ ↦ ∃ τ ∈ S, PartialAssignment.ConsistentOn X κ τ
  let Nbr (S : Finset R.PA) : Finset R.PA :=
    cfilter P₂ fun κ ↦ ∃ κ' ∈ S, PartialAssignment.ConsistentOn X κ κ'
  have hFw_eq_NF : ∀ S ⊆ P₁, Fw S = Nbr (F S) := by
    intro S hS
    ext κ
    simp only [Fw, Nbr, F, mem_cfilter]
    constructor
    · rintro ⟨hκ, τ, hτS, hcons⟩
      obtain ⟨κ', hκ'P₂, hκ'τ, hκκ'⟩ :=
        (consistentOn_iff_exists_extendsPA (h1 τ (hS hτS)) κ).mp hcons
      exact ⟨hκ, κ', ⟨hκ'P₂, τ, hτS, hκ'τ⟩, hκκ'⟩
    · rintro ⟨hκ, κ', ⟨hκ'P₂, τ, hτS, hκ'τ⟩, hκκ'⟩
      exact ⟨hκ, τ, hτS,
        (consistentOn_iff_exists_extendsPA (h1 τ (hS hτS)) κ).mpr ⟨κ', hκ'P₂, hκ'τ, hκκ'⟩⟩
  suffices hmain : ∀ S : Finset R.PA, S ⊆ P₁ → ((Fw S).card : ℝ) ≤ γ * ((F S).card : ℝ) from
    hmain T hT
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp [Fw, F, cfilter_eq_filter]
  | @insert τ T₀ hτnot ih =>
    intro hsub
    have hτP₁ : τ ∈ P₁ := hsub (Finset.mem_insert_self τ T₀)
    have hT₀sub : T₀ ⊆ P₁ := fun σ hσ ↦ hsub (Finset.mem_insert_of_mem hσ)
    have hIH : ((Fw T₀).card : ℝ) ≤ γ * ((F T₀).card : ℝ) := ih hT₀sub
    have hF_ins : F (insert τ T₀) = F T₀ ∪ F {τ} := by
      ext κ
      simp only [F, Finset.mem_union, mem_cfilter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hκ, σ, rfl | hσ, hext⟩
        · exact Or.inr ⟨hκ, σ, rfl, hext⟩
        · exact Or.inl ⟨hκ, σ, hσ, hext⟩
      · rintro (⟨hκ, σ, hσ, hext⟩ | ⟨hκ, σ, rfl, hext⟩)
        · exact ⟨hκ, σ, Or.inr hσ, hext⟩
        · exact ⟨hκ, σ, Or.inl rfl, hext⟩
    have hFw_ins : Fw (insert τ T₀) = Fw T₀ ∪ Fw {τ} := by
      ext κ
      simp only [Fw, Finset.mem_union, mem_cfilter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hκ, σ, rfl | hσ, hc⟩
        · exact Or.inr ⟨hκ, σ, rfl, hc⟩
        · exact Or.inl ⟨hκ, σ, hσ, hc⟩
      · rintro (⟨hκ, σ, hσ, hc⟩ | ⟨hκ, σ, rfl, hc⟩)
        · exact ⟨hκ, σ, Or.inr hσ, hc⟩
        · exact ⟨hκ, σ, Or.inl rfl, hc⟩
    have h2τ : ((Fw {τ}).card : ℝ) = γ * ((F {τ}).card : ℝ) := by
      have hL : Fw {τ} = cfilter P₂ (fun κ ↦ PartialAssignment.ConsistentOn X κ τ) := by
        ext κ; simp [Fw]
      have hR : F {τ} = cfilter P₂ (fun κ ↦ PartialAssignment.ExtendsPA κ τ) := by
        ext κ; simp [F]
      rw [hL, hR]
      exact h2 τ hτP₁
    let V' : Finset R.PA := F T₀ ∩ F {τ}
    by_cases hV' : V' = ∅
    · have hdisj : Disjoint (F T₀) (F {τ}) := Finset.disjoint_iff_inter_eq_empty.mpr hV'
      have hunion_le : (Fw (insert τ T₀)).card ≤ (Fw T₀).card + (Fw {τ}).card := by
        rw [hFw_ins]
        exact Finset.card_union_le _ _
      have hF_eq : (F (insert τ T₀)).card = (F T₀).card + (F {τ}).card := by
        rw [hF_ins, Finset.card_union_of_disjoint hdisj]
      have h1' : ((Fw (insert τ T₀)).card : ℝ) ≤ ((Fw T₀).card : ℝ) + ((Fw {τ}).card : ℝ) := by
        exact_mod_cast hunion_le
      have hF' : ((F (insert τ T₀)).card : ℝ) = ((F T₀).card : ℝ) + ((F {τ}).card : ℝ) := by
        exact_mod_cast hF_eq
      nlinarith
    · have hV'ne : V'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV'
      have hV'subFτ : V' ⊆ F {τ} := Finset.inter_subset_right
      have hV'subFT₀ : V' ⊆ F T₀ := Finset.inter_subset_left
      have hFτ_ne : (F {τ}).Nonempty := hV'ne.mono hV'subFτ
      have hNbrV'_sub_Fwτ : Nbr V' ⊆ Fw {τ} := by
        rw [hFw_eq_NF {τ} (Finset.singleton_subset_iff.mpr hτP₁)]
        intro κ hκ
        simp only [Nbr, mem_cfilter] at hκ ⊢
        obtain ⟨hκP₂, κ', hκ'V', hc⟩ := hκ
        exact ⟨hκP₂, κ', hV'subFτ hκ'V', hc⟩
      have hNbrV'_sub_FwT₀ : Nbr V' ⊆ Fw T₀ := by
        rw [hFw_eq_NF T₀ hT₀sub]
        intro κ hκ
        simp only [Nbr, mem_cfilter] at hκ ⊢
        obtain ⟨hκP₂, κ', hκ'V', hc⟩ := hκ
        exact ⟨hκP₂, κ', hV'subFT₀ hκ'V', hc⟩
      have hsdiff_sub : Fw {τ} \ Fw T₀ ⊆ Fw {τ} \ Nbr V' :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl hNbrV'_sub_FwT₀
      have hFw_split : (Fw (insert τ T₀)).card = (Fw T₀).card + (Fw {τ} \ Fw T₀).card := by
        rw [hFw_ins, ← Finset.union_sdiff_self_eq_union,
          Finset.card_union_of_disjoint Finset.disjoint_sdiff]
      have hF_split : (F (insert τ T₀)).card + V'.card = (F T₀).card + (F {τ}).card := by
        rw [hF_ins]
        exact Finset.card_union_add_card_inter (F T₀) (F {τ})
      have hsdiff_card :
          ((Fw {τ} \ Nbr V').card : ℝ) = ((Fw {τ}).card : ℝ) - ((Nbr V').card : ℝ) := by
        have hnat : (Fw {τ} \ Nbr V').card = (Fw {τ}).card - (Nbr V').card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hNbrV'_sub_Fwτ]
        have hle : (Nbr V').card ≤ (Fw {τ}).card := Finset.card_le_card hNbrV'_sub_Fwτ
        rw [hnat]
        exact Nat.cast_sub hle
      have hA :
          ((Fw (insert τ T₀)).card : ℝ) ≤
            γ * ((F (insert τ T₀)).card : ℝ) + γ * (V'.card : ℝ) - ((Nbr V').card : ℝ) := by
        have h1' : ((Fw (insert τ T₀)).card : ℝ) =
            ((Fw T₀).card : ℝ) + ((Fw {τ} \ Fw T₀).card : ℝ) := by
          exact_mod_cast hFw_split
        have h2' : ((Fw {τ} \ Fw T₀).card : ℝ) ≤ ((Fw {τ} \ Nbr V').card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsdiff_sub)
        have h3' : ((F (insert τ T₀)).card : ℝ) + (V'.card : ℝ) =
            ((F T₀).card : ℝ) + ((F {τ}).card : ℝ) := by
          exact_mod_cast hF_split
        nlinarith
      obtain ⟨n, Vk, d₀, d₁, hdisj₀, hdisj, hd₁, hdeg₀, hdeg₁, hcov⟩ := h3 τ hτP₁
      let Adj : {κ // κ ∈ P₂} → {κ // κ ∈ P₂} → Prop :=
        fun κ₁ κ₂ ↦ PartialAssignment.ConsistentOn X κ₁.val κ₂.val
      let V₀s : Finset {κ // κ ∈ P₂} :=
        cfilter Finset.univ fun κ ↦ PartialAssignment.ExtendsPA κ.val τ
      let V's : Finset {κ // κ ∈ P₂} :=
        cfilter Finset.univ fun κ ↦ κ.val ∈ V'
      have hcard_V₀ : V₀s.card = (F {τ}).card := by
        refine Finset.card_bij (fun κ _ ↦ κ.val) (fun κ hκ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · simp only [V₀s, mem_cfilter, Finset.mem_univ, true_and] at hκ
          simp [F, κ.property, hκ]
        · intro κ hκ
          simp only [F, mem_cfilter, Finset.mem_singleton, exists_eq_left] at hκ
          exact ⟨⟨κ, hκ.1⟩, by simp [V₀s, hκ.2], rfl⟩
      have hcard_V' : V's.card = V'.card := by
        refine Finset.card_bij (fun κ _ ↦ κ.val) (fun κ hκ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · simpa [V's] using hκ
        · intro κ hκ
          have hκP₂ : κ ∈ P₂ := (mem_cfilter.mp (hV'subFτ hκ)).1
          exact ⟨⟨κ, hκP₂⟩, by simp [V's, hκ], rfl⟩
      have hV's_ne : V's.Nonempty := by
        rw [← Finset.card_pos, hcard_V']
        exact Finset.card_pos.mpr hV'ne
      have hV's_sub : V's ⊆ V₀s := by
        intro κ hκ
        simp only [V's, mem_cfilter, Finset.mem_univ, true_and] at hκ
        have hFτ := hV'subFτ hκ
        simp only [F, mem_cfilter, Finset.mem_singleton, exists_eq_left] at hFτ
        simp [V₀s, hFτ.2]
      have hcov_fin : relNeighbors Adj V₀s ⊆ V₀s ∪ Finset.univ.biUnion Vk := by
        intro w hw
        simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hcov w hw with hwV₀ | ⟨k, hwk⟩
        · exact Finset.mem_union_left _ hwV₀
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hwk⟩)
      have hgood :=
        good_graph_expansion Adj (fun _ _ h ↦ PartialAssignment.consistentOn_symm h)
          V₀s Vk hdisj₀ hdisj d₀ d₁ hd₁
          (fun k v hv ↦ by rw [← cfilter_eq_filter]; exact hdeg₀ k v hv)
          (fun k w hw ↦ by rw [← cfilter_eq_filter]; exact hdeg₁ k w hw)
          hcov_fin hV's_ne hV's_sub
      have hcard_NV₀ : (relNeighbors Adj V₀s).card = (Fw {τ}).card := by
        rw [hFw_eq_NF {τ} (Finset.singleton_subset_iff.mpr hτP₁)]
        refine Finset.card_bij (fun κ _ ↦ κ.val) (fun κ hκ ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
          obtain ⟨v, hv, hadj⟩ := hκ
          simp only [V₀s, mem_cfilter, Finset.mem_univ, true_and] at hv
          simp only [Nbr, F, mem_cfilter, Finset.mem_singleton, exists_eq_left]
          exact ⟨κ.property, v.val, ⟨v.property, hv⟩, PartialAssignment.consistentOn_symm hadj⟩
        · intro κ hκ
          simp only [Nbr, F, mem_cfilter, Finset.mem_singleton, exists_eq_left] at hκ
          obtain ⟨hκP₂, κ', ⟨hκ'P₂, hκ'τ⟩, hcons⟩ := hκ
          refine ⟨⟨κ, hκP₂⟩, ?_, rfl⟩
          simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨κ', hκ'P₂⟩, by simp [V₀s, hκ'τ], PartialAssignment.consistentOn_symm hcons⟩
      have hself_V₀ : ∀ v ∈ V₀s, Adj v v := by
        have hgt : (F {τ}).card < (Fw {τ}).card := by
          have hpos : (0 : ℝ) < ((F {τ}).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hFτ_ne)
          have hltR : ((F {τ}).card : ℝ) < ((Fw {τ}).card : ℝ) := by nlinarith
          exact_mod_cast hltR
        have hdiff_ne : (relNeighbors Adj V₀s \ V₀s).Nonempty := by
          rw [← Finset.card_pos]
          have hle : V₀s.card < (relNeighbors Adj V₀s).card := by
            rw [hcard_V₀, hcard_NV₀]; exact hgt
          have h1 := Finset.card_sdiff_add_card_inter (relNeighbors Adj V₀s) V₀s
          have h2 := Finset.card_le_card
            (Finset.inter_subset_right (s₁ := relNeighbors Adj V₀s) (s₂ := V₀s))
          omega
        obtain ⟨w, hw⟩ := hdiff_ne
        simp only [Finset.mem_sdiff] at hw
        have hwN : ∃ v ∈ V₀s, Adj v w := by
          simpa [relNeighbors] using hw.1
        rcases hcov w hwN with hwV₀ | ⟨k, hwk⟩
        · exact False.elim (hw.2 hwV₀)
        · have hd₀pos : 0 < d₀ k := by
            have hd₁k : 0 < (cfilter V₀s fun v ↦ Adj w v).card := by
              rw [hdeg₁ k w hwk]; exact hd₁ k
            obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hd₁k
            rw [mem_cfilter] at hv₀
            have hpos : 0 < (cfilter (Vk k) fun u ↦ Adj v₀ u).card :=
              Finset.card_pos.mpr ⟨w, mem_cfilter.mpr
                ⟨hwk, PartialAssignment.consistentOn_symm hv₀.2⟩⟩
            rw [hdeg₀ k v₀ hv₀.1] at hpos
            exact hpos
          intro v hv
          have hpos : 0 < (cfilter (Vk k) fun u ↦ Adj v u).card := by
            rw [hdeg₀ k v hv]; exact hd₀pos
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          obtain ⟨x, hxX, hxv, _⟩ := PartialAssignment.consistentOn_iff.mp (mem_cfilter.mp hu).2
          exact PartialAssignment.consistentOn_iff.mpr ⟨x, hxX, hxv, hxv⟩
      have hV₀_sub_NV₀ : V₀s ⊆ relNeighbors Adj V₀s := fun v hv ↦ by
        simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hv, hself_V₀ v hv⟩
      have hV'_sub_NV' : V's ⊆ relNeighbors Adj V's := fun v hv ↦ by
        simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hv, hself_V₀ v (hV's_sub hv)⟩
      have hcard_NV' : (relNeighbors Adj V's).card = (Nbr V').card := by
        refine Finset.card_bij (fun κ _ ↦ κ.val) (fun κ hκ ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hκ
          obtain ⟨v, hv, hadj⟩ := hκ
          simp only [V's, mem_cfilter, Finset.mem_univ, true_and] at hv
          simp only [Nbr, mem_cfilter]
          exact ⟨κ.property, v.val, hv, PartialAssignment.consistentOn_symm hadj⟩
        · intro κ hκ
          simp only [Nbr, mem_cfilter] at hκ
          obtain ⟨hκP₂, κ', hκ'V', hcons⟩ := hκ
          have hκ'P₂ : κ' ∈ P₂ := (mem_cfilter.mp (hV'subFτ hκ'V')).1
          refine ⟨⟨κ, hκP₂⟩, ?_, rfl⟩
          simp only [relNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨κ', hκ'P₂⟩, by simp [V's, hκ'V'], PartialAssignment.consistentOn_symm hcons⟩
      have hNV'_ge : (V's.card : ℝ) + ((relNeighbors Adj V's \ V₀s).card : ℝ) ≤
          ((relNeighbors Adj V's).card : ℝ) := by
        have hdisj_sub : Disjoint V's (relNeighbors Adj V's \ V₀s) :=
          Finset.disjoint_sdiff.mono_left hV's_sub
        have hunion_sub : V's ∪ (relNeighbors Adj V's \ V₀s) ⊆ relNeighbors Adj V's :=
          Finset.union_subset hV'_sub_NV' Finset.sdiff_subset
        have hnat : V's.card + (relNeighbors Adj V's \ V₀s).card ≤ (relNeighbors Adj V's).card := by
          rw [← Finset.card_union_of_disjoint hdisj_sub]
          exact Finset.card_le_card hunion_sub
        exact_mod_cast hnat
      have hNV₀_sdiff :
          ((relNeighbors Adj V₀s \ V₀s).card : ℝ) =
            ((relNeighbors Adj V₀s).card : ℝ) - (V₀s.card : ℝ) := by
        have hnat : (relNeighbors Adj V₀s \ V₀s).card =
            (relNeighbors Adj V₀s).card - V₀s.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hV₀_sub_NV₀]
        rw [hnat]
        exact Nat.cast_sub (Finset.card_le_card hV₀_sub_NV₀)
      have hV₀pos : (0 : ℝ) < (V₀s.card : ℝ) := by
        rw [hcard_V₀]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr hFτ_ne)
      have hV'pos : (0 : ℝ) < (V's.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hV's_ne)
      have hB : γ * (V'.card : ℝ) ≤ ((Nbr V').card : ℝ) := by
        have hexp :
            (V's.card : ℝ) * (((relNeighbors Adj V₀s \ V₀s).card : ℝ) / (V₀s.card : ℝ)) ≤
              ((relNeighbors Adj V's \ V₀s).card : ℝ) := by
          have := (le_div_iff₀ hV'pos).mp hgood
          linarith
        have hratio :
            (V's.card : ℝ) +
              (V's.card : ℝ) * (((relNeighbors Adj V₀s \ V₀s).card : ℝ) / (V₀s.card : ℝ)) =
            γ * (V's.card : ℝ) := by
          rw [hNV₀_sdiff, hcard_NV₀, hcard_V₀, h2τ]
          have hFτ_ne0 : ((F {τ}).card : ℝ) ≠ 0 := by
            rw [← hcard_V₀]
            exact hV₀pos.ne'
          field_simp [hFτ_ne0]
          ring
        rw [← hcard_V', ← hcard_NV']
        linarith
      linarith

/-! ### Geometric Series Helper for Appendices A–C -/

/-- If `a : ℕ → ℝ` is nonnegative and satisfies `a (l + 1) ≤ q * a l` for all `l < r` with
`0 ≤ q < 1`, then `∑ l ∈ range (r + 1), a l ≤ a 0 / (1 - q)`. -/
theorem geom_ratio_sum_le {a : ℕ → ℝ} {q : ℝ} {r : ℕ}
    (ha0 : 0 ≤ a 0) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ l < r, a (l + 1) ≤ q * a l) :
    ∑ l ∈ Finset.range (r + 1), a l ≤ a 0 / (1 - q) := by
  have hpow : ∀ l ≤ r, a l ≤ q ^ l * a 0 := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      calc
        a (l + 1) ≤ q * a l := hstep l (Nat.lt_of_succ_le hl)
        _ ≤ q * (q ^ l * a 0) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hl)) hq0
        _ = q ^ (l + 1) * a 0 := by rw [pow_succ']; ring
  have hsum_le :
      ∑ l ∈ Finset.range (r + 1), a l ≤ (∑ l ∈ Finset.range (r + 1), q ^ l) * a 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l hl ↦ hpow l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
  have hgeom : ∑ l ∈ Finset.range (r + 1), q ^ l ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne]
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hneg : (q ^ (r + 1) - 1) / (q - 1) = (1 - q ^ (r + 1)) / (1 - q) := by
      have hqsub : q - 1 = -(1 - q) := by ring
      rw [hqsub, div_neg]
      ring
    rw [hneg]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (r + 1)]) h1q.le
  calc
    ∑ l ∈ Finset.range (r + 1), a l ≤ (∑ l ∈ Finset.range (r + 1), q ^ l) * a 0 := hsum_le
    _ ≤ (1 / (1 - q)) * a 0 := mul_le_mul_of_nonneg_right hgeom ha0
    _ = a 0 / (1 - q) := by ring

end CslibFrontier.Computability.Complexity.BlackBoxTFNP
