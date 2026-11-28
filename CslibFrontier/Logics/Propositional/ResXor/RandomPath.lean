module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import CslibFrontier.Logics.Propositional.ResXor.RandomWalk

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Implication Probability Bounds along Random Paths in Parity Decision DAGs

Probabilistic upper bounds on semantic implication along the random walk on a parity decision DAG:

- Consistency predicate (`ConsistentWith`) and monotonicity of inconsistency along walk transitions.
- One-step inconsistency lower bound at active non-constant queries
  (`branch_step_inconsistent_prob`).
- Potential-function induction (`prob_implies_le_pow`) yielding a distribution `D` over valid
  long paths with `Pr[Ψ_p ⊨ Φ] ≤ exp(-rank Φ / (2^(ℓ + 1) * ℓ))` (`exists_path_distribution`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL
open scoped ENNReal

local instance instFactPrimeTwoRP2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section RandomPathSec

variable {m ℓ : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g) (hg : IsOneStifling g)
  {φ : CNF (Fin m)} {w : ℕ} {H : Set (Fin m → Option Bool)} (hH : IsGoodSet φ w H)
  {G : ParityDAG (Fin m × Fin ℓ)} (hG : G.Refutes (liftCNF gc φ))

/-! ### : Estimating the probability of semantic implication -/

/-- Whether a linear system `Φ` is consistent with `ρ.toLinSys` (i.e. `ρ ∧ Φ` is satisfiable). -/
def ConsistentWith (ρ : AffineRestriction (Fin m × Fin ℓ)) (Φ : LinSys (Fin m × Fin ℓ)) : Prop :=
  (ρ.toLinSys ++ Φ).Satisfiable

/-- Monotonicity of inconsistency: once `ρ` is inconsistent with `Φ`, every subsequent state
in `walkStep` remains inconsistent with `Φ`. -/
private theorem walkStep_inconsistent_preserved (Φ : LinSys (Fin m × Fin ℓ)) :
    ∀ (fuel : ℕ) (s : WalkState g H w G),
      ¬ ConsistentWith s.ρ Φ →
      ∀ s' ∈ (walkStep gc hg hH hG fuel s).support, ¬ ConsistentWith s'.ρ Φ := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hinc s' hs'
    rw [walkStep_zero, PMF.mem_support_pure_iff] at hs'
    exact hs' ▸ hinc
  | succ fuel ih =>
    intro s hinc s' hs'
    by_cases hlen : s.path.length < w / 2
    · by_cases hbsize : bsize s.ρ < w / 2
      · by_cases hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 = 0
        · rw [walkStep_succ_const gc hg hH hG fuel s hlen hbsize hconst] at hs'
          exact ih _ (by simpa [WalkState.extendConst_ρ] using hinc) s' hs'
        · rw [walkStep_succ_nonconst gc hg hH hG fuel s hlen hbsize hconst,
            PMF.mem_support_bind_iff] at hs'
          obtain ⟨s₁, hs₁, hs'⟩ := hs'
          rw [PMF.mem_support_bind_iff] at hs₁
          obtain ⟨c, _, hc⟩ := hs₁
          let ch := exists_branch_choices hg hH s hbsize hconst
          cases c
          · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff,
              PMF.mem_support_pure_iff] at hc
            obtain ⟨b, _, rfl⟩ := hc
            refine ih _ (fun ⟨y, hy⟩ => hinc ⟨y, ?_⟩) s' hs'
            rw [LinSys.satisfies_append_iff] at hy ⊢
            exact ⟨s.branchBUpdate_ρ_implies gc hg hH hG hlen hbsize ch.choose
              ch.choose_spec.choose ch.choose_spec.choose_spec.choose_spec.choose_spec.1
              ch.choose_spec.choose_spec.choose
              ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
              ch.choose_spec.choose_spec.choose_spec.choose
              ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2 b y hy.1, hy.2⟩
          · simp only [↓reduceIte, PMF.mem_support_bind_iff] at hc
            obtain ⟨β, hβmem, hβs⟩ := hc
            rw [mem_support_uniformFinsetPMF_iff] at hβmem
            have hβ : g β = ch.choose_spec.choose_spec.choose := mem_gadgetPreimage_iff.1 hβmem
            simp only [hβ, ↓reduceDIte, PMF.mem_support_pure_iff] at hβs
            subst hβs
            refine ih _ (fun ⟨y, hy⟩ => hinc ⟨y, ?_⟩) s' hs'
            rw [LinSys.satisfies_append_iff] at hy ⊢
            exact ⟨s.branchAUpdate_ρ_implies hg hbsize ch.choose
              ch.choose_spec.choose_spec.choose_spec.choose_spec.2.1
              ch.choose_spec.choose_spec.choose
              ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 β hβ y hy.1, hy.2⟩
      · rw [walkStep_succ_of_not_hbsize gc hg hH hG fuel s hlen hbsize,
          PMF.mem_support_pure_iff] at hs'
        exact hs' ▸ hinc
    · rw [walkStep_succ_of_not_hlen gc hg hH hG fuel s hlen, PMF.mem_support_pure_iff] at hs'
      exact hs' ▸ hinc

/-- Helper: adding at most `d` vectors to `V` increases `finrank (V ⊓ U)` by at most `d`. -/
private theorem finrank_sup_span_inf_le {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] {V U : Submodule (ZMod 2) E}
    (T : Finset E) :
    Module.finrank (ZMod 2) ↥((V ⊔ Submodule.span (ZMod 2) (T : Set E)) ⊓ U) ≤
      Module.finrank (ZMod 2) ↥(V ⊓ U) + T.card := by
  classical
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (V ⊔ Submodule.span (ZMod 2) (T : Set E)) U
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq V U
  have h3 : Module.finrank (ZMod 2) ↥(V ⊔ U) ≤
      Module.finrank (ZMod 2) ↥((V ⊔ Submodule.span (ZMod 2) (T : Set E)) ⊔ U) :=
    Submodule.finrank_mono (sup_le_sup_right le_sup_left U)
  have h4 : ∀ (S : Finset E),
      Module.finrank (ZMod 2) ↥(V ⊔ Submodule.span (ZMod 2) (S : Set E)) ≤
        Module.finrank (ZMod 2) V + S.card := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      have hle : V ⊔ Submodule.span (ZMod 2) ((∅ : Finset E) : Set E) ≤ V :=
        sup_le le_rfl (by simp)
      exact (Submodule.finrank_mono hle).trans (Nat.le_add_right _ _)
    | insert x s hx ih =>
      rw [Finset.coe_insert, Submodule.span_insert, sup_left_comm, Finset.card_insert_of_notMem hx]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) {x}) (V ⊔ Submodule.span (ZMod 2) (s : Set E))
      have hsing : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) ({x} : Set E)) ≤ 1 := by
        by_cases hx0 : x = 0
        · subst hx0
          rw [Submodule.span_zero_singleton, finrank_bot]
          exact Nat.zero_le 1
        · rw [finrank_span_singleton hx0]
      omega
  have h4T := h4 T
  omega

private theorem card_branchAForms_le (i : Fin m) : (branchAForms (ℓ := ℓ) i).card ≤ ℓ := by
  have hsub : branchAForms (ℓ := ℓ) i ⊆
      Finset.univ.image fun k : Fin ℓ => Pi.single (i, k) (1 : ZMod 2) := fun f hf => by
    obtain ⟨k, rfl⟩ := (mem_branchAForms_iff i f).1 hf
    exact Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

private theorem card_branchBForms_le (i : Fin m) (j : Fin ℓ) (f : LinForm (Fin m × Fin ℓ)) :
    (branchBForms i j f).card ≤ ℓ := by
  rw [branchBForms_eq_insert]
  refine (Finset.card_insert_le _ _).trans ?_
  refine (Nat.add_le_add_right Finset.card_image_le 1).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  exact (Nat.sub_add_cancel (Fin.pos j)).le

/-- Helper: every element of `span (branchAForms i)` is a block-`i` sum `∑ k, c k • e_{i, k}`. -/
private theorem mem_span_branchAForms_iff (i : Fin m) (h : LinForm (Fin m × Fin ℓ)) :
    h ∈ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _) ↔
      ∀ p : Fin m × Fin ℓ, p.1 ≠ i → h p = 0 := by
  constructor
  · intro hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := (mem_branchAForms_iff i x).1 hx
      intro p hp
      have hne : p ≠ (i, k) := fun heq => hp (congrArg Prod.fst heq)
      simp [hne]
    | zero => intro _ _; rfl
    | add x y _ _ ihx ihy => intro p hp; simp [ihx p hp, ihy p hp]
    | smul c x _ ihx => intro p hp; simp [ihx p hp]
  · intro hsupp
    have heq : h = ∑ k : Fin ℓ, h (i, k) • Pi.single (i, k) (1 : ZMod 2) := by
      ext ⟨u, k'⟩
      by_cases hu : u = i
      · subst hu
        simp [Pi.single_apply]
      · simp [hsupp (u, k') hu, hu]
    rw [heq]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact (mem_branchAForms_iff i _).2 ⟨k, rfl⟩

/-- at a non-constant step of `walkStep` where
`s.ρ` is consistent with `Φ`, if adding either `branchAForms i` or `branchBForms i j f` strictly
increases `dim (V_ρ ∩ U)`, then the one-step distribution makes `ρ'` inconsistent with `Φ` with
probability at least `2^(-(ℓ + 1))`. -/
theorem branch_step_inconsistent_prob (s : WalkState g H w G) (hlen : s.path.length < w / 2)
    (hbsize : bsize s.ρ < w / 2)
    (hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 ≠ 0)
    (Φ : LinSys (Fin m × Fin ℓ)) :
    let ch := exists_branch_choices hg hH s hbsize hconst
    let i := ch.choose
    let j := ch.choose_spec.choose
    let α := ch.choose_spec.choose_spec.choose
    let z := ch.choose_spec.choose_spec.choose_spec.choose
    let hspec := ch.choose_spec.choose_spec.choose_spec.choose_spec
    let f := G.query (G.endpoint G.src s.path)
    let V := s.ρ.toLinSys.spanForms
    let U := Φ.spanForms
    let hpre_ne : (gadgetPreimage g α).Nonempty :=
      hg.isOneSubspaceResilient.preimage_nonempty hg.1 α
    let stepDist : PMF (WalkState g H w G) :=
      (uniformFintypePMF Bool).bind fun c =>
        if c then
          (uniformFinsetPMF (gadgetPreimage g α) hpre_ne).bind fun β =>
            if hβ : g β = α then
              PMF.pure (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
            else PMF.pure s
        else
          (uniformFintypePMF (ZMod 2)).bind fun b =>
            PMF.pure
              (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z hspec.2.2.2 b)
    (Module.finrank (ZMod 2) ↥(V ⊓ U) <
        Module.finrank (ZMod 2)
          ↥((V ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _)) ⊓ U) ∨
      Module.finrank (ZMod 2) ↥(V ⊓ U) <
        Module.finrank (ZMod 2)
          ↥((V ⊔ Submodule.span (ZMod 2) (branchBForms i j f : Set _)) ⊓ U)) →
    ((2 ^ (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ ≤ pmfProb stepDist {s' | ¬ ConsistentWith s'.ρ Φ} := by
  intro ch i j α z hspec f V U hpre_ne stepDist hinc
 -- Evaluate `pmfProb stepDist` explicitly as `(1/2) * (Pr_A + Pr_B)`.
  have hprob_eq : pmfProb stepDist {s' | ¬ ConsistentWith s'.ρ Φ} =
      (2 : ℝ≥0∞)⁻¹ * (
        ((gadgetPreimage g α).card : ℝ≥0∞)⁻¹ *
          ∑ β ∈ gadgetPreimage g α,
            Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
              (if hβ : g β = α then s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ
               else s) +
        (2 : ℝ≥0∞)⁻¹ *
          ∑ b : ZMod 2,
            Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
              (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z hspec.2.2.2 b))
                := by
    simp only [pmfProb_eq_expect, stepDist, pmfExpect_bind, pmfExpect_uniformOfFintype,
      Fintype.card_bool, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      pmfExpect_uniformOfFinset, ZMod.card, Nat.cast_ofNat]
    congr 1
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs <;> simp [pmfExpect_pure]
    · congr 1
      refine Finset.sum_congr rfl fun b _ => by simp [pmfExpect_pure]
  rw [hprob_eq]
  by_cases hcase1 : Module.finrank (ZMod 2) ↥(V ⊓ U) <
      Module.finrank (ZMod 2)
        ↥((V ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _)) ⊓ U)
  · -- Case 1: there exist `v ∈ V` and `h ∈ span (branchAForms i)` with `v + h ∈ U \ V`.
    have hnotle :
        ¬ ((V ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _)) ⊓ U ≤ V ⊓ U) :=
      fun hle => absurd (Submodule.finrank_mono hle) (not_le_of_gt hcase1)
    obtain ⟨u, ⟨huSup, huU⟩, huNot⟩ := IsConcreteLE.not_le_iff_exists.1 hnotle
    have huNotV : u ∉ V := fun huV => huNot ⟨huV, huU⟩
    obtain ⟨v, hvV, h, hhA, hvh⟩ := Submodule.mem_sup.1 huSup
    have hh_ne0 : h ≠ 0 := by
      rintro rfl
      rw [add_zero] at hvh
      exact huNotV (hvh ▸ hvV)
    obtain ⟨γ, hγ⟩ := LinSys.exists_val_of_mem_spanForms huU
    obtain ⟨δ, hδ⟩ := LinSys.exists_val_of_mem_spanForms hvV
 -- Define the nonzero linear form `h_block : LinForm (Fin ℓ)` on block `i`.
    let hBlock : LinForm (Fin ℓ) := fun k => h (i, k)
    have hhBlock_ne0 : hBlock ≠ 0 := by
      intro h0
      apply hh_ne0
      ext ⟨u', k⟩
      by_cases hu' : u' = i
      · subst hu'; exact congrFun h0 k
      · exact (mem_span_branchAForms_iff i h).1 hhA (u', k) hu'
 -- For every `β ∈ g⁻¹(α)` with `evalForm hBlock β ≠ γ + δ`, Branch A is inconsistent with `Φ`.
    have hbad_β : ∀ β ∈ gadgetPreimage g α,
        evalForm hBlock (fun k => boolToF2 (β k)) ≠ γ + δ →
        ¬ ConsistentWith
          (if hβ : g β = α then s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ else s).ρ
          Φ := by
      intro β hβmem hne ⟨y, hy⟩
      have hβ : g β = α := mem_gadgetPreimage_iff.1 hβmem
      simp only [hβ, ↓reduceDIte] at hy
      rw [LinSys.satisfies_append_iff] at hy
      have hy_ρ : s.ρ.toLinSys.Satisfies y :=
        s.branchAUpdate_ρ_implies hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ y hy.1
      have hy_block : ∀ k : Fin ℓ, y (i, k) = boolToF2 (β k) := fun k => by
        have hyeq := (AffineRestriction.satisfies_toLinSys_iff _ y).1 hy.1
        have hass := s.branchAUpdate_ρ_assign hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ k
        conv_lhs => rw [hyeq]
        rw [AffineRestriction.extend_of_some _ y hass]
        simp [evalAff_eq]
      have hheval : evalForm h y = evalForm hBlock (fun k => boolToF2 (β k)) := by
        simp only [evalForm_eq_sum, Fintype.sum_prod_type]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest0 : ∑ u' ∈ Finset.univ.erase i, ∑ k : Fin ℓ, h (u', k) * y (u', k) = 0 :=
          Finset.sum_eq_zero fun u' hu' => Finset.sum_eq_zero fun k _ => by
            simp [(mem_span_branchAForms_iff i h).1 hhA (u', k) (Finset.mem_erase.1 hu').1]
        rw [hrest0, add_zero]
        refine Finset.sum_congr rfl fun k _ => by rw [hy_block k]
      have hu_eq : evalForm u y = γ := hγ y hy.2
      have hv_eq : evalForm v y = δ := hδ y hy_ρ
      rw [← hvh, evalForm_add, hv_eq, hheval] at hu_eq
      have hdd : δ + δ = 0 := by rcases zmod2_eq_zero_or_one δ with rfl | rfl <;> decide
      have h1 := congrArg (· + δ) hu_eq
      rw [add_right_comm, hdd, zero_add] at h1
      exact hne h1
    set goodSet := (gadgetPreimage g α).filter fun β =>
      evalForm hBlock (fun k => boolToF2 (β k)) ≠ γ + δ
    have hsum_ge : (goodSet.card : ℝ≥0∞) ≤
        ∑ β ∈ gadgetPreimage g α,
          Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
            (if hβ : g β = α then s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ
             else s) := by
      calc
        (goodSet.card : ℝ≥0∞) = ∑ _β ∈ goodSet, (1 : ℝ≥0∞) := by simp
        _ ≤ ∑ β ∈ goodSet,
            Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
              (if hβ : g β = α then s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ
               else s) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          have hmem := Finset.mem_filter.1 hβ
          rw [Set.indicator_of_mem (hbad_β β hmem.1 hmem.2)]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hfrac : ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ ≤
        ((gadgetPreimage g α).card : ℝ≥0∞)⁻¹ * (goodSet.card : ℝ≥0∞) := by
      have hcard_le : (gadgetPreimage g α).card ≤ 2 ^ ℓ := by
        have hc : (gadgetPreimage g α).card ≤ Fintype.card (Fin ℓ → Bool) := Finset.card_le_univ _
        simpa using hc
      have hgood_pos : 1 ≤ goodSet.card := by
        obtain ⟨x₀, hx₀g, hx₀f⟩ := hg.isOneSubspaceResilient hBlock hhBlock_ne0 (γ + δ) α
        exact Finset.card_pos.2 ⟨x₀, Finset.mem_filter.2 ⟨mem_gadgetPreimage_iff.2 hx₀g, hx₀f⟩⟩
      calc
        ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ ≤ ((gadgetPreimage g α).card : ℝ≥0∞)⁻¹ :=
          ENNReal.inv_le_inv.2 (Nat.cast_le.2 hcard_le)
        _ = ((gadgetPreimage g α).card : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
        _ ≤ ((gadgetPreimage g α).card : ℝ≥0∞)⁻¹ * (goodSet.card : ℝ≥0∞) :=
          mul_le_mul' le_rfl (by exact_mod_cast hgood_pos)
    calc
      ((2 ^ (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * ((2 ^ ℓ : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by simp))
          (Or.inl (by simp))]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (((gadgetPreimage g α).card : ℝ≥0∞)⁻¹ * (goodSet.card : ℝ≥0∞)) :=
        mul_le_mul' le_rfl hfrac
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (((gadgetPreimage g α).card : ℝ≥0∞)⁻¹ *
            ∑ β ∈ gadgetPreimage g α,
              Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
                (if hβ : g β = α then s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ
                 else s)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hsum_ge)
      _ ≤ _ := mul_le_mul' le_rfl le_self_add
  · -- Case 2: Case 1 fails, so adding `branchBForms i j f` increases the intersection with `U`.
    have hcase2 := hinc.resolve_left hcase1
    have hnotle : ¬ ((V ⊔ Submodule.span (ZMod 2) (branchBForms i j f : Set _)) ⊓ U ≤ V ⊓ U) :=
      fun hle => absurd (Submodule.finrank_mono hle) (not_le_of_gt hcase2)
    obtain ⟨u, ⟨huSup, huU⟩, huNot⟩ := IsConcreteLE.not_le_iff_exists.1 hnotle
 -- Decompose `u = v + c_f • f + h` with `v ∈ V`, `h ∈ span {e_{i, k} | k ≠ j}`.
    let Eset : Set (LinForm (Fin m × Fin ℓ)) :=
      (fun k : Fin ℓ => (Pi.single (i, k) (1 : ZMod 2) : LinForm (Fin m × Fin ℓ))) ''
        ((Finset.univ.erase j : Finset (Fin ℓ)) : Set (Fin ℓ))
    have hB_span : Submodule.span (ZMod 2) (branchBForms i j f : Set _) =
        Submodule.span (ZMod 2) {f} ⊔ Submodule.span (ZMod 2) Eset := by
      rw [branchBForms_eq_insert, Finset.coe_insert, Submodule.span_insert, Finset.coe_image]
    rw [hB_span, ← sup_assoc] at huSup
    obtain ⟨w₁, hw₁, h, hhE, hwh⟩ := Submodule.mem_sup.1 huSup
    obtain ⟨v, hvV, cf_f, hcf_f, hvcf⟩ := Submodule.mem_sup.1 hw₁
    obtain ⟨c_f, rfl⟩ := Submodule.mem_span_singleton.1 hcf_f
 -- `c_f` MUST be `1`; otherwise `u ∈ (V ⊔ span (branchAForms i)) ⊓ U`, triggering Case 1!
    have hcf1 : c_f = 1 := by
      rcases zmod2_eq_zero_or_one c_f with rfl | rfl
      · exfalso
        have hhA : h ∈ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _) := by
          refine Submodule.span_mono ?_ hhE
          intro x hx
          simp only [Eset, Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
            and_true] at hx
          obtain ⟨k, _, rfl⟩ := hx
          exact (mem_branchAForms_iff i _).2 ⟨k, rfl⟩
        have huA : u ∈ (V ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _)) ⊓ U := by
          refine ⟨?_, huU⟩
          rw [← hwh, ← hvcf, zero_smul, add_zero]
          exact Submodule.add_mem_sup hvV hhA
        have hlt : Module.finrank (ZMod 2) ↥(V ⊓ U) <
            Module.finrank (ZMod 2)
              ↥((V ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _)) ⊓ U) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
            (inf_le_inf_right U le_sup_left) fun heq => huNot (heq ▸ huA))
        exact hcase1 hlt
      · rfl
    subst hcf1
    rw [one_smul] at hvcf
 -- On `k ≠ j`, `h` evaluates to a deterministic constant `η` under `z`, and `h (i, j) = 0`.
    have hh_supp_all : ∀ h' ∈ Submodule.span (ZMod 2) Eset,
        ∀ p : Fin m × Fin ℓ, (p.1 ≠ i ∨ p.2 = j) → h' p = 0 := fun h' hh' => by
      induction hh' using Submodule.span_induction with
      | mem x hx =>
        simp only [Eset, Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ,
          and_true] at hx
        obtain ⟨k, hkj, rfl⟩ := hx
        intro p hp
        have hne : p ≠ (i, k) := fun heq => by
          rcases hp with h1 | h2
          · exact h1 (congrArg Prod.fst heq)
          · exact hkj (h2 ▸ (congrArg Prod.snd heq).symm)
        simp [hne]
      | zero => intro _ _; rfl
      | add x y _ _ ihx ihy => intro p hp; simp [ihx p hp, ihy p hp]
      | smul c x _ ihx => intro p hp; simp [ihx p hp]
    have hh_supp : ∀ p : Fin m × Fin ℓ, (p.1 ≠ i ∨ p.2 = j) → h p = 0 := hh_supp_all h hhE
    obtain ⟨γ, hγ⟩ := LinSys.exists_val_of_mem_spanForms huU
    obtain ⟨δ, hδ⟩ := LinSys.exists_val_of_mem_spanForms hvV
    let η : ZMod 2 := ∑ k ∈ Finset.univ.erase j, h (i, k) * boolToF2 (z k)
 -- For `b₀ := γ + δ + η + 1`, Branch B forces `f = b₀`, hence `u = δ + b₀ + η = γ + 1 ≠ γ`.
    let b₀ : ZMod 2 := γ + δ + η + 1
    have hbad_b₀ : ¬ ConsistentWith
        (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
          hspec.2.2.2 b₀).ρ Φ := by
      rintro ⟨y, hy⟩
      rw [LinSys.satisfies_append_iff] at hy
      have hy_ρ : s.ρ.toLinSys.Satisfies y :=
        s.branchBUpdate_ρ_implies gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
          hspec.2.2.2 b₀ y hy.1
 -- `y` satisfies `f = b₀` (the last edge of `pathSys`).
      have hy_f : evalForm f y = b₀ := by
        have hpath := (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
          hspec.2.2.2 b₀).himp y hy.1
        rw [s.branchBUpdate_path, G.pathSys_append, LinSys.satisfies_append_iff] at hpath
        have hlast := hpath.2
        simp only [ParityDAG.pathSys_cons, ParityDAG.pathSys_nil, LinSys.satisfies_cons_iff,
          LinEq.satisfies_iff] at hlast
        exact hlast.1
 -- `y` satisfies `h = η` because `ρ'` fixes all `(i, k)` (`k ≠ j`) to `z k`.
      have hy_h : evalForm h y = η := by
        have hy_ik : ∀ k ∈ Finset.univ.erase j, y (i, k) = boolToF2 (z k) := fun k hk => by
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hyeq := (AffineRestriction.satisfies_toLinSys_iff _ y).1 hy.1
          have hass := s.branchBUpdate_ρ_assign_ne gc hg hH hG hlen hbsize i j hspec.1 hspec.2.1
            α hspec.2.2.1 z hspec.2.2.2 b₀ hkj
          conv_lhs => rw [hyeq]
          rw [AffineRestriction.extend_of_some _ y hass]
          simp [evalAff_eq]
        simp only [evalForm_eq_sum, Fintype.sum_prod_type]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hrest0 : ∑ u' ∈ Finset.univ.erase i, ∑ k : Fin ℓ, h (u', k) * y (u', k) = 0 :=
          Finset.sum_eq_zero fun u' hu' => Finset.sum_eq_zero fun k _ => by
            simp [hh_supp (u', k) (Or.inl (Finset.mem_erase.1 hu').1)]
        rw [hrest0, add_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          hh_supp (i, j) (Or.inr rfl), zero_mul, zero_add]
        refine Finset.sum_congr rfl fun k hk => by rw [hy_ik k hk]
      have hu_eq : evalForm u y = γ := hγ y hy.2
      have hv_eq : evalForm v y = δ := hδ y hy_ρ
      rw [← hwh, ← hvcf, evalForm_add, evalForm_add, hv_eq, hy_f, hy_h] at hu_eq
      have hcontra : γ + 1 = γ := by
        calc
          γ + 1 = δ + (γ + δ + η + 1) + η := by
            have : δ + (γ + δ + η + 1) + η = (δ + δ) + (η + η) + (γ + 1) := by ring
            simp [this]
          _ = γ := hu_eq
      have h10 : (1 : ZMod 2) = 0 := by
        have hgg : γ + γ = 0 := by rcases zmod2_eq_zero_or_one γ with rfl | rfl <;> decide
        have h1 := congrArg (· + γ) hcontra
        rw [add_right_comm, hgg, zero_add] at h1
        exact h1
      exact absurd h10 (by decide)
 -- Therefore the Branch-B sum is at least `1`, giving total prob `≥ (1/2) * (1/2) = 1/4 ≥
 -- 2^{-(ℓ+1)}`.
    have hsumB : (1 : ℝ≥0∞) ≤ ∑ b : ZMod 2,
        Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
          (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z hspec.2.2.2 b) := by
      calc
        (1 : ℝ≥0∞) = Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
            (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z hspec.2.2.2 b₀)
              := by
          rw [Set.indicator_of_mem hbad_b₀]
        _ ≤ _ := Finset.single_le_sum
            (f := fun b : ZMod 2 =>
              Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => (1 : ℝ≥0∞))
                (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z hspec.2.2.2 b))
            (fun _ _ => bot_le) (Finset.mem_univ b₀)
    have hpow_le : (4 : ℕ) ≤ 2 ^ (ℓ + 1) := by
      have h1 := hg.1
      have : 2 ≤ ℓ + 1 := by omega
      calc (4 : ℕ) = 2 ^ 2 := by decide
        _ ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by decide) this
    calc
      ((2 ^ (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ ≤ ((4 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.2 (Nat.cast_le.2 hpow_le)
      _ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        rw [show (4 : ℕ) = 2 * 2 by decide, Nat.cast_mul, Nat.cast_ofNat,
          ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * ∑ b : ZMod 2,
            Set.indicator {s' : WalkState g H w G | ¬ ConsistentWith s'.ρ Φ} (fun _ => 1)
              (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z hspec.2.2.2 b))
                := by
        refine mul_le_mul' le_rfl ?_
        simpa using mul_le_mul' (le_refl (2 : ℝ≥0∞)⁻¹) hsumB
      _ ≤ _ := mul_le_mul' le_rfl le_add_self

/-- starting from any `WalkState` `s`,
`Pr[s_final.ρ ⊨ Φ] ≤ (1 - 2^(-(ℓ+1))) ^ ((rank Φ - dim (V_ρ ∩ U)) / ℓ)`. -/
theorem prob_implies_le_pow_aux (Φ : LinSys (Fin m × Fin ℓ)) :
    ∀ (fuel : ℕ) (s : WalkState g H w G),
      pmfProb (walkStep gc hg hH hG fuel s) {s' | s'.ρ.toLinSys.Implies Φ} ≤
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))) ^
          (((Φ.rank - Module.finrank (ZMod 2) ↥(s.ρ.toLinSys.spanForms ⊓ Φ.spanForms) : ℕ) : ℝ) /
            (ℓ : ℝ))) := by
  set p : ℝ := 1 - (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))
  have hp_pos : 0 < p := by
    have h1 : (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      have h2 : (1 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero ℓ)
      exact inv_lt_one_of_one_lt₀ h2
    linarith
  have hp_le1 : p ≤ 1 := by
    have h1 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) := by positivity
    linarith
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hg.1
  let θ : ℝ := p ^ ((ℓ : ℝ)⁻¹)
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hp_pos _
  have hθ_le1 : θ ≤ 1 := Real.rpow_le_one hp_pos.le hp_le1 (inv_nonneg.2 hℓpos.le)
  have hθ_pow : ∀ d : ℕ, p ^ ((d : ℝ) / (ℓ : ℝ)) = θ ^ d := fun d => by
    rw [div_eq_mul_inv, mul_comm, Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  have hθ_ell : θ ^ ℓ = p := by
    rw [← hθ_pow ℓ, div_self hℓpos.ne', Real.rpow_one]
  intro fuel
  induction fuel with
  | zero =>
    intro s
    rw [walkStep_zero, pmfProb_pure]
    by_cases himp : s.ρ.toLinSys.Implies Φ
    · rw [Set.indicator_of_mem himp]
      have hle : Φ.spanForms ≤ s.ρ.toLinSys.spanForms :=
        LinSys.spanForms_le_of_implies (AffineRestriction.satisfiable_toLinSys s.ρ) himp
      have hinf : s.ρ.toLinSys.spanForms ⊓ Φ.spanForms = Φ.spanForms := inf_eq_right.2 hle
      have h0 : Φ.rank - Module.finrank (ZMod 2) ↥(s.ρ.toLinSys.spanForms ⊓ Φ.spanForms) = 0 := by
        rw [hinf, LinSys.rank_eq_finrank]; exact Nat.sub_self _
      simp [h0]
    · rw [Set.indicator_of_notMem himp]
      exact bot_le
  | succ fuel ih =>
    intro s
 -- If `s.ρ` is already inconsistent with `Φ`, no future state can imply `Φ`.
    by_cases hcons : ConsistentWith s.ρ Φ
    swap
    · have h0 : pmfProb (walkStep gc hg hH hG (fuel + 1) s) {s' | s'.ρ.toLinSys.Implies Φ} = 0 :=
        pmfProb_eq_zero_of_support_disjoint _ fun s' hs' himp => by
          obtain ⟨y, hy⟩ := AffineRestriction.satisfiable_toLinSys s'.ρ
          exact walkStep_inconsistent_preserved gc hg hH hG Φ (fuel + 1) s hcons s' hs'
            ⟨y, LinSys.satisfies_append_iff.2 ⟨hy, himp y hy⟩⟩
      rw [h0]
      exact bot_le
    by_cases hlen : s.path.length < w / 2
    · by_cases hbsize : bsize s.ρ < w / 2
      · by_cases hconst : (s.ρ.applyForm (G.query (G.endpoint G.src s.path))).1 = 0
        · rw [walkStep_succ_const gc hg hH hG fuel s hlen hbsize hconst]
          have hρeq : (s.extendConst gc hg hH hG hlen hconst).ρ = s.ρ :=
            WalkState.extendConst_ρ s gc hg hH hG hlen hconst
          have hih := ih (s.extendConst gc hg hH hG hlen hconst)
          have hfin : Module.finrank (ZMod 2)
              ↥((s.extendConst gc hg hH hG hlen hconst).ρ.toLinSys.spanForms ⊓ Φ.spanForms) =
              Module.finrank (ZMod 2) ↥(s.ρ.toLinSys.spanForms ⊓ Φ.spanForms) := by
            rw [hρeq]
          rwa [hfin] at hih
        · -- Non-constant coin-flip step.
          set ch := exists_branch_choices hg hH s hbsize hconst
          set i := ch.choose
          set j := ch.choose_spec.choose
          set α := ch.choose_spec.choose_spec.choose
          set z := ch.choose_spec.choose_spec.choose_spec.choose
          set hspec := ch.choose_spec.choose_spec.choose_spec.choose_spec
          set f := G.query (G.endpoint G.src s.path)
          set V := s.ρ.toLinSys.spanForms
          set U := Φ.spanForms
          set d := Φ.rank - Module.finrank (ZMod 2) ↥(V ⊓ U)
 -- Express the RHS as `ENNReal.ofReal (θ ^ d)`.
          rw [hθ_pow d]
          let hpre_ne : (gadgetPreimage g α).Nonempty :=
            hg.isOneSubspaceResilient.preimage_nonempty hg.1 α
          let stepDist : PMF (WalkState g H w G) :=
            (uniformFintypePMF Bool).bind fun c =>
              if c then
                (uniformFinsetPMF (gadgetPreimage g α) hpre_ne).bind fun β =>
                  if hβ : g β = α then
                    PMF.pure (s.branchAUpdate hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
                  else PMF.pure s
              else
                (uniformFintypePMF (ZMod 2)).bind fun b =>
                  PMF.pure
                    (s.branchBUpdate gc hg hH hG hlen hbsize i j hspec.1 α hspec.2.2.1 z
                      hspec.2.2.2 b)
          have hbind : walkStep gc hg hH hG (fuel + 1) s =
              stepDist.bind (walkStep gc hg hH hG fuel) :=
            walkStep_succ_nonconst gc hg hH hG fuel s hlen hbsize hconst
          have hprob_bind : pmfProb (stepDist.bind (walkStep gc hg hH hG fuel))
                {s' | s'.ρ.toLinSys.Implies Φ} =
              pmfExpect stepDist (fun s₁ =>
                pmfProb (walkStep gc hg hH hG fuel s₁) {s' | s'.ρ.toLinSys.Implies Φ}) :=
            pmfProb_bind stepDist (walkStep gc hg hH hG fuel) _
          have hspan_le : ∀ s₁ ∈ stepDist.support,
              s₁.ρ.toLinSys.spanForms ≤
                V ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _) ∨
              s₁.ρ.toLinSys.spanForms ≤
                V ⊔ Submodule.span (ZMod 2) (branchBForms i j f : Set _) := by
            intro s₁ hs₁
            simp only [stepDist, PMF.mem_support_bind_iff] at hs₁
            obtain ⟨c, _, hc⟩ := hs₁
            cases c
            · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_bind_iff,
                PMF.mem_support_pure_iff] at hc
              obtain ⟨b, _, rfl⟩ := hc
              exact Or.inr (s.branchBUpdate_spanForms_le gc hg hH hG hlen hbsize i j hspec.1 α
                hspec.2.2.1 z hspec.2.2.2 b)
            · simp only [↓reduceIte, PMF.mem_support_bind_iff] at hc
              obtain ⟨β, hβmem, hβs⟩ := hc
              rw [mem_support_uniformFinsetPMF_iff] at hβmem
              have hβ : g β = α := (mem_gadgetPreimage_iff).1 hβmem
              simp only [hβ, ↓reduceDIte, PMF.mem_support_pure_iff] at hβs
              subst hβs
              exact Or.inl (s.branchAUpdate_spanForms_le hg hbsize i hspec.2.1 α hspec.2.2.1 β hβ)
 -- Rewrite the goal using `hbind` and `hprob_bind`.
          rw [hbind, hprob_bind]
 -- Split on whether either branch can strictly increase `dim (V ⊓ U)`.
          by_cases hinc :
              Module.finrank (ZMod 2) ↥(V ⊓ U) <
                Module.finrank (ZMod 2)
                  ↥((V ⊔ Submodule.span (ZMod 2) (branchAForms (ℓ := ℓ) i : Set _)) ⊓ U) ∨
              Module.finrank (ZMod 2) ↥(V ⊓ U) <
                Module.finrank (ZMod 2)
                  ↥((V ⊔ Submodule.span (ZMod 2) (branchBForms i j f : Set _)) ⊓ U)
          · -- Active step: with probability `≥ 2^(-(ℓ+1))`, `s₁` becomes inconsistent (`prob = 0`),
 -- and on consistent `s₁`, `d(s₁) ≥ d - ℓ`, so `prob ≤ θ^(d - ℓ)`.
            have hdrop : ∀ s₁ ∈ stepDist.support,
                pmfProb (walkStep gc hg hH hG fuel s₁) {s' | s'.ρ.toLinSys.Implies Φ} ≤
                  Set.indicator {s₁ | ConsistentWith s₁.ρ Φ}
                    (fun _ => ENNReal.ofReal (θ ^ (d - ℓ))) s₁ := by
              intro s₁ hs₁
              by_cases hc₁ : ConsistentWith s₁.ρ Φ
              · rw [Set.indicator_of_mem hc₁]
                refine (ih s₁).trans ?_
                rw [hθ_pow]
                apply ENNReal.ofReal_le_ofReal
                have hd₁ : d - ℓ ≤
                    Φ.rank - Module.finrank (ZMod 2) ↥(s₁.ρ.toLinSys.spanForms ⊓ U) := by
                  have hfin_le : Module.finrank (ZMod 2) ↥(s₁.ρ.toLinSys.spanForms ⊓ U) ≤
                      Module.finrank (ZMod 2) ↥(V ⊓ U) + ℓ := by
                    rcases hspan_le s₁ hs₁ with hA | hB
                    · exact (Submodule.finrank_mono (inf_le_inf_right U hA)).trans
                        ((finrank_sup_span_inf_le (branchAForms (ℓ := ℓ) i)).trans
                          (Nat.add_le_add_left (card_branchAForms_le i) _))
                    · exact (Submodule.finrank_mono (inf_le_inf_right U hB)).trans
                        ((finrank_sup_span_inf_le (branchBForms i j f)).trans
                          (Nat.add_le_add_left (card_branchBForms_le i j f) _))
                  omega
                exact pow_le_pow_of_le_one hθ_pos.le hθ_le1 hd₁
              · rw [Set.indicator_of_notMem hc₁]
                have h0 : pmfProb (walkStep gc hg hH hG fuel s₁)
                    {s' | s'.ρ.toLinSys.Implies Φ} = 0 :=
                  pmfProb_eq_zero_of_support_disjoint _ fun s' hs' himp => by
                    obtain ⟨y, hy⟩ := AffineRestriction.satisfiable_toLinSys s'.ρ
                    exact walkStep_inconsistent_preserved gc hg hH hG Φ fuel s₁ hc₁ s' hs'
                      ⟨y, LinSys.satisfies_append_iff.2 ⟨hy, himp y hy⟩⟩
                rw [h0]
            have hstep_cons : pmfProb stepDist {s₁ | ConsistentWith s₁.ρ Φ} ≤ ENNReal.ofReal p := by
              have hL57 := branch_step_inconsistent_prob gc hg hH hG s hlen hbsize hconst Φ hinc
              have hsum := pmfProb_compl_add stepDist {s₁ | ConsistentWith s₁.ρ Φ}
              have hcompl : ({s₁ : WalkState g H w G | ConsistentWith s₁.ρ Φ}ᶜ) =
                  {s₁ | ¬ ConsistentWith s₁.ρ Φ} := rfl
              rw [hcompl] at hsum
              have hp_eq : ENNReal.ofReal p + ((2 ^ (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
                have hinv : ((2 ^ (ℓ + 1) : ℕ) : ℝ≥0∞)⁻¹ =
                    ENNReal.ofReal ((2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))) := by
                  rw [zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (by positivity)]
                  congr 1
                  norm_cast
                rw [hinv, ← ENNReal.ofReal_add hp_pos.le (by positivity)]
                simp [p]
              by_contra hgt
              push Not at hgt
              have hlt := ENNReal.add_lt_add_of_lt_of_le (by simp) hgt hL57
              rw [hsum, hp_eq] at hlt
              exact lt_irrefl _ hlt
            calc
              pmfExpect stepDist (fun s₁ =>
                  pmfProb (walkStep gc hg hH hG fuel s₁) {s' | s'.ρ.toLinSys.Implies Φ})
                  ≤ pmfExpect stepDist (fun s₁ =>
                      Set.indicator {s₁ | ConsistentWith s₁.ρ Φ}
                        (fun _ => ENNReal.ofReal (θ ^ (d - ℓ))) s₁) :=
                pmfExpect_mono_on_support stepDist hdrop
              _ = pmfProb stepDist {s₁ | ConsistentWith s₁.ρ Φ} *
                    ENNReal.ofReal (θ ^ (d - ℓ)) :=
                pmfExpect_indicator_const stepDist _ _
              _ ≤ ENNReal.ofReal p * ENNReal.ofReal (θ ^ (d - ℓ)) :=
                mul_le_mul' hstep_cons le_rfl
              _ = ENNReal.ofReal (θ ^ (ℓ + (d - ℓ))) := by
                rw [← ENNReal.ofReal_mul hp_pos.le, ← hθ_ell, pow_add]
              _ ≤ ENNReal.ofReal (θ ^ d) :=
                ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hθ_pos.le hθ_le1 (by omega))
          · -- Inactive step: neither branch increases `dim (V ⊓ U)`, so `d(s₁) = d` everywhere.
            push Not at hinc
            have hsame : ∀ s₁ ∈ stepDist.support,
                pmfProb (walkStep gc hg hH hG fuel s₁) {s' | s'.ρ.toLinSys.Implies Φ} ≤
                  ENNReal.ofReal (θ ^ d) := by
              intro s₁ hs₁
              refine (ih s₁).trans ?_
              rw [hθ_pow]
              apply ENNReal.ofReal_le_ofReal
              have hfin_le : Module.finrank (ZMod 2) ↥(s₁.ρ.toLinSys.spanForms ⊓ U) ≤
                  Module.finrank (ZMod 2) ↥(V ⊓ U) := by
                rcases hspan_le s₁ hs₁ with hA | hB
                · exact (Submodule.finrank_mono (inf_le_inf_right U hA)).trans hinc.1
                · exact (Submodule.finrank_mono (inf_le_inf_right U hB)).trans hinc.2
              exact pow_le_pow_of_le_one hθ_pos.le hθ_le1 (Nat.sub_le_sub_left hfin_le Φ.rank)
            exact (pmfExpect_mono_on_support stepDist hsame).trans (pmfExpect_const stepDist _).le
      · rw [walkStep_succ_of_not_hbsize gc hg hH hG fuel s hlen hbsize, pmfProb_pure]
        by_cases himp : s.ρ.toLinSys.Implies Φ
        · rw [Set.indicator_of_mem himp]
          have hle : Φ.spanForms ≤ s.ρ.toLinSys.spanForms :=
            LinSys.spanForms_le_of_implies (AffineRestriction.satisfiable_toLinSys s.ρ) himp
          have hinf : s.ρ.toLinSys.spanForms ⊓ Φ.spanForms = Φ.spanForms := inf_eq_right.2 hle
          have h0 : Φ.rank - Module.finrank (ZMod 2) ↥(s.ρ.toLinSys.spanForms ⊓ Φ.spanForms) = 0 :=
            by rw [hinf, LinSys.rank_eq_finrank]; exact Nat.sub_self _
          simp [h0]
        · rw [Set.indicator_of_notMem himp]
          exact bot_le
    · rw [walkStep_succ_of_not_hlen gc hg hH hG fuel s hlen, pmfProb_pure]
      by_cases himp : s.ρ.toLinSys.Implies Φ
      · rw [Set.indicator_of_mem himp]
        have hle : Φ.spanForms ≤ s.ρ.toLinSys.spanForms :=
          LinSys.spanForms_le_of_implies (AffineRestriction.satisfiable_toLinSys s.ρ) himp
        have hinf : s.ρ.toLinSys.spanForms ⊓ Φ.spanForms = Φ.spanForms := inf_eq_right.2 hle
        have h0 : Φ.rank - Module.finrank (ZMod 2) ↥(s.ρ.toLinSys.spanForms ⊓ Φ.spanForms) = 0 := by
          rw [hinf, LinSys.rank_eq_finrank]; exact Nat.sub_self _
        simp [h0]
      · rw [Set.indicator_of_notMem himp]
        exact bot_le

/-- for any linear system `Φ` over lifted variables `X`, the final restriction
`ρ` of the sampling algorithm satisfies
`Pr[ρ ⊨ Φ] ≤ (1 - 2^(-(ℓ + 1))) ^ (rank Φ / ℓ)`. -/
theorem prob_implies_le_pow (Φ : LinSys (Fin m × Fin ℓ)) :
    pmfProb (walkStep gc hg hH hG (2 * (w / 2)) (WalkState.init hH))
        {s | s.ρ.toLinSys.Implies Φ} ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))) ^ ((Φ.rank : ℝ) / (ℓ : ℝ))) := by
  have h1 := prob_implies_le_pow_aux gc hg hH hG Φ (2 * (w / 2)) (WalkState.init hH)
  have hbot : (WalkState.init (g := g) (H := H) (w := w) (G := G) hH).ρ.toLinSys.spanForms = ⊥ :=
    by simp [WalkState.init_ρ]
  have hfin : Module.finrank (ZMod 2)
      ↥((WalkState.init (g := g) (H := H) (w := w) (G := G) hH).ρ.toLinSys.spanForms ⊓
        Φ.spanForms) = 0 := by
    rw [hbot, bot_inf_eq, finrank_bot]
  rwa [hfin, Nat.sub_zero] at h1

include gc hg hH hG in
/-- given a `1`-stifling gadget `g : Gadget ℓ`, a set `H` of `w`-good partial
assignments for `φ` (`w > 0`), and a parity decision DAG `G` refuting `φ ∘ g`, there exists a
probability distribution `D : PMF (List (ZMod 2))` supported on valid paths from `G.src` such
that:
1. `Pr_{p ~ D}[|p| ≥ (w - 1) / 6] ≥ 1 / 4`;
2. for every `p ∈ D.support`, `G.ValidPath G.src p` and there exist a solution `τ` of `Ψ_p`
 and a block set `J ⊇ Cl(L(Ψ_p))` with `induced_g(τ)|_J ∈ H`;
3. for every linear system `Φ`, `Pr_{p ~ D}[Ψ_p ⊨ Φ] ≤ exp(-rank Φ / (2^(ℓ+1) * ℓ))`. -/
theorem exists_path_distribution (hw : 0 < w) :
    ∃ D : PMF (List (ZMod 2)),
      (∀ p ∈ D.support, G.ValidPath G.src p) ∧
      ((4 : ℝ≥0∞)⁻¹ ≤ pmfProb D {p | ((w : ℝ) - 1) / 6 ≤ (p.length : ℝ)}) ∧
      (∀ p ∈ D.support, ∃ (τ : Fin m × Fin ℓ → ZMod 2) (J : Finset (Fin m)),
        (G.pathSys G.src p).Satisfies τ ∧
        closure (G.pathSys G.src p).forms ⊆ J ∧
        restrictAssign (inducedFull g τ) J ∈ H) ∧
      (∀ Φ : LinSys (Fin m × Fin ℓ),
        pmfProb D {p | (G.pathSys G.src p).Implies Φ} ≤
          ENNReal.ofReal (Real.exp (-((Φ.rank : ℝ) / ((2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ)))))) := by
  set W := walkStep gc hg hH hG (2 * (w / 2)) (WalkState.init hH)
  refine ⟨mapPMF W WalkState.path, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨s, _, rfl⟩ := (mem_support_mapPMF_iff W WalkState.path p).1 hp
    exact s.valid
  · rw [pmfProb_map]
    exact prob_path_length_ge gc hg hH hG hw
  · intro p hp
    obtain ⟨s, _, rfl⟩ := (mem_support_mapPMF_iff W WalkState.path p).1 hp
    exact exists_solution_closure_good hg hH s
  · intro Φ
    rw [pmfProb_map]
    have hmono : pmfProb W {s | (G.pathSys G.src s.path).Implies Φ} ≤
        pmfProb W {s | s.ρ.toLinSys.Implies Φ} :=
      pmfProb_mono W fun s hs => s.himp.trans hs
    refine (hmono.trans (prob_implies_le_pow gc hg hH hG Φ)).trans (ENNReal.ofReal_le_ofReal ?_)
 -- Elementary inequality `(1 - x) ^ r ≤ exp (-x * r)` for `x = 2^(-(ℓ+1))`, `r = rank Φ / ℓ`.
    have hx_lt1 : (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) < 1 := by
      rw [zpow_neg, zpow_natCast]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero ℓ))
    have h1mx_pos : 0 < 1 - (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) := by linarith
    have h1mx_le_exp : 1 - (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)) ≤
        Real.exp (-((2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ)))) := by
      have := Real.add_one_le_exp (-((2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))))
      linarith
    have hr_nn : 0 ≤ (Φ.rank : ℝ) / (ℓ : ℝ) := by positivity
    calc
      (1 - (2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))) ^ ((Φ.rank : ℝ) / (ℓ : ℝ))
          ≤ (Real.exp (-((2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))))) ^ ((Φ.rank : ℝ) / (ℓ : ℝ)) :=
        Real.rpow_le_rpow h1mx_pos.le h1mx_le_exp hr_nn
      _ = Real.exp (-((2 : ℝ) ^ (-((ℓ + 1 : ℕ) : ℤ))) * ((Φ.rank : ℝ) / (ℓ : ℝ))) := by
        rw [← Real.exp_mul]
      _ = Real.exp (-((Φ.rank : ℝ) / ((2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ)))) := by
        congr 1
        rw [zpow_neg, zpow_natCast]
        ring

end RandomPathSec

end CslibFrontier.Logics.Propositional.ResXor

end
