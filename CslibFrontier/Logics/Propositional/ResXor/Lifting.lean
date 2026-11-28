module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import CslibFrontier.Logics.Propositional.ResXor.RandomPath

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting Resolution Width and Depth to `Res(⊕)` Size and Depth

Lifting theorems converting resolution width and depth lower bounds into size-depth tradeoffs for
parity decision DAGs and `Res(⊕)`:

- One-time rollback property (`HasOneTimeRollbackWith`, `HasOneTimeRollback`) for `w`-good sets.
- Extraction of a deep, low-rank node and restricted refuting subgraph
  (`exists_deep_low_rank_subgraph_restrict`).
- Width-depth to size-depth lifting for parity decision DAGs and `Res(⊕)`
  (`lifting_width_depth_to_parityDAG_size_depth`, `lifting_width_depth_to_resXor_size_depth`,
  `lifting_width_depth_ge_to_resXor_size_depth`).
- Pure width to size-depth lifting (`lifting_width_to_resXor_size_depth`,
  `lifting_width_ge_to_resXor_size_depth`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL
open scoped ENNReal

/-! ### Elementary logarithmic helpers -/

/-- Explicit gadget-dependent constant `c_ℓ = 3 * 2^(ℓ + 1) * ℓ` used in the result. -/
noncomputable def liftLogConst (ℓ : ℕ) : ℝ :=
  3 * (2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ)

/-- Explicit denominator constant `24 * (c_ℓ + 2)` in the result. -/
noncomputable def liftDepthDenom (ℓ : ℕ) : ℝ :=
  24 * (liftLogConst ℓ + 2)

theorem liftLogConst_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < liftLogConst ℓ := by
  unfold liftLogConst
  positivity

theorem liftLogConst_ge_twelve {ℓ : ℕ} (hℓ : 0 < ℓ) : 12 ≤ liftLogConst ℓ := by
  unfold liftLogConst
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (ℓ + 1) := by
    have h2 : 2 ≤ ℓ + 1 := by omega
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) h2
  nlinarith

theorem liftDepthDenom_pos {ℓ : ℕ} (hℓ : 0 < ℓ) : 0 < liftDepthDenom ℓ := by
  unfold liftDepthDenom
  have := liftLogConst_pos hℓ
  linarith

theorem liftDepthDenom_ge_24 {ℓ : ℕ} (hℓ : 0 < ℓ) : 24 ≤ liftDepthDenom ℓ := by
  unfold liftDepthDenom
  have := liftLogConst_pos hℓ
  linarith

/-- Elementary lower bound `1 / 2 ≤ log 2` from `1 + (-1/2) ≤ exp (-1/2)`. -/
private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have hexp_neg : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at hexp_neg
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hexp_neg hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp] at hlog

/-- Any parity decision DAG refuting `φ ∘ g` when `φ` admits a `w`-good set `H` has
non-sink source, size at least `2`, and depth at least `1`. -/
theorem parityDAG_size_ge_two_and_depth_pos {m ℓ w : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (hg : IsOneStifling g) {φ : CNF (Fin m)} {H : Set (Fin m → Option Bool)}
    (hH : IsGoodSet φ w H) {G : ParityDAG (Fin m × Fin ℓ)} (hG : G.Refutes (liftCNF gc φ)) :
    2 ≤ G.size ∧ 1 ≤ G.depth := by
  have hns : G.isSink G.src = false := by
    simpa [WalkState.init_path] using endpoint_isSink_false gc hg hH hG (WalkState.init hH)
  have hne : G.child G.src 0 ≠ G.src := fun heq => by
    have hlt := G.topo_child G.src 0 hns
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have hpair : ({G.src, G.child G.src 0} : Finset G.V).card = 2 :=
    Finset.card_pair hne.symm
  have hsize : 2 ≤ G.size := by
    rw [ParityDAG.size_eq_card, ← hpair]
    exact Finset.card_le_univ _
  have hdepth : 1 ≤ G.depth := by
    have hlt := G.depthFrom_child_lt hns 0
    rw [G.depth_eq_depthFrom]
    omega
  exact ⟨hsize, hdepth⟩

/-! ### One-time rollback property and deep low-rank path extraction -/

/-- **One-time rollback property (explicit family form, )**: `H_of` assigns to every
subassignment `τ` of some assignment in `H` a `w`-good set `H_of τ` for `φ` containing `τ`. -/
@[expose] def HasOneTimeRollbackWith {m : ℕ} (φ : CNF (Fin m)) (w : ℕ)
    (H : Set (Fin m → Option Bool))
    (H_of : (Fin m → Option Bool) → Set (Fin m → Option Bool)) : Prop :=
  ∀ τ : Fin m → Option Bool, (∃ τ₀ ∈ H, PartialSub τ τ₀) →
    IsGoodSet φ w (H_of τ) ∧ τ ∈ H_of τ

/-- **One-time rollback property**: for every subassignment `τ` of some assignment in `H`,
there exists a `w`-good set `H_τ` for `φ` such that `τ ∈ H_τ`. -/
@[expose] def HasOneTimeRollback {m : ℕ} (φ : CNF (Fin m)) (w : ℕ)
    (H : Set (Fin m → Option Bool)) : Prop :=
  ∃ H_of, HasOneTimeRollbackWith φ w H H_of

/-- Core existence of a deep low-rank node in `G` from the result. -/
private theorem exists_deep_low_rank_path {m ℓ w : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (hg : IsOneStifling g) {φ : CNF (Fin m)} {H : Set (Fin m → Option Bool)}
    (hH : IsGoodSet φ w H) {G : ParityDAG (Fin m × Fin ℓ)} (hG : G.Refutes (liftCNF gc φ)) :
    ∃ p₀ : List (ZMod 2),
      G.ValidPath G.src p₀ ∧
      ((w : ℝ) - 1) / 6 ≤ (p₀.length : ℝ) ∧
      ((G.sys (G.endpoint G.src p₀)).rank : ℝ) ≤ liftLogConst ℓ * Real.log (G.size : ℝ) ∧
      ∃ (τ : Fin m × Fin ℓ → ZMod 2) (J : Finset (Fin m)),
        (G.pathSys G.src p₀).Satisfies τ ∧
        closure (G.pathSys G.src p₀).forms ⊆ J ∧
        restrictAssign (inducedFull g τ) J ∈ H := by
  classical
  have hsize2 : 2 ≤ G.size := (parityDAG_size_ge_two_and_depth_pos gc hg hH hG).1
  have hlog_pos : 0 < Real.log (G.size : ℝ) := by
    have h1 : (1 : ℝ) < (G.size : ℝ) := by exact_mod_cast (by omega : 1 < G.size)
    exact Real.log_pos h1
  by_cases hw : w = 0
  · subst hw
    refine ⟨[], trivial, by norm_num, ?_, 0, ∅,
      (by rw [G.pathSys_nil]; exact LinSys.satisfies_nil 0), ?_, ?_⟩
    · have h0 : (G.sys G.src).rank = 0 := by
        simp [hG.1]
      rw [G.endpoint_nil, h0, Nat.cast_zero]
      exact mul_nonneg (liftLogConst_pos hg.1).le hlog_pos.le
    · have hcl : closure (G.pathSys G.src []).forms = ∅ := by
        have hle := closure_card_le_finrank (G.pathSys G.src []).forms
        have h0 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (G.pathSys G.src []).forms) =
            0 := by
          rw [← LinSys.spanForms_eq_span, ← LinSys.rank_eq_finrank, G.pathSys_nil]
          simp
        rw [h0, Nat.le_zero, Finset.card_eq_zero] at hle
        exact hle
      rw [hcl]
    · rw [restrictAssign_empty]
      exact hH.1
  · have hwpos : 0 < w := Nat.pos_of_ne_zero hw
    obtain ⟨D, hvalid, hlong, hsol, himp⟩ := exists_path_distribution gc hg hH hG hwpos
 -- Suppose for contradiction every long path in `D.support` lands at a node of rank `> c_ℓ log
 -- S`.
    by_contra hnone
    push Not at hnone
    set A : Set (List (ZMod 2)) := {p | ((w : ℝ) - 1) / 6 ≤ (p.length : ℝ)}
    have hsub_union : ∀ p ∈ D.support, p ∈ A →
        p ∈ ⋃ v ∈ (Finset.univ : Finset G.V),
          {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
            ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} := by
      intro p hp hpA
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
      exact ⟨G.endpoint G.src p, hvalid p hp, rfl, hpA⟩
    have hprob_le : pmfProb D A ≤ ∑ v : G.V,
        pmfProb D {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
          ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} := by
      have h1 : pmfProb D A ≤ pmfProb D (⋃ v ∈ (Finset.univ : Finset G.V),
          {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
            ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)}) :=
        pmfProb_mono_on_support D hsub_union
      exact h1.trans (pmfProb_iUnion_finset_le D Finset.univ _)
 -- Bound each summand strictly below `ENNReal.ofReal ((G.size : ℝ) ^ 3)⁻¹`.
    have hSpos : (0 : ℝ) < (G.size : ℝ) := by exact_mod_cast (by omega : 0 < G.size)
    have hterm_lt : ∀ v : G.V,
        pmfProb D {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
          ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} <
          ENNReal.ofReal (((G.size : ℝ) ^ 3)⁻¹) := by
      intro v
      by_cases hex : ∃ p ∈ D.support, G.endpoint G.src p = v ∧ ((w : ℝ) - 1) / 6 ≤ (p.length : ℝ)
      · obtain ⟨p, hpD, hpv, hplen⟩ := hex
        have hrank_gt : liftLogConst ℓ * Real.log (G.size : ℝ) < ((G.sys v).rank : ℝ) := by
          obtain ⟨τ, J, hτ, hcl, hmem⟩ := hsol p hpD
          have hbad := hnone p (hvalid p hpD) hplen
          by_contra hle
          push Not at hle
          rw [← hpv] at hle
          exact hbad hle τ J hτ hcl hmem
        have hmono : pmfProb D {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
              ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} ≤
            pmfProb D {q | (G.pathSys G.src q).Implies (G.sys v)} :=
          pmfProb_mono D fun q ⟨hqv, hqe, _⟩ => hqe ▸ G.path_implies_of_src hG hqv
        have hexp_lt : Real.exp (-(((G.sys v).rank : ℝ) / ((2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ)))) <
            ((G.size : ℝ) ^ 3)⁻¹ := by
          have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ) := by
            have hℓpos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 hg.1
            positivity
          have harg_lt : -(((G.sys v).rank : ℝ) / ((2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ))) <
              -((3 : ℕ) * Real.log (G.size : ℝ)) := by
            have hdiv : 3 * Real.log (G.size : ℝ) <
                ((G.sys v).rank : ℝ) / ((2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ)) := by
              rw [lt_div_iff₀ hden_pos]
              unfold liftLogConst at hrank_gt
              linarith
            push_cast
            linarith
          calc
            Real.exp (-(((G.sys v).rank : ℝ) / ((2 : ℝ) ^ (ℓ + 1) * (ℓ : ℝ))))
                < Real.exp (-((3 : ℕ) * Real.log (G.size : ℝ))) := Real.exp_lt_exp.2 harg_lt
            _ = (Real.exp ((3 : ℕ) * Real.log (G.size : ℝ)))⁻¹ := Real.exp_neg _
            _ = ((Real.exp (Real.log (G.size : ℝ))) ^ 3)⁻¹ := by rw [Real.exp_nat_mul]
            _ = ((G.size : ℝ) ^ 3)⁻¹ := by rw [Real.exp_log hSpos]
        refine lt_of_le_of_lt (hmono.trans (himp (G.sys v))) ?_
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hexp_lt
      · -- No `p ∈ D.support` lands in this set, so its probability is `0 < S⁻³`.
        have hzero : pmfProb D {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
            ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} = 0 :=
          pmfProb_eq_zero_of_support_disjoint D fun q hqD ⟨_, hqe, hql⟩ => hex ⟨q, hqD, hqe, hql⟩
        rw [hzero]
        exact ENNReal.ofReal_pos.2 (by positivity)
    have hsum_lt : ∑ v : G.V,
        pmfProb D {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
          ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} <
        ∑ _v : G.V, ENNReal.ofReal (((G.size : ℝ) ^ 3)⁻¹) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ G.src),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ G.src)]
      have hle_rest :
          ∑ v ∈ Finset.univ.erase G.src,
            pmfProb D {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
              ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} ≤
          ∑ _v ∈ Finset.univ.erase G.src, ENNReal.ofReal (((G.size : ℝ) ^ 3)⁻¹) :=
        Finset.sum_le_sum fun v _ => (hterm_lt v).le
      have hne_top :
          ∑ v ∈ Finset.univ.erase G.src,
            pmfProb D {q | G.ValidPath G.src q ∧ G.endpoint G.src q = v ∧
              ((w : ℝ) - 1) / 6 ≤ (q.length : ℝ)} ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) hle_rest
      exact ENNReal.add_lt_add_of_lt_of_le hne_top (hterm_lt G.src) hle_rest
    have hsum_eq : ∑ _v : G.V, ENNReal.ofReal (((G.size : ℝ) ^ 3)⁻¹) =
        ENNReal.ofReal (((G.size : ℝ) ^ 2)⁻¹) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← G.size_eq_card]
      rw [← ENNReal.ofReal_natCast G.size, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      field_simp [hSpos.ne']
    have hle_quarter : ENNReal.ofReal (((G.size : ℝ) ^ 2)⁻¹) ≤ (4 : ℝ≥0∞)⁻¹ := by
      have hq : (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((4 : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [hq]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : (4 : ℝ) ≤ (G.size : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (G.size : ℝ) := by exact_mod_cast hsize2
        nlinarith
      exact inv_anti₀ (by norm_num) h4
    have hcontra : (4 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ :=
      lt_of_le_of_lt (hlong.trans hprob_le) (lt_of_lt_of_le (hsum_eq ▸ hsum_lt) hle_quarter)
    exact lt_irrefl _ hcontra

/-- given a `1`-stifling gadget `g : Gadget ℓ`,
a `w`-good set `H` for `φ`, and a parity decision DAG `G` refuting `φ ∘ g`, there exists a node
`v` of `G` with a valid path `p₀` from `G.src` to `v` of length at least `(w - 1) / 6` and
`rank (G.sys v) ≤ liftLogConst ℓ * log G.size`; moreover, if `H` has the one-time rollback
property witnessed by `H_of` and `liftLogConst ℓ * log G.size < w`, then there exist an affine
restriction `ρ` and a partial assignment `σ` such that `bsize ρ ≤ rank (G.sys v)`,
`σ ∈ H_of τ` for some subassignment `τ` of an assignment in `H`,
`(partialDom σ).card ≤ rank (G.sys v)`,
and `(G.subgraph v).restrict ρ...` refutes `liftCNF gc (φ.restrictBy σ)`. -/
theorem exists_deep_low_rank_subgraph_restrict_with {m ℓ w : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (hg : IsOneStifling g)
    {φ : CNF (Fin m)} {H : Set (Fin m → Option Bool)} (hH : IsGoodSet φ w H)
    {G : ParityDAG (Fin m × Fin ℓ)} (hG : G.Refutes (liftCNF gc φ)) :
    ∃ (v : G.V) (p₀ : List (ZMod 2)),
      G.ValidPath G.src p₀ ∧
      G.endpoint G.src p₀ = v ∧
      ((w : ℝ) - 1) / 6 ≤ (p₀.length : ℝ) ∧
      ((G.sys v).rank : ℝ) ≤ liftLogConst ℓ * Real.log (G.size : ℝ) ∧
      ∀ (H_of : (Fin m → Option Bool) → Set (Fin m → Option Bool)),
        HasOneTimeRollbackWith φ w H H_of →
        liftLogConst ℓ * Real.log (G.size : ℝ) < (w : ℝ) →
        ∃ (ρ : AffineRestriction (Fin m × Fin ℓ)) (σ τ : Fin m → Option Bool)
          (hsrc : ∀ x, (ρ.applySys ((G.subgraph v).sys (G.subgraph v).src)).Satisfies x),
          (∃ τ₀ ∈ H, PartialSub τ τ₀) ∧
          σ ∈ H_of τ ∧
          bsize ρ ≤ (G.sys v).rank ∧
          (partialDom σ).card ≤ (G.sys v).rank ∧
          ((G.subgraph v).restrict ρ hsrc).Refutes (liftCNF gc (φ.restrictBy σ)) := by
  obtain ⟨p₀, hvalid, hlen, hrank, π, J, hπsat, hclJ, hJmem⟩ :=
    exists_deep_low_rank_path gc hg hH hG
  set v := G.endpoint G.src p₀
  refine ⟨v, p₀, hvalid, rfl, hlen, hrank, fun H_of hroll hltw => ?_⟩
  have himp_v : (G.pathSys G.src p₀).Implies (G.sys v) := G.path_implies_of_src hG hvalid
  have hπv : (G.sys v).Satisfies π := himp_v π hπsat
  have hspan_le : (G.sys v).spanForms ≤ (G.pathSys G.src p₀).spanForms :=
    LinSys.spanForms_le_of_implies ⟨π, hπsat⟩ himp_v
  have hcl_sub : closure (G.sys v).forms ⊆ J := by
    have h1 : closure (G.sys v).forms ⊆ closure (G.pathSys G.src p₀).forms := by
      rw [LinSys.spanForms_eq_span, LinSys.spanForms_eq_span] at hspan_le
      simpa [closure_eq_closureSubspace] using closureSubspace_mono hspan_le
    exact h1.trans hclJ
  let τ := restrictAssign (inducedFull g π) (closure (G.sys v).forms)
  have hτsub : PartialSub τ (restrictAssign (inducedFull g π) J) := by
    intro i a hi
    by_cases hmem : i ∈ closure (G.sys v).forms
    · have hi' : some (inducedFull g π i) = some a := by
        simpa [τ, restrictAssign_apply_of_mem _ hmem] using hi
      simpa [restrictAssign_apply_of_mem _ (hcl_sub hmem)] using hi'
    · simp [τ, restrictAssign_apply_of_notMem _ hmem] at hi
  obtain ⟨hHτ_good, hτ_in⟩ := hroll τ ⟨restrictAssign (inducedFull g π) J, hJmem, hτsub⟩
  have hrank_le_w : (G.sys v).rank ≤ w := by
    have hlt : ((G.sys v).rank : ℝ) < (w : ℝ) := lt_of_le_of_lt hrank hltw
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  obtain ⟨ρ, σ, hgood, himpρ, hbsize⟩ :=
    exists_hGood_satisfies_of_closure_mem hg hHτ_good hrank_le_w hπv hτ_in
  have hsrc : ∀ x, (ρ.applySys ((G.subgraph v).sys (G.subgraph v).src)).Satisfies x :=
    (AffineRestriction.toLinSys_implies_iff_applySys_valid ρ (G.sys v)).1 himpρ
  have hdom_σ : (partialDom σ).card ≤ (G.sys v).rank := by
    rw [← hgood.2.1, ← bsize_eq_card_touchedBlocks]
    exact hbsize
  exact ⟨ρ, σ, τ, hsrc, ⟨restrictAssign (inducedFull g π) J, hJmem, hτsub⟩,
    hgood.2.2.1, hbsize, hdom_σ, ParityDAG.refutes_subgraph_restrict gc hgood hG v himpρ⟩

/-- existential form matching the paper statement verbatim. -/
theorem exists_deep_low_rank_subgraph_restrict {m ℓ w : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (hg : IsOneStifling g)
    {φ : CNF (Fin m)} {H : Set (Fin m → Option Bool)} (hH : IsGoodSet φ w H)
    {G : ParityDAG (Fin m × Fin ℓ)} (hG : G.Refutes (liftCNF gc φ)) :
    ∃ (c : ℝ), 0 < c ∧ ∃ (v : G.V) (p₀ : List (ZMod 2)),
      G.ValidPath G.src p₀ ∧
      G.endpoint G.src p₀ = v ∧
      ((w : ℝ) - 1) / 6 ≤ (p₀.length : ℝ) ∧
      (HasOneTimeRollback φ w H → c * Real.log (G.size : ℝ) < (w : ℝ) →
        ∃ (ρ : AffineRestriction (Fin m × Fin ℓ)) (σ τ : Fin m → Option Bool)
          (H_τ : Set (Fin m → Option Bool))
          (hsrc : ∀ x, (ρ.applySys ((G.subgraph v).sys (G.subgraph v).src)).Satisfies x),
          (∃ τ₀ ∈ H, PartialSub τ τ₀) ∧
          IsGoodSet φ w H_τ ∧ τ ∈ H_τ ∧ σ ∈ H_τ ∧
          ((partialDom σ).card : ℝ) ≤ c * Real.log (G.size : ℝ) ∧
          ((G.subgraph v).restrict ρ hsrc).Refutes (liftCNF gc (φ.restrictBy σ))) := by
  obtain ⟨v, p₀, hvalid, hend, hlen, hrank, hcont⟩ :=
    exists_deep_low_rank_subgraph_restrict_with gc hg hH hG
  refine ⟨liftLogConst ℓ, liftLogConst_pos hg.1, v, p₀, hvalid, hend, hlen, fun hroll hlt => ?_⟩
  obtain ⟨H_of, hrollWith⟩ := hroll
  obtain ⟨ρ, σ, τ, hsrc, hτsub, hσmem, _, hdom, href⟩ := hcont H_of hrollWith hlt
  obtain ⟨hHτ_good, hτ_in⟩ := hrollWith τ hτsub
  refine ⟨ρ, σ, τ, H_of τ, hsrc, hτsub, hHτ_good, hτ_in, hσmem, ?_, href⟩
  exact (Nat.cast_le.2 hdom).trans hrank

/-! ### Restricting a winning strategy and width-depth lifting -/

/-- Merge two partial assignments, preferring `σ` over `π'` where `σ` is defined. -/
private def mergePartial {V : Type*} (σ π' : V → Option Bool) : V → Option Bool :=
  fun x => match σ x with
    | some b => some b
    | none => π' x

private theorem partialDom_mergePartial {V : Type*} [Fintype V] [DecidableEq V]
    (σ π' : V → Option Bool) :
    partialDom (mergePartial σ π') = partialDom σ ∪ partialDom π' := by
  ext x
  simp only [mem_partialDom_iff, mergePartial, Finset.mem_union]
  cases σ x <;> simp

private theorem partialSub_mergePartial_right {V : Type*} {σ ρ' π' : V → Option Bool}
    (h : PartialSub ρ' π') : PartialSub (mergePartial σ ρ') (mergePartial σ π') := by
  intro x b hx
  dsimp only [mergePartial] at hx ⊢
  cases hσx : σ x with
  | some a => simpa [hσx] using hx
  | none =>
    simp only [hσx] at hx ⊢
    exact h x b hx

/-- Restricting a `(w, h)`-winning strategy `B` by a partial assignment `σ` with `(σ, k) ∈ B`,
`|σ| ≤ Δ`, and `k ≤ w + Δ` produces a `(w - Δ, h - (w + Δ))`-winning strategy for `φ|_σ`. -/
private theorem isWinningStrategy_restrictBy {m w h Δ k : ℕ} {φ : CNF (Fin m)}
    {B : Set ((Fin m → Option Bool) × ℕ)} (hB : IsWinningStrategy φ w h B)
    {σ : Fin m → Option Bool} (hσB : (σ, k) ∈ B)
    (hσcard : (partialDom σ).card ≤ Δ) (hk : k ≤ w + Δ) (hΔ : Δ ≤ w) (hwΔ : w + Δ ≤ h) :
    ∃ B', IsWinningStrategy (φ.restrictBy σ) (w - Δ) (h - (w + Δ)) B' := by
  let B' : Set ((Fin m → Option Bool) × ℕ) :=
    {p | (partialDom p.1).card ≤ w - Δ ∧ p.2 ≤ h - (w + Δ) ∧
      ∃ j' ≤ p.2, (mergePartial σ p.1, j' + k) ∈ B}
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp, Nat.zero_le _, 0, le_rfl, ?_⟩
    have hm : mergePartial σ emptyPartial = σ := by
      ext x
      simp only [mergePartial, emptyPartial_apply]
      cases σ x <;> rfl
    simpa [hm] using hσB
  · rintro π' j ⟨hcard, hj, j', _, hmem⟩
    refine ⟨hcard, hj, fun c' hc' hf => ?_⟩
    obtain ⟨c, hcφ, hnsat, rfl⟩ := CNF.mem_restrictBy.1 hc'
    refine (hB.2.1 _ _ hmem).2.2 c hcφ fun l hl => ?_
    dsimp only [mergePartial]
    cases hσl : σ l.1 with
    | none =>
      have hl' : l ∈ c.filter (fun l => decide (σ l.1 = none)) :=
        List.mem_filter.2 ⟨hl, by simp [hσl]⟩
      exact hf l hl'
    | some b =>
      have hne : b ≠ l.2 := fun heq => hnsat l hl (heq ▸ hσl)
      have hbang : b = !l.2 := by
        rcases l with ⟨v, p⟩
        dsimp only at hne ⊢
        cases b <;> cases p <;> simp_all
      simp [hbang]
  · rintro π' ρ' j ⟨hcard, hj, j', hj', hmem⟩ hsub
    exact ⟨(Finset.card_le_card hsub.dom_subset).trans hcard, hj, j', hj',
      hB.2.2.1 _ _ _ hmem (partialSub_mergePartial_right hsub)⟩
  · rintro π' j ⟨hcard, hj, j', hj', hmem⟩ hltw hlth x hx
    have hdom_upd : (partialDom (Function.update π' x (some true))).card =
        (partialDom π').card + 1 := by
      rw [partialDom_update_some,
        Finset.card_insert_of_notMem (by simp [mem_partialDom_iff, hx])]
    cases hσx : σ x with
    | some b =>
      refine ⟨b, ?_, by omega, j', by omega, ?_⟩
      · rw [partialDom_update_some,
          Finset.card_insert_of_notMem (by simp [mem_partialDom_iff, hx])]
        omega
      · have hm : mergePartial σ (Function.update π' x (some b)) = mergePartial σ π' := by
          ext u
          by_cases hu : u = x
          · subst hu; simp [mergePartial, hσx]
          · simp [mergePartial, Function.update_of_ne hu]
        rwa [hm]
    | none =>
      have hmx : mergePartial σ π' x = none := by simp [mergePartial, hσx, hx]
      have hmcard : (partialDom (mergePartial σ π')).card < w := by
        rw [partialDom_mergePartial]
        have hu := Finset.card_union_le (partialDom σ) (partialDom π')
        omega
      have hmstep : j' + k < h := by omega
      obtain ⟨a, ha⟩ := hB.2.2.2 _ _ hmem hmcard hmstep x hmx
      refine ⟨a, ?_, by omega, j' + 1, by omega, ?_⟩
      · rw [partialDom_update_some,
          Finset.card_insert_of_notMem (by simp [mem_partialDom_iff, hx])]
        omega
      · have hm : mergePartial σ (Function.update π' x (some a)) =
            Function.update (mergePartial σ π') x (some a) := by
          ext u
          by_cases hu : u = x
          · subst hu; simp [mergePartial, hσx]
          · simp [mergePartial, Function.update_of_ne hu]
        rw [hm]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha

/-- Core strong-induction theorem for the result on parity decision DAGs. -/
private theorem lifting_parityDAG_induction {m ℓ S : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (hg : IsOneStifling g) (hS2 : 2 ≤ S) :
    ∀ (w h : ℕ) (φ : CNF (Fin m)) (B : Set ((Fin m → Option Bool) × ℕ)),
      IsWinningStrategy φ w h B →
      ∀ (G : ParityDAG (Fin m × Fin ℓ)),
        G.Refutes (liftCNF gc φ) → G.size ≤ S →
        min ((h : ℝ) / 24)
          ((w : ℝ) ^ 2 / (24 * (Nat.ceil (liftLogConst ℓ * Real.log (S : ℝ)) : ℝ))) ≤
          (G.depth : ℝ) := by
  set Δ : ℕ := Nat.ceil (liftLogConst ℓ * Real.log (S : ℝ))
  have hlogS : (1 : ℝ) / 2 ≤ Real.log (S : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
  have hΔ_ge : 6 ≤ Δ := by
    have h6 : (6 : ℝ) ≤ liftLogConst ℓ * Real.log (S : ℝ) := by
      have hc := liftLogConst_ge_twelve hg.1
      nlinarith
    have hle : (6 : ℝ) ≤ (Δ : ℝ) := h6.trans (Nat.le_ceil _)
    exact_mod_cast hle
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro h φ B hB G hG hGS
    have hH0 : IsGoodSet φ (min w h) {τ | (τ, (partialDom τ).card) ∈ B} :=
      isGoodSet_of_winningStrategy hB
    have ⟨hGsize2, hGdepth1⟩ := parityDAG_size_ge_two_and_depth_pos gc hg hH0 hG
 -- Base case `w = 0` or `h = 0`.
    by_cases hwh0 : w = 0 ∨ h = 0
    · rcases hwh0 with rfl | rfl
      · exact (min_le_right _ _).trans (by simp)
      · exact (min_le_left _ _).trans (by simp)
    push Not at hwh0
    obtain ⟨hw0, hh0⟩ := hwh0
 -- Case 1: `h < 2 * w`. Apply the result directly to `H = {τ | (τ, |τ|) ∈ B}`.
    by_cases hh2w : h < 2 * w
    · by_cases hmin1 : min w h ≤ 1
      · have hle1 : min ((h : ℝ) / 24) ((w : ℝ) ^ 2 / (24 * (Δ : ℝ))) ≤ 1 := by
          rcases le_total w h with hwh | hhw
          · have hw1 : w = 1 := by omega
            subst hw1
            refine (min_le_right _ _).trans ?_
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
            push_cast
            linarith
          · have hh1 : h = 1 := by omega
            subst hh1
            refine (min_le_left _ _).trans (by norm_num)
        exact hle1.trans (by exact_mod_cast hGdepth1)
      · obtain ⟨v, p₀, hvalid, _, hplen, _, _⟩ :=
        exists_deep_low_rank_subgraph_restrict_with gc hg hH0 hG
        have hdepth_ge : (p₀.length : ℝ) ≤ (G.depth : ℝ) := by
          exact_mod_cast ParityDAG.length_le_depth hvalid
        have hm2 : (2 : ℝ) ≤ (min w h : ℝ) := by exact_mod_cast (by omega : 2 ≤ min w h)
        have h12 : (min w h : ℝ) / 12 ≤ (p₀.length : ℝ) := by
          have : (min w h : ℝ) / 12 ≤ ((min w h : ℝ) - 1) / 6 := by linarith
          exact this.trans (by simpa [Nat.cast_min] using hplen)
        have hh24 : (h : ℝ) / 24 ≤ (min w h : ℝ) / 12 := by
          have h2w : (h : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast (by omega : h ≤ 2 * w)
          rw [le_div_iff₀ (by norm_num), le_min_iff]
          constructor <;> linarith
        exact (min_le_left _ _).trans (hh24.trans (h12.trans hdepth_ge))
 -- Now `2 * w ≤ h`.
    push Not at hh2w
    have hH : IsGoodSet φ w {τ | (τ, (partialDom τ).card) ∈ B} := by
      have hmin : min w h = w := Nat.min_eq_left (by omega)
      simpa [hmin] using hH0
 -- Case 2: `w ≤ 2 * Δ`. Apply the result directly (no recursion needed).
    by_cases hw2Δ : w ≤ 2 * Δ
    · by_cases hw1 : w = 1
      · subst hw1
        have hle1 : ((1 : ℕ) : ℝ) ^ 2 / (24 * (Δ : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
          push_cast
          linarith
        have hG1 : (1 : ℝ) ≤ (G.depth : ℝ) := by exact_mod_cast hGdepth1
        exact (min_le_right _ _).trans (hle1.trans hG1)
      · obtain ⟨v, p₀, hvalid, _, hplen, _, _⟩ :=
        exists_deep_low_rank_subgraph_restrict_with gc hg hH hG
        have hdepth_ge : (p₀.length : ℝ) ≤ (G.depth : ℝ) := by
          exact_mod_cast ParityDAG.length_le_depth hvalid
        have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 2 ≤ w)
        have h12 : (w : ℝ) / 12 ≤ (p₀.length : ℝ) := by linarith
        have hquad : (w : ℝ) ^ 2 / (24 * (Δ : ℝ)) ≤ (w : ℝ) / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hle : (w : ℝ) ≤ 2 * (Δ : ℝ) := by exact_mod_cast hw2Δ
          nlinarith
        exact (min_le_right _ _).trans (hquad.trans (h12.trans hdepth_ge))
 -- Case 3: `2 * Δ < w` and `2 * w ≤ h`. Use one-time rollback + the result + IH.
    push Not at hw2Δ
    set H := {τ : Fin m → Option Bool | (τ, (partialDom τ).card) ∈ B}
    let H_of : (Fin m → Option Bool) → Set (Fin m → Option Bool) :=
      fun τ => {π | ∃ i ≤ w + (partialDom π).card, (π, i) ∈ B}
    have hroll : HasOneTimeRollbackWith φ w H H_of := by
      intro τ ⟨τ₀, hτ₀H, hsub⟩
      have hτ₀card : (partialDom τ₀).card ≤ w := (hB.2.1 τ₀ _ hτ₀H).1
      have hτB : (τ, (partialDom τ₀).card) ∈ B := hB.2.2.1 τ₀ τ _ hτ₀H hsub
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact ⟨0, Nat.zero_le _, hB.1⟩
      · rintro π ⟨i, _, hi⟩
        exact (hB.2.1 π i hi).1
      · rintro π ⟨i, _, hi⟩ c hc
        exact (hB.2.1 π i hi).2.2 c hc
      · rintro π ⟨i, hi_le, hi⟩ hlt x hx
        have hi_lt : i < h := by omega
        obtain ⟨a, ha⟩ := hB.2.2.2 π i hi hlt hi_lt x hx
        refine ⟨a, i + 1, ?_, ha⟩
        rw [partialDom_update_some,
          Finset.card_insert_of_notMem (by simp [mem_partialDom_iff, hx])]
        omega
      · exact ⟨(partialDom τ₀).card, by omega, hτB⟩
    have hlt_w : liftLogConst ℓ * Real.log (G.size : ℝ) < (w : ℝ) := by
      have hlog_le : Real.log (G.size : ℝ) ≤ Real.log (S : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < G.size)) (by exact_mod_cast hGS)
      have hcpos := (liftLogConst_pos hg.1).le
      have h1 : liftLogConst ℓ * Real.log (G.size : ℝ) ≤ (Δ : ℝ) :=
        (mul_le_mul_of_nonneg_left hlog_le hcpos).trans (Nat.le_ceil _)
      have h2 : (Δ : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : Δ < w)
      exact lt_of_le_of_lt h1 h2
    obtain ⟨v, p₀, hvalid, hend, hplen, hrank, hcont⟩ :=
      exists_deep_low_rank_subgraph_restrict_with gc hg hH hG
    obtain ⟨ρ, σ, τ, hsrc, _, hσmem, _, hσdom, href⟩ := hcont H_of hroll hlt_w
    have hrank_le_Δ : (G.sys v).rank ≤ Δ := by
      have hlog_le : Real.log (G.size : ℝ) ≤ Real.log (S : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < G.size)) (by exact_mod_cast hGS)
      have h1 : ((G.sys v).rank : ℝ) ≤ liftLogConst ℓ * Real.log (S : ℝ) :=
        hrank.trans (mul_le_mul_of_nonneg_left hlog_le (liftLogConst_pos hg.1).le)
      exact Nat.le_ceil _ |> fun h2 => by exact_mod_cast (h1.trans h2)
    have hσcard : (partialDom σ).card ≤ Δ := hσdom.trans hrank_le_Δ
    obtain ⟨k, hk_le, hσB⟩ := hσmem
    have hk : k ≤ w + Δ := hk_le.trans (Nat.add_le_add_left hσcard w)
    obtain ⟨B', hB'⟩ := isWinningStrategy_restrictBy hB hσB hσcard hk (by omega) (by omega)
    set G' := (G.subgraph v).restrict ρ hsrc
    have hG'size : G'.size ≤ S :=
      ((G.subgraph v).size_restrict_le ρ hsrc).trans (by simpa using hGS)
    have hIH := ih (w - Δ) (by omega) (h - (w + Δ)) (φ.restrictBy σ) B' hB' G' href hG'size
    have hdepth_add : p₀.length + G'.depth ≤ G.depth := by
      have h1 : G'.depth ≤ G.depthFrom v := by
        simpa [ParityDAG.depth_subgraph] using (G.subgraph v).depth_restrict_le ρ hsrc
      have h2 := ParityDAG.length_add_depthFrom_le hvalid
      rw [hend] at h2
      rw [G.depth_eq_depthFrom]
      omega
    have hw_12 : (w : ℝ) / 12 ≤ (p₀.length : ℝ) := by
      have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 2 ≤ w)
      linarith
    have hGdepth_ge : (w : ℝ) / 12 + (G'.depth : ℝ) ≤ (G.depth : ℝ) := by
      have hcast : (p₀.length : ℝ) + (G'.depth : ℝ) ≤ (G.depth : ℝ) := by exact_mod_cast hdepth_add
      linarith
 -- Check both branches of `min` from `hIH`.
    rcases le_total (((h - (w + Δ) : ℕ) : ℝ) / 24)
        (((w - Δ : ℕ) : ℝ) ^ 2 / (24 * (Δ : ℝ))) with hminL | hminR
    · rw [min_eq_left hminL] at hIH
      have hsub : ((h - (w + Δ) : ℕ) : ℝ) = (h : ℝ) - (w : ℝ) - (Δ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]; ring
      rw [hsub] at hIH
      have hΔw : (Δ : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : Δ ≤ w)
      have h1 : (h : ℝ) / 24 ≤ (w : ℝ) / 12 + ((h : ℝ) - (w : ℝ) - (Δ : ℝ)) / 24 := by linarith
      exact (min_le_left _ _).trans (h1.trans (by linarith))
    · rw [min_eq_right hminR] at hIH
      have hsub : ((w - Δ : ℕ) : ℝ) = (w : ℝ) - (Δ : ℝ) := Nat.cast_sub (by omega)
      rw [hsub] at hIH
      have hquad : (w : ℝ) ^ 2 / (24 * (Δ : ℝ)) ≤
          (w : ℝ) / 12 + ((w : ℝ) - (Δ : ℝ)) ^ 2 / (24 * (Δ : ℝ)) := by
        have hdiff : (w : ℝ) / 12 + ((w : ℝ) - (Δ : ℝ)) ^ 2 / (24 * (Δ : ℝ)) -
            (w : ℝ) ^ 2 / (24 * (Δ : ℝ)) = (Δ : ℝ) ^ 2 / (24 * (Δ : ℝ)) := by
          field_simp [hΔ_pos.ne']
          ring
        have hnn : 0 ≤ (Δ : ℝ) ^ 2 / (24 * (Δ : ℝ)) := by positivity
        linarith
      exact (min_le_right _ _).trans (hquad.trans (by linarith))

/-- if `φ` has no resolution refutation of width at
most `w` and depth at most `h` and `g : Gadget ℓ` is `1`-stifling, then every parity decision DAG
refuting `φ ∘ g` of size at most `S` has depth at least
`(1 / liftDepthDenom ℓ) * min h (w^2 / log S)`. -/
theorem lifting_width_depth_to_parityDAG_size_depth {m ℓ w h S : ℕ} {g : Gadget ℓ}
    (gc : GadgetCNF g) (hg : IsOneStifling g) {φ : CNF (Fin m)}
    (hno : ¬ RefutableInWidthDepth φ w h)
    {G : ParityDAG (Fin m × Fin ℓ)} (hG : G.Refutes (liftCNF gc φ)) (hGS : G.size ≤ S) :
    (1 / liftDepthDenom ℓ) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ (G.depth : ℝ) := by
  obtain ⟨B, hB⟩ := exists_winningStrategy_of_not_refutableInWidthDepth hno
  have hH0 := isGoodSet_of_winningStrategy hB
  have hG2 := (parityDAG_size_ge_two_and_depth_pos gc hg hH0 hG).1
  have hS2 : 2 ≤ S := hG2.trans hGS
  have hlogS : (1 : ℝ) / 2 ≤ Real.log (S : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
  have hlogS_pos : 0 < Real.log (S : ℝ) := by linarith
  have hCpos := liftDepthDenom_pos hg.1
  have hC24 := liftDepthDenom_ge_24 hg.1
  set Δ : ℕ := Nat.ceil (liftLogConst ℓ * Real.log (S : ℝ))
  have hΔ_le : 24 * (Δ : ℝ) ≤ liftDepthDenom ℓ * Real.log (S : ℝ) := by
    have hlt : (Δ : ℝ) < liftLogConst ℓ * Real.log (S : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by have := liftLogConst_pos hg.1; positivity)
    unfold liftDepthDenom
    nlinarith
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
    have hpos : 0 < liftLogConst ℓ * Real.log (S : ℝ) := by
      have := liftLogConst_pos hg.1; positivity
    exact lt_of_lt_of_le hpos (Nat.le_ceil _)
  have hmain := lifting_parityDAG_induction gc hg hS2 w h φ B hB G hG hGS
  refine le_trans ?_ hmain
  rw [le_min_iff]
  constructor
  · calc
      (1 / liftDepthDenom ℓ) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ))
          ≤ (1 / liftDepthDenom ℓ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ (1 / 24 : ℝ) * (h : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg h)
        exact one_div_le_one_div_of_le (by norm_num) hC24
      _ = (h : ℝ) / 24 := by ring
  · calc
      (1 / liftDepthDenom ℓ) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ))
          ≤ (1 / liftDepthDenom ℓ) * ((w : ℝ) ^ 2 / Real.log (S : ℝ)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (w : ℝ) ^ 2 / (liftDepthDenom ℓ * Real.log (S : ℝ)) := by ring
      _ ≤ (w : ℝ) ^ 2 / (24 * (Δ : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hΔ_le

/-- **the result (`Res(⊕)` form)**: if `φ` has no resolution refutation of width at most `w`
and depth at most `h` and `g : Gadget ℓ` is `1`-stifling, then every `Res(⊕)` refutation `R` of
`φ ∘ g` of size at most `S` has depth at least `(1 / liftDepthDenom ℓ) * min h (w^2 / log S)`. -/
theorem lifting_width_depth_to_resXor_size_depth {m ℓ w h S : ℕ} {g : Gadget ℓ}
    (gc : GadgetCNF g) (hg : IsOneStifling g) {φ : CNF (Fin m)}
    (hno : ¬ RefutableInWidthDepth φ w h)
    (R : ResXorRefutation (liftCNF gc φ)) (hRS : R.size ≤ S) :
    (1 / liftDepthDenom ℓ) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ (R.depth : ℝ) := by
  have h1 := lifting_width_depth_to_parityDAG_size_depth gc hg hno R.toParityDAG_refutes
    (R.toParityDAG_size_le.trans hRS)
  exact h1.trans (Nat.cast_le.2 R.toParityDAG_depth_le)

/-- if every resolution refutation
of `φ` has either width at least `w` or depth at least `h`, and `g : Gadget ℓ` is `1`-stifling,
then every `Res(⊕)` refutation of `φ ∘ g` of size at most `S` (`2 ≤ S`) has depth at least
`(1 / (4 * liftDepthDenom ℓ)) * min h (w^2 / log S)`. -/
theorem lifting_width_depth_ge_to_resXor_size_depth {m ℓ w h S : ℕ} {g : Gadget ℓ}
    (gc : GadgetCNF g) (hg : IsOneStifling g)
    {φ : CNF (Fin m)} (hno : ∀ R : ResRefutation φ, w ≤ R.width ∨ h ≤ R.depth)
    (R : ResXorRefutation (liftCNF gc φ)) (hRS : R.size ≤ S) (hS2 : 2 ≤ S) :
    (1 / (4 * liftDepthDenom ℓ)) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤
      (R.depth : ℝ) := by
  have hCpos := liftDepthDenom_pos hg.1
  have hC24 := liftDepthDenom_ge_24 hg.1
  have hlogS : (1 : ℝ) / 2 ≤ Real.log (S : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
  have hlogS_pos : 0 < Real.log (S : ℝ) := by linarith
  by_cases h0 : w = 0 ∨ h = 0
  · rcases h0 with rfl | rfl
    · have hmul : (1 / (4 * liftDepthDenom ℓ)) *
          min (h : ℝ) (((0 : ℕ) : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp)
      exact hmul.trans (Nat.cast_nonneg _)
    · have hle : min ((0 : ℕ) : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ 0 :=
        (min_le_left _ _).trans (by simp)
      have hmul : (1 / (4 * liftDepthDenom ℓ)) *
          min ((0 : ℕ) : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      exact hmul.trans (Nat.cast_nonneg _)
  push Not at h0
  obtain ⟨hw0, hh0⟩ := h0
  have hno' : ¬ RefutableInWidthDepth φ (w - 1) (h - 1) := by
    intro hder
    obtain ⟨R₀, hwR, hdR⟩ := hder.exists_resRefutation
    rcases hno R₀ with h1 | h2 <;> omega
  by_cases h1 : w = 1 ∨ h = 1
  · obtain ⟨B, hB⟩ := exists_winningStrategy_of_not_refutableInWidthDepth hno'
    have hdepth1 := (parityDAG_size_ge_two_and_depth_pos gc hg
      (isGoodSet_of_winningStrategy hB) R.toParityDAG_refutes).2
    have hRdepth1 : (1 : ℝ) ≤ (R.depth : ℝ) := by
      exact_mod_cast (hdepth1.trans R.toParityDAG_depth_le)
    refine le_trans ?_ hRdepth1
    rcases h1 with rfl | rfl
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      have hdiv : ((1 : ℕ) : ℝ) ^ 2 / Real.log (S : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hlogS_pos]; norm_num; linarith
      have hinv : (1 / (4 * liftDepthDenom ℓ)) * 2 ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
      exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans hinv
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ?_
      rw [Nat.cast_one, mul_one, div_le_one (by positivity)]
      linarith
  · push Not at h1
    obtain ⟨hw1, hh1⟩ := h1
    have hmain := lifting_width_depth_to_resXor_size_depth gc hg hno' R hRS
    have hw_half : (w : ℝ) / 2 ≤ ((w - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have hw2 : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : 2 ≤ w)
      linarith
    have hh_half : (h : ℝ) / 2 ≤ ((h - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : 2 ≤ h)
      linarith
    have hmin_ge : (1 / 4 : ℝ) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤
        min ((h - 1 : ℕ) : ℝ) (((w - 1 : ℕ) : ℝ) ^ 2 / Real.log (S : ℝ)) := by
      rw [le_min_iff]
      constructor
      · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (by linarith)
      · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
        have hsq : (1 / 4 : ℝ) * (w : ℝ) ^ 2 ≤ ((w - 1 : ℕ) : ℝ) ^ 2 := by
          have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
          nlinarith
        calc
          (1 / 4 : ℝ) * ((w : ℝ) ^ 2 / Real.log (S : ℝ))
              = ((1 / 4 : ℝ) * (w : ℝ) ^ 2) / Real.log (S : ℝ) := by ring
          _ ≤ ((w - 1 : ℕ) : ℝ) ^ 2 / Real.log (S : ℝ) :=
            div_le_div_of_nonneg_right hsq hlogS_pos.le
    calc
      (1 / (4 * liftDepthDenom ℓ)) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ))
          = (1 / liftDepthDenom ℓ) *
              ((1 / 4 : ℝ) * min (h : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ))) := by ring
      _ ≤ (1 / liftDepthDenom ℓ) *
            min ((h - 1 : ℕ) : ℝ) (((w - 1 : ℕ) : ℝ) ^ 2 / Real.log (S : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin_ge (by positivity)
      _ ≤ (R.depth : ℝ) := hmain

/-- if `φ` has no resolution refutation of width
at most `w` and `g : Gadget ℓ` is `1`-stifling, then every `Res(⊕)` refutation of `φ ∘ g` of
size at most `S` has depth at least `(1 / liftDepthDenom ℓ) * (w^2 / log S)`. -/
theorem lifting_width_to_resXor_size_depth {m ℓ w S : ℕ} {g : Gadget ℓ}
    (gc : GadgetCNF g) (hg : IsOneStifling g) {φ : CNF (Fin m)}
    (hno : ¬ φ.RefutableInWidth w)
    (R : ResXorRefutation (liftCNF gc φ)) (hRS : R.size ≤ S) :
    (1 / liftDepthDenom ℓ) * ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ (R.depth : ℝ) := by
  have hnoD : ¬ RefutableInWidthDepth φ w (2 * w ^ 2) := fun hd =>
    hno ((refutableInWidth_iff_exists_refutableInWidthDepth φ w).2 ⟨2 * w ^ 2, hd⟩)
  obtain ⟨B, hB⟩ := exists_winningStrategy_of_not_refutableInWidthDepth hnoD
  have hG2 := (parityDAG_size_ge_two_and_depth_pos gc hg
    (isGoodSet_of_winningStrategy hB) R.toParityDAG_refutes).1
  have hS2 : 2 ≤ S := hG2.trans (R.toParityDAG_size_le.trans hRS)
  have hlogS : (1 : ℝ) / 2 ≤ Real.log (S : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
  have hmain := lifting_width_depth_to_resXor_size_depth gc hg hnoD R hRS
  have hmin : min ((2 * w ^ 2 : ℕ) : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) =
      (w : ℝ) ^ 2 / Real.log (S : ℝ) := by
    refine min_eq_right ?_
    rw [div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  rw [hmin] at hmain
  exact hmain

/-- if every resolution refutation of `φ` has
width at least `w` and `g : Gadget ℓ` is `1`-stifling, then every `Res(⊕)` refutation of `φ ∘ g`
of size at most `S` (`2 ≤ S`) has depth at least `(1 / (4 * liftDepthDenom ℓ)) * (w^2 / log S)`. -/
theorem lifting_width_ge_to_resXor_size_depth {m ℓ w S : ℕ} {g : Gadget ℓ} (gc : GadgetCNF g)
    (hg : IsOneStifling g)
    {φ : CNF (Fin m)} (hno : ∀ R : ResRefutation φ, w ≤ R.width)
    (R : ResXorRefutation (liftCNF gc φ)) (hRS : R.size ≤ S) (hS2 : 2 ≤ S) :
    (1 / (4 * liftDepthDenom ℓ)) * ((w : ℝ) ^ 2 / Real.log (S : ℝ)) ≤ (R.depth : ℝ) := by
  have hlogS : (1 : ℝ) / 2 ≤ Real.log (S : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hS2))
  have hmain := lifting_width_depth_ge_to_resXor_size_depth (h :=
    2 * w ^ 2) gc hg (fun R₀ => Or.inl (hno R₀)) R hRS hS2
  have hmin : min ((2 * w ^ 2 : ℕ) : ℝ) ((w : ℝ) ^ 2 / Real.log (S : ℝ)) =
      (w : ℝ) ^ 2 / Real.log (S : ℝ) := by
    refine min_eq_right ?_
    rw [div_le_iff₀ (by linarith)]
    push_cast
    nlinarith
  rw [hmin] at hmain
  exact hmain

end CslibFrontier.Logics.Propositional.ResXor

end
