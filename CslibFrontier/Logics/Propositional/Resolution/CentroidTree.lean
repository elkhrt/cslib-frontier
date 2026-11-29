module

public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
public import Mathlib.Data.Nat.Log
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Centroid Decomposition of Tree-Like Resolution

Bidirectional translations between width- and size-bounded tree-like resolution derivations and
depth-bounded DPLL decision trees:

* `exists_decisionTree_of_derivation`: every tree-like resolution refutation of a CNF `φ` with
  maximum clause width `w` and size `s` yields a DPLL decision tree finding a falsified clause of
  `φ` of depth at most `(w + 1) * (4 * ⌈log₂ s⌉ + 2)` via centroid decomposition.
* `unbalanced_treeRes_depth_counterexample`: exhibits a family of width-`2` tree-like refutations
  whose direct un-rebalanced DPLL trees have linear depth, witnessing that balancing is necessary.
* `findsFalsifiedClause_exists_derivation_width`: every DPLL decision tree of depth `d` finding a
  falsified clause yields a tree-like refutation of size `< 2 * 2^d` and maximum width `≤ d`.
* `nonePathClauses` and `relabelNoneToClause`: CNF extraction from `Option`-valued partial
  decision trees.
-/

public section

namespace CslibFrontier.Logics.Propositional.Resolution

open Cslib Cslib.Logic.PL

section CentroidDecomposition

variable {V : Type*} [DecidableEq V]

/-- Number of leaves of a tree-like resolution derivation. -/
@[expose] def derivationLeafCount {φ : CNF V} : {c : Clause V} → φ.Derivation c → ℕ
  | _, .mem _ => 1
  | _, .resolvent _ d₁ d₂ _ _ => derivationLeafCount d₁ + derivationLeafCount d₂

/-- Maximum clause width occurring anywhere in a tree-like resolution derivation. -/
@[expose] def derivationMaxWidth {φ : CNF V} : {c : Clause V} → φ.Derivation c → ℕ
  | c, .mem _ => c.width
  | _, .resolvent (c₁ := c₁) (c₂ := c₂) v d₁ d₂ _ _ =>
    max (c₁.resolvent c₂ v).width (max (derivationMaxWidth d₁) (derivationMaxWidth d₂))

theorem derivationLeafCount_pos {φ : CNF V} : {c : Clause V} → (d : φ.Derivation c) →
    0 < derivationLeafCount d
  | _, .mem _ => Nat.one_pos
  | _, .resolvent _ d₁ _ _ _ => Nat.add_pos_left (derivationLeafCount_pos d₁) _

theorem two_mul_derivationLeafCount {φ : CNF V} : {c : Clause V} → (d : φ.Derivation c) →
    2 * derivationLeafCount d = d.size + 1
  | _, .mem _ => rfl
  | _, .resolvent _ d₁ d₂ _ _ => by
    have h₁ := two_mul_derivationLeafCount d₁
    have h₂ := two_mul_derivationLeafCount d₂
    simp only [derivationLeafCount, CNF.Derivation.size_resolvent]
    omega

theorem width_le_derivationMaxWidth {φ : CNF V} : {c : Clause V} → (d : φ.Derivation c) →
    c.width ≤ derivationMaxWidth d
  | _, .mem _ => le_rfl
  | _, .resolvent _ _ _ _ _ => le_max_left _ _

/-- Restricting a tree-like derivation preserves both the leaf count and maximum width bounds. -/
theorem derivation_restrict_width_leafCount {φ : CNF V} {c : Clause V} (v : V) (b : Bool)
    (d : φ.Derivation c) (hvc : (v, b) ∉ c) :
    ∃ (c' : Clause V) (d' : (φ.restrict v b).Derivation c'),
      (∀ l ∈ c', l ∈ c) ∧
      derivationLeafCount d' ≤ derivationLeafCount d ∧
      derivationMaxWidth d' ≤ derivationMaxWidth d := by
  induction d with
  | @mem c hc =>
    refine ⟨c.filter (· ≠ (v, !b)), .mem (CNF.mem_restrict.2 ⟨c, hc, hvc, rfl⟩),
      fun l hl => (List.mem_filter.1 hl).1, le_rfl, ?_⟩
    exact Clause.width_le_width fun l hl => (List.mem_filter.1 hl).1
  | @resolvent c₁ c₂ u d₁ d₂ hu₁ hu₂ ih₁ ih₂ =>
    have hw₁ : derivationMaxWidth d₁ ≤ derivationMaxWidth (.resolvent u d₁ d₂ hu₁ hu₂) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hw₂ : derivationMaxWidth d₂ ≤ derivationMaxWidth (.resolvent u d₁ d₂ hu₁ hu₂) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    by_cases hv₁ : (v, b) ∈ c₁
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Clause.eq_of_mem_of_notMem_resolvent_left hv₁ hvc)
      obtain ⟨c₂', d₂', hsub₂, hl₂, hmw₂⟩ :=
        ih₂ fun hv₂ => hvc (Clause.mem_resolvent.2 (Or.inr ⟨hv₂, by simp⟩))
      exact ⟨c₂', d₂',
        Clause.subset_resolvent_right hsub₂ fun hv => d₂'.fst_ne_of_restrict hv rfl,
        by simp only [derivationLeafCount]; omega, hmw₂.trans hw₂⟩
    by_cases hv₂ : (v, b) ∈ c₂
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Clause.eq_of_mem_of_notMem_resolvent_right hv₂ hvc)
      obtain ⟨c₁', d₁', hsub₁, hl₁, hmw₁⟩ := ih₁ hv₁
      exact ⟨c₁', d₁',
        Clause.subset_resolvent_left hsub₁ fun hv => d₁'.fst_ne_of_restrict hv rfl,
        by simp only [derivationLeafCount]; omega, hmw₁.trans hw₁⟩
    obtain ⟨c₁', d₁', hsub₁, hl₁, hmw₁⟩ := ih₁ hv₁
    obtain ⟨c₂', d₂', hsub₂, hl₂, hmw₂⟩ := ih₂ hv₂
    by_cases hu₁' : (u, true) ∈ c₁'
    · by_cases hu₂' : (u, false) ∈ c₂'
      · refine ⟨c₁'.resolvent c₂' u, .resolvent u d₁' d₂' hu₁' hu₂',
          Clause.resolvent_subset_resolvent hsub₁ hsub₂,
          by simp only [derivationLeafCount]; omega, ?_⟩
        simp only [derivationMaxWidth]
        have hcw : (c₁'.resolvent c₂' u).width ≤ (c₁.resolvent c₂ u).width :=
          Clause.width_le_width (Clause.resolvent_subset_resolvent hsub₁ hsub₂)
        exact max_le (hcw.trans (le_max_left _ _))
          (max_le (hmw₁.trans hw₁) (hmw₂.trans hw₂))
      · exact ⟨c₂', d₂', Clause.subset_resolvent_right hsub₂ hu₂',
          by simp only [derivationLeafCount]; omega, hmw₂.trans hw₂⟩
    · exact ⟨c₁', d₁', Clause.subset_resolvent_left hsub₁ hu₁',
        by simp only [derivationLeafCount]; omega, hmw₁.trans hw₁⟩

/-- Weakening the axiom list of a tree-like derivation preserves leaf count and maximum width. -/
private def derivationMono {φ ψ : CNF V} (hsub : ∀ c ∈ φ, c ∈ ψ) :
    {c : Clause V} → φ.Derivation c → ψ.Derivation c
  | _, .mem hc => .mem (hsub _ hc)
  | _, .resolvent v d₁ d₂ hv₁ hv₂ =>
    .resolvent v (derivationMono hsub d₁) (derivationMono hsub d₂) hv₁ hv₂

private theorem leafCount_derivationMono {φ ψ : CNF V} (hsub : ∀ c ∈ φ, c ∈ ψ) :
    {c : Clause V} → (d : φ.Derivation c) →
      derivationLeafCount (derivationMono hsub d) = derivationLeafCount d
  | _, .mem _ => rfl
  | _, .resolvent _ d₁ d₂ _ _ => by
    simp [derivationMono, derivationLeafCount,
      leafCount_derivationMono hsub d₁, leafCount_derivationMono hsub d₂]

private theorem maxWidth_derivationMono {φ ψ : CNF V} (hsub : ∀ c ∈ φ, c ∈ ψ) :
    {c : Clause V} → (d : φ.Derivation c) →
      derivationMaxWidth (derivationMono hsub d) = derivationMaxWidth d
  | _, .mem _ => rfl
  | _, .resolvent _ d₁ d₂ _ _ => by
    simp [derivationMono, derivationMaxWidth,
      maxWidth_derivationMono hsub d₁, maxWidth_derivationMono hsub d₂]

/-- **Centroid split of a tree-like derivation**: any derivation `d` with `L ≥ 2` leaves contains
a subderivation `sub` of some clause `c_mid` with `L < 3 * sub.leafCount` and
`3 * sub.leafCount ≤ 2 * L`, together with a top derivation `top : (c_mid :: φ).Derivation c`
obtained by replacing `sub` with the axiom `c_mid`. -/
private theorem exists_centroid_split {φ : CNF V} :
    ∀ {c : Clause V} (d : φ.Derivation c) (L : ℕ),
      2 ≤ L →
      derivationLeafCount d ≤ L →
      2 * L < 3 * derivationLeafCount d →
      ∃ (c_mid : Clause V) (sub : φ.Derivation c_mid) (top : CNF.Derivation (c_mid :: φ) c),
        L < 3 * derivationLeafCount sub ∧
        3 * derivationLeafCount sub ≤ 2 * L ∧
        derivationLeafCount top + derivationLeafCount sub = derivationLeafCount d + 1 ∧
        derivationMaxWidth sub ≤ derivationMaxWidth d ∧
        derivationMaxWidth top ≤ derivationMaxWidth d
  | _, .mem _, L, hL2, _, hgt => by
    exfalso; simp only [derivationLeafCount] at hgt; omega
  | _, .resolvent (c₁ := c₁) (c₂ := c₂) v d₁ d₂ hv₁ hv₂, L, hL2, hle, hgt => by
    have hL1 : derivationLeafCount d₁ + derivationLeafCount d₂ =
        derivationLeafCount (.resolvent v d₁ d₂ hv₁ hv₂) := rfl
    have hw₁ : derivationMaxWidth d₁ ≤ derivationMaxWidth (.resolvent v d₁ d₂ hv₁ hv₂) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have hw₂ : derivationMaxWidth d₂ ≤ derivationMaxWidth (.resolvent v d₁ d₂ hv₁ hv₂) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have hcw : (c₁.resolvent c₂ v).width ≤ derivationMaxWidth (.resolvent v d₁ d₂ hv₁ hv₂) :=
      le_max_left _ _
    by_cases h1 : 2 * L < 3 * derivationLeafCount d₁
    · obtain ⟨c_mid, sub, top₁, hlo, hhi, hsum, hws, hwt⟩ :=
        exists_centroid_split d₁ L hL2 (by omega) h1
      let d₂' := derivationMono (fun _ h => List.mem_cons_of_mem c_mid h) d₂
      let top : CNF.Derivation (c_mid :: φ) _ := .resolvent v top₁ d₂' hv₁ hv₂
      refine ⟨c_mid, sub, top, hlo, hhi, ?_, hws.trans hw₁, ?_⟩
      · simp only [top, derivationLeafCount, d₂', leafCount_derivationMono]
        omega
      · simp only [top, derivationMaxWidth, d₂', maxWidth_derivationMono]
        exact max_le hcw (max_le (hwt.trans hw₁) hw₂)
    · by_cases h2 : 2 * L < 3 * derivationLeafCount d₂
      · obtain ⟨c_mid, sub, top₂, hlo, hhi, hsum, hws, hwt⟩ :=
          exists_centroid_split d₂ L hL2 (by omega) h2
        let d₁' := derivationMono (fun _ h => List.mem_cons_of_mem c_mid h) d₁
        let top : CNF.Derivation (c_mid :: φ) _ := .resolvent v d₁' top₂ hv₁ hv₂
        refine ⟨c_mid, sub, top, hlo, hhi, ?_, hws.trans hw₂, ?_⟩
        · simp only [top, derivationLeafCount, d₁', leafCount_derivationMono]
          omega
        · simp only [top, derivationMaxWidth, d₁', maxWidth_derivationMono]
          exact max_le hcw (max_le hw₁ (hwt.trans hw₂))
      · by_cases hcmp : derivationLeafCount d₂ ≤ derivationLeafCount d₁
        · let d₂' := derivationMono (fun _ h => List.mem_cons_of_mem c₁ h) d₂
          let top : CNF.Derivation (c₁ :: φ) _ :=
            .resolvent v (.mem List.mem_cons_self) d₂' hv₁ hv₂
          refine ⟨c₁, d₁, top, by omega, by omega, ?_, hw₁, ?_⟩
          · simp only [top, derivationLeafCount, d₂', leafCount_derivationMono]
            omega
          · simp only [top, derivationMaxWidth, d₂', maxWidth_derivationMono]
            exact max_le hcw (max_le ((width_le_derivationMaxWidth d₁).trans hw₁) hw₂)
        · let d₁' := derivationMono (fun _ h => List.mem_cons_of_mem c₂ h) d₁
          let top : CNF.Derivation (c₂ :: φ) _ :=
            .resolvent v d₁' (.mem List.mem_cons_self) hv₁ hv₂
          refine ⟨c₂, d₂, top, by omega, by omega, ?_, hw₂, ?_⟩
          · simp only [top, derivationLeafCount, d₁', leafCount_derivationMono]
            omega
          · simp only [top, derivationMaxWidth, d₁', maxWidth_derivationMono]
            exact max_le hcw (max_le hw₁ ((width_le_derivationMaxWidth d₂).trans hw₂))

/-- Core recursive centroid conversion for `derivationLeafCount d * 4 ^ k ≤ 5 ^ k`:
produces a decision tree of depth `≤ (w + 1) * (k + 2)` finding a falsified clause of `φ`
whenever `c.eval σ = false`. -/
private theorem exists_decisionTree_of_derivation_aux (w : ℕ) :
    ∀ (k : ℕ) {φ : CNF V} {c : Clause V} (d : φ.Derivation c),
      derivationMaxWidth d ≤ w →
      derivationLeafCount d * 4 ^ k ≤ 5 ^ k →
      ∃ t : DecisionTree V (Clause V),
        t.depth ≤ (w + 1) * (k + 2) ∧
        ∀ σ : V → Bool, c.eval σ = false → t.eval σ ∈ φ ∧ (t.eval σ).eval σ = false := by
  intro k
  induction k with
  | zero =>
    intro φ c d hw hL
    simp only [pow_zero, mul_one] at hL
    cases d with
    | mem hc =>
      exact ⟨.leaf c, by simp, fun σ hσ => ⟨hc, hσ⟩⟩
    | resolvent _ d₁ d₂ _ _ =>
      have h1 := derivationLeafCount_pos d₁
      have h2 := derivationLeafCount_pos d₂
      simp only [derivationLeafCount] at hL
      omega
  | succ k ih =>
    intro φ c d hw hL
    set L := derivationLeafCount d with hLdef
    by_cases hsmall : L ≤ 4
    · have hdepth_le : ∀ {c₀ : Clause V} (d₀ : φ.Derivation c₀),
          d₀.toDecisionTree.depth + 1 ≤ derivationLeafCount d₀ := by
        intro c₀ d₀
        induction d₀ with
        | mem _ => simp [CNF.Derivation.toDecisionTree, derivationLeafCount]
        | resolvent _ d₁ d₂ _ _ ih₁ ih₂ =>
          simp only [CNF.Derivation.toDecisionTree, DecisionTree.depth_node, derivationLeafCount]
          have := derivationLeafCount_pos d₁
          have := derivationLeafCount_pos d₂
          omega
      refine ⟨d.toDecisionTree, ?_, fun σ hσ => d.eval_toDecisionTree hσ⟩
      have hd := hdepth_le d
      nlinarith
    · obtain ⟨c_mid, sub, top, hlo, hhi, hsum, hws, hwt⟩ :=
        exists_centroid_split d L (by omega) le_rfl (by omega)
      have hsub_le : derivationLeafCount sub * 4 ^ k ≤ 5 ^ k := by
        have h1 : 3 * (derivationLeafCount sub * 4 ^ k) ≤ 2 * (L * 4 ^ k) :=
          calc 3 * (derivationLeafCount sub * 4 ^ k)
              = (3 * derivationLeafCount sub) * 4 ^ k := by ring
            _ ≤ (2 * L) * 4 ^ k := Nat.mul_le_mul_right _ hhi
            _ = 2 * (L * 4 ^ k) := by ring
        have h2 : 4 * (L * 4 ^ k) ≤ 5 * 5 ^ k := by
          have : L * 4 ^ (k + 1) = 4 * (L * 4 ^ k) := by rw [pow_succ]; ring
          have : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
          omega
        omega
      obtain ⟨t_sub, ht_sub_d, ht_sub_ev⟩ := ih sub (hws.trans hw) hsub_le
      have htop_le : derivationLeafCount top * 4 ^ k ≤ 5 ^ k := by
        have h54 : 5 * derivationLeafCount top ≤ 4 * L := by omega
        have h1 : 5 * (derivationLeafCount top * 4 ^ k) ≤ L * 4 ^ (k + 1) :=
          calc 5 * (derivationLeafCount top * 4 ^ k)
              = (5 * derivationLeafCount top) * 4 ^ k := by ring
            _ ≤ (4 * L) * 4 ^ k := Nat.mul_le_mul_right _ h54
            _ = L * 4 ^ (k + 1) := by rw [pow_succ]; ring
        have h2 : 5 ^ (k + 1) = 5 * 5 ^ k := by rw [pow_succ]; ring
        omega
      let vars : List V := (c_mid.map Prod.fst).dedup
      have hvars_len : vars.length ≤ w := by
        have h1 : vars.length = (c_mid.map Prod.fst).toFinset.card := by
          rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]
          congr 1
          ext v
          simp
        have h2 : (c_mid.map Prod.fst).toFinset = c_mid.toFinset.image Prod.fst := by
          ext v; simp
        have h3 : (c_mid.toFinset.image Prod.fst).card ≤ c_mid.toFinset.card :=
          Finset.card_image_le
        have h4 : c_mid.width ≤ w := (width_le_derivationMaxWidth sub).trans (hws.trans hw)
        exact (h1.trans (congrArg Finset.card h2)).trans_le (h3.trans h4)
      have hbranch : ∀ a : V → Bool, ∃ t : DecisionTree V (Clause V),
          t.depth ≤ (w + 1) * (k + 2) ∧
          ∀ σ : V → Bool, c.eval σ = false → (∀ l ∈ c_mid, a l.1 = σ l.1) →
            t.eval σ ∈ φ ∧ (t.eval σ).eval σ = false := by
        intro a
        by_cases hcm : c_mid.eval a = false
        · refine ⟨t_sub, ht_sub_d, fun σ _ ha => ht_sub_ev σ ?_⟩
          rw [← Clause.eval_congr ha, hcm]
        · have htrue : c_mid.eval a = true := Bool.eq_true_of_not_eq_false hcm
          obtain ⟨l, hl_mem, hal⟩ := (Clause.eval_eq_true_iff a c_mid).1 htrue
          by_cases hlc : l ∈ c
          · refine ⟨.leaf c, by simp, fun σ hσ ha => ?_⟩
            exfalso
            have hσl : σ l.1 = l.2 := (ha l hl_mem).symm.trans hal
            have hcf := (Clause.eval_eq_false_iff σ c).1 hσ l hlc
            rw [hσl] at hcf
            cases l.2 <;> simp at hcf
          · obtain ⟨c', d', hc'_sub, hd'_L, hd'_w⟩ :=
              derivation_restrict_width_leafCount l.1 l.2 top hlc
            have hrestr_eq : CNF.restrict (c_mid :: φ) l.1 l.2 = φ.restrict l.1 l.2 := by
              simp [CNF.restrict, hl_mem]
            let d'' : (φ.restrict l.1 l.2).Derivation c' :=
              derivationMono (fun _ h => hrestr_eq ▸ h) d'
            have hd''_w : derivationMaxWidth d'' ≤ w := by
              rw [maxWidth_derivationMono]
              exact hd'_w.trans (hwt.trans hw)
            have hd''_L : derivationLeafCount d'' * 4 ^ k ≤ 5 ^ k := by
              rw [leafCount_derivationMono]
              exact (Nat.mul_le_mul_right _ hd'_L).trans htop_le
            obtain ⟨t', ht'_d, ht'_ev⟩ := ih d'' hd''_w hd''_L
            let tLift : DecisionTree V (Clause V) :=
              t'.map fun cl =>
                if hcl : cl ∈ φ.restrict l.1 l.2 then
                  Classical.choose (CNF.exists_of_mem_restrict hcl)
                else cl
            refine ⟨tLift, by simpa [tLift, DecisionTree.depth_map] using ht'_d, fun σ hσ ha => ?_⟩
            have hσl : σ l.1 = l.2 := (ha l hl_mem).symm.trans hal
            have hc'_false : c'.eval σ = false :=
              (Clause.eval_eq_false_iff σ c').2 fun lit hlit =>
                (Clause.eval_eq_false_iff σ c).1 hσ lit (hc'_sub lit hlit)
            obtain ⟨hcl_mem, hcl_false⟩ := ht'_ev σ hc'_false
            simp only [tLift, DecisionTree.eval_map, hcl_mem, ↓reduceDIte]
            have hpar := Classical.choose_spec (CNF.exists_of_mem_restrict hcl_mem)
            refine ⟨hpar.1, (Clause.eval_eq_false_iff σ _).2 fun lit hlit => ?_⟩
            rcases hpar.2.2 lit hlit with hcl' | rfl
            · exact (Clause.eval_eq_false_iff σ _).1 hcl_false lit hcl'
            · simp [hσl]
      choose cont hcont_d hcont_ev using hbranch
      refine ⟨DecisionTree.graft vars cont (fun _ => false), ?_, ?_⟩
      · exact (DecisionTree.depth_graft_le vars cont _ (d := (w + 1) * (k + 2)) hcont_d).trans
          (by nlinarith)
      · intro σ hσ
        rw [DecisionTree.eval_graft]
        refine hcont_ev _ σ hσ fun l hl => ?_
        have hv : l.1 ∈ vars := by
          simp only [vars, List.mem_dedup, List.mem_map]
          exact ⟨l, hl, rfl⟩
        simp [hv]

/-- **Centroid decomposition of tree-like resolution**: every tree-like refutation `d` of `φ`
with maximum clause width `≤ w` yields a DPLL decision tree finding a falsified clause of `φ`
with depth at most `(w + 1) * (4 * Nat.clog 2 d.size + 2)`. -/
theorem exists_decisionTree_of_derivation {φ : CNF V} (d : φ.Derivation []) :
    ∃ t : DecisionTree V (Clause V),
      t.depth ≤ (derivationMaxWidth d + 1) * (4 * Nat.clog 2 d.size + 2) ∧
      t.FindsFalsifiedClause φ := by
  set m := Nat.clog 2 d.size
  have hL_le : derivationLeafCount d ≤ d.size := by
    have := two_mul_derivationLeafCount d
    have := d.size_pos
    omega
  have hpow : derivationLeafCount d * 4 ^ (4 * m) ≤ 5 ^ (4 * m) := by
    have h1 : derivationLeafCount d ≤ 2 ^ m :=
      hL_le.trans (Nat.le_pow_clog one_lt_two d.size)
    calc derivationLeafCount d * 4 ^ (4 * m)
        ≤ 2 ^ m * 4 ^ (4 * m) := Nat.mul_le_mul_right _ h1
      _ = (2 * 4 ^ 4) ^ m := by rw [mul_pow, ← pow_mul]
      _ ≤ (5 ^ 4) ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ = 5 ^ (4 * m) := by rw [← pow_mul]
  obtain ⟨t, hd, hev⟩ := exists_decisionTree_of_derivation_aux (derivationMaxWidth d) (4 * m)
    d le_rfl hpow
  exact ⟨t, hd, fun σ => hev σ rfl⟩

private theorem derivationMaxWidth_cast {φ : CNF V} {c c' : Clause V} (h : c = c')
    (d : φ.Derivation c) : derivationMaxWidth (h ▸ d) = derivationMaxWidth d := by
  subst h; rfl

private theorem derivationSize_cast {φ : CNF V} {c c' : Clause V} (h : c = c')
    (d : φ.Derivation c) : (h ▸ d).size = d.size := by
  subst h; rfl

private theorem derivationToDecisionTree_cast {φ : CNF V} {c c' : Clause V} (h : c = c')
    (d : φ.Derivation c) : (h ▸ d).toDecisionTree.depth = d.toDecisionTree.depth := by
  subst h; rfl

/-- **Unbalanced tree-like resolution depth lower bound**:
For every `k`, there is an unsatisfiable CNF formula `φ` and a tree-like resolution refutation
`d : φ.Derivation []` of maximum clause width `≤ 2` whose untransformed decision tree
`d.toDecisionTree` has depth `k` and size `2 * k + 1`. -/
theorem unbalanced_treeRes_depth_counterexample (k : ℕ) :
    ∃ (φ : CNF ℕ) (d : φ.Derivation []),
      derivationMaxWidth d ≤ 2 ∧
      d.size = 2 * k + 1 ∧
      d.toDecisionTree.depth = k := by
  induction k with
  | zero =>
    refine ⟨[[]], .mem List.mem_cons_self, by simp [derivationMaxWidth, Clause.width], rfl, rfl⟩
  | succ k =>
    let chainClauses (n : ℕ) : CNF ℕ :=
      [(0, true)] :: (List.range n).map (fun i => [(i, false), (i + 1, true)])
    have hdt_mono : ∀ {φ ψ : CNF ℕ} (hs : ∀ c ∈ φ, c ∈ ψ) {c : Clause ℕ}
        (dd : φ.Derivation c), (derivationMono hs dd).toDecisionTree.depth =
          dd.toDecisionTree.depth := by
      intro φ ψ hs c dd
      induction dd with
      | mem _ => rfl
      | resolvent _ _ _ _ _ i1 i2 =>
        simp [derivationMono, CNF.Derivation.toDecisionTree, i1, i2]
    have hchain : ∀ n, ∃ d : (chainClauses n).Derivation [(n, true)],
        derivationMaxWidth d ≤ 2 ∧ d.size = 2 * n + 1 ∧ d.toDecisionTree.depth = n := by
      intro n
      induction n with
      | zero =>
        refine ⟨.mem List.mem_cons_self, ?_, rfl, rfl⟩
        simp [derivationMaxWidth, Clause.width]
      | succ n ih =>
        obtain ⟨dn, hwn, hsn, hdn⟩ := ih
        have hsub : ∀ c ∈ chainClauses n, c ∈ chainClauses (n + 1) := fun c hc => by
          simp only [chainClauses, List.mem_cons, List.mem_map, List.mem_range] at hc ⊢
          rcases hc with rfl | ⟨i, hi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, by omega, rfl⟩
        have hstep : [(n, false), (n + 1, true)] ∈ chainClauses (n + 1) := by
          simp only [chainClauses, List.mem_cons, List.mem_map, List.mem_range]
          exact Or.inr ⟨n, by omega, rfl⟩
        let d_left := derivationMono hsub dn
        let d_right : (chainClauses (n + 1)).Derivation [(n, false), (n + 1, true)] := .mem hstep
        let d_res := CNF.Derivation.resolvent n d_left d_right
          List.mem_cons_self List.mem_cons_self
        have hres_eq : Clause.resolvent [(n, true)] [(n, false), (n + 1, true)] n =
            [(n + 1, true)] := by
          simp [Clause.resolvent]
        refine ⟨hres_eq ▸ d_res, ?_, ?_, ?_⟩
        · rw [derivationMaxWidth_cast]
          simp only [d_res, derivationMaxWidth, d_left, d_right, maxWidth_derivationMono]
          have hw_res : Clause.width (Clause.resolvent [(n, true)] [(n, false), (n + 1, true)] n) ≤
              2 := by
            rw [hres_eq]; simp [Clause.width]
          have hw_r : Clause.width [(n, false), (n + 1, true)] ≤ 2 :=
            (List.toFinset_card_le _).trans (by simp)
          omega
        · rw [derivationSize_cast]
          have hsz_mono : d_left.size = dn.size := by
            have h1 := two_mul_derivationLeafCount d_left
            have h2 := two_mul_derivationLeafCount dn
            have h3 : derivationLeafCount d_left = derivationLeafCount dn :=
              leafCount_derivationMono hsub dn
            omega
          simp only [d_res, d_right, CNF.Derivation.size_resolvent, CNF.Derivation.size_mem]
          omega
        · rw [derivationToDecisionTree_cast]
          simp only [d_res, d_right, d_left, CNF.Derivation.toDecisionTree, DecisionTree.depth_node,
            DecisionTree.depth_leaf, hdt_mono]
          omega
    obtain ⟨dk, hwk, hsk, hdk⟩ := hchain k
    let φ : CNF ℕ := [(k, false)] :: chainClauses k
    let dk' : φ.Derivation [(k, true)] :=
      derivationMono (fun _ h => List.mem_cons_of_mem [(k, false)] h) dk
    let d_end : φ.Derivation [(k, false)] := .mem List.mem_cons_self
    let d_fin := CNF.Derivation.resolvent k dk' d_end List.mem_cons_self List.mem_cons_self
    have hnil_eq : Clause.resolvent [(k, true)] [(k, false)] k = [] := by
      simp [Clause.resolvent]
    refine ⟨φ, hnil_eq ▸ d_fin, ?_, ?_, ?_⟩
    · rw [derivationMaxWidth_cast]
      simp only [d_fin, derivationMaxWidth, dk', d_end, maxWidth_derivationMono]
      have hw0 : Clause.width (Clause.resolvent [(k, true)] [(k, false)] k) = 0 := by
        rw [hnil_eq]; rfl
      have hw1 : Clause.width [(k, false)] ≤ 2 := (List.toFinset_card_le _).trans (by simp)
      omega
    · rw [derivationSize_cast]
      have hsz_mono : dk'.size = dk.size := by
        have h1 := two_mul_derivationLeafCount dk'
        have h2 := two_mul_derivationLeafCount dk
        have h3 : derivationLeafCount dk' = derivationLeafCount dk :=
          leafCount_derivationMono (fun _ h => List.mem_cons_of_mem [(k, false)] h) dk
        omega
      simp only [d_fin, d_end, CNF.Derivation.size_resolvent, CNF.Derivation.size_mem]
      omega
    · rw [derivationToDecisionTree_cast]
      simp only [d_fin, d_end, dk', CNF.Derivation.toDecisionTree, DecisionTree.depth_node,
        DecisionTree.depth_leaf, hdt_mono]
      omega

/-! ### DPLL tree to width- and size-bounded tree-like derivation -/

/-- Strengthened version of `FindsFalsifiedClause.exists_derivation` that also bounds the
maximum clause width of the resulting tree-like derivation by `π.length + t.depth`. -/
theorem exists_derivation_of_eval_width (φ : CNF V) :
    ∀ (t : DecisionTree V (Clause V)) (π : List (Literal V)),
      (∀ v, (v, true) ∈ π → (v, false) ∉ π) →
      (∀ σ : V → Bool, (∀ l ∈ π, σ l.1 = l.2) → t.eval σ ∈ φ ∧ (t.eval σ).eval σ = false) →
      ∃ (c : Clause V) (d : φ.Derivation c),
        (∀ l ∈ c, (l.1, !l.2) ∈ π) ∧
        d.size + 1 ≤ 2 * t.leafCount ∧
        derivationMaxWidth d ≤ π.length + t.depth
  | .leaf c, π, hπ, ht => by
    let σ₀ : V → Bool := fun x => decide ((x, true) ∈ π)
    have hσ₀ : ∀ l ∈ π, σ₀ l.1 = l.2 := by
      rintro ⟨x, _ | _⟩ hl
      · simpa [σ₀] using fun h => hπ x h hl
      · simpa [σ₀] using hl
    have hc_sub : ∀ l ∈ c, (l.1, !l.2) ∈ π := by
      rintro ⟨u, a⟩ hl
      by_contra hna
      have hext : ∀ l ∈ π, Function.update σ₀ u a l.1 = l.2 := by
        rintro ⟨x, a'⟩ hl'
        by_cases hxu : x = u
        · subst hxu
          rw [Function.update_self]
          cases a <;> cases a' <;> simp_all
        · rw [Function.update_of_ne hxu]
          exact hσ₀ _ hl'
      have := (Clause.eval_eq_false_iff _ c).1 (ht _ hext).2 _ hl
      simp at this
    refine ⟨c, .mem (ht σ₀ hσ₀).1, hc_sub, le_rfl, ?_⟩
    simp only [derivationMaxWidth, DecisionTree.depth_leaf, add_zero]
    have hcard : c.width ≤ π.toFinset.card := by
      refine Finset.card_le_card_of_injOn (fun l => (l.1, !l.2))
        (fun l hl => List.mem_toFinset.2 (hc_sub l (List.mem_toFinset.1 hl))) ?_
      rintro ⟨u₁, b₁⟩ _ ⟨u₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      cases b₁ <;> cases b₂ <;> simp_all
    exact hcard.trans (List.toFinset_card_le π)
  | .node u t₀ t₁, π, hπ, ht => by
    have hcount : t₀.leafCount + t₁.leafCount = (DecisionTree.node u t₀ t₁).leafCount := rfl
    have hd₀ : t₀.depth ≤ (DecisionTree.node u t₀ t₁).depth := by simp; omega
    have hd₁ : t₁.depth ≤ (DecisionTree.node u t₀ t₁).depth := by simp; omega
    by_cases hu₁ : (u, true) ∈ π
    · obtain ⟨c, d, hc, hsize, hmw⟩ := exists_derivation_of_eval_width φ t₁ π hπ fun σ hσ => by
        simpa [DecisionTree.eval, hσ _ hu₁] using ht σ hσ
      exact ⟨c, d, hc, by omega, hmw.trans (by omega)⟩
    by_cases hu₀ : (u, false) ∈ π
    · obtain ⟨c, d, hc, hsize, hmw⟩ := exists_derivation_of_eval_width φ t₀ π hπ fun σ hσ => by
        simpa [DecisionTree.eval, hσ _ hu₀] using ht σ hσ
      exact ⟨c, d, hc, by omega, hmw.trans (by omega)⟩
    have hπ' (s : Bool) (hs : (u, !s) ∉ π) :
        ∀ v, (v, true) ∈ (u, s) :: π → (v, false) ∉ (u, s) :: π := by
      intro v hv hv'
      rcases List.mem_cons.1 hv with h | h <;> rcases List.mem_cons.1 hv' with h' | h'
      · cases h.trans h'.symm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hs h'
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'; exact hs h
      · exact hπ v h h'
    obtain ⟨c₀, d₀, hc₀, hsize₀, hmw₀⟩ :=
      exists_derivation_of_eval_width φ t₀ ((u, false) :: π) (hπ' false hu₁) fun σ hσ => by
        have hσu : σ u = false := hσ _ List.mem_cons_self
        simpa [DecisionTree.eval, hσu] using ht σ fun l hl => hσ l (List.mem_cons_of_mem _ hl)
    obtain ⟨c₁, d₁, hc₁, hsize₁, hmw₁⟩ :=
      exists_derivation_of_eval_width φ t₁ ((u, true) :: π) (hπ' true hu₀) fun σ hσ => by
        have hσu : σ u = true := hσ _ List.mem_cons_self
        simpa [DecisionTree.eval, hσu] using ht σ fun l hl => hσ l (List.mem_cons_of_mem _ hl)
    have hc₀' : ∀ l ∈ c₀, l ≠ (u, true) → (l.1, !l.2) ∈ π := fun l hl hne =>
      Literal.negate_mem_of_mem_cons (s := false) (hc₀ l hl) hne
    have hc₁' : ∀ l ∈ c₁, l ≠ (u, false) → (l.1, !l.2) ∈ π := fun l hl hne =>
      Literal.negate_mem_of_mem_cons (s := true) (hc₁ l hl) hne
    have hlen_bound : ∀ d_sub : ℕ, d_sub ≤ max t₀.depth t₁.depth →
        ((u, false) :: π).length + d_sub ≤ π.length + (DecisionTree.node u t₀ t₁).depth := by
      intro d_sub hds
      simp only [List.length_cons, DecisionTree.depth_node]
      omega
    by_cases hv₀ : (u, true) ∈ c₀
    · by_cases hv₁ : (u, false) ∈ c₁
      · have hres_sub : ∀ l ∈ c₀.resolvent c₁ u, (l.1, !l.2) ∈ π := fun l hl => by
          rcases Clause.mem_resolvent.1 hl with ⟨hl, hne⟩ | ⟨hl, hne⟩
          exacts [hc₀' l hl hne, hc₁' l hl hne]
        refine ⟨c₀.resolvent c₁ u, .resolvent u d₀ d₁ hv₀ hv₁, hres_sub, ?_, ?_⟩
        · rw [CNF.Derivation.size_resolvent]; omega
        · simp only [derivationMaxWidth]
          have hcard : (c₀.resolvent c₁ u).width ≤ π.toFinset.card := by
            refine Finset.card_le_card_of_injOn (fun l => (l.1, !l.2))
              (fun l hl => List.mem_toFinset.2 (hres_sub l (List.mem_toFinset.1 hl))) ?_
            rintro ⟨v₁, b₁⟩ _ ⟨v₂, b₂⟩ _ heq
            simp only [Prod.mk.injEq] at heq
            cases b₁ <;> cases b₂ <;> simp_all
          have hcw : (c₀.resolvent c₁ u).width ≤ π.length + (DecisionTree.node u t₀ t₁).depth :=
            (hcard.trans (List.toFinset_card_le π)).trans (Nat.le_add_right _ _)
          have hmw₀' : derivationMaxWidth d₀ ≤ π.length + (DecisionTree.node u t₀ t₁).depth :=
            hmw₀.trans (hlen_bound _ (le_max_left _ _))
          have hmw₁' : derivationMaxWidth d₁ ≤ π.length + (DecisionTree.node u t₀ t₁).depth :=
            hmw₁.trans (hlen_bound _ (le_max_right _ _))
          exact max_le hcw (max_le hmw₀' hmw₁')
      · exact ⟨c₁, d₁, fun l hl => hc₁' l hl fun h => hv₁ (h ▸ hl), by omega,
          hmw₁.trans (hlen_bound _ (le_max_right _ _))⟩
    · exact ⟨c₀, d₀, fun l hl => hc₀' l hl fun h => hv₀ (h ▸ hl), by omega,
        hmw₀.trans (hlen_bound _ (le_max_left _ _))⟩

/-- A DPLL tree of depth `d` finding a falsified clause of `φ` yields a tree-like refutation of
size `< 2 * 2^d` and maximum clause width `≤ d`. -/
theorem findsFalsifiedClause_exists_derivation_width {φ : CNF V}
    {t : DecisionTree V (Clause V)} (ht : t.FindsFalsifiedClause φ) :
    ∃ d : φ.Derivation [], d.size + 1 ≤ 2 * t.leafCount ∧ derivationMaxWidth d ≤ t.depth := by
  obtain ⟨c, d, hc, hsize, hmw⟩ :=
    exists_derivation_of_eval_width φ t [] (by simp) fun σ _ => ht σ
  obtain rfl : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hc l hl
  exact ⟨d, hsize, by simpa using hmw⟩

/-- Collect the negations of all root-to-`none` paths of an `Option`-valued decision tree. -/
@[expose] def nonePathClauses {α : Type*} :
    DecisionTree V (Option α) → List (Literal V) → CNF V
  | .leaf none, π => [π.map Std.Sat.Literal.negate]
  | .leaf (some _), _ => []
  | .node u t₀ t₁, π =>
    nonePathClauses t₀ ((u, false) :: π) ++ nonePathClauses t₁ ((u, true) :: π)

/-- Relabel every `some i` leaf of a `SearchCNF` decision tree to `φ[i]` and every `none` leaf
to the negated path clause along the branch to that leaf. -/
@[expose] def relabelNoneToClause {n : ℕ} (φ : CNF (Fin n)) :
    DecisionTree (Fin n) (Option (Fin φ.length)) → List (Literal (Fin n)) →
      DecisionTree (Fin n) (Clause (Fin n))
  | .leaf none, π => .leaf (π.map Std.Sat.Literal.negate)
  | .leaf (some i), _ => .leaf (φ[i.val]'i.isLt)
  | .node u t₀ t₁, π =>
    .node u (relabelNoneToClause φ t₀ ((u, false) :: π))
      (relabelNoneToClause φ t₁ ((u, true) :: π))

theorem depth_relabelNoneToClause {n : ℕ} (φ : CNF (Fin n))
    (t : DecisionTree (Fin n) (Option (Fin φ.length))) (π : List (Literal (Fin n))) :
    (relabelNoneToClause φ t π).depth = t.depth := by
  induction t generalizing π with
  | leaf o => cases o <;> rfl
  | node u t₀ t₁ ih₀ ih₁ =>
    simp [relabelNoneToClause, DecisionTree.depth_node, ih₀, ih₁]

omit [DecidableEq V] in
/-- For an assignment `σ` consistent with `π`, `nonePathClauses t π` is satisfied by `σ` iff
`t.eval σ` is `some`. -/
theorem eval_nonePathClauses_iff {α : Type*} (t : DecisionTree V (Option α)) :
    ∀ (π : List (Literal V)) (σ : V → Bool),
      (∀ l ∈ π, σ l.1 = l.2) →
      ((nonePathClauses t π).eval σ = true ↔ (t.eval σ).isSome = true) := by
  induction t with
  | leaf o =>
    intro π σ hπ
    cases o with
    | none =>
      simp only [nonePathClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
        DecisionTree.eval_leaf, Option.isSome_none, Bool.false_eq_true, iff_false]
      intro htrue
      obtain ⟨l, hl, hσl⟩ := (Clause.eval_eq_true_iff σ _).1 htrue
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      have h1 := hπ l' hl'
      obtain ⟨u, b⟩ := l'
      simp only [Std.Sat.Literal.negate] at hσl
      cases b <;> simp_all
    | some a =>
      simp [nonePathClauses]
  | node u t₀ t₁ ih₀ ih₁ =>
    intro π σ hπ
    have hsat_off : ∀ {t' : DecisionTree V (Option α)} {π' : List (Literal V)},
        (∃ l ∈ π', σ l.1 ≠ l.2) → (nonePathClauses t' π').eval σ = true := by
      intro t'
      induction t' with
      | leaf o =>
        intro π' ⟨⟨v, b⟩, hmem, hne⟩
        cases o with
        | some _ => rfl
        | none =>
          simp only [nonePathClauses, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
            Clause.eval_eq_true_iff, List.mem_map]
          refine ⟨(v, !b), ⟨(v, b), hmem, rfl⟩, ?_⟩
          cases hσv : σ v <;> cases b <;> simp_all
      | node v l r ihl ihr =>
        intro π' ⟨lit, hmem, hne⟩
        simp only [nonePathClauses, CNF.eval_append, Bool.and_eq_true]
        exact ⟨ihl ⟨lit, List.mem_cons_of_mem _ hmem, hne⟩,
          ihr ⟨lit, List.mem_cons_of_mem _ hmem, hne⟩⟩
    simp only [nonePathClauses, CNF.eval_append, Bool.and_eq_true, DecisionTree.eval_node]
    cases hu : σ u
    · have h1 : (nonePathClauses t₁ ((u, true) :: π)).eval σ = true :=
        hsat_off ⟨(u, true), List.mem_cons_self, by simp [hu]⟩
      simp only [h1, and_true, Bool.cond_false]
      exact ih₀ ((u, false) :: π) σ fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl'
        · exact hu
        · exact hπ l hl'
    · have h0 : (nonePathClauses t₀ ((u, false) :: π)).eval σ = true :=
        hsat_off ⟨(u, false), List.mem_cons_self, by simp [hu]⟩
      simp only [h0, true_and, Bool.cond_true]
      exact ih₁ ((u, true) :: π) σ fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl'
        · exact hu
        · exact hπ l hl'

private theorem eval_relabelNoneToClause_aux {n : ℕ} (φ : CNF (Fin n))
    (t : DecisionTree (Fin n) (Option (Fin φ.length))) :
    ∀ (π : List (Literal (Fin n))) (σ : Fin n → Bool),
      (∀ l ∈ π, σ l.1 = l.2) →
      (∀ i, t.eval σ = some i → (φ[i.val]'i.isLt).eval σ = false) →
      (relabelNoneToClause φ t π).eval σ ∈ φ ++ nonePathClauses t π ∧
      ((relabelNoneToClause φ t π).eval σ).eval σ = false := by
  induction t with
  | leaf o =>
    intro π σ hπ hsound
    cases o with
    | none =>
      simp only [relabelNoneToClause, DecisionTree.eval_leaf, nonePathClauses, List.mem_append,
        List.mem_singleton, or_true, true_and]
      rw [Clause.eval_eq_false_iff]
      intro l hl
      obtain ⟨⟨u, b⟩, hmem, rfl⟩ := List.mem_map.1 hl
      have h1 := hπ (u, b) hmem
      cases b <;> simp_all [Std.Sat.Literal.negate]
    | some i =>
      refine ⟨List.mem_append_left _ (List.getElem_mem i.isLt), hsound i rfl⟩
  | node u t₀ t₁ ih₀ ih₁ =>
    intro π σ hπ hsound
    simp only [relabelNoneToClause, DecisionTree.eval_node, nonePathClauses]
    cases hu : σ u
    · simp only [Bool.cond_false]
      have hrec := ih₀ ((u, false) :: π) σ (fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl'
        · exact hu
        · exact hπ l hl') (fun i hi => hsound i (by simp [DecisionTree.eval_node, hu, hi]))
      refine ⟨?_, hrec.2⟩
      rcases List.mem_append.1 hrec.1 with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_left _ h2)
    · simp only [Bool.cond_true]
      have hrec := ih₁ ((u, true) :: π) σ (fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl'
        · exact hu
        · exact hπ l hl') (fun i hi => hsound i (by simp [DecisionTree.eval_node, hu, hi]))
      refine ⟨?_, hrec.2⟩
      rcases List.mem_append.1 hrec.1 with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_append_right _ h2)

theorem findsFalsifiedClause_relabelNoneToClause {n : ℕ} (φ : CNF (Fin n))
    (t : DecisionTree (Fin n) (Option (Fin φ.length)))
    (hsound : ∀ σ i, t.eval σ = some i → (φ[i.val]'i.isLt).eval σ = false) :
    (relabelNoneToClause φ t []).FindsFalsifiedClause (φ ++ nonePathClauses t []) :=
  fun σ => eval_relabelNoneToClause_aux φ t [] σ (by simp) (hsound σ)

end CentroidDecomposition

end CslibFrontier.Logics.Propositional.Resolution
