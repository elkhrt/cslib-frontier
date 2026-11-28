module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import CslibFrontier.Logics.Propositional.ResXor.Restriction

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Width Lifting and Quadratic Size Lower Bounds for `Res(⊕)`

Linear-algebraic and proof-complexity lower bounds for `Res(⊕)`:

- Subspace-sequence multiplicity lemma (`exists_ne_zero_card_mem_subspace_ge_finrank`): any sequence
  of subspaces starting at `⊥`, growing by at most one vector per step, and ending at dimension `k`
  has a nonzero vector belonging to at least `k` subspaces.
- Lifting resolution width to parity decision DAG width and `Res(⊕)` width
  (`parityDAG_width_ge_of_resolution_width`, `lifting_resolution_width_to_resXor_width`).
- Quadratic `w * (w + 1) / 2` lower bound on unrestricted `Res(⊕)` refutation size
  (`parityDAG_size_ge_quadratic_of_resolution_width`,
  `resXor_size_ge_quadratic_of_resolution_width`).
-/

public section

namespace CslibFrontier.Logics.Propositional.ResXor

open Cslib.Logic.PL

local instance instFactPrimeTwoQuad : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Subspace sequence multiplicity lemma -/

section SubspaceSequence

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Adding a one-dimensional span to `A` increases `finrank ((A ⊔ K·x) ⊓ B)` by at most `1`. -/
private theorem finrank_sup_span_singleton_inf_le (A B : Submodule K E) (x : E) :
    Module.finrank K ↥((A ⊔ Submodule.span K {x}) ⊓ B) ≤
      Module.finrank K ↥(A ⊓ B) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ Submodule.span K {x}) B
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h3 : Module.finrank K ↥(A ⊔ B) ≤ Module.finrank K ↥((A ⊔ Submodule.span K {x}) ⊔ B) :=
    Submodule.finrank_mono (sup_le_sup_right le_sup_left B)
  have h4 : Module.finrank K ↥(A ⊔ Submodule.span K {x}) ≤ Module.finrank K A + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span K {x})
    have hspan : Module.finrank K ↥(Submodule.span K {x}) ≤ 1 := by
      by_cases hx0 : x = 0
      · rw [hx0, Submodule.span_zero_singleton, finrank_bot]
        exact Nat.zero_le 1
      · rw [finrank_span_singleton hx0]
    omega
  omega

/-- If `U ≤ W` and `finrank W ≤ finrank U + 1`, then `W ≤ U ⊔ span {y}` for some `y`. -/
private theorem exists_le_sup_span_singleton_of_finrank_le_succ {U W : Submodule K E}
    (hUW : U ≤ W) (hfin : Module.finrank K W ≤ Module.finrank K U + 1) :
    ∃ y : E, W ≤ U ⊔ Submodule.span K {y} := by
  by_cases hle : W ≤ U
  · exact ⟨0, hle.trans le_sup_left⟩
  · have hnot : ∃ y ∈ W, y ∉ U := IsConcreteLE.not_le_iff_exists.1 hle
    obtain ⟨y, hyW, hyU⟩ := hnot
    have hlt : U < U ⊔ Submodule.span K {y} :=
      lt_of_le_of_ne le_sup_left fun heq => hyU (heq ▸ Submodule.mem_sup_right
        (Submodule.subset_span rfl))
    have hsub : U ⊔ Submodule.span K {y} ≤ W :=
      sup_le hUW ((Submodule.span_singleton_le_iff_mem y W).2 hyW)
    have hlt_fin : Module.finrank K U < Module.finrank K ↥(U ⊔ Submodule.span K {y}) :=
      Submodule.finrank_lt_finrank_of_lt hlt
    have hle_fin : Module.finrank K ↥(U ⊔ Submodule.span K {y}) ≤ Module.finrank K W :=
      Submodule.finrank_mono hsub
    have heq : U ⊔ Submodule.span K {y} = W :=
      Submodule.eq_of_le_of_finrank_eq hsub (by omega)
    exact ⟨y, heq.symm.le⟩

/-- if `V₀ = ⊥`, each `V_{i+1} ≤ V_i ⊔ K·x_i`, and
`0 < finrank K (V_{s-1})`, then there exists a nonzero vector `x ∈ E` belonging to at least
`finrank K (V_{s-1})` of the subspaces `V_0, …, V_{s-1}`. -/
theorem exists_ne_zero_card_mem_subspace_ge_finrank_of_pos :
    ∀ (k : ℕ), 0 < k →
      ∀ {s : ℕ} (hs : 0 < s) (V : Fin s → Submodule K E),
        V ⟨0, hs⟩ = ⊥ →
        (∀ i : Fin s, (hi : i.val + 1 < s) →
          ∃ x : E, V ⟨i.val + 1, hi⟩ ≤ V i ⊔ Submodule.span K {x}) →
        Module.finrank K (V ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) = k →
        ∃ x : E, x ≠ 0 ∧ k ≤ Nat.card {i : Fin s // x ∈ V i} := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    classical
    intro hkpos s hs V hV0 hstep hVk
    set last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    by_cases hk1 : k = 1
    · subst hk1
      have hne : V last ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hVk
        omega
      obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨x, hx0, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Finset.card_pos.2 ⟨last, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxV⟩⟩
    have hk2 : 2 ≤ k := by omega
    let V' : Fin s → Submodule K E := fun i => V i ⊓ V last
    have hV'0 : V' ⟨0, hs⟩ = ⊥ := by simp [V', hV0]
    have hV'last : Module.finrank K (V' last) = k :=
      (LinearEquiv.ofEq _ _ (inf_idem (V last))).finrank_eq.trans hVk
    have hV'step_fin : ∀ i : Fin s, (hi : i.val + 1 < s) →
        Module.finrank K (V' ⟨i.val + 1, hi⟩) ≤ Module.finrank K (V' i) + 1 := fun i hi => by
      obtain ⟨x, hx⟩ := hstep i hi
      have hsub : V' ⟨i.val + 1, hi⟩ ≤ (V i ⊔ Submodule.span K {x}) ⊓ V last :=
        inf_le_inf_right (V last) hx
      exact (Submodule.finrank_mono hsub).trans (finrank_sup_span_singleton_inf_le (V i) (V last) x)
    have hV'step : ∀ i : Fin s, (hi : i.val + 1 < s) →
        ∃ y : E, V' ⟨i.val + 1, hi⟩ ≤ V' i ⊔ Submodule.span K {y} := fun i hi => by
      obtain ⟨x, hx⟩ := hstep i hi
      have hsub : V' ⟨i.val + 1, hi⟩ ≤ (V i ⊔ Submodule.span K {x}) ⊓ V last :=
        inf_le_inf_right (V last) hx
      obtain ⟨y, hy⟩ := exists_le_sup_span_singleton_of_finrank_le_succ
        (U := V' i) (W := (V i ⊔ Submodule.span K {x}) ⊓ V last)
        (inf_le_inf_right (V last) le_sup_left) (finrank_sup_span_singleton_inf_le (V i) (V last) x)
      exact ⟨y, hsub.trans hy⟩
 -- Find the smallest index `j` with `k - 1 ≤ finrank (V' j)`.
    have hex_ge : ∃ n : ℕ, ∃ hn : n < s, k - 1 ≤ Module.finrank K (V' ⟨n, hn⟩) :=
      ⟨s - 1, Nat.sub_lt hs Nat.one_pos, by
        change k - 1 ≤ Module.finrank K (V' last)
        rw [hV'last]; omega⟩
    set jval := Nat.find hex_ge with hjval_def
    have hspec_j := Nat.find_spec hex_ge
    rw [← hjval_def] at hspec_j
    obtain ⟨hjlt, hjge⟩ := hspec_j
    have hjpos : 0 < jval := by
      by_contra h0
      have hjeq : jval = 0 := by omega
      have hfin0 : Module.finrank K (V' ⟨jval, hjlt⟩) = 0 := by
        have : (⟨jval, hjlt⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext hjeq
        rw [this, hV'0, finrank_bot]
      omega
    have hjprev_lt : Module.finrank K (V' ⟨jval - 1, by omega⟩) < k - 1 := by
      by_contra hge
      push Not at hge
      have hmin := Nat.find_min hex_ge (m := jval - 1) (by omega)
      exact hmin ⟨by omega, hge⟩
    have hj_eq : Module.finrank K (V' ⟨jval, hjlt⟩) = k - 1 := by
      have hstep1 := hV'step_fin ⟨jval - 1, by omega⟩ (by change jval - 1 + 1 < s; omega)
      have heq : (⟨jval - 1 + 1, by omega⟩ : Fin s) = ⟨jval, hjlt⟩ := Fin.ext (by dsimp; omega)
      rw [heq] at hstep1
      omega
    have hj_lt_last : jval < s - 1 := by
      by_contra hge
      have hjeq : (⟨jval, hjlt⟩ : Fin s) = last := Fin.ext (by dsimp [last]; omega)
      rw [hjeq, hV'last] at hj_eq
      omega
 -- Apply IH to `V'` restricted to `Fin (jval + 1)`.
    let Vpref : Fin (jval + 1) → Submodule K E := fun i => V' ⟨i.val, by omega⟩
    obtain ⟨x, hx0, hxcard⟩ := ih (k - 1) (by omega) (by omega) (Nat.succ_pos jval) Vpref
      (by simpa [Vpref] using hV'0)
      (fun i hi => hV'step ⟨i.val, by omega⟩ (by change i.val + 1 < s; omega))
      (by
        have heq : (⟨jval + 1 - 1, by omega⟩ : Fin s) = ⟨jval, hjlt⟩ := Fin.ext rfl
        simpa [Vpref, heq] using hj_eq)
    have hxcard' : k - 1 ≤ (Finset.univ.filter fun i : Fin (jval + 1) => x ∈ Vpref i).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hxcard
      convert hxcard
 -- Since `k - 1 ≥ 1`, `x ∈ V' r ≤ V last` for some `r ≤ jval`.
    have hnonempty : (Finset.univ.filter fun i : Fin (jval + 1) => x ∈ Vpref i).Nonempty :=
      Finset.card_pos.1 (by omega)
    obtain ⟨r, hr⟩ := hnonempty
    have hx_last : x ∈ V last := ((Finset.mem_filter.1 hr).2).2
 -- Embed the `≥ k - 1` matching indices of `Fin (jval + 1)` into `Fin s`, plus `last`.
    let emb : Fin (jval + 1) ↪ Fin s :=
      ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (congrArg (Fin.val : Fin s → ℕ) h)⟩
    let S₁ := (Finset.univ.filter fun i : Fin (jval + 1) => x ∈ Vpref i).map emb
    have hS₁_sub : S₁ ⊆ Finset.univ.filter fun i : Fin s => x ∈ V i := by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_filter.1 ha).2).1⟩
    have hlast_not : last ∉ S₁ := by
      intro hmem
      obtain ⟨a, _, ha⟩ := Finset.mem_map.1 hmem
      have hval : a.val = s - 1 := congrArg Fin.val ha
      have ha_lt : a.val < jval + 1 := a.isLt
      omega
    have hins_sub : insert last S₁ ⊆ Finset.univ.filter fun i : Fin s => x ∈ V i :=
      Finset.insert_subset_iff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hx_last⟩, hS₁_sub⟩
    refine ⟨x, hx0, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_ins : (Finset.univ.filter fun i : Fin (jval + 1) => x ∈ Vpref i).card + 1 ≤
        (Finset.univ.filter fun i : Fin s => x ∈ V i).card := by
      have hle := Finset.card_le_card hins_sub
      rw [Finset.card_insert_of_notMem hlast_not, Finset.card_map] at hle
      exact hle
    have hcard_eq : (Finset.univ.filter fun i : Fin s => x ∈ V i).card =
        (Finset.univ.filter (fun x_1 : Fin s => x ∈ V x_1)).card := by congr 1
    omega

/-- over any field `K` and nontrivial finite-dimensional vector space `E` (in
particular `Fin n → K` with `n ≥ 1`), if `V₀ = ⊥` and each `V_{i+1} ≤ V_i ⊔ K·x_i`, then some
nonzero vector `x ∈ E` belongs to at least `finrank K (V_{s-1})` of the subspaces. -/
theorem exists_ne_zero_card_mem_subspace_ge_finrank [Nontrivial E] {s : ℕ} (hs : 0 < s)
    (V : Fin s → Submodule K E) (hV0 : V ⟨0, hs⟩ = ⊥)
    (hstep : ∀ i : Fin s, (hi : i.val + 1 < s) →
      ∃ x : E, V ⟨i.val + 1, hi⟩ ≤ V i ⊔ Submodule.span K {x}) :
    ∃ x : E, x ≠ 0 ∧
      Module.finrank K (V ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤
        Nat.card {i : Fin s // x ∈ V i} := by
  by_cases hk0 : Module.finrank K (V ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) = 0
  · obtain ⟨x, hx⟩ := exists_ne (0 : E)
    exact ⟨x, hx, by omega⟩
  · exact exists_ne_zero_card_mem_subspace_ge_finrank_of_pos _ (Nat.pos_of_ne_zero hk0)
      hs V hV0 hstep rfl

end SubspaceSequence

/-! ### Resolution width lifts to `Res(⊕)` width -/

section WidthLifting

variable {m ℓ : ℕ} {g : Gadget ℓ}

/-- Helper: given a satisfiable linear system `Φ` with solution `x`, closure `S = Cl(L(Φ))`,
a superset of blocks `S' ⊇ S`, and target unlifted values `target : Fin m → Bool` agreeing with
`inducedFull g x` on `S`, there exists a solution `x'` of `Φ` whose induced assignment agrees
with `target` on all of `S'`. -/
private theorem exists_sol_agreeing_on_superset (hg : IsOneStifling g)
    {Φ : LinSys (Fin m × Fin ℓ)} {x : Fin m × Fin ℓ → ZMod 2} (hx : Φ.Satisfies x)
    (S' : Finset (Fin m)) (_hSS' : closure Φ.forms ⊆ S')
    (target : Fin m → Bool)
    (hagree : ∀ i ∈ closure Φ.forms, inducedFull g x i = target i) :
    ∃ x' : Fin m × Fin ℓ → ZMod 2,
      Φ.Satisfies x' ∧ ∀ i ∈ S', inducedFull g x' i = target i := by
  classical
  set S := closure Φ.forms
  set V := Φ.spanForms
  set W := V.map (removeBlocksLM S)
  set r := Module.finrank (ZMod 2) W
  have hS_eq : S = closureSubspace V := by
    change closure Φ.forms = closureSubspace Φ.spanForms
    rw [closure_eq_closureSubspace, LinSys.spanForms_eq_span]
  have hsafe : IsSafeSubspace W := by
    change IsSafeSubspace (V.map (removeBlocksLM S))
    rw [hS_eq]
    exact isSafeSubspace_map_closureSubspace V
  obtain ⟨b, piv, hinj, hpiv⟩ := hsafe
  have hpiv_not_S : ∀ t : Fin r, (piv t).1 ∉ S := fun t htS => by
    obtain ⟨f, _, hfeq⟩ := (b t).2
    have h0 := congrFun hfeq (piv t)
    simp only [removeBlocksLM_apply, removeBlocks_apply_of_mem htS] at h0
    have h1 := hpiv t t
    simp only [↓reduceIte] at h1
    exact one_ne_zero (h1.symm.trans h0.symm)
  let P : Finset (Fin m) := Finset.univ.image fun t : Fin r => (piv t).1
  have hblock_t : ∀ i : Fin m, i ∈ P → ∃ t : Fin r, (piv t).1 = i := fun i hi => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hi
    exact ⟨t, ht⟩
 -- For each `t : Fin r`, stifle block `(piv t).1` off `(piv t).2` to force `target (piv t).1`.
  have hstifle : ∀ t : Fin r, ∃ z : Fin ℓ → Bool,
      ∀ y : Fin ℓ → Bool, (∀ j, j ≠ (piv t).2 → y j = z j) → g y = target (piv t).1 :=
    fun t => hg.2 (piv t).2 (target (piv t).1)
  choose zStifle hzStifle using hstifle
 -- For every block `i`, pick a preimage of `target i`.
  have hpre : ∀ i : Fin m, ∃ z : Fin ℓ → Bool, g z = target i := fun i =>
    hg.exists_eval_eq (target i)
  choose zPre hzPre using hpre
 -- Lift each basis form `b t` to `(gLift t, aLift t) ∈ Φ.spanEqs`.
  have hlift_eq : ∀ t : Fin r, ∃ (g_t : LinForm (Fin m × Fin ℓ)) (a_t : ZMod 2),
      (g_t, a_t) ∈ Φ.spanEqs ∧ removeBlocks S g_t = (b t).1 := fun t => by
    obtain ⟨f, hfV, hfeq⟩ := (b t).2
    change f ∈ Φ.spanForms at hfV
    rw [← LinSys.map_fst_spanEqs Φ] at hfV
    obtain ⟨⟨g_t, a_t⟩, hmem, hfg⟩ := hfV
    dsimp at hfg
    subst hfg
    rw [removeBlocksLM_apply] at hfeq
    exact ⟨g_t, a_t, hmem, hfeq⟩
  choose gLift aLift hgLift_mem hgLift_rem using hlift_eq
 -- Set all non-pivot variables first.
  let base : Fin m × Fin ℓ → ZMod 2 := fun p =>
    if p.1 ∈ S then x p
    else if hp : p.1 ∈ P then
      let t := (hblock_t p.1 hp).choose
      if p.2 = (piv t).2 then 0 else boolToF2 (zStifle t p.2)
    else boolToF2 (zPre p.1 p.2)
 -- Now set each pivot coordinate `piv t` to solve `(gLift t, aLift t)`.
  let x' : Fin m × Fin ℓ → ZMod 2 := fun p =>
    if hp : p.1 ∈ P then
      let t := (hblock_t p.1 hp).choose
      if p.2 = (piv t).2 then
        aLift t + evalForm (gLift t) base
      else base p
    else base p
  have hx'_nonpiv : ∀ q : Fin m × Fin ℓ, (∀ t : Fin r, q ≠ piv t) → x' q = base q := fun q hq => by
    dsimp only [x']
    split_ifs with hp hp2
    · let t := (hblock_t q.1 hp).choose
      have hqt : q = piv t := Prod.ext (hblock_t q.1 hp).choose_spec.symm hp2
      exact absurd hqt (hq t)
    · rfl
    · rfl
  have hx'_piv : ∀ t : Fin r, x' (piv t) = aLift t + evalForm (gLift t) base := fun t => by
    have htP : (piv t).1 ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ t)
    have hch : (hblock_t (piv t).1 htP).choose = t := hinj (hblock_t (piv t).1 htP).choose_spec
    simp [x', htP, hch]
  have hx'_S : ∀ p : Fin m × Fin ℓ, p.1 ∈ S → x' p = x p := fun p hpS => by
    have hpP : p.1 ∉ P := fun hpP => by
      obtain ⟨t, ht⟩ := hblock_t p.1 hpP
      exact hpiv_not_S t (ht ▸ hpS)
    simp [x', base, hpS, hpP]
  have hx'_basis : ∀ t : Fin r, LinEq.Satisfies x' (gLift t, aLift t) := fun t => by
    have hdiff : ∀ q : Fin m × Fin ℓ,
        gLift t q * x' q = gLift t q * base q + if q = piv t then x' (piv t) else 0 := fun q => by
      by_cases hqp : q = piv t
      · subst hqp
        have htP : (piv t).1 ∈ P := Finset.mem_image_of_mem _ (Finset.mem_univ t)
        have htS : (piv t).1 ∉ S := hpiv_not_S t
        have hch : (hblock_t (piv t).1 htP).choose = t := hinj (hblock_t (piv t).1 htP).choose_spec
        have hbase0 : base (piv t) = 0 := by simp [base, htS, htP, hch]
        have hrem := congrFun (hgLift_rem t) (piv t)
        rw [removeBlocks_apply_of_notMem htS] at hrem
        have h1 : gLift t (piv t) = 1 := by rw [hrem, hpiv t t]; simp
        simp [hbase0, h1]
      · simp only [hqp, ↓reduceIte, add_zero]
        by_cases hex : ∃ s : Fin r, q = piv s
        · obtain ⟨s, rfl⟩ := hex
          have hts : t ≠ s := fun h => hqp (h ▸ rfl)
          have hrem := congrFun (hgLift_rem t) (piv s)
          rw [removeBlocks_apply_of_notMem (hpiv_not_S s)] at hrem
          have h0 : gLift t (piv s) = 0 := by
            rw [hrem, hpiv t s]
            simp only [hts, ↓reduceIte]
          simp [h0]
        · push Not at hex
          rw [hx'_nonpiv q hex]
    rw [LinEq.satisfies_iff, evalForm_eq_sum]
    simp_rw [hdiff, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hx'_piv]
    rw [evalForm_eq_sum, add_left_comm, zmod2_add_self, add_zero]
  refine ⟨x', ?_, ?_⟩
  · -- Verify `Φ.Satisfies x'` exactly as in the preceding result.
    intro ⟨f, a⟩ hfa
    have hfW : removeBlocks S f ∈ W :=
      ⟨f, by
        change f ∈ Φ.spanForms
        rw [LinSys.spanForms_eq_span]
        exact Submodule.subset_span (LinSys.mem_forms_iff.2 ⟨a, hfa⟩),
       removeBlocksLM_apply S f⟩
    let coef := b.repr ⟨removeBlocks S f, hfW⟩
    let gcomb : LinForm (Fin m × Fin ℓ) := ∑ t : Fin r, (coef t) • gLift t
    let acomb : ZMod 2 := ∑ t : Fin r, coef t * aLift t
    have hcomb_mem : (gcomb, acomb) ∈ Φ.spanEqs := by
      have heq : (gcomb, acomb) = ∑ t : Fin r, (coef t) • (gLift t, aLift t) := by
        apply Prod.ext
        · rw [Prod.fst_sum]; simp [gcomb]
        · rw [Prod.snd_sum]; simp [acomb]
      rw [heq]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hgLift_mem t)
    have hcomb_sat : LinEq.Satisfies x' (gcomb, acomb) := by
      have heq : (gcomb, acomb) = ∑ t : Fin r, (coef t) • (gLift t, aLift t) := by
        apply Prod.ext
        · rw [Prod.fst_sum]; simp [gcomb]
        · rw [Prod.snd_sum]; simp [acomb]
      rw [heq]
      have hsum : ∀ (I : Finset (Fin r)),
          LinEq.Satisfies x' (∑ t ∈ I, (coef t) • (gLift t, aLift t)) := by
        intro I
        induction I using Finset.induction_on with
        | empty => simp
        | insert t I ht ih =>
          rw [Finset.sum_insert ht]
          exact LinEq.satisfies_add (LinEq.satisfies_smul _ (hx'_basis t)) ih
      exact hsum Finset.univ
    have hdiff_supp : ∀ p : Fin m × Fin ℓ, p.1 ∉ S → (f + gcomb) p = 0 := fun p hpS => by
      have hrep := congrFun (congrArg Subtype.val (b.sum_repr ⟨removeBlocks S f, hfW⟩)) p
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hrep
      have hrem_f : removeBlocks S f p = f p := removeBlocks_apply_of_notMem hpS
      have hrem_g : gcomb p = ∑ t : Fin r, coef t * (b t).1 p := by
        simp only [gcomb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        have := congrFun (hgLift_rem t) p
        rw [removeBlocks_apply_of_notMem hpS] at this
        rw [this]
      rw [Pi.add_apply, hrem_g, hrep, hrem_f, zmod2_add_self]
    have hdiff_eval : evalForm (f + gcomb) x' = evalForm (f + gcomb) x := by
      rw [evalForm_eq_sum, evalForm_eq_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpS : p.1 ∈ S
      · rw [hx'_S p hpS]
      · simp [hdiff_supp p hpS]
    have hfx : evalForm f x = a := hx (f, a) hfa
    have hgx : evalForm gcomb x = acomb := LinSys.satisfies_spanEqs hx hcomb_mem
    have hgy : evalForm gcomb x' = acomb := hcomb_sat
    simp only [evalForm_add, hfx, hgx, hgy] at hdiff_eval
    change evalForm f x' = a
    have h2 := congrArg (· + acomb) hdiff_eval
    simpa [add_assoc] using h2
  · -- Verify `inducedFull g x' i = target i` for every `i ∈ S'`.
    intro i _
    by_cases hiS : i ∈ S
    · have heq : (fun j => f2ToBool (x' (i, j))) = fun j => f2ToBool (x (i, j)) := by
        ext j; rw [hx'_S (i, j) hiS]
      rw [inducedFull_apply, heq, ← inducedFull_apply g x i]
      exact hagree i hiS
    · by_cases hiP : i ∈ P
      · obtain ⟨t, rfl⟩ := hblock_t i hiP
        have hch : (hblock_t (piv t).1 hiP).choose = t := hinj (hblock_t (piv t).1 hiP).choose_spec
        rw [inducedFull_apply]
        refine hzStifle t _ fun j hj => ?_
        have hne : ∀ s : Fin r, ((piv t).1, j) ≠ piv s := fun s hs => by
          have hfst : (piv t).1 = (piv s).1 := by rw [← hs]
          have hst : t = s := hinj hfst
          subst hst
          exact hj (by rw [← hs])
        rw [hx'_nonpiv _ hne]
        simp [base, hiS, hiP, hch, hj]
      · have heq : (fun j => f2ToBool (x' (i, j))) = zPre i := by
          ext j
          simp [x', base, hiS, hiP]
        rw [inducedFull_apply, heq]
        exact hzPre i

/-- if every resolution refutation of `φ` has
width at least `w` (i.e. `w = 0` or `¬ φ.RefutableInWidth (w - 1)`) and `g` is `1`-stifling,
then every parity decision DAG `G` refuting `φ ∘ g` has width at least `w`. -/
theorem parityDAG_width_ge_of_resolution_width (gc : GadgetCNF g) (hg : IsOneStifling g)
    {φ : CNF (Fin m)} {w : ℕ} (hno : ∀ w' < w, ¬ φ.RefutableInWidth w')
    {G : ParityDAG (Fin m × Fin ℓ)} (hG : G.Refutes (liftCNF gc φ)) :
    w ≤ G.width := by
  cases w with
  | zero => exact Nat.zero_le _
  | succ w' =>
    have hno' : ¬ φ.RefutableInWidth w' := hno w' (Nat.lt_succ_self w')
    by_contra hlt
    push Not at hlt
    have hGwidth : ∀ v : G.V, (G.sys v).rank ≤ w' := fun v =>
      (G.rank_sys_le_width v).trans (Nat.le_of_lt_succ hlt)
 -- Define `H` as partial assignments of size `≤ w' + 1` falsifying no width-`≤ w'` derived
 -- clause.
    let WDer (c : Clause (Fin m)) : Prop :=
      ∃ ls, φ.IsProof ls ∧ c ∈ ls ∧ ∀ d ∈ ls, d.width ≤ w'
    let H : Set (Fin m → Option Bool) :=
      {ρ | (partialDom ρ).card ≤ w' + 1 ∧ ∀ c, WDer c → ¬ PartialFalsifies ρ c}
    have hH_empty : emptyPartial ∈ H := by
      refine ⟨by simp, fun c ⟨ls, hp, hc, hw⟩ hf => ?_⟩
      have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
        have := hf l hl; rw [emptyPartial_apply] at this; cases this
      exact hno' ⟨ls, hp, hnil ▸ hc, hw⟩
    have hH_sub : ∀ {ρ₁ ρ₂}, PartialSub ρ₁ ρ₂ → ρ₂ ∈ H → ρ₁ ∈ H := fun hsub hρ₂ =>
      ⟨(Finset.card_le_card hsub.dom_subset).trans hρ₂.1,
        fun c hc hf => hρ₂.2 c hc (hf.mono hsub)⟩
 -- Extension property of `H` up to size `w' + 1`.
    have hH_ext : ∀ ρ ∈ H, (partialDom ρ).card < w' + 1 → ∀ i : Fin m, ρ i = none →
        ∃ a : Bool, Function.update ρ i (some a) ∈ H := by
      intro ρ hρ hcard i hi
      by_contra hnone
      push Not at hnone
      have hdom (a : Bool) : (partialDom (Function.update ρ i (some a))).card ≤ w' + 1 := by
        rw [partialDom_update_some,
          Finset.card_insert_of_notMem (by rw [mem_partialDom_iff, hi]; simp)]
        omega
      have hex (a : Bool) : ∃ c, WDer c ∧ PartialFalsifies (Function.update ρ i (some a)) c ∧
          (i, !a) ∈ c := by
        have hnot := hnone a
        simp only [H, Set.mem_ofPred_eq, hdom a, true_and, not_forall, not_not] at hnot
        obtain ⟨c, hc, hf⟩ := hnot
        refine ⟨c, hc, hf, ?_⟩
        by_contra hni
        refine hρ.2 c hc fun l hl => ?_
        have h1 := hf l hl
        by_cases hli : l.1 = i
        · rcases l with ⟨v, b⟩
          dsimp only at hli; subst hli
          simp only [Function.update_self, Option.some.injEq] at h1
          have hba : b = !a := by cases a <;> cases b <;> simp at h1 ⊢
          exact absurd (hba ▸ hl) hni
        · simpa [Function.update_of_ne hli] using h1
      obtain ⟨c₀, ⟨ls₀, hp₀, hc₀, hw₀⟩, hf₀, hi₀⟩ := hex false
      obtain ⟨c₁, ⟨ls₁, hp₁, hc₁, hw₁⟩, hf₁, hi₁⟩ := hex true
      have hfR : PartialFalsifies ρ (c₀.resolvent c₁ i) := fun l hl => by
        rcases Clause.mem_resolvent.1 hl with ⟨h, hne⟩ | ⟨h, hne⟩
        · have h1 := hf₀ l h
          by_cases hli : l.1 = i
          · rcases l with ⟨v, b⟩; dsimp only at hli; subst hli
            simp only [Function.update_self, Option.some.injEq] at h1
            have hb : b = true := by cases b <;> simp at h1 ⊢
            exact absurd (hb ▸ rfl) hne
          · simpa [Function.update_of_ne hli] using h1
        · have h1 := hf₁ l h
          by_cases hli : l.1 = i
          · rcases l with ⟨v, b⟩; dsimp only at hli; subst hli
            simp only [Function.update_self, Option.some.injEq] at h1
            have hb : b = false := by cases b <;> simp at h1 ⊢
            exact absurd (hb ▸ rfl) hne
          · simpa [Function.update_of_ne hli] using h1
      have hRw : (c₀.resolvent c₁ i).width ≤ w' :=
        (clause_width_le_of_partialFalsifies hfR).trans (Nat.le_of_lt_succ hcard)
      refine hρ.2 (c₀.resolvent c₁ i) ⟨_, (hp₀.append hp₁).resolvent i (List.mem_append_left _ hc₀)
        (List.mem_append_right _ hc₁) hi₀ hi₁, List.mem_cons_self, fun d hd => ?_⟩ hfR
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hRw
      · exact (List.mem_append.1 hd).elim (hw₀ d) (hw₁ d)
 -- `H₀` restricts `H` to size `≤ w'`, forming a genuine `w'`-good set for `φ`.
    let H₀ : Set (Fin m → Option Bool) := {ρ | ρ ∈ H ∧ (partialDom ρ).card ≤ w'}
    have hH₀_good : IsGoodSet φ w' H₀ := by
      refine ⟨⟨hH_empty, by simp⟩, fun ρ hρ => hρ.2, fun ρ hρ c hc hf => ?_, ?_⟩
      · have hcw : c.width ≤ w' := (clause_width_le_of_partialFalsifies hf).trans hρ.2
        exact hρ.1.2 c ⟨[c], CNF.IsProof.nil.mem hc, List.mem_singleton_self _, by simpa using hcw⟩
          hf
      · intro ρ hρ hlt i hi
        obtain ⟨a, ha⟩ := hH_ext ρ hρ.1 (by omega) i hi
        refine ⟨a, ha, ?_⟩
        rw [partialDom_update_some,
          Finset.card_insert_of_notMem (by rw [mem_partialDom_iff, hi]; simp)]
        omega
 -- Inductive extension of `ρ ∈ H` to a finite set `E` with `#(partialDom ρ ∪ E) ≤ w' + 1`.
    have hH_ext_finset : ∀ (E : Finset (Fin m)) (ρ : Fin m → Option Bool),
        ρ ∈ H → (partialDom ρ ∪ E).card ≤ w' + 1 →
        ∃ ρ' ∈ H, PartialSub ρ ρ' ∧ partialDom ρ' = partialDom ρ ∪ E := by
      intro E
      induction E using Finset.induction_on with
      | empty => intro ρ hρ _; exact ⟨ρ, hρ, PartialSub.refl ρ, by simp⟩
      | @insert i E hiE ih =>
        intro ρ hρ hcard
        by_cases hiρ : i ∈ partialDom ρ
        · have hunion : partialDom ρ ∪ insert i E = partialDom ρ ∪ E := by
            ext u; by_cases hu : u = i <;> simp [hu, hiρ]
          rw [hunion] at hcard ⊢
          exact ih ρ hρ hcard
        · have hcard1 : (partialDom ρ ∪ E).card ≤ w' + 1 :=
            (Finset.card_le_card (Finset.union_subset_union_right (Finset.subset_insert i E))).trans
              hcard
          obtain ⟨ρ₁, hρ₁, hsub₁, hdom₁⟩ := ih ρ hρ hcard1
          have hi₁ : ρ₁ i = none := by
            by_contra hne
            have him : i ∈ partialDom ρ₁ :=
              (mem_partialDom_iff ρ₁ i).2 (Option.isSome_iff_ne_none.2 hne)
            rw [hdom₁, Finset.mem_union] at him
            exact him.elim hiρ hiE
          have hlt1 : (partialDom ρ₁).card < w' + 1 := by
            have hnot : i ∉ partialDom ρ₁ := by rw [mem_partialDom_iff, hi₁]; simp
            have hins : (insert i (partialDom ρ₁)).card ≤ w' + 1 := by
              rw [hdom₁, ← Finset.union_insert]; exact hcard
            rw [Finset.card_insert_of_notMem hnot] at hins
            omega
          obtain ⟨a, ha⟩ := hH_ext ρ₁ hρ₁ hlt1 i hi₁
          refine ⟨Function.update ρ₁ i (some a), ha,
            hsub₁.trans (partialSub_update_of_none hi₁ a), ?_⟩
          rw [partialDom_update_some, hdom₁, Finset.union_insert]
 -- Well-founded induction on `G.topo v`: no node `v` can have a solution matching `H` on
 -- `Cl(Φ_v)`.
    have hwalk : ∀ v : G.V,
        ¬ ∃ x : Fin m × Fin ℓ → ZMod 2,
          (G.sys v).Satisfies x ∧
          restrictAssign (inducedFull g x) (closure (G.sys v).forms) ∈ H := by
      have hwalk_aux : ∀ n : ℕ, ∀ v : G.V, G.topo v = n →
          ¬ ∃ x : Fin m × Fin ℓ → ZMod 2,
            (G.sys v).Satisfies x ∧
            restrictAssign (inducedFull g x) (closure (G.sys v).forms) ∈ H := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro v hv_topo
          rintro ⟨x, hx, hcl⟩
          by_cases hsink : G.isSink v = true
          · -- At a sink, apply the preceding result with `H₀` to contradict inconsistency.
            have hcl₀ : restrictAssign (inducedFull g x) (closure (G.sys v).forms) ∈ H₀ :=
              ⟨hcl, by
                rw [partialDom_restrictAssign]
                have hle := closure_card_le_finrank (G.sys v).forms
                rw [← LinSys.spanForms_eq_span, ← LinSys.rank_eq_finrank] at hle
                exact hle.trans (hGwidth v)⟩
            obtain ⟨σ, ρ, hσ, himp, _⟩ :=
              exists_hGood_satisfies_of_closure_mem hg hH₀_good (hGwidth v) hx hcl₀
            obtain ⟨d, hd, hdincon⟩ := hG.2 v hsink
            obtain ⟨C, hCφ, hdC⟩ := (mem_liftCNF_iff gc).1 hd
 -- Since `ρ ∈ H₀`, `ρ` does not falsify `C`, so some total extension `τ` satisfies `C`.
            have hnf : ¬ PartialFalsifies ρ C := hH₀_good.2.2.1 ρ hσ.2.2.1 C hCφ
            have hex_lit : ∃ l ∈ C, ρ l.1 ≠ some (!l.2) := by
              by_contra hall
              push Not at hall
              exact hnf hall
            obtain ⟨l₀, hl₀C, hl₀ρ⟩ := hex_lit
            let τ : Fin m → Bool := fun i =>
              match ρ i with
              | some b => b
              | none => if i = l₀.1 then l₀.2 else false
            have hτC : C.eval τ = true := by
              rw [Clause.eval_eq_true_iff]
              refine ⟨l₀, hl₀C, ?_⟩
              cases hρl : ρ l₀.1 with
              | none => simp [τ, hρl]
              | some b =>
                have hb : b = l₀.2 := by
                  by_contra hne
                  apply hl₀ρ
                  rw [hρl]
                  congr 1
                  exact Bool.eq_not_of_ne hne
                simp [τ, hρl, hb]
 -- Build a lifted assignment `z` off `touchedBlocks σ` inducing `τ` on untouched blocks.
            have hpre : ∀ i : Fin m, ∃ u : Fin ℓ → Bool, g u = τ i :=
              fun i => hg.exists_eval_eq (τ i)
            choose zPre hzPre using hpre
            let z : Fin m × Fin ℓ → ZMod 2 := fun p => boolToF2 (zPre p.1 p.2)
            let y := σ.extend z
            have hy_sys : (G.sys v).Satisfies y :=
              himp y (AffineRestriction.satisfies_toLinSys_extend σ z)
            have hy_ind : inducedFull g y = τ := by
              ext i
              cases hρi : ρ i with
              | some a =>
                have h1 := hσ.induced_eq (AffineRestriction.satisfies_toLinSys_extend σ z) hρi
                simpa [τ, hρi] using h1
              | none =>
                have hnot : i ∉ touchedBlocks σ := by
                  rw [hσ.2.1, mem_partialDom_iff, hρi]; simp
                have heq : (fun j => f2ToBool (y (i, j))) = zPre i := by
                  ext j
                  have hnone : σ.assign (i, j) = none := by
                    by_contra hne
                    exact hnot ((mem_touchedBlocks_iff σ i).2
                      ⟨j, Option.isSome_iff_ne_none.2 hne⟩)
                  dsimp only [y]
                  rw [AffineRestriction.extend_of_none σ z hnone]
                  simp [z]
                rw [inducedFull_apply, heq]
                exact hzPre i
            have hd_true : d.eval (fun p => f2ToBool (y p)) = true := by
              have hlift_true : (liftClause gc C).eval (fun p => f2ToBool (y p)) = true := by
                rw [eval_liftClause]
                have : (fun i => g (fun j => f2ToBool (y (i, j)))) = τ := by
                  ext i; rw [← inducedFull_apply g y i, hy_ind]
                rw [this]
                exact hτC
              exact (CNF.eval_eq_true_iff _ _).1 hlift_true d hdC
            have hd_false := hdincon y hy_sys
            simp [hd_true] at hd_false
          · -- At a non-sink node `v`, step to a child while maintaining the invariant in `H`.
            have hns : G.isSink v = false := Bool.eq_false_iff.2 hsink
            let F' : Set (LinForm (Fin m × Fin ℓ)) := insert (G.query v) (G.sys v).forms
            set S := closure (G.sys v).forms
            set S' := closure F'
            have hSS' : S ⊆ S' := closure_mono (Set.subset_insert _ _)
            have hF'_rank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) F') ≤ w' + 1 := by
              have hsp : Submodule.span (ZMod 2) F' =
                  (G.sys v).spanForms ⊔ Submodule.span (ZMod 2) {G.query v} := by
                rw [Submodule.span_insert, sup_comm, ← LinSys.spanForms_eq_span]
              rw [hsp]
              have hsup := Submodule.finrank_sup_add_finrank_inf_eq
                (G.sys v).spanForms (Submodule.span (ZMod 2) {G.query v})
              have h1 : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {G.query v}) ≤ 1 := by
                by_cases hq0 : G.query v = 0
                · rw [hq0, Submodule.span_zero_singleton, finrank_bot]
                  exact Nat.zero_le 1
                · rw [finrank_span_singleton hq0]
              have h2 : Module.finrank (ZMod 2) (G.sys v).spanForms ≤ w' := by
                rw [← LinSys.rank_eq_finrank]; exact hGwidth v
              omega
            have hS'_card : S'.card ≤ w' + 1 := (closure_card_le_finrank F').trans hF'_rank
            have hunion_eq : partialDom (restrictAssign (inducedFull g x) S) ∪ S' = S' := by
              rw [partialDom_restrictAssign]
              exact Finset.union_eq_right.2 hSS'
            obtain ⟨ρ', hρ'H, hsubρ', hdomρ'⟩ :=
              hH_ext_finset S' (restrictAssign (inducedFull g x) S) hcl
                (by rw [hunion_eq]; exact hS'_card)
            rw [hunion_eq] at hdomρ'
            let target : Fin m → Bool := fun i => (ρ' i).getD false
            have hagree : ∀ i ∈ S, inducedFull g x i = target i := fun i hiS => by
              have h1 : restrictAssign (inducedFull g x) S i = some (inducedFull g x i) :=
                restrictAssign_apply_of_mem _ hiS
              have h2 := hsubρ' i _ h1
              simp [target, h2]
            obtain ⟨x', hx'_sat, hx'_ind⟩ :=
              exists_sol_agreeing_on_superset hg hx S' hSS' target hagree
            set α := evalForm (G.query v) x' with hα
            have hchild_sat : (G.sys (G.child v α)).Satisfies x' :=
              G.edge_implies v α hns x' (LinSys.satisfies_cons_iff.2 ⟨hα.symm, hx'_sat⟩)
 -- Closure of `G.sys (G.child v α)` is contained in `S' = closure F'`.
            have hcl_child : closure (G.sys (G.child v α)).forms ⊆ S' := by
              have himp := G.edge_implies v α hns
              have hsat_edge : LinSys.Satisfiable ((G.query v, α) :: G.sys v) :=
                ⟨x', LinSys.satisfies_cons_iff.2 ⟨hα.symm, hx'_sat⟩⟩
              have hsp_le := LinSys.spanForms_le_of_implies hsat_edge himp
              have hF'_eq :
                  LinSys.spanForms ((G.query v, α) :: G.sys v) = Submodule.span (ZMod 2) F' := by
                rw [LinSys.spanForms_eq_span]
                congr 1
                ext f
                simp only [LinSys.mem_forms_iff, List.mem_cons, Prod.mk.injEq, F',
                  Set.mem_insert_iff]
                constructor
                · rintro ⟨a, ⟨rfl, _⟩ | hmem⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨a, hmem⟩
                · rintro (rfl | ⟨a, hmem⟩)
                  · exact ⟨α, Or.inl ⟨rfl, rfl⟩⟩
                  · exact ⟨a, Or.inr hmem⟩
              rw [hF'_eq] at hsp_le
              change closure (G.sys (G.child v α)).forms ⊆ closure F'
              rw [closure_eq_closureSubspace, closure_eq_closureSubspace,
                ← LinSys.spanForms_eq_span]
              exact closureSubspace_mono hsp_le
 -- `restrictAssign (inducedFull g x') (closure (G.sys (G.child v α)).forms)` is a
 -- subassignment of `ρ'`, hence belongs to `H`.
            have hsub_child :
                PartialSub (restrictAssign (inducedFull g x') (closure (G.sys (G.child v α)).forms))
                  ρ' := by
              intro i b hi
              by_cases hic : i ∈ closure (G.sys (G.child v α)).forms
              · rw [restrictAssign_apply_of_mem _ hic] at hi
                simp only [Option.some.injEq] at hi
                have hiS' : i ∈ S' := hcl_child hic
                have his : (ρ' i).isSome := by
                  rw [← hdomρ', mem_partialDom_iff] at hiS'
                  exact hiS'
                obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 his
                have htb : target i = b' := by simp [target, hb']
                have hix : inducedFull g x' i = b' := (hx'_ind i hiS').trans htb
                rw [← hi, hix]
                exact hb'
              · rw [restrictAssign_apply_of_notMem _ hic] at hi
                cases hi
            exact ih (G.topo (G.child v α)) (hv_topo ▸ G.topo_child v α hns) (G.child v α) rfl
              ⟨x', hchild_sat, hH_sub hsub_child hρ'H⟩
      exact fun v => hwalk_aux (G.topo v) v rfl
 -- Contradiction at `G.src`, where `G.sys G.src = []` and `closure ∅ = ∅`.
    have hcl_src : closure (G.sys G.src).forms = ∅ := by
      have hcard := closure_card_le_finrank (G.sys G.src).forms
      have h0 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (G.sys G.src).forms) = 0 := by
        rw [← LinSys.spanForms_eq_span, hG.1, LinSys.spanForms_nil, finrank_bot]
      have : (closure (G.sys G.src).forms).card = 0 := by omega
      exact Finset.card_eq_zero.1 this
    refine hwalk G.src ⟨0, by simp [hG.1], ?_⟩
    have hempty : restrictAssign (inducedFull g 0) (closure (G.sys G.src).forms) =
      emptyPartial := by
      rw [hcl_src, restrictAssign_empty]
    rwa [hempty]

/-- **the result ([4], `Res(⊕)` refutation form)**: resolution width lifts via any `1`-stifling
gadget to `Res(⊕)` width. -/
theorem lifting_resolution_width_to_resXor_width (gc : GadgetCNF g) (hg : IsOneStifling g)
    {φ : CNF (Fin m)} {w : ℕ} (hno : ∀ w' < w, ¬ φ.RefutableInWidth w')
    (R : ResXorRefutation (liftCNF gc φ)) :
    w ≤ R.width :=
  (parityDAG_width_ge_of_resolution_width gc hg hno R.toParityDAG_refutes).trans
    R.toParityDAG_width_le

end WidthLifting

/-! ### / Pure quadratic size lower bound for `Res(⊕)` -/

section QuadraticSize

variable {X : Type*} [Fintype X]

/-- Prune a parity decision DAG to the vertices reachable from `G.src`. -/
private noncomputable def ParityDAG.pruneReachable (G : ParityDAG X) : ParityDAG X :=
  { V := { v : G.V // ∃ bs : List (ZMod 2), G.ValidPath G.src bs ∧ G.endpoint G.src bs = v }
    fintypeV := @Subtype.fintype G.V
      (fun v => ∃ bs : List (ZMod 2), G.ValidPath G.src bs ∧ G.endpoint G.src bs = v)
      (Classical.decPred _) G.fintypeV
    decEqV := fun a b => Classical.propDecidable (a = b)
    src := ⟨G.src, [], G.validPath_nil G.src, G.endpoint_nil G.src⟩
    isSink := fun v => G.isSink v.1
    sys := fun v => G.sys v.1
    query := fun v => G.query v.1
    child := fun v α =>
      if h : G.isSink v.1 = false then
        ⟨G.child v.1 α, by
          obtain ⟨bs, hbs, hbe⟩ := v.2
          exact ⟨bs ++ [α],
            G.validPath_append hbs
              ((G.validPath_cons_iff _ α []).2 ⟨hbe.symm ▸ h, G.validPath_nil _⟩),
            by rw [G.endpoint_append, hbe, G.endpoint_cons, G.endpoint_nil]⟩⟩
      else v
    topo := fun v => G.topo v.1
    topo_child := fun v α hv => by
      simp only [hv, ↓reduceDIte]
      exact G.topo_child v.1 α hv
    edge_implies := fun v α hv => by
      simp only [hv, ↓reduceDIte]
      exact G.edge_implies v.1 α hv }

private theorem ParityDAG.pruneReachable_refutes {G : ParityDAG X} {φ : CNF X}
    (hG : G.Refutes φ) : G.pruneReachable.Refutes φ :=
  ⟨hG.1, fun v hv => hG.2 v.1 hv⟩

private theorem ParityDAG.pruneReachable_size_le (G : ParityDAG X) :
    G.pruneReachable.size ≤ G.size := by
  classical
  rw [ParityDAG.size_eq_card, ParityDAG.size_eq_card]
  exact (@Fintype.card_congr _ _ G.pruneReachable.instFintypeV (Subtype.fintype _)
    (Equiv.refl _)).trans_le (Fintype.card_subtype_le _)

/-- If `u` is a non-sink node whose `α`-edge is inconsistent with `G.sys u`, bypassing `u` to
its other child `G.child u (α + 1)` strictly reduces the number of vertices while preserving
refutation of `φ`. -/
private theorem ParityDAG.exists_smaller_of_unsat_edge {G : ParityDAG X} {φ : CNF X}
    (hG : G.Refutes φ) {u : G.V} (hu : G.isSink u = false) (α : ZMod 2)
    (hunsat : ¬ LinSys.Satisfiable ((G.query u, α) :: G.sys u)) :
    ∃ G' : ParityDAG X, G'.Refutes φ ∧ G'.size < G.size := by
  classical
  let w := G.child u (α + 1)
  have hwu : w ≠ u := fun heq => by
    have hlt := G.topo_child u (α + 1) hu
    change G.topo w < G.topo u at hlt
    rw [heq] at hlt
    omega
 -- `G.sys u` semantically implies `G.sys w`.
  have hu_implies_w : (G.sys u).Implies (G.sys w) := by
    intro x hx
    have hneq : evalForm (G.query u) x ≠ α := fun heq =>
      hunsat ⟨x, LinSys.satisfies_cons_iff.2 ⟨heq, hx⟩⟩
    have hval : evalForm (G.query u) x = α + 1 := by
      rcases zmod2_eq_zero_or_one α with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one (evalForm (G.query u) x) with h | h <;> simp_all
    exact G.edge_implies u (α + 1) hu x (LinSys.satisfies_cons_iff.2 ⟨hval, hx⟩)
  let V' := { v : G.V // v ≠ u }
  let redir (v : G.V) : V' := if h : v = u then ⟨w, hwu⟩ else ⟨v, h⟩
  have htopo_redir : ∀ v : G.V, G.topo (redir v).1 ≤ G.topo v := fun v => by
    dsimp only [redir]
    split_ifs with h
    · rw [h]; exact Nat.le_of_lt (G.topo_child u (α + 1) hu)
    · exact le_rfl
  have himp_redir : ∀ v : G.V, (G.sys v).Implies (G.sys (redir v).1) := fun v => by
    dsimp only [redir]
    split_ifs with h
    · rw [h]; exact hu_implies_w
    · exact LinSys.Implies.refl _
  let root : V' := redir G.src
  have hroot_valid : ∀ x : X → ZMod 2, (G.sys root.1).Satisfies x := fun x =>
    himp_redir G.src x (by simp [hG.1])
  let G' : ParityDAG X :=
    { V := V'
      src := root
      isSink := fun v => G.isSink v.1
      sys := fun v => if v = root then [] else G.sys v.1
      query := fun v => G.query v.1
      child := fun v β => redir (G.child v.1 β)
      topo := fun v => G.topo v.1
      topo_child := fun v β hv =>
        (htopo_redir (G.child v.1 β)).trans_lt (G.topo_child v.1 β hv)
      edge_implies := fun v β hv x hx => by
        rw [LinSys.satisfies_cons_iff] at hx
        have hv_sat : (G.sys v.1).Satisfies x := by
          split_ifs at hx with hr
          · subst hr; exact hroot_valid x
          · exact hx.2
        have hch := G.edge_implies v.1 β hv x (LinSys.satisfies_cons_iff.2 ⟨hx.1, hv_sat⟩)
        have hred := himp_redir (G.child v.1 β) x hch
        split_ifs
        · exact LinSys.satisfies_nil x
        · exact hred }
  refine ⟨G', ⟨by simp [G'], fun v hv => ?_⟩, ?_⟩
  · obtain ⟨c, hcφ, hcincon⟩ := hG.2 v.1 hv
    refine ⟨c, hcφ, fun x hx => hcincon x ?_⟩
    dsimp only [G'] at hx
    split_ifs at hx with hr
    · subst hr; exact hroot_valid x
    · exact hx
  · have hlt : Fintype.card V' < Fintype.card G.V := by
      have hcard : Fintype.card V' = (Finset.univ.erase u).card := by
        simp only [V', Fintype.card_subtype]
        congr 1
        ext v; simp [Finset.mem_erase]
      rw [hcard]
      exact Finset.card_erase_lt_of_mem (Finset.mem_univ u)
    rw [ParityDAG.size_eq_card, ParityDAG.size_eq_card]
    exact hlt

/-- if every resolution refutation of
an unsatisfiable CNF formula `φ` has width at least `w` and `g` is `1`-stifling, then every
parity decision DAG refuting `φ ∘ g` has size at least `w * (w + 1) / 2`. -/
theorem parityDAG_size_ge_quadratic_of_resolution_width {m ℓ : ℕ} {g : Gadget ℓ}
    (gc : GadgetCNF g) (hg : IsOneStifling g) :
    ∀ (w : ℕ) (φ : CNF (Fin m)),
      (∀ w' < w, ¬ φ.RefutableInWidth w') →
      ∀ (G : ParityDAG (Fin m × Fin ℓ)),
        G.Refutes (liftCNF gc φ) →
        w * (w + 1) / 2 ≤ G.size := by
  intro w
  induction w with
  | zero => intro _ _ _ _; simp
  | succ w ih =>
    intro φ hno G hG
    cases w with
    | zero =>
 -- Base case `w = 1`: `1 * 2 / 2 = 1 ≤ G.size` since `G.src : G.V`.
      have hpos : 0 < G.size := by
        rw [ParityDAG.size_eq_card]
        exact Fintype.card_pos_iff.2 ⟨G.src⟩
      omega
    | succ w₀ =>
      classical
 -- Pick a minimum-size parity decision DAG `G₀` refuting `liftCNF gc φ`.
      have hex : ∃ s : ℕ, ∃ G' : ParityDAG (Fin m × Fin ℓ),
          G'.Refutes (liftCNF gc φ) ∧ G'.size = s := ⟨G.size, G, hG, rfl⟩
      let sMin := Nat.find hex
      have hsMin_le : sMin ≤ G.size := Nat.find_min' hex ⟨G, hG, rfl⟩
      obtain ⟨G₀, hG₀, hG₀_size⟩ := Nat.find_spec hex
      have hmin : ∀ G' : ParityDAG (Fin m × Fin ℓ),
          G'.Refutes (liftCNF gc φ) → G₀.size ≤ G'.size := fun G' hG' => by
        rw [hG₀_size]
        exact Nat.find_min' hex ⟨G', hG', rfl⟩
 -- Every node of `G₀` is reachable from `G₀.src`.
      have hreach : ∀ v : G₀.V, ∃ bs : List (ZMod 2),
          G₀.ValidPath G₀.src bs ∧ G₀.endpoint G₀.src bs = v := by
        intro v
        by_contra hnot
        have hlt : G₀.pruneReachable.size < G₀.size := by
          have hcard : G₀.pruneReachable.size =
              (Finset.univ.filter fun u : G₀.V =>
                ∃ bs : List (ZMod 2), G₀.ValidPath G₀.src bs ∧ G₀.endpoint G₀.src bs = u).card := by
            rw [ParityDAG.size_eq_card]
            exact (@Fintype.card_congr _ _ G₀.pruneReachable.instFintypeV (Subtype.fintype _)
              (Equiv.refl _)).trans (Fintype.card_subtype _)
          rw [hcard, ParityDAG.size_eq_card]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
            ⟨Finset.filter_subset _ _, fun heq => by
              have hv : v ∈ Finset.univ.filter (fun u : G₀.V =>
                  ∃ bs : List (ZMod 2), G₀.ValidPath G₀.src bs ∧ G₀.endpoint G₀.src bs = u) :=
                heq.symm ▸ Finset.mem_univ v
              exact hnot (Finset.mem_filter.1 hv).2⟩)
        have hle := hmin G₀.pruneReachable (G₀.pruneReachable_refutes hG₀)
        omega
 -- Every outgoing edge of a non-sink node `u` is consistent with `G₀.sys u`.
      have hedge_sat : ∀ u : G₀.V, G₀.isSink u = false → ∀ α : ZMod 2,
          LinSys.Satisfiable ((G₀.query u, α) :: G₀.sys u) := by
        intro u hu α
        by_contra hunsat
        obtain ⟨G', hG', hlt⟩ := G₀.exists_smaller_of_unsat_edge hG₀ hu α hunsat
        have hle := hmin G' hG'
        omega
 -- By the result, `G₀` has a node `v` with `(G₀.sys v).rank ≥ w₀ + 2`.
      have hwidth : w₀ + 2 ≤ G₀.width :=
        parityDAG_width_ge_of_resolution_width gc hg hno hG₀
      have hex_v : ∃ v : G₀.V, w₀ + 2 ≤ (G₀.sys v).rank := by
        by_contra hall
        push Not at hall
        have hle : G₀.width ≤ w₀ + 1 := G₀.width_le_of_forall fun v => Nat.le_of_lt_succ (hall v)
        omega
      obtain ⟨v, hv_rank⟩ := hex_v
      obtain ⟨bs, hbs_valid, hbs_end⟩ := hreach v
 -- Form the sequence of nodes `v₀, …, v_{s-1}` along `bs` (`s = bs.length + 1`).
      let nodes := G₀.pathNodes G₀.src bs
      have hnodes_len : nodes.length = bs.length + 1 := by
        have hlen : ∀ (u : G₀.V) (cs : List (ZMod 2)), (G₀.pathNodes u cs).length =
          cs.length + 1 := by
          intro u cs
          induction cs generalizing u with
          | nil => simp [ParityDAG.pathNodes_nil]
          | cons α rest ih => simp [ParityDAG.pathNodes_cons, ih]
        exact hlen G₀.src bs
      have hnodes_nodup : nodes.Nodup := G₀.nodup_pathNodes hbs_valid
      let s := bs.length + 1
      let nodeAt (i : Fin s) : G₀.V := nodes.get ⟨i.val, by omega⟩
      have hnodeAt_inj : Function.Injective nodeAt := fun a b hab => by
        have hget := (List.nodup_iff_injective_get.1 hnodes_nodup) hab
        exact Fin.ext (congrArg (Fin.val : Fin nodes.length → ℕ) hget)
      have hnodeAt_zero : nodeAt ⟨0, Nat.succ_pos _⟩ = G₀.src := by
        cases bs <;> simp [nodeAt, nodes, ParityDAG.pathNodes_nil, ParityDAG.pathNodes_cons]
      have hnodeAt_last : nodeAt ⟨s - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ = v := by
        have hlast : ∀ (u : G₀.V) (cs : List (ZMod 2)),
            (G₀.pathNodes u cs).get ⟨cs.length, by
              have : (G₀.pathNodes u cs).length = cs.length + 1 := by
                induction cs generalizing u with
                | nil => simp [ParityDAG.pathNodes_nil]
                | cons _ _ ih => simp [ParityDAG.pathNodes_cons, ih]
              omega⟩ = G₀.endpoint u cs := by
          intro u cs
          induction cs generalizing u with
          | nil => simp [ParityDAG.pathNodes_nil]
          | cons α rest ih =>
            simpa [ParityDAG.pathNodes_cons, ParityDAG.endpoint_cons] using ih (G₀.child u α)
        simpa [nodeAt, nodes, s] using (hlast G₀.src bs).trans hbs_end
 -- Each step `nodeAt i → nodeAt (i+1)` is a valid edge labeled `bs[i]`.
      have hnodeAt_step : ∀ i : Fin s, (hi : i.val + 1 < s) →
          G₀.isSink (nodeAt i) = false ∧
          nodeAt ⟨i.val + 1, hi⟩ = G₀.child (nodeAt i) (bs.get ⟨i.val, by omega⟩) := by
        have haux : ∀ (u : G₀.V) (cs : List (ZMod 2)), G₀.ValidPath u cs →
            ∀ (k : ℕ) (hk : k < cs.length) (h1 : k < (G₀.pathNodes u cs).length)
              (h2 : k + 1 < (G₀.pathNodes u cs).length),
              G₀.isSink ((G₀.pathNodes u cs).get ⟨k, h1⟩) = false ∧
              (G₀.pathNodes u cs).get ⟨k + 1, h2⟩ =
                G₀.child ((G₀.pathNodes u cs).get ⟨k, h1⟩) (cs.get ⟨k, hk⟩) := by
          intro u cs
          induction cs generalizing u with
          | nil => intro _ k hk; simp at hk
          | cons α rest ih =>
            intro hval k hk h1 h2
            cases k with
            | zero =>
              refine ⟨by simpa [ParityDAG.pathNodes_cons] using hval.1, ?_⟩
              cases rest <;> simp [ParityDAG.pathNodes_nil, ParityDAG.pathNodes_cons]
            | succ k' =>
              simp only [ParityDAG.pathNodes_cons, List.get_eq_getElem, List.getElem_cons_succ]
              exact ih (G₀.child u α) hval.2 k' (Nat.lt_of_succ_lt_succ hk)
                (by simp only [ParityDAG.pathNodes_cons, List.length_cons] at h1; omega)
                (by simp only [ParityDAG.pathNodes_cons, List.length_cons] at h2; omega)
        intro i hi
        exact haux G₀.src bs hbs_valid i.val (by omega) _ _
 -- Every node `nodeAt i` has a satisfiable linear system.
      have hnodeAt_sat : ∀ i : Fin s, (G₀.sys (nodeAt i)).Satisfiable := by
        intro ⟨k, hk⟩
        induction k with
        | zero =>
          have : nodeAt ⟨0, hk⟩ = G₀.src := hnodeAt_zero
          rw [this, hG₀.1]
          exact LinSys.satisfiable_nil
        | succ k' _ =>
          have hst := hnodeAt_step ⟨k', by omega⟩ hk
          obtain ⟨x, hx⟩ := hedge_sat (nodeAt ⟨k', by omega⟩) hst.1 (bs.get ⟨k', by omega⟩)
          refine ⟨x, ?_⟩
          rw [hst.2]
          exact G₀.edge_implies _ _ hst.1 x hx
 -- Apply the result to `V_i := (G₀.sys (nodeAt i)).spanEqs` inside `LinEq (Fin m × Fin ℓ)`.
      let V : Fin s → Submodule (ZMod 2) (LinEq (Fin m × Fin ℓ)) :=
        fun i => (G₀.sys (nodeAt i)).spanEqs
      have hV0 : V ⟨0, Nat.succ_pos _⟩ = ⊥ := by
        dsimp only [V]
        rw [hnodeAt_zero, hG₀.1, LinSys.spanEqs_eq_span]
        simp
      have hVstep : ∀ i : Fin s, (hi : i.val + 1 < s) →
          ∃ e : LinEq (Fin m × Fin ℓ), V ⟨i.val + 1, hi⟩ ≤ V i ⊔ Submodule.span (ZMod 2) {e} := by
        intro i hi
        have hst := hnodeAt_step i hi
        let α := bs.get ⟨i.val, by omega⟩
        refine ⟨(G₀.query (nodeAt i), α), ?_⟩
        have hsat := hedge_sat (nodeAt i) hst.1 α
        have himp := G₀.edge_implies (nodeAt i) α hst.1
        have hle := LinSys.spanEqs_le_of_implies hsat himp
        rw [← hst.2] at hle
        refine hle.trans ?_
        dsimp only [V]
        rw [LinSys.spanEqs_eq_span, LinSys.spanEqs_eq_span]
        have hset :
            {e : LinEq (Fin m × Fin ℓ) | e ∈ (G₀.query (nodeAt i), α) :: G₀.sys (nodeAt i)} =
            insert (G₀.query (nodeAt i), α) {e | e ∈ G₀.sys (nodeAt i)} := by
          ext e; simp
        rw [hset, Submodule.span_insert, sup_comm]
      have hVlast : w₀ + 2 ≤
        Module.finrank (ZMod 2) (V ⟨s - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩) := by
        have hsat := hnodeAt_sat ⟨s - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩
        rw [show V ⟨s - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩ = (G₀.sys v).spanEqs by
          simp [V, hnodeAt_last]]
        rw [LinSys.finrank_spanEqs_eq_rank (hnodeAt_last ▸ hsat)]
        exact hv_rank
      have hVlast_pos :
          0 < Module.finrank (ZMod 2) (V ⟨s - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩) := by
        omega
      obtain ⟨⟨f, rhs⟩, hne0, hcard_ge⟩ :=
        exists_ne_zero_card_mem_subspace_ge_finrank_of_pos _ hVlast_pos
          (Nat.succ_pos bs.length) V hV0 hVstep rfl
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard_ge
      have hcard_w : w₀ + 2 ≤ (Finset.univ.filter fun i : Fin s => (f, rhs) ∈ V i).card :=
        hVlast.trans hcard_ge
 -- Since `(f, rhs)` belongs to some satisfiable `V i`, `(f, rhs) ≠ (0, 1)`, hence `f ≠ 0`.
      have hne_empty : (Finset.univ.filter fun i : Fin s => (f, rhs) ∈ V i).Nonempty :=
        Finset.card_pos.1 (by omega)
      obtain ⟨i₁, hi₁⟩ := hne_empty
      have hf_ne0 : f ≠ 0 := by
        intro hf0
        subst hf0
        rcases zmod2_eq_zero_or_one rhs with rfl | rfl
        · exact hne0 rfl
        · exact ((LinSys.satisfiable_iff_zero_one_notMem_spanEqs _).1 (hnodeAt_sat i₁))
            (Finset.mem_filter.1 hi₁).2
      have hex_var : ∃ p : Fin m × Fin ℓ, f p = 1 := by
        by_contra hall
        push Not at hall
        apply hf_ne0
        ext p
        rcases zmod2_eq_zero_or_one (f p) with h | h
        · exact h
        · exact absurd h (hall p)
      obtain ⟨⟨i₀, j₀⟩, hfij⟩ := hex_var
 -- By the result, pick `a₀ : Bool` so `φ.restrict i₀ a₀` has no refutation of width `≤ w₀`.
      obtain ⟨a₀, ha₀_no⟩ :=
        exists_restrict_not_refutableInWidth (hno (w₀ + 1) (Nat.lt_succ_self _)) i₀
      have hno_restr : ∀ w' < w₀ + 1, ¬ (φ.restrict i₀ a₀).RefutableInWidth w' :=
        fun w' hw' hr => ha₀_no (hr.mono (Nat.le_of_lt_succ hw'))
 -- By 1-stiflingness of `g`, fix all `j ≠ j₀` in block `i₀` to force `g = a₀`.
      obtain ⟨z, hz⟩ := hg.2 j₀ a₀
      let τ₁ : Fin m × Fin ℓ → Option Bool := fun p =>
        if p.1 = i₀ ∧ p.2 ≠ j₀ then some (z p.2) else none
      have hforce : ForcesBlock g τ₁ i₀ a₀ := fun y hy =>
        hz y fun j hj => hy j (z j) (by simp [τ₁, hj])
 -- Build affine restriction `ρ` agreeing with `τ₁` and setting `(i₀, j₀)` to falsify `f =
 -- rhs`.
      let cOff : ZMod 2 := (∑ j ∈ Finset.univ.erase j₀, f (i₀, j) * boolToF2 (z j)) + rhs + 1
      let aff : AffForm (Fin m × Fin ℓ) := (fun q => if q.1 = i₀ then 0 else f q, cOff)
      let ρ : AffineRestriction (Fin m × Fin ℓ) :=
        { assign := fun p =>
            if p.1 = i₀ then
              if p.2 = j₀ then some aff else some (0, boolToF2 (z p.2))
            else none
          indep := fun p a ha q hq => by
            have hqi : q.1 = i₀ := by
              by_contra hne
              simp [hne] at hq
            split_ifs at ha with hp1 hp2
            · simp only [Option.some.injEq] at ha
              subst ha
              simp [aff, hqi]
            · simp only [Option.some.injEq] at ha
              subst ha; rfl }
 -- Verify `ρ` falsifies the equation `(f, rhs)` on every assignment.
      have hρ_falsifies : ∀ x : Fin m × Fin ℓ → ZMod 2,
          ¬ LinEq.Satisfies (ρ.extend x) (f, rhs) := by
        intro x hsat
        have hsum : evalForm f (ρ.extend x) = rhs + 1 := by
          have hterm : ∀ q : Fin m × Fin ℓ, f q * ρ.extend x q =
              (if q.1 = i₀ then
                if q.2 = j₀ then evalAff aff x else f q * boolToF2 (z q.2)
              else f q * x q) := fun q => by
            by_cases hq1 : q.1 = i₀
            · by_cases hq2 : q.2 = j₀
              · have hqp : q = (i₀, j₀) := Prod.ext hq1 hq2
                rw [hqp]
                have hass : ρ.assign (i₀, j₀) = some aff := by simp [ρ]
                rw [AffineRestriction.extend_of_some ρ x hass, hfij]
                simp
              · have hass : ρ.assign q = some (0, boolToF2 (z q.2)) := by simp [ρ, hq1, hq2]
                rw [AffineRestriction.extend_of_some ρ x hass]
                simp [hq1, hq2, evalAff_eq]
            · have hass : ρ.assign q = none := by simp [ρ, hq1]
              rw [AffineRestriction.extend_of_none ρ x hass]
              simp [hq1]
          rw [evalForm_eq_sum]
          simp_rw [hterm]
          rw [Fintype.sum_prod_type]
          have hsplit : ∑ i : Fin m, ∑ j : Fin ℓ,
              (if i = i₀ then
                if j = j₀ then evalAff aff x else f (i, j) * boolToF2 (z j)
              else f (i, j) * x (i, j)) =
              (evalAff aff x + ∑ j ∈ Finset.univ.erase j₀, f (i₀, j) * boolToF2 (z j)) +
              ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin ℓ, f (i, j) * x (i, j) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            congr 1
            · simp only [↓reduceIte]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
              simp only [↓reduceIte]
              congr 1
              refine Finset.sum_congr rfl fun j hj => ?_
              simp [(Finset.mem_erase.1 hj).1]
            · refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
              simp [(Finset.mem_erase.1 hi).1]
          rw [hsplit]
          have haff_eval : evalAff aff x =
              (∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin ℓ, f (i, j) * x (i, j)) + cOff := by
            simp only [evalAff_eq, aff, evalForm_eq_sum, Fintype.sum_prod_type]
            congr 1
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
            refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
            simp [(Finset.mem_erase.1 hi).1]
          rw [haff_eval]
          set A := ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin ℓ, f (i, j) * x (i, j)
          set B := ∑ j ∈ Finset.univ.erase j₀, f (i₀, j) * boolToF2 (z j)
          calc
            (A + (B + rhs + 1) + B) + A = (A + A) + (B + B) + (rhs + 1) := by ac_rfl
            _ = rhs + 1 := by simp
        have heq : evalForm f (ρ.extend x) = rhs := hsat
        rw [hsum] at heq
        have h10 : (1 : ZMod 2) = 0 := by
          have h := congrArg (· + rhs) heq
          rw [add_right_comm, zmod2_add_self, zero_add] at h
          exact h
        exact one_ne_zero h10
 -- Every node `nodeAt i` with `(f, rhs) ∈ V i` is falsified by `ρ`.
      let D : Finset G₀.V := (Finset.univ.filter fun i : Fin s => (f, rhs) ∈ V i).image nodeAt
      have hD_card : w₀ + 2 ≤ D.card := by
        rw [Finset.card_image_of_injective _ hnodeAt_inj]
        exact hcard_w
      have hD_unsat : ∀ u ∈ D, ¬ G₀.NodeSurvives ρ u := by
        intro u hu ⟨x, hx⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
        rw [AffineRestriction.satisfies_applySys_iff] at hx
        exact hρ_falsifies x (LinSys.satisfies_spanEqs hx (Finset.mem_filter.1 hi).2)
 -- By the result + the result, `G₀|_ρ` refutes `(φ.restrict i₀ a₀) ∘ g`.
      have hprop42 :=
        liftCNF_restrict_block gc φ i₀ a₀ τ₁ (fun i' j hne => by simp [τ₁, hne]) hforce
 -- Relate `φ.restrictBy (Function.update emptyPartial i₀ (some a₀))` to `φ.restrict i₀ a₀`.
      have hrestr_eq : φ.restrictBy (Function.update emptyPartial i₀ (some a₀)) ⊆
          φ.restrict i₀ a₀ := by
        intro c hc
        obtain ⟨d, hd, hns, rfl⟩ := CNF.mem_restrictBy.1 hc
        have hnot : (i₀, a₀) ∉ d := fun hmem => hns (i₀, a₀) hmem (by simp)
        refine CNF.mem_restrict.2 ⟨d, hd, hnot, List.filter_congr fun l hl => ?_⟩
        rcases l with ⟨u, b⟩
        by_cases hu : u = i₀
        · subst hu
          have hb : b = !a₀ := Bool.eq_not_of_ne fun heq => hnot (heq ▸ hl)
          simp [hb]
        · simp [emptyPartial_apply, hu]
      have hlift_sub : ∀ c ∈ (liftCNF gc φ).restrictBy τ₁,
          ∃ d ∈ liftCNF gc (φ.restrict i₀ a₀), ∀ l ∈ d, l ∈ c := fun c hc => by
        obtain ⟨d, hd, hsub⟩ := hprop42.2 c hc
        obtain ⟨C, hC, hdC⟩ := (mem_liftCNF_iff gc).1 hd
        exact ⟨d, (mem_liftCNF_iff gc).2 ⟨C, hrestr_eq hC, hdC⟩, hsub⟩
      have havoid : ∀ d ∈ liftCNF gc (φ.restrict i₀ a₀), ∀ l ∈ d, ρ.assign l.1 = none := by
        intro d hd l hl
        obtain ⟨C, hC, hdC⟩ := (mem_liftCNF_iff gc).1 hd
        have hli_in_C : ∃ b : Bool, (l.1.1, b) ∈ C := by
          have hmem_clause : ∀ (C₀ : Clause (Fin m)) (d₀ : Clause (Fin m × Fin ℓ)),
              d₀ ∈ liftClause gc C₀ → ∀ lit ∈ d₀, ∃ b : Bool, (lit.1.1, b) ∈ C₀ := by
            intro C₀
            induction C₀ with
            | nil =>
              intro d₀ hd₀ lit hlit
              simp only [liftClause_nil, List.mem_singleton] at hd₀
              subst hd₀; cases hlit
            | cons l₀ rest ihC =>
              intro d₀ hd₀ lit hlit
              simp only [liftClause_cons, mem_cnfOr] at hd₀
              obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := hd₀
              rcases List.mem_append.1 hlit with h1 | h2
              · obtain ⟨c₁, _, rfl⟩ := List.mem_map.1 hd₁
                obtain ⟨l₁, _, rfl⟩ := List.mem_map.1 h1
                exact ⟨l₀.2, List.mem_cons_self⟩
              · obtain ⟨b, hb⟩ := ihC d₂ hd₂ lit h2
                exact ⟨b, List.mem_cons_of_mem _ hb⟩
          exact hmem_clause C d hdC l hl
        obtain ⟨b, hb⟩ := hli_in_C
        have hne : l.1.1 ≠ i₀ := CNF.fst_ne_of_mem_restrict hC hb
        simp [ρ, hne]
      have hGρ_refutes := G₀.refutes_restrict hG₀ ρ τ₁ (fun p b hp => by
        by_cases h1 : p.1 = i₀ ∧ p.2 ≠ j₀
        · have hzb : z p.2 = b := by simpa [τ₁, h1.1, h1.2] using hp
          rw [← hzb]
          simp [ρ, h1.1, h1.2]
        · simp [τ₁, h1] at hp) hlift_sub havoid
      have hih := ih (φ.restrict i₀ a₀) hno_restr _ hGρ_refutes
      have hsize_drop := G₀.size_restrict_add_falsified_le ρ
        (fun x => (AffineRestriction.satisfies_applySys_iff ρ _ x).2
          (by rw [hG₀.1]; exact LinSys.satisfies_nil _)) D hD_unsat
      have hcalc : (w₀ + 1 + 1) * (w₀ + 1 + 1 + 1) / 2 =
          (w₀ + 1) * (w₀ + 1 + 1) / 2 + (w₀ + 2) := by
        have hmul : (w₀ + 1 + 1) * (w₀ + 1 + 1 + 1) =
            (w₀ + 1) * (w₀ + 1 + 1) + 2 * (w₀ + 2) := by
          calc
            (w₀ + 1 + 1) * (w₀ + 1 + 1 + 1)
                = (w₀ + 1 + 1) * (w₀ + 1) + (w₀ + 1 + 1) * 2 := by rw [← Nat.mul_add]
            _ = (w₀ + 1) * (w₀ + 1 + 1) + 2 * (w₀ + 2) := by
              rw [Nat.mul_comm (w₀ + 1 + 1), Nat.mul_comm _ 2]
        rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
      omega

/-- **the result / the result (`Res(⊕)` refutation form)**: if every resolution refutation of
an unsatisfiable CNF formula `φ` has width at least `w` and `g` is `1`-stifling, then every
`Res(⊕)` refutation of `φ ∘ g` has size at least `w * (w + 1) / 2`. -/
theorem resXor_size_ge_quadratic_of_resolution_width {m ℓ : ℕ} {g : Gadget ℓ}
    (gc : GadgetCNF g) (hg : IsOneStifling g) {φ : CNF (Fin m)} {w : ℕ}
    (hno : ∀ w' < w, ¬ φ.RefutableInWidth w')
    (R : ResXorRefutation (liftCNF gc φ)) :
    w * (w + 1) / 2 ≤ R.size :=
  (parityDAG_size_ge_quadratic_of_resolution_width gc hg w φ hno R.toParityDAG
    R.toParityDAG_refutes).trans R.toParityDAG_size_le

end QuadraticSize

end CslibFrontier.Logics.Propositional.ResXor

end
