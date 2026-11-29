module

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Derivative and Coin-Problem Lower Bounds for Low-Degree `𝔽₂` Polynomials

This module proves an unconditional derivative bound for the acceptance probability of low-degree
polynomials over `𝔽₂` under product Bernoulli distributions `N_p^t`:

- `deriv_bernoulliAverage_lowDegree_abs_le`: for any `t, D : ℕ`, any
  `Q ∈ lowDegree (ZMod 2) (Fin t) D`, and any `p ∈ (0, 1)`,
  `|d/dp ℙ_{N_p^t}[Q = 1]| ≤ 2 D / min(p, 1 - p)`.
- `bernoulliAverage_lowDegree_diff_le`: integrating over `[1/2 - ε, 1/2 + ε]` for `ε ∈ [0, 1/4]`
  yields `|ℙ_{N_{1/2+ε}^t}[Q = 1] - ℙ_{N_{1/2-ε}^t}[Q = 1]| ≤ 16 D ε`.
- `coin_degree_lower_bound`: any degree-`D` `𝔽₂` polynomial distinguishing `N_{1/2+ε}^t` from
  `N_{1/2-ε}^t` with error at most `η` satisfies `(1 - 2 η) / (16 ε) ≤ D`.

The proof combines truncated Möbius inversion in characteristic 2, Smolensky-style tail-layer
bounds, an exact two-stage Bernoulli rescaling identity, and the Mean Value Theorem.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis

open Finset Cslib Cslib.BitString

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Hamming weight on an arbitrary finite index type `ι`. -/
private def cardTrue {ι : Type*} [Fintype ι] (x : ι → Bool) : ℕ :=
  (univ.filter fun i : ι => x i = true).card

private theorem cardTrue_not {ι : Type*} [Fintype ι] (x : ι → Bool) :
    cardTrue (fun i => !x i) = Fintype.card ι - cardTrue x := by
  classical
  unfold cardTrue
  dsimp only
  have hdisj : Disjoint (univ.filter fun i : ι => x i = true)
      (univ.filter fun i : ι => (!x i) = true) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp [h1] at h2
  have hunion : (univ.filter fun i : ι => x i = true) ∪
      (univ.filter fun i : ι => (!x i) = true) = univ := by
    ext i
    cases hx : x i <;> simp [hx]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at hcard
  omega

/-- Over `ZMod 2`, any function on `{x : ι → Bool | cardTrue x ≤ r}` agrees on that set with a
polynomial of degree at most `r` (truncated Möbius inversion in characteristic `2`). -/
private theorem exists_lowDegree_eq_on_cardTrue_le {ι : Type*} [Fintype ι]
    (r : ℕ) (f : (ι → Bool) → ZMod 2) :
    ∃ h ∈ lowDegree (ZMod 2) ι r, ∀ x : ι → Bool, cardTrue x ≤ r → h x = f x := by
  classical
  let coeff (E : Finset ι) : ZMod 2 :=
    ∑ U ∈ E.powerset, f (fun i => decide (i ∈ U))
  let S_r : Finset (Finset ι) := (univ : Finset ι).powerset.filter (fun E => #E ≤ r)
  let h : (ι → Bool) → ZMod 2 :=
    fun x => ∑ E ∈ S_r, coeff E * monomial (ZMod 2) E x
  refine ⟨h, ?_, ?_⟩
  · have hsum : h = ∑ E ∈ S_r, coeff E • monomial (ZMod 2) E := by
      ext x
      simp [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
    refine Submodule.sum_mem _ fun E hE => Submodule.smul_mem _ _ ?_
    exact monomial_mem_lowDegree (mem_filter.1 hE).2
  · intro x hx
    let X : Finset ι := univ.filter fun i : ι => x i = true
    have hX_le : #X ≤ r := hx
    have hmon (E : Finset ι) :
        monomial (ZMod 2) E x = if E ⊆ X then 1 else 0 := by
      unfold monomial
      by_cases hEX : E ⊆ X
      · rw [ite_eq_left hEX]
        refine prod_eq_one fun i hi => ?_
        have hxi : x i = true := (mem_filter.1 (hEX hi)).2
        simp [bitVal, hxi]
      · rw [ite_eq_right hEX]
        rw [Finset.not_subset] at hEX
        obtain ⟨i, hiE, hiX⟩ := hEX
        have hxi : x i = false := by
          cases hx' : x i
          · rfl
          · exfalso
            exact hiX (mem_filter.2 ⟨mem_univ i, hx'⟩)
        refine prod_eq_zero hiE ?_
        simp [bitVal, hxi]
    have hX_sub : X.powerset ⊆ S_r := by
      intro E hE
      have hEX : E ⊆ X := mem_powerset.1 hE
      exact mem_filter.2 ⟨mem_powerset.2 (subset_univ E), (card_le_card hEX).trans hX_le⟩
    have hhx : h x = ∑ E ∈ X.powerset, coeff E := by
      dsimp [h]
      have hite : ∑ E ∈ S_r, coeff E * monomial (ZMod 2) E x =
          ∑ E ∈ S_r, if E ∈ X.powerset then coeff E else 0 := by
        refine sum_congr rfl fun E _ => ?_
        by_cases hEX : E ⊆ X
        · simp [hmon, hEX]
        · simp [hmon, hEX]
      rw [hite, ← sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hX_sub]
    rw [hhx]
    have hswap : ∑ E ∈ X.powerset, coeff E =
        ∑ U ∈ X.powerset,
          ((X.powerset.filter fun E => U ⊆ E).card : ZMod 2) *
            f (fun i => decide (i ∈ U)) := by
      simp_rw [coeff]
      have h1 : ∀ E ∈ X.powerset,
          ∑ U ∈ E.powerset, f (fun i => decide (i ∈ U)) =
          ∑ U ∈ X.powerset, if U ⊆ E then f (fun i => decide (i ∈ U)) else 0 := by
        intro E hE
        have hEX : E ⊆ X := mem_powerset.1 hE
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext U
        simp only [mem_powerset, mem_filter]
        exact ⟨fun hUE => ⟨hUE.trans hEX, hUE⟩, fun h => h.2⟩
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun U _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hswap]
    have hcount (U : Finset ι) (hUX : U ⊆ X) :
        (X.powerset.filter fun E => U ⊆ E).card = 2 ^ (X \ U).card := by
      rw [← Finset.card_powerset]
      refine Finset.card_bij (fun E _ => E \ U) (fun E hE => ?_) (fun E1 hE1 E2 hE2 h => ?_)
        (fun V hV => ?_)
      · rw [mem_powerset]
        exact Finset.sdiff_subset_sdiff (mem_powerset.1 (mem_filter.1 hE).1) Subset.rfl
      · have hU1 : U ⊆ E1 := (mem_filter.1 hE1).2
        have hU2 : U ⊆ E2 := (mem_filter.1 hE2).2
        rw [← Finset.sdiff_union_of_subset hU1, ← Finset.sdiff_union_of_subset hU2, h]
      · refine ⟨V ∪ U, mem_filter.2 ⟨mem_powerset.2 ?_, Finset.subset_union_right⟩, ?_⟩
        · exact Finset.union_subset ((mem_powerset.1 hV).trans Finset.sdiff_subset) hUX
        · have hdisj : Disjoint V U :=
            Disjoint.mono_left (mem_powerset.1 hV) Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
    have hsingle : ∑ U ∈ X.powerset,
        ((X.powerset.filter fun E => U ⊆ E).card : ZMod 2) * f (fun i => decide (i ∈ U)) =
        f (fun i => decide (i ∈ X)) := by
      rw [Finset.sum_eq_single X]
      · rw [hcount X Subset.rfl, Finset.sdiff_self, card_empty, pow_zero, Nat.cast_one, one_mul]
      · intro U hU hne
        have hUX : U ⊆ X := mem_powerset.1 hU
        have hpos : 0 < (X \ U).card := by
          rw [Finset.card_pos]
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hne (Finset.Subset.antisymm hUX hempty)
        rw [hcount U hUX, Nat.cast_pow, Nat.cast_ofNat]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_pow hpos.ne', zero_mul]
      · intro hXmem
        exact absurd (mem_powerset.2 Subset.rfl) hXmem
    rw [hsingle]
    congr 1
    ext i
    simp only [X, mem_filter, mem_univ, true_and]
    cases x i <;> rfl

/-- **Smolensky-style dimension bound on symmetric tail layers**: if `Q` has degree at most `D`
over `ZMod 2` and `2 r < #ι`, then the set `G` where `Q = 1` on `{weight ≥ #ι - r}` or `Q = 0`
on `{weight ≤ r}` has cardinality at most `∑_{j = 0}^{r + D} C(#ι, j)`. -/
private theorem smolensky_layers_card_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D r : ℕ} {Q : (ι → Bool) → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) ι D)
    (hr : 2 * r < Fintype.card ι) :
    ((univ.filter fun x : ι → Bool => Fintype.card ι - r ≤ cardTrue x ∧ Q x = 1) ∪
      (univ.filter fun x : ι → Bool => cardTrue x ≤ r ∧ Q x = 0)).card ≤
      ∑ j ∈ range (r + D + 1), (Fintype.card ι).choose j := by
  classical
  let m := Fintype.card ι
  let U1 : Finset (ι → Bool) := univ.filter fun x => m - r ≤ cardTrue x ∧ Q x = 1
  let L0 : Finset (ι → Bool) := univ.filter fun x => cardTrue x ≤ r ∧ Q x = 0
  let G : Finset (ι → Bool) := U1 ∪ L0
  let MonSet : Finset (Finset ι) := (univ : Finset ι).powerset.filter fun S => #S ≤ r + D
  let evalMap : (MonSet → ZMod 2) → (G → ZMod 2) :=
    fun c x => ∑ S : MonSet, c S * monomial (ZMod 2) S.1 x.1
  have hsurj : Function.Surjective evalMap := by
    intro f
    obtain ⟨h1, hh1_mem, hh1_eq⟩ := exists_lowDegree_eq_on_cardTrue_le r
      (fun x : ι → Bool => if hx : x ∈ G then f ⟨x, hx⟩ else 0)
    obtain ⟨h2', hh2'_mem, hh2'_eq⟩ := exists_lowDegree_eq_on_cardTrue_le r
      (fun y : ι → Bool =>
        if hy : (fun i => !y i) ∈ G then f ⟨fun i => !y i, hy⟩ - h1 (fun i => !y i) else 0)
    let h2 : (ι → Bool) → ZMod 2 := fun x => h2' (fun i => !x i)
    have hh2_mem : h2 ∈ lowDegree (ZMod 2) ι r := comp_not_mem_lowDegree hh2'_mem
    let H : (ι → Bool) → ZMod 2 := h1 + Q * h2
    have hH_mem : H ∈ lowDegree (ZMod 2) ι (r + D) := by
      refine Submodule.add_mem _ (lowDegree_mono (Nat.le_add_right r D) hh1_mem) ?_
      have hmul := mul_mem_lowDegree hQ hh2_mem
      rwa [add_comm] at hmul
    have hH_eq : ∀ x : G, H x.1 = f x := by
      intro ⟨x, hx⟩
      rcases mem_union.1 hx with hxU | hxL
      · have hx_w : m - r ≤ cardTrue x := (mem_filter.1 hxU).2.1
        have hx_Q : Q x = 1 := (mem_filter.1 hxU).2.2
        have hnot_w : cardTrue (fun i => !x i) ≤ r := by
          rw [cardTrue_not]
          omega
        have hh2x : h2 x = f ⟨x, hx⟩ - h1 x := by
          dsimp [h2]
          rw [hh2'_eq (fun i => !x i) hnot_w]
          have hnn : (fun i => !(!x i)) = x := by ext i; simp
          simp only [hnn, hx, ↓reduceDIte]
        change h1 x + Q x * h2 x = f ⟨x, hx⟩
        rw [hx_Q, one_mul, hh2x, add_sub_cancel]
      · have hx_w : cardTrue x ≤ r := (mem_filter.1 hxL).2.1
        have hx_Q : Q x = 0 := (mem_filter.1 hxL).2.2
        have hh1x : h1 x = f ⟨x, hx⟩ := by
          rw [hh1_eq x hx_w, dite_eq_left hx]
        change h1 x + Q x * h2 x = f ⟨x, hx⟩
        rw [hx_Q, zero_mul, add_zero, hh1x]
    rw [lowDegree, Submodule.mem_span_image_iff_exists_fun] at hH_mem
    obtain ⟨U, hU_sub, c, hc_eq⟩ := hH_mem
    let c' : MonSet → ZMod 2 := fun S => if h : S.1 ∈ U then c ⟨S.1, h⟩ else 0
    refine ⟨c', ?_⟩
    ext x
    have hval := congrFun hc_eq x.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    rw [← hH_eq x, ← hval]
    dsimp [evalMap, c']
    have hU_mem : ∀ S ∈ U, S ∈ MonSet := fun S hS => by
      have hS' := hU_sub hS
      rw [Set.mem_ofPred_eq] at hS'
      exact mem_filter.2 ⟨mem_powerset.2 (subset_univ S), hS'⟩
    have hsum1 :
        ∑ S ∈ MonSet.attach, (if h : S.1 ∈ U then c ⟨S.1, h⟩ else 0) * monomial (ZMod 2) S.1 x.1 =
        ∑ S ∈ MonSet, if h : S ∈ U then c ⟨S, h⟩ * monomial (ZMod 2) S x.1 else 0 := by
      rw [← Finset.sum_attach MonSet
        (fun S => if h : S ∈ U then c ⟨S, h⟩ * monomial (ZMod 2) S x.1 else 0)]
      refine sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    have hsum2 :
        ∑ S ∈ U.attach, c S * monomial (ZMod 2) S.1 x.1 =
        ∑ S ∈ U, if h : S ∈ U then c ⟨S, h⟩ * monomial (ZMod 2) S x.1 else 0 := by
      rw [← Finset.sum_attach U
        (fun S => if h : S ∈ U then c ⟨S, h⟩ * monomial (ZMod 2) S x.1 else 0)]
      refine sum_congr rfl fun S _ => ?_
      simp [S.2]
    rw [hsum1, hsum2]
    symm
    exact sum_subset (fun S hS => hU_mem S hS) (fun S _ hSU => by simp [hSU])
  have hcard_fun : Fintype.card (G → ZMod 2) ≤ Fintype.card (MonSet → ZMod 2) :=
    Fintype.card_le_of_surjective evalMap hsurj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard_fun
  have hG_le : G.card ≤ MonSet.card :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hcard_fun
  have hMon_eq : MonSet.card = ∑ j ∈ range (r + D + 1), m.choose j := by
    have hbi : MonSet = (range (r + D + 1)).biUnion
        (fun j => (univ : Finset ι).powersetCard j) := by
      ext S
      simp only [MonSet, mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion,
        mem_range, mem_powersetCard]
      exact ⟨fun h => ⟨#S, by omega, rfl⟩, fun ⟨j, hj, hEq⟩ => by omega⟩
    rw [hbi, Finset.card_biUnion]
    · refine sum_congr rfl fun j _ => ?_
      rw [Finset.card_powersetCard, Finset.card_univ]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hSi hSj
      have hi := (mem_powersetCard.1 hSi).2
      have hj := (mem_powersetCard.1 hSj).2
      exact hij (hi.symm.trans hj)
  exact hG_le.trans_eq hMon_eq

/-- Difference bound on symmetric tail layers:
`#{Q = 1 ∧ weight ≥ m - r} - #{Q = 1 ∧ weight ≤ r} ≤ ∑_{j = r + 1}^{r + D} C(m, j)`. -/
private theorem layer_diff_le_choose_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D r : ℕ} {Q : (ι → Bool) → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) ι D)
    (hr : 2 * r < Fintype.card ι) :
    ((univ.filter fun x : ι → Bool => Fintype.card ι - r ≤ cardTrue x ∧ Q x = 1).card : ℝ) -
      ((univ.filter fun x : ι → Bool => cardTrue x ≤ r ∧ Q x = 1).card : ℝ) ≤
      ∑ j ∈ Icc (r + 1) (r + D), ((Fintype.card ι).choose j : ℝ) := by
  let m := Fintype.card ι
  let U1 : Finset (ι → Bool) := univ.filter fun x => m - r ≤ cardTrue x ∧ Q x = 1
  let L0 : Finset (ι → Bool) := univ.filter fun x => cardTrue x ≤ r ∧ Q x = 0
  let L1 : Finset (ι → Bool) := univ.filter fun x => cardTrue x ≤ r ∧ Q x = 1
  let L : Finset (ι → Bool) := univ.filter fun x => cardTrue x ≤ r
  have hdisj_UL : Disjoint U1 L0 := by
    rw [Finset.disjoint_filter]
    intro x _ hU hL
    omega
  have hL_part : L0.card + L1.card = L.card := by
    have hdisj : Disjoint L0 L1 := by
      rw [Finset.disjoint_filter]
      intro x _ h0 h1
      have : (0 : ZMod 2) = 1 := h0.2.symm.trans h1.2
      exact absurd this (by decide)
    have hunion : L0 ∪ L1 = L := by
      ext x
      simp only [L0, L1, L, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hx
        rcases zmod2_eq_zero_or_one (Q x) with h0 | h1
        · exact Or.inl ⟨hx, h0⟩
        · exact Or.inr ⟨hx, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hL_card : L.card = ∑ j ∈ range (r + 1), m.choose j := by
    have hbi : L = (range (r + 1)).biUnion
        (fun j => univ.filter fun x : ι → Bool => cardTrue x = j) := by
      ext x
      simp only [L, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
      exact ⟨fun h => ⟨cardTrue x, by omega, rfl⟩, fun ⟨j, hj, hEq⟩ => by omega⟩
    rw [hbi, Finset.card_biUnion]
    · refine sum_congr rfl fun j _ => ?_
      have hcard_j : (univ.filter fun x : ι → Bool => cardTrue x = j).card =
          ((univ : Finset ι).powersetCard j).card := by
        refine Finset.card_bij (fun x _ => univ.filter fun i => x i = true)
          (fun x hx => mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hx).2⟩)
          (fun x _ y _ hxy => ?_)
          (fun S hS => ⟨fun i => decide (i ∈ S), ?_, ?_⟩)
        · ext i
          have hi : i ∈ (univ.filter fun i => x i = true) ↔
              i ∈ (univ.filter fun i => y i = true) := by
            rw [hxy]
          simp only [mem_filter, mem_univ, true_and] at hi
          cases hx' : x i <;> cases hy' : y i <;> simp_all
        · rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          unfold cardTrue
          have : (univ.filter fun i : ι => decide (i ∈ S) = true) = S := by
            ext i; simp
          rw [this]
          exact (mem_powersetCard.1 hS).2
        · ext i; simp
      rw [hcard_j, Finset.card_powersetCard, Finset.card_univ]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact hij (h1.symm.trans h2)
  have hsmol := smolensky_layers_card_le hQ hr
  rw [Finset.card_union_of_disjoint hdisj_UL] at hsmol
  have hsplit : ∑ j ∈ range (r + D + 1), m.choose j =
      (∑ j ∈ range (r + 1), m.choose j) + ∑ j ∈ Icc (r + 1) (r + D), m.choose j := by
    have hdisj : Disjoint (range (r + 1)) (Icc (r + 1) (r + D)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [mem_range] at hj1
      rw [mem_Icc] at hj2
      omega
    have hunion : range (r + 1) ∪ Icc (r + 1) (r + D) = range (r + D + 1) := by
      ext j
      simp only [mem_union, mem_range, mem_Icc]
      omega
    rw [← Finset.sum_union hdisj, hunion]
  have hnat : U1.card + L0.card ≤ L.card + ∑ j ∈ Icc (r + 1) (r + D), m.choose j := by
    rw [hL_card, ← hsplit]
    exact hsmol
  have hnat' : U1.card ≤ L1.card + ∑ j ∈ Icc (r + 1) (r + D), m.choose j := by omega
  have hcast : (U1.card : ℝ) ≤ (L1.card : ℝ) + ∑ j ∈ Icc (r + 1) (r + D), (m.choose j : ℝ) := by
    exact_mod_cast hnat'
  linarith only [hcast]

/-- Express `bernoulliWeight p x` in terms of `cardTrue x`. -/
private theorem bernoulliWeight_eq_pow {ι : Type*} [Fintype ι] (p : ℝ) (x : ι → Bool) :
    bernoulliWeight p x = p ^ cardTrue x * (1 - p) ^ (Fintype.card ι - cardTrue x) := by
  classical
  unfold bernoulliWeight cardTrue
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have hdisj : Disjoint (univ.filter fun i : ι => x i = true)
      (univ.filter fun i : ι => ¬x i = true) :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
  have hunion : (univ.filter fun i : ι => x i = true) ∪
      (univ.filter fun i : ι => ¬x i = true) = univ := by
    ext i; by_cases h : x i = true <;> simp [h]
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at hcard
  omega

/-- Derivative of `p ↦ p^a * (1 - p)^b` at `p = 1/2`. -/
private theorem hasDerivAt_pow_mul_one_sub_pow_half (a b : ℕ) :
    HasDerivAt (fun p : ℝ => p ^ a * (1 - p) ^ b)
      (2 * ((a : ℝ) - (b : ℝ)) * (1 / 2 : ℝ) ^ (a + b)) (1 / 2) := by
  have h1 : HasDerivAt (fun p : ℝ => p ^ a) ((a : ℝ) * (1 / 2 : ℝ) ^ (a - 1)) (1 / 2) :=
    hasDerivAt_pow a (1 / 2 : ℝ)
  have hsub : HasDerivAt (fun p : ℝ => 1 - p) (-1) (1 / 2) := by
    simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun p : ℝ => (1 - p) ^ b)
      ((b : ℝ) * (1 - (1 / 2 : ℝ)) ^ (b - 1) * (-1)) (1 / 2) :=
    hsub.pow b
  have hmul := h1.mul h2
  convert hmul using 1
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12]
  have ha_eq : (a : ℝ) * (1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) ^ b =
      2 * (a : ℝ) * (1 / 2 : ℝ) ^ (a + b) := by
    cases a with
    | zero => simp
    | succ a' =>
      simp only [Nat.add_sub_cancel, Nat.succ_add, pow_succ]
      rw [pow_add]
      ring
  have hb_eq : (1 / 2 : ℝ) ^ a * ((b : ℝ) * (1 / 2 : ℝ) ^ (b - 1) * -1) =
      -(2 * (b : ℝ) * (1 / 2 : ℝ) ^ (a + b)) := by
    cases b with
    | zero => simp
    | succ b' =>
      rw [Nat.succ_sub_one, pow_add, pow_succ]
      ring
  rw [ha_eq, hb_eq]
  ring

/-- Derivative of `p ↦ bernoulliAverage p f` at `p = 1/2`. -/
private theorem hasDerivAt_bernoulliAverage_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    HasDerivAt (fun p : ℝ => bernoulliAverage p f)
      (2 * (1 / 2 : ℝ) ^ Fintype.card ι *
        ∑ x : ι → Bool, f x * (2 * (cardTrue x : ℝ) - (Fintype.card ι : ℝ))) (1 / 2) := by
  have heq : (fun p : ℝ => bernoulliAverage p f) =
      fun p => ∑ x : ι → Bool,
        (p ^ cardTrue x * (1 - p) ^ (Fintype.card ι - cardTrue x)) * f x := by
    ext p
    unfold bernoulliAverage
    refine sum_congr rfl fun x _ => ?_
    rw [bernoulliWeight_eq_pow]
  rw [heq]
  have hsum : HasDerivAt
      (fun p : ℝ => ∑ x : ι → Bool,
        (p ^ cardTrue x * (1 - p) ^ (Fintype.card ι - cardTrue x)) * f x)
      (∑ x : ι → Bool,
        (2 * ((cardTrue x : ℝ) - ((Fintype.card ι - cardTrue x : ℕ) : ℝ)) *
          (1 / 2 : ℝ) ^ (cardTrue x + (Fintype.card ι - cardTrue x))) * f x) (1 / 2) := by
    simpa using HasDerivAt.fun_sum fun x (_ : x ∈ (univ : Finset (ι → Bool))) =>
      (hasDerivAt_pow_mul_one_sub_pow_half (cardTrue x)
        (Fintype.card ι - cardTrue x)).mul_const (f x)
  convert hsum using 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hle : cardTrue x ≤ Fintype.card ι := by
    unfold cardTrue
    exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  rw [Nat.add_sub_of_le hle, Nat.cast_sub hle]
  ring

/-- `p ↦ bernoulliAverage p f` is differentiable everywhere on `ℝ`. -/
private theorem differentiable_bernoulliAverage {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    Differentiable ℝ (fun p : ℝ => bernoulliAverage p f) := by
  have heq : (fun p : ℝ => bernoulliAverage p f) =
      fun p => ∑ x : ι → Bool,
        (p ^ cardTrue x * (1 - p) ^ (Fintype.card ι - cardTrue x)) * f x := by
    ext p
    unfold bernoulliAverage
    refine sum_congr rfl fun x _ => ?_
    rw [bernoulliWeight_eq_pow]
  rw [heq]
  refine Differentiable.fun_sum fun x _ => ?_
  refine Differentiable.mul ?_ (differentiable_const (f x))
  refine Differentiable.mul (differentiable_pow (cardTrue x)) ?_
  exact ((differentiable_const (1 : ℝ)).sub differentiable_id).pow (Fintype.card ι - cardTrue x)

/-- Elementary telescoping identity: for `w ≤ m`,
`2 w - m = ∑_{k = 1}^{m} (1_{w ≥ max(k, m + 1 - k)} - 1_{w ≤ m - max(k, m + 1 - k)})`. -/
private theorem two_mul_sub_eq_sum_symm_ind {m w : ℕ} (hw : w ≤ m) :
    (2 * (w : ℝ) - (m : ℝ)) =
      ∑ k ∈ Icc 1 m,
        ((if max k (m + 1 - k) ≤ w then (1 : ℝ) else 0) -
         (if w ≤ m - max k (m + 1 - k) then (1 : ℝ) else 0)) := by
  have h1 : (w : ℝ) = ∑ k ∈ Icc 1 m, if k ≤ w then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Icc 1 m).filter (fun k => k ≤ w) = Icc 1 w := by
      ext k
      simp only [mem_filter, mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    simp
  have h2 : ((m - w : ℕ) : ℝ) = ∑ k ∈ Icc 1 m, if w ≤ m - k then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hfilt : (Icc 1 m).filter (fun k => w ≤ m - k) = Icc 1 (m - w) := by
      ext k
      simp only [mem_filter, mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc]
    simp
  have hdiff : (2 * (w : ℝ) - (m : ℝ)) =
      ∑ k ∈ Icc 1 m, ((if k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - k then (1 : ℝ) else 0)) := by
    rw [sum_sub_distrib, ← h1, ← h2, Nat.cast_sub hw]
    ring
  rw [hdiff]
  have hsymm : ∑ k ∈ Icc 1 m,
      ((if k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - k then (1 : ℝ) else 0)) =
      ∑ k ∈ Icc 1 m,
      ((if m + 1 - k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - (m + 1 - k) then (1 : ℝ) else 0)) := by
    refine sum_bij (fun k _ => m + 1 - k) (fun k hk => ?_) (fun a ha b hb hab => ?_)
      (fun k hk => ⟨m + 1 - k, ?_, ?_⟩) (fun k hk => ?_)
    · rw [mem_Icc] at hk ⊢; omega
    · rw [mem_Icc] at ha hb; omega
    · rw [mem_Icc] at hk ⊢; omega
    · rw [mem_Icc] at hk; omega
    · rw [mem_Icc] at hk
      have h1' : m + 1 - (m + 1 - k) = k := by omega
      rw [h1']
  have hpt (k : ℕ) (hk : k ∈ Icc 1 m) :
      ((if k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - k then (1 : ℝ) else 0)) +
      ((if m + 1 - k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - (m + 1 - k) then (1 : ℝ) else 0)) =
      2 * ((if max k (m + 1 - k) ≤ w then (1 : ℝ) else 0) -
           (if w ≤ m - max k (m + 1 - k) then (1 : ℝ) else 0)) := by
    rw [mem_Icc] at hk
    by_cases hkm : k ≤ m + 1 - k
    · rw [max_eq_right hkm]
      by_cases h1 : m + 1 - k ≤ w
      · have a1 : k ≤ w := by omega
        have a2 : ¬ w ≤ m - k := by omega
        have a3 : ¬ w ≤ m - (m + 1 - k) := by omega
        simp [h1, a1, a2, a3]; ring
      · by_cases h2 : w ≤ m - (m + 1 - k)
        · have a1 : ¬ k ≤ w := by omega
          have a2 : w ≤ m - k := by omega
          simp [h1, h2, a1, a2]; ring
        · have a1 : k ≤ w := by omega
          have a2 : w ≤ m - k := by omega
          simp [h1, h2, a1, a2]
    · have hmk : m + 1 - k ≤ k := by omega
      rw [max_eq_left hmk]
      by_cases h1 : k ≤ w
      · have a1 : m + 1 - k ≤ w := by omega
        have a2 : ¬ w ≤ m - k := by omega
        have a3 : ¬ w ≤ m - (m + 1 - k) := by omega
        simp [h1, a1, a2, a3]; ring
      · by_cases h2 : w ≤ m - k
        · have a1 : ¬ m + 1 - k ≤ w := by omega
          have a2 : w ≤ m - (m + 1 - k) := by omega
          simp [h1, h2, a1, a2]; ring
        · have a1 : m + 1 - k ≤ w := by omega
          have a2 : w ≤ m - (m + 1 - k) := by omega
          simp [h1, h2, a1, a2]
  have h2sum :
      2 * ∑ k ∈ Icc 1 m,
        ((if k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - k then (1 : ℝ) else 0)) =
      2 * ∑ k ∈ Icc 1 m,
        ((if max k (m + 1 - k) ≤ w then (1 : ℝ) else 0) -
         (if w ≤ m - max k (m + 1 - k) then (1 : ℝ) else 0)) := by
    calc 2 * ∑ k ∈ Icc 1 m,
            ((if k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - k then (1 : ℝ) else 0))
        = (∑ k ∈ Icc 1 m, ((if k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - k then (1 : ℝ) else 0))) +
          (∑ k ∈ Icc 1 m, ((if m + 1 - k ≤ w then (1 : ℝ) else 0) -
            (if w ≤ m - (m + 1 - k) then (1 : ℝ) else 0))) := by
          rw [← hsymm]; ring
      _ = ∑ k ∈ Icc 1 m,
          (((if k ≤ w then (1 : ℝ) else 0) - (if w ≤ m - k then (1 : ℝ) else 0)) +
           ((if m + 1 - k ≤ w then (1 : ℝ) else 0) -
            (if w ≤ m - (m + 1 - k) then (1 : ℝ) else 0))) := by
          rw [← sum_add_distrib]
      _ = ∑ k ∈ Icc 1 m,
          2 * ((if max k (m + 1 - k) ≤ w then (1 : ℝ) else 0) -
               (if w ≤ m - max k (m + 1 - k) then (1 : ℝ) else 0)) :=
          sum_congr rfl hpt
      _ = _ := by rw [← mul_sum]
  linarith only [h2sum]

/-- Upper bound on the uniform derivative: `deriv (p ↦ ℙ_{N_p^ι}[Q = 1]) (1/2) ≤ 4 D`. -/
private theorem deriv_bernoulliAverage_half_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} {Q : (ι → Bool) → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) ι D) :
    deriv (fun p : ℝ => bernoulliAverage p (fun x => if Q x = 1 then (1 : ℝ) else 0)) (1 / 2) ≤
      4 * (D : ℝ) := by
  let m := Fintype.card ι
  rw [(hasDerivAt_bernoulliAverage_half _).deriv]
  have hsum_eq :
      ∑ x : ι → Bool, (if Q x = 1 then (1 : ℝ) else 0) * (2 * (cardTrue x : ℝ) - (m : ℝ)) =
      ∑ k ∈ Icc 1 m,
        (((univ.filter fun x : ι → Bool =>
            m - (m - max k (m + 1 - k)) ≤ cardTrue x ∧ Q x = 1).card : ℝ) -
         ((univ.filter fun x : ι → Bool =>
            cardTrue x ≤ m - max k (m + 1 - k) ∧ Q x = 1).card : ℝ)) := by
    have hpt (x : ι → Bool) :
        (if Q x = 1 then (1 : ℝ) else 0) * (2 * (cardTrue x : ℝ) - (m : ℝ)) =
        ∑ k ∈ Icc 1 m, (if Q x = 1 then (1 : ℝ) else 0) *
          ((if max k (m + 1 - k) ≤ cardTrue x then (1 : ℝ) else 0) -
           (if cardTrue x ≤ m - max k (m + 1 - k) then (1 : ℝ) else 0)) := by
      have hw : cardTrue x ≤ m := by
        unfold cardTrue
        exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ
      rw [two_mul_sub_eq_sum_symm_ind hw, mul_sum]
    simp_rw [hpt]
    rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    have hmax_le : max k (m + 1 - k) ≤ m := by omega
    have hsub_sub : m - (m - max k (m + 1 - k)) = max k (m + 1 - k) := Nat.sub_sub_self hmax_le
    rw [hsub_sub]
    simp_rw [mul_sub]
    rw [sum_sub_distrib]
    congr 1
    · have h1 : ∀ x : ι → Bool,
          (if Q x = 1 then (1 : ℝ) else 0) *
            (if max k (m + 1 - k) ≤ cardTrue x then (1 : ℝ) else 0) =
          if max k (m + 1 - k) ≤ cardTrue x ∧ Q x = 1 then (1 : ℝ) else 0 := by
        intro x
        by_cases hA : Q x = 1 <;> by_cases hB : max k (m + 1 - k) ≤ cardTrue x <;>
          simp [hA, hB]
      simp_rw [h1]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    · have h2 : ∀ x : ι → Bool,
          (if Q x = 1 then (1 : ℝ) else 0) *
            (if cardTrue x ≤ m - max k (m + 1 - k) then (1 : ℝ) else 0) =
          if cardTrue x ≤ m - max k (m + 1 - k) ∧ Q x = 1 then (1 : ℝ) else 0 := by
        intro x
        by_cases hA : Q x = 1 <;> by_cases hB : cardTrue x ≤ m - max k (m + 1 - k) <;>
          simp [hA, hB]
      simp_rw [h2]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq]
  have hstep1 :
      ∑ k ∈ Icc 1 m,
        (((univ.filter fun x : ι → Bool =>
            m - (m - max k (m + 1 - k)) ≤ cardTrue x ∧ Q x = 1).card : ℝ) -
         ((univ.filter fun x : ι → Bool =>
            cardTrue x ≤ m - max k (m + 1 - k) ∧ Q x = 1).card : ℝ)) ≤
      ∑ k ∈ Icc 1 m,
        ∑ j ∈ Icc (m - max k (m + 1 - k) + 1) (m - max k (m + 1 - k) + D),
          (m.choose j : ℝ) := by
    refine sum_le_sum fun k hk => ?_
    rw [mem_Icc] at hk
    have hr : 2 * (m - max k (m + 1 - k)) < m := by omega
    exact layer_diff_le_choose_sum hQ hr
  have hstep2 :
      ∑ k ∈ Icc 1 m,
        ∑ j ∈ Icc (m - max k (m + 1 - k) + 1) (m - max k (m + 1 - k) + D),
          (m.choose j : ℝ) ≤
      2 * ∑ r ∈ range (m + 1), ∑ j ∈ Icc (r + 1) (r + D), (m.choose j : ℝ) := by
    let g (r : ℕ) : ℝ := ∑ j ∈ Icc (r + 1) (r + D), (m.choose j : ℝ)
    have hg_nn (r : ℕ) : 0 ≤ g r := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hfiber : ∑ k ∈ Icc 1 m, g (m - max k (m + 1 - k)) =
        ∑ r ∈ range (m + 1),
          (((Icc 1 m).filter fun k => m - max k (m + 1 - k) = r).card : ℝ) * g r := by
      have hmap : ∀ k ∈ Icc 1 m, m - max k (m + 1 - k) ∈ range (m + 1) := by
        intro k hk; rw [mem_range]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_congr rfl (fun k hk => by rw [(mem_filter.1 hk).2]), sum_const, nsmul_eq_mul]
    rw [hfiber, mul_sum]
    refine sum_le_sum fun r _ => ?_
    have hcard_le2 : ((Icc 1 m).filter fun k => m - max k (m + 1 - k) = r).card ≤ 2 := by
      have hsub : ((Icc 1 m).filter fun k => m - max k (m + 1 - k) = r) ⊆
          ({r + 1, m - r} : Finset ℕ) := by
        intro k hk
        have hk1 := mem_Icc.1 (mem_filter.1 hk).1
        have hkr := (mem_filter.1 hk).2
        simp only [mem_insert, mem_singleton]
        omega
      exact (card_le_card hsub).trans Finset.card_le_two
    have hcard_R : (((Icc 1 m).filter fun k => m - max k (m + 1 - k) = r).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard_le2
    exact mul_le_mul_of_nonneg_right hcard_R (hg_nn r)
  have hstep3 :
      ∑ r ∈ range (m + 1), ∑ j ∈ Icc (r + 1) (r + D), (m.choose j : ℝ) ≤
      (D : ℝ) * (2 : ℝ) ^ m := by
    have hcut (r : ℕ) :
        ∑ j ∈ Icc (r + 1) (r + D), (m.choose j : ℝ) =
        ∑ j ∈ range (m + 1), if r + 1 ≤ j ∧ j ≤ r + D then (m.choose j : ℝ) else 0 := by
      rw [← sum_filter]
      symm
      refine sum_subset_zero_on_sdiff (fun j hj => ?_) (fun j hj => ?_) (fun _ _ => rfl)
      · rw [mem_filter] at hj; rw [mem_Icc]; exact hj.2
      · rw [mem_sdiff] at hj
        have hgt : m < j := by
          by_contra hle
          apply hj.2
          exact mem_filter.2 ⟨mem_range.2 (by omega), mem_Icc.1 hj.1⟩
        exact_mod_cast Nat.choose_eq_zero_of_lt hgt
    simp_rw [hcut]
    rw [sum_comm]
    have hsum_bin : ∑ j ∈ range (m + 1), (m.choose j : ℝ) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [← hsum_bin, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcard_leD : ((range (m + 1)).filter fun r => r + 1 ≤ j ∧ j ≤ r + D).card ≤ D := by
      have hsub : ((range (m + 1)).filter fun r => r + 1 ≤ j ∧ j ≤ r + D) ⊆
          Ico (j - D) j := by
        intro r hr
        have hcond := (mem_filter.1 hr).2
        rw [mem_Ico]
        omega
      exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    have hcard_R : (((range (m + 1)).filter fun r => r + 1 ≤ j ∧ j ≤ r + D).card : ℝ) ≤
        (D : ℝ) := by
      exact_mod_cast hcard_leD
    exact mul_le_mul_of_nonneg_right hcard_R (Nat.cast_nonneg _)
  have hcomb :
      ∑ k ∈ Icc 1 m,
        (((univ.filter fun x : ι → Bool =>
            m - (m - max k (m + 1 - k)) ≤ cardTrue x ∧ Q x = 1).card : ℝ) -
         ((univ.filter fun x : ι → Bool =>
            cardTrue x ≤ m - max k (m + 1 - k) ∧ Q x = 1).card : ℝ)) ≤
      2 * (D : ℝ) * (2 : ℝ) ^ m := by
    linarith only [hstep1, hstep2, hstep3]
  have hmul_pos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left hcomb hmul_pos
  have hpow_cancel : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  have hrhs : 2 * (1 / 2 : ℝ) ^ m * (2 * (D : ℝ) * (2 : ℝ) ^ m) = 4 * (D : ℝ) := by
    calc 2 * (1 / 2 : ℝ) ^ m * (2 * (D : ℝ) * (2 : ℝ) ^ m)
        = 4 * (D : ℝ) * ((1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
      _ = 4 * (D : ℝ) := by rw [hpow_cancel, mul_one]
  linarith only [hmul_le, hrhs]

/-- Two-sided bound on the uniform derivative: `|deriv (p ↦ ℙ_{N_p^ι}[Q = 1]) (1/2)| ≤ 4 D`. -/
private theorem deriv_bernoulliAverage_half_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ℕ} {Q : (ι → Bool) → ZMod 2} (hQ : Q ∈ lowDegree (ZMod 2) ι D) :
    |deriv (fun p : ℝ => bernoulliAverage p (fun x => if Q x = 1 then (1 : ℝ) else 0)) (1 / 2)| ≤
      4 * (D : ℝ) := by
  rw [abs_le]
  constructor
  · have h1Q : 1 - Q ∈ lowDegree (ZMod 2) ι D := one_sub_mem_lowDegree hQ
    have hub := deriv_bernoulliAverage_half_le h1Q
    have hrel : (fun p : ℝ => bernoulliAverage p (fun x => if (1 - Q) x = 1 then (1 : ℝ) else 0)) =
        fun p : ℝ => 1 - bernoulliAverage p (fun x => if Q x = 1 then (1 : ℝ) else 0) := by
      ext p
      have hpt : (fun x : ι → Bool => if (1 - Q) x = 1 then (1 : ℝ) else 0) =
          fun x => 1 - (if Q x = 1 then (1 : ℝ) else 0) := by
        ext x
        change (if 1 - Q x = 1 then (1 : ℝ) else 0) = 1 - (if Q x = 1 then (1 : ℝ) else 0)
        rcases zmod2_eq_zero_or_one (Q x) with h | h <;> rw [h] <;> norm_num
      rw [hpt, bernoulliAverage_sub, bernoulliAverage_const]
    rw [hrel] at hub
    have hd : HasDerivAt
        (fun p : ℝ => 1 - bernoulliAverage p (fun x => if Q x = 1 then (1 : ℝ) else 0))
        (-deriv (fun p : ℝ => bernoulliAverage p (fun x => if Q x = 1 then (1 : ℝ) else 0))
          (1 / 2)) (1 / 2) :=
      ((differentiable_bernoulliAverage _).differentiableAt.hasDerivAt).const_sub (1 : ℝ)
    rw [hd.deriv] at hub
    linarith only [hub]
  · exact deriv_bernoulliAverage_half_le hQ

/-- Exact two-stage Bernoulli rescaling identity:
`bernoulliAverage ((2p - 1) + 2(1 - p)u) f` equals
`∑_A (2(1-p))^{|A|} (2p-1)^{t-|A|} bernoulliAverage u (f|_A)`. -/
private theorem bernoulliAverage_rescale_eq {t : ℕ} (p u : ℝ) (f : BitString t → ℝ) :
    bernoulliAverage ((2 * p - 1) + 2 * (1 - p) * u) f =
      ∑ A : Finset (Fin t),
        (2 * (1 - p)) ^ A.card * (2 * p - 1) ^ (t - A.card) *
          bernoulliAverage u (fun y : {i : Fin t // i ∈ A} → Bool =>
            f (fun i => if h : i ∈ A then y ⟨i, h⟩ else true)) := by
  classical
  have hrhs_term (A : Finset (Fin t)) :
      (2 * (1 - p)) ^ A.card * (2 * p - 1) ^ (t - A.card) *
        bernoulliAverage u (fun y : {i : Fin t // i ∈ A} → Bool =>
          f (fun i => if h : i ∈ A then y ⟨i, h⟩ else true)) =
      ∑ x : BitString t,
        (∏ i ∈ A, (2 * (1 - p) * if x i then u else 1 - u)) *
        (∏ i ∈ Aᶜ, ((2 * p - 1) * if x i then 1 else 0)) * f x := by
    let S_A : Finset (BitString t) := univ.filter fun x => ∀ i ∈ Aᶜ, x i = true
    have hzero :
        ∑ x : BitString t,
          (∏ i ∈ A, (2 * (1 - p) * if x i then u else 1 - u)) *
          (∏ i ∈ Aᶜ, ((2 * p - 1) * if x i then 1 else 0)) * f x =
        ∑ x ∈ S_A,
          (∏ i ∈ A, (2 * (1 - p) * if x i then u else 1 - u)) *
          (∏ i ∈ Aᶜ, ((2 * p - 1) * if x i then 1 else 0)) * f x := by
      symm
      refine sum_subset (subset_univ S_A) fun x _ hx => ?_
      simp only [S_A, mem_filter, mem_univ, true_and, not_forall] at hx
      obtain ⟨i, hiAc, hxf⟩ := hx
      have hxf' : x i = false := by cases h : x i <;> simp_all
      have hp0 : ∏ j ∈ Aᶜ, ((2 * p - 1) * if x j then (1 : ℝ) else 0) = 0 :=
        prod_eq_zero hiAc (by simp [hxf'])
      rw [hp0, mul_zero, zero_mul]
    rw [hzero]
    unfold bernoulliAverage
    rw [mul_sum]
    let emb : ({i : Fin t // i ∈ A} → Bool) → BitString t :=
      fun y i => if h : i ∈ A then y ⟨i, h⟩ else true
    refine sum_bij (fun y _ => emb y) (fun y _ => ?_) (fun y1 _ y2 _ h => ?_)
      (fun x hx => ?_) (fun y _ => ?_)
    · simp only [S_A, mem_filter, mem_univ, true_and]
      intro i hi
      have hni : i ∉ A := mem_compl.1 hi
      simp [emb, hni]
    · ext ⟨i, hi⟩
      have hi' := congrFun h i
      simp only [emb, dite_eq_left hi] at hi'
      exact hi'
    · refine ⟨fun i => x i.1, mem_univ _, ?_⟩
      have hx' : ∀ i ∈ Aᶜ, x i = true := (mem_filter.1 hx).2
      ext i
      by_cases hi : i ∈ A
      · simp [emb, hi]
      · simp [emb, hi, hx' i (mem_compl.2 hi)]
    · have hprodA :
          ∏ i ∈ A, (2 * (1 - p) * if emb y i then u else 1 - u) =
          (2 * (1 - p)) ^ A.card * bernoulliWeight u y := by
        rw [prod_mul_distrib, prod_const]
        congr 1
        unfold bernoulliWeight
        rw [← Finset.prod_coe_sort A (fun i => if emb y i then u else 1 - u)]
        refine prod_congr rfl fun ⟨i, hi⟩ _ => ?_
        simp [emb, hi]
      have hprodAc :
          ∏ i ∈ Aᶜ, ((2 * p - 1) * if emb y i then (1 : ℝ) else 0) =
          (2 * p - 1) ^ (t - A.card) := by
        have h1 : ∀ i ∈ Aᶜ, ((2 * p - 1) * if emb y i then (1 : ℝ) else 0) = 2 * p - 1 := by
          intro i hi
          have hni : i ∉ A := mem_compl.1 hi
          simp [emb, hni]
        rw [prod_congr rfl h1, prod_const, Finset.card_compl, Fintype.card_fin]
      rw [hprodA, hprodAc]
      ring
  simp_rw [hrhs_term]
  rw [sum_comm]
  unfold bernoulliAverage
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul]
  congr 1
  unfold bernoulliWeight
  have hadd := Finset.prod_add
    (fun i : Fin t => 2 * (1 - p) * if x i then u else 1 - u)
    (fun i : Fin t => (2 * p - 1) * if x i then (1 : ℝ) else 0)
    (univ : Finset (Fin t))
  have hpow : (univ : Finset (Fin t)).powerset = univ := by
    ext A; simp
  rw [hpow] at hadd
  have hsdiff (A : Finset (Fin t)) : (univ : Finset (Fin t)) \ A = Aᶜ := by
    ext i; simp
  simp_rw [hsdiff] at hadd
  rw [← hadd]
  refine prod_congr rfl fun i _ => ?_
  cases x i <;> simp <;> ring

/-- **Biased derivative bound for low-degree `𝔽₂` polynomials**:
For any `Q ∈ lowDegree (ZMod 2) (Fin t) D` and `p ∈ (0, 1)`,
`|d/dp ℙ_{N_p^t}[Q = 1]| ≤ 2 D / min(p, 1 - p)`. -/
theorem deriv_bernoulliAverage_lowDegree_abs_le {t D : ℕ} {Q : BitString t → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin t) D) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    |deriv (fun r : ℝ => bernoulliAverage r (fun x => if Q x = 1 then (1 : ℝ) else 0)) p| ≤
      2 * (D : ℝ) / min p (1 - p) := by
  let f : BitString t → ℝ := fun x => if Q x = 1 then 1 else 0
  have hge_half : ∀ (Q' : BitString t → ZMod 2), Q' ∈ lowDegree (ZMod 2) (Fin t) D →
      ∀ (q : ℝ), 1 / 2 ≤ q → q < 1 →
      |deriv (fun r : ℝ => bernoulliAverage r (fun x => if Q' x = 1 then (1 : ℝ) else 0)) q| ≤
        2 * (D : ℝ) / (1 - q) := by
    intro Q' hQ' q hq_half hq1
    let f' : BitString t → ℝ := fun x => if Q' x = 1 then 1 else 0
    let F : ℝ → ℝ := fun r => bernoulliAverage r f'
    let lin : ℝ → ℝ := fun u => (2 * q - 1) + 2 * (1 - q) * u
    have hlin_val : lin (1 / 2) = q := by dsimp [lin]; ring
    have hlin_deriv : HasDerivAt lin (2 * (1 - q)) (1 / 2) := by
      have h1 : HasDerivAt (fun u : ℝ => 2 * (1 - q) * u) (2 * (1 - q)) (1 / 2) := by
        simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (2 * (1 - q))
      simpa [lin] using h1.const_add (2 * q - 1)
    have hF_deriv : HasDerivAt F (deriv F q) q :=
      (differentiable_bernoulliAverage (ι := Fin t) f').differentiableAt.hasDerivAt
    have hcomp_deriv : HasDerivAt (fun u => F (lin u)) (deriv F q * (2 * (1 - q))) (1 / 2) := by
      change HasDerivAt (F ∘ lin) (deriv F q * (2 * (1 - q))) (1 / 2)
      exact HasDerivAt.comp (1 / 2 : ℝ) (hlin_val.symm ▸ hF_deriv) hlin_deriv
    let gA (A : Finset (Fin t)) : ℝ → ℝ :=
      fun u => bernoulliAverage u (fun y : {i : Fin t // i ∈ A} → Bool =>
        f' (fun i => if h : i ∈ A then y ⟨i, h⟩ else true))
    have hF_eq : (fun u => F (lin u)) =
        fun u => ∑ A : Finset (Fin t),
          (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * gA A u := by
      ext u
      exact bernoulliAverage_rescale_eq q u f'
    have hrhs_deriv : HasDerivAt
        (fun u => ∑ A : Finset (Fin t),
          (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * gA A u)
        (∑ A : Finset (Fin t),
          (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * deriv (gA A) (1 / 2)) (1 / 2) := by
      simpa using HasDerivAt.fun_sum fun A (_ : A ∈ (univ : Finset (Finset (Fin t)))) =>
        ((differentiable_bernoulliAverage (ι := {i : Fin t // i ∈ A})
          _).differentiableAt.hasDerivAt).const_mul
          ((2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card))
    rw [hF_eq] at hcomp_deriv
    have hderiv_eq : deriv F q * (2 * (1 - q)) =
        ∑ A : Finset (Fin t),
          (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * deriv (gA A) (1 / 2) :=
      hcomp_deriv.unique hrhs_deriv
    have hQA_bound (A : Finset (Fin t)) : |deriv (gA A) (1 / 2)| ≤ 4 * (D : ℝ) := by
      let φ : ({i : Fin t // i ∈ A} → Bool) → BitString t :=
        fun y i => if h : i ∈ A then y ⟨i, h⟩ else true
      have hφ_deg : ∀ i : Fin t,
          (fun y : {i : Fin t // i ∈ A} → Bool => bitVal (ZMod 2) (φ y i)) ∈
            lowDegree (ZMod 2) {i : Fin t // i ∈ A} 1 := by
        intro i
        by_cases hi : i ∈ A
        · have heq : (fun y : {i : Fin t // i ∈ A} → Bool => bitVal (ZMod 2) (φ y i)) =
              fun y => bitVal (ZMod 2) (y ⟨i, hi⟩) := by
            ext y; simp [φ, hi]
          rw [heq]
          exact bitVal_mem_lowDegree (⟨i, hi⟩ : {i : Fin t // i ∈ A})
        · have heq : (fun y : {i : Fin t // i ∈ A} → Bool => bitVal (ZMod 2) (φ y i)) =
              fun _ => 1 := by
            ext y; simp [φ, hi, bitVal]
          rw [heq]
          exact const_mem_lowDegree 1 1
      have hQA : (fun y : {i : Fin t // i ∈ A} → Bool => Q' (φ y)) ∈
          lowDegree (ZMod 2) {i : Fin t // i ∈ A} D :=
        comp_mem_lowDegree hφ_deg hQ'
      exact deriv_bernoulliAverage_half_abs_le hQA
    have hw_nn (A : Finset (Fin t)) :
        0 ≤ (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) := by
      have h1 : 0 ≤ 2 * (1 - q) := by linarith only [hq1]
      have h2 : 0 ≤ 2 * q - 1 := by linarith only [hq_half]
      positivity
    have hw_sum : ∑ A : Finset (Fin t),
        (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) = 1 := by
      have h := Finset.prod_add (fun _ : Fin t => 2 * (1 - q)) (fun _ : Fin t => 2 * q - 1)
        (univ : Finset (Fin t))
      have hpow : (univ : Finset (Fin t)).powerset = univ := by ext A; simp
      rw [hpow] at h
      have h1 : ∏ _i : Fin t, (2 * (1 - q) + (2 * q - 1)) = 1 := by
        refine prod_eq_one fun _ _ => by ring
      rw [h1] at h
      refine (sum_congr rfl fun A _ => ?_).trans h.symm
      rw [prod_const, prod_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin]
    have habs_le : |deriv F q * (2 * (1 - q))| ≤ 4 * (D : ℝ) := by
      rw [hderiv_eq]
      calc |∑ A : Finset (Fin t),
              (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * deriv (gA A) (1 / 2)|
          ≤ ∑ A : Finset (Fin t),
              |(2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * deriv (gA A) (1 / 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ A : Finset (Fin t),
              (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * |deriv (gA A) (1 / 2)| := by
            refine sum_congr rfl fun A _ => by rw [abs_mul, abs_of_nonneg (hw_nn A)]
        _ ≤ ∑ A : Finset (Fin t),
              (2 * (1 - q)) ^ A.card * (2 * q - 1) ^ (t - A.card) * (4 * (D : ℝ)) :=
            sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hQA_bound A) (hw_nn A)
        _ = 4 * (D : ℝ) := by rw [← sum_mul, hw_sum, one_mul]
    have h1q_pos : 0 < 1 - q := by linarith only [hq1]
    rw [abs_mul, abs_of_pos (by linarith only [h1q_pos] : 0 < 2 * (1 - q))] at habs_le
    rw [le_div_iff₀ h1q_pos]
    linarith only [habs_le]
  by_cases hp_half : 1 / 2 ≤ p
  · have hmin : min p (1 - p) = 1 - p := min_eq_right (by linarith only [hp_half])
    rw [hmin]
    exact hge_half Q hQ p hp_half hp1
  · have hmin : min p (1 - p) = p := min_eq_left (by linarith only [hp_half])
    rw [hmin]
    let Q' : BitString t → ZMod 2 := fun x => Q (fun i => !x i)
    have hQ' : Q' ∈ lowDegree (ZMod 2) (Fin t) D := comp_not_mem_lowDegree hQ
    have hbound := hge_half Q' hQ' (1 - p) (by linarith only [hp_half]) (by linarith only [hp0])
    have h11 : 1 - (1 - p) = p := by ring
    rw [h11] at hbound
    have hsymm : (fun r : ℝ => bernoulliAverage r (fun x => if Q' x = 1 then (1 : ℝ) else 0)) =
        fun r : ℝ => bernoulliAverage (1 - r) (fun x => if Q x = 1 then (1 : ℝ) else 0) := by
      ext r
      unfold bernoulliAverage
      refine sum_bij (fun x _ => fun i => !x i) (fun _ _ => mem_univ _)
        (fun a _ b _ h => by ext i; exact Bool.not_inj (congrFun h i))
        (fun y _ => ⟨fun i => !y i, mem_univ _, by ext i; simp⟩) (fun x _ => ?_)
      have hw : bernoulliWeight r x = bernoulliWeight (1 - r) (fun i => !x i) := by
        unfold bernoulliWeight
        refine prod_congr rfl fun i _ => ?_
        cases h : x i <;> simp [h]
      rw [hw]
    rw [hsymm] at hbound
    let F : ℝ → ℝ := fun r => bernoulliAverage r f
    have hF_deriv : HasDerivAt F (deriv F p) p :=
      (differentiable_bernoulliAverage (ι := Fin t) f).differentiableAt.hasDerivAt
    have hsub_deriv : HasDerivAt (fun r : ℝ => 1 - r) (-1) (1 - p) := by
      simpa using (hasDerivAt_id (1 - p)).const_sub (1 : ℝ)
    have hcomp : HasDerivAt (fun r : ℝ => F (1 - r)) (deriv F p * (-1)) (1 - p) := by
      change HasDerivAt (F ∘ fun r : ℝ => 1 - r) (deriv F p * (-1)) (1 - p)
      exact HasDerivAt.comp (1 - p) (h11.symm ▸ hF_deriv) hsub_deriv
    have hderiv_neg :
        deriv (fun r : ℝ => bernoulliAverage (1 - r) (fun x => if Q x = 1 then (1 : ℝ) else 0))
          (1 - p) =
        -(deriv (fun r : ℝ => bernoulliAverage r (fun x => if Q x = 1 then (1 : ℝ) else 0)) p) := by
      simpa [F, f] using hcomp.deriv
    rw [hderiv_neg, abs_neg] at hbound
    exact hbound

/-- **Lipschitz bound across `1/2 ± ε` for low-degree `𝔽₂` polynomials**:
For any `Q ∈ lowDegree (ZMod 2) (Fin t) D` and `ε ∈ [0, 1/4]`,
`|ℙ_{N_{1/2+ε}^t}[Q = 1] - ℙ_{N_{1/2-ε}^t}[Q = 1]| ≤ 16 D ε`. -/
theorem bernoulliAverage_lowDegree_diff_le {t D : ℕ} {Q : BitString t → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin t) D) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    |bernoulliAverage (1 / 2 + ε) (fun x => if Q x = 1 then (1 : ℝ) else 0) -
     bernoulliAverage (1 / 2 - ε) (fun x => if Q x = 1 then (1 : ℝ) else 0)| ≤
      16 * (D : ℝ) * ε := by
  let F : ℝ → ℝ := fun r => bernoulliAverage r (fun x => if Q x = 1 then (1 : ℝ) else 0)
  change |F (1 / 2 + ε) - F (1 / 2 - ε)| ≤ 16 * (D : ℝ) * ε
  rcases hε0.eq_or_lt with rfl | hε_pos
  · simp
  · have hlt : (1 / 2 : ℝ) - ε < 1 / 2 + ε := by linarith only [hε_pos]
    have hdiff : Differentiable ℝ F := differentiable_bernoulliAverage (ι := Fin t) _
    obtain ⟨c, ⟨hc_lo, hc_hi⟩, hc_eq⟩ := exists_deriv_eq_slope F hlt
      hdiff.continuous.continuousOn hdiff.differentiableOn
    have hsub_pos : (0 : ℝ) < (1 / 2 + ε) - (1 / 2 - ε) := by linarith only [hε_pos]
    have hdiff_eq : F (1 / 2 + ε) - F (1 / 2 - ε) = deriv F c * (2 * ε) := by
      have h1 := (eq_div_iff hsub_pos.ne').1 hc_eq
      linarith only [h1]
    have hc_ge : (1 / 4 : ℝ) ≤ min c (1 - c) := le_min (by linarith only [hc_lo, hε1])
      (by linarith only [hc_hi, hε1])
    have hc0 : 0 < c := by linarith only [hc_lo, hε1]
    have hc1 : c < 1 := by linarith only [hc_hi, hε1]
    have hderiv_le : |deriv F c| ≤ 8 * (D : ℝ) := by
      have hb := deriv_bernoulliAverage_lowDegree_abs_le hQ hc0 hc1
      have hdiv_le : 2 * (D : ℝ) / min c (1 - c) ≤ 2 * (D : ℝ) / (1 / 4) := by
        gcongr
      linarith only [hb, hdiv_le]
    rw [hdiff_eq, abs_mul, abs_of_pos (by linarith only [hε_pos] : 0 < 2 * ε)]
    nlinarith only [hderiv_le, hε_pos]

/-- Any degree-`D` `𝔽₂` polynomial on `t` bits separating the `p = 1/2 + ε` and `p = 1/2 - ε`
product Bernoulli distributions with error at most `η` has degree at least
`(1 - 2 η) / (16 ε)`. -/
theorem coin_degree_lower_bound {t D : ℕ} {Q : BitString t → ZMod 2}
    (hQ : Q ∈ lowDegree (ZMod 2) (Fin t) D) {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hpos : 1 - η ≤ bernoulliAverage (1 / 2 + ε) (fun x => if Q x = 1 then (1 : ℝ) else 0))
    (hneg : 1 - η ≤ bernoulliAverage (1 / 2 - ε) (fun x => if Q x = 0 then (1 : ℝ) else 0)) :
    (1 - 2 * η) / (16 * ε) ≤ (D : ℝ) := by
  have hcompl :
      bernoulliAverage (1 / 2 - ε) (fun x => if Q x = 0 then (1 : ℝ) else 0) =
      1 - bernoulliAverage (1 / 2 - ε) (fun x => if Q x = 1 then (1 : ℝ) else 0) := by
    have hpt : (fun x : BitString t => if Q x = 0 then (1 : ℝ) else 0) =
        fun x => 1 - (if Q x = 1 then (1 : ℝ) else 0) := by
      ext x
      rcases zmod2_eq_zero_or_one (Q x) with h | h <;> rw [h] <;> norm_num
    rw [hpt, bernoulliAverage_sub, bernoulliAverage_const]
  rw [hcompl] at hneg
  have hlip := bernoulliAverage_lowDegree_diff_le hQ hε0.le hε1
  have hdiff_le : bernoulliAverage (1 / 2 + ε) (fun x => if Q x = 1 then (1 : ℝ) else 0) -
      bernoulliAverage (1 / 2 - ε) (fun x => if Q x = 1 then (1 : ℝ) else 0) ≤
      16 * (D : ℝ) * ε := (le_abs_self _).trans hlip
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * ε)]
  linarith only [hpos, hneg, hdiff_le]


end CslibFrontier.Foundations.BooleanAnalysis
