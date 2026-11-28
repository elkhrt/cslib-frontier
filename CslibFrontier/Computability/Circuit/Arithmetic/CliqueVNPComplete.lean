module

public import CslibFrontier.Computability.Circuit.Arithmetic.CliqueParseTree
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# VNP-Completeness of the Clique Polynomial

This module combines the `VNP`-membership and padded `P`-partite clique projection from
`CliquePoly` with the homogeneous parse-tree decomposition from `CliqueParseTree` to prove
that `cliqueFamily K` is `VNP`-complete (`IsVNPComplete (cliqueFamily K)`)
over **every** commutative ring `K` (with no characteristic restriction), unconditionally under
standard Lean axioms.

## Main results

* `isPProjection_cliqueFamily_of_mem_VNP`: every family in `VNP K` is a `p`-projection of
  `cliqueFamily K`.
* `isVNPComplete_cliqueFamily`: `IsVNPComplete (cliqueFamily K)` over every commutative
  ring `K`.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic

open MvPolynomial Finset Cslib Cslib.Circuits Cslib.Circuits.Arithmetic

section CliqueVNPComplete

variable {K : Type*} [CommRing K]

/-- Single-instance projection from `booleanSum M (c.polynomial 0)` to `cliquePoly K N (N / 2)`. -/
private theorem isProjection_booleanSum_cliquePoly {v M : ℕ}
    (c : Circuit (arithSignature K) (v + M) 1) (d : ℕ) (hd1 : 1 ≤ d)
    (hdeg : (c.polynomial 0).totalDegree ≤ d) :
    let V := (d + 1) + (2 * d - 1) * treeVCard (v + M) c.size d + 2 * M
    let P := 2 * d + M
    let N := 2 * (V - P)
    IsProjection (booleanSum M (c.polynomial 0)) (cliquePoly K N (N / 2)) := by
  classical
  intro V P N
  let p := c.program
  let out := c.outputs 0
  let s := c.size
  let T := treeVCard (v + M) s d
  let sz : Fin P → ℕ := fun idx =>
    if idx.val = 0 then d + 1
    else if idx.val < 2 * d then T
    else 2
  have hsz2 : ∀ idx : Fin P, 2 ≤ sz idx := fun idx => by
    dsimp only [sz]; split_ifs
    · omega
    · exact two_le_treeVCard _ _ _
    · omega
  have hV_eq : (∑ idx : Fin P, sz idx) = V := by
    let s0 : Finset (Fin P) := {⟨0, by omega⟩}
    let sT : Finset (Fin P) := Finset.univ.filter fun idx : Fin P => 1 ≤ idx.val ∧ idx.val < 2 * d
    let sB : Finset (Fin P) := Finset.univ.filter fun idx : Fin P => 2 * d ≤ idx.val
    have hd0T : Disjoint s0 sT := by simp [s0, sT]
    have hd0B : Disjoint s0 sB := by
      rw [Finset.disjoint_singleton_left]; simp [sB]; omega
    have hdTB : Disjoint sT sB := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [sT, sB, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2; omega
    have hun : s0 ∪ sT ∪ sB = Finset.univ := by
      ext x; simp only [s0, sT, sB, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true, Fin.ext_iff]; omega
    have hcT : sT.card = 2 * d - 1 := by
      have hbij : sT.card = (Finset.range (2 * d - 1)).card := by
        refine Finset.card_bij (fun idx _ => idx.val - 1) (fun idx hi => by
          simp only [sT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by omega))
          (fun a ha b hb h => by
            simp only [sT, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega))
          (fun k hk => by
            rw [Finset.mem_range] at hk
            refine ⟨⟨1 + k, by dsimp only [P]; omega⟩, ?_, by dsimp only; omega⟩
            simp only [sT, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      rw [hbij, Finset.card_range]
    have hcB : sB.card = M := by
      have hbij : sB.card = (Finset.range M).card := by
        refine Finset.card_bij (fun idx _ => idx.val - 2 * d) (fun idx hi => by
          simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr (by have := idx.isLt; dsimp only [P] at this; omega))
          (fun a ha b hb h => by
            simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Fin.ext (by omega))
          (fun k hk => by
            rw [Finset.mem_range] at hk
            refine ⟨⟨2 * d + k, by dsimp only [P]; omega⟩, ?_, by dsimp only; omega⟩
            simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      rw [hbij, Finset.card_range]
    rw [← hun, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd0B, hdTB⟩),
      Finset.sum_union hd0T, Finset.sum_singleton]
    have h0 : sz ⟨0, by omega⟩ = d + 1 := by simp [sz]
    have hT : ∑ idx ∈ sT, sz idx = (2 * d - 1) * T := by
      have : ∑ idx ∈ sT, sz idx = ∑ _idx ∈ sT, T := Finset.sum_congr rfl fun idx hi => by
        simp only [sT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [sz, show idx.val ≠ 0 by omega, hi.2]
      rw [this, Finset.sum_const, hcT, smul_eq_mul]
    have hB : ∑ idx ∈ sB, sz idx = 2 * M := by
      have : ∑ idx ∈ sB, sz idx = ∑ _idx ∈ sB, 2 := Finset.sum_congr rfl fun idx hi => by
        simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [sz, show idx.val ≠ 0 by omega, show ¬ idx.val < 2 * d by omega]
      rw [this, Finset.sum_const, hcB, smul_eq_mul, mul_comm]
    rw [h0, hT, hB]
  let toTree (idx : Fin P) (h1 : idx.val ≠ 0) (h2 : idx.val < 2 * d) (u : Fin (sz idx)) :
      TreeV (v + M) s d :=
    (treeVEquiv (v + M) s d).symm (Fin.cast (by simp [sz, h1, h2, T]) u)
  let toBool (idx : Fin P) (h1 : idx.val ≠ 0) (h2 : ¬ idx.val < 2 * d) (u : Fin (sz idx)) : Bool :=
    u.val = 1
  let xProj : ∀ idx : Fin P, Fin (sz idx) → Fin v ⊕ K := fun idx u =>
    if h1 : idx.val = 0 then Sum.inr 1
    else if h2 : idx.val < 2 * d then treeXProj (toTree idx h1 h2 u)
    else Sum.inr 1
  let eWt : ∀ (i₁ : Fin P), Fin (sz i₁) → ∀ (i₂ : Fin P), Fin (sz i₂) → K := fun i₁ u₁ i₂ u₂ =>
    if h10 : i₁.val = 0 then
      if h20 : i₂.val = 0 then 1
      else if h2T : i₂.val < 2 * d then
        let r := u₁.val
        let t := i₂.val - 1
        let v₂ := toTree i₂ h20 h2T u₂
        if t = 0 then
          if r = 0 then (match v₂ with | .bot => wireConst p out | _ => 0)
          else entryWt p out r v₂
        else
          if t < 2 * r - 1 then 1
          else match v₂ with | .bot => 1 | _ => 0
      else 1
    else if h1T : i₁.val < 2 * d then
      let v₁ := toTree i₁ h10 h1T u₁
      if h20 : i₂.val = 0 then 1
      else if h2T : i₂.val < 2 * d then
        treeTreeEdge p (i₁.val - 1) v₁ (i₂.val - 1) (toTree i₂ h20 h2T u₂)
      else
        treeBoolEdge v₁ ⟨i₂.val - 2 * d, by have := i₂.isLt; dsimp only [P] at this; omega⟩
          (toBool i₂ h20 h2T u₂)
    else 1
  have hproj := isProjection_cliquePoly_of_partite (K := K) sz hsz2 xProj eWt
  rw [hV_eq] at hproj
  suffices hsum_eq :
      (∑ ch : (idx : Fin P) → Fin (sz idx),
        (∏ idx : Fin P, Sum.elim X (fun a => C a) (xProj idx (ch idx))) *
        (∏ e ∈ (Finset.univ ×ˢ Finset.univ).filter (fun e : Fin P × Fin P => e.1 < e.2),
          C (eWt e.1 (ch e.1) e.2 (ch e.2)))) =
      booleanSum M (c.polynomial 0) by
    rwa [hsum_eq] at hproj
  let eqCh : ((idx : Fin P) → Fin (sz idx)) ≃
      Fin (d + 1) × (Fin (2 * d - 1) → TreeV (v + M) s d) × (Fin M → Bool) :=
    { toFun := fun ch =>
        (Fin.cast (by simp [sz]) (ch ⟨0, by omega⟩),
         fun t => toTree ⟨1 + t.val, by dsimp only [P]; omega⟩ (by simp) (by dsimp only; omega)
           (ch ⟨1 + t.val, by dsimp only [P]; omega⟩),
         fun j => toBool ⟨2 * d + j.val, by dsimp only [P]; omega⟩ (by dsimp only; omega)
           (by dsimp only; omega) (ch ⟨2 * d + j.val, by dsimp only [P]; omega⟩))
      invFun := fun ⟨r, τ, e⟩ idx =>
        if h1 : idx.val = 0 then Fin.cast (by simp [sz, h1]) r
        else if h2 : idx.val < 2 * d then
          Fin.cast (by simp [sz, h1, h2, T]) (treeVEquiv (v + M) s d (τ ⟨idx.val - 1, by omega⟩))
        else
          Fin.cast (by simp [sz, h1, h2]) (if e ⟨idx.val - 2 * d, by
            have := idx.isLt; dsimp only [P] at this; omega⟩ then (1 : Fin 2) else 0)
      left_inv := fun ch => by
        funext idx
        dsimp only
        have hch_val : ∀ {a b : Fin P}, a = b → (ch a).val = (ch b).val := by
          intro a b h; subst h; rfl
        by_cases h1 : idx.val = 0
        · simp only [h1, ↓reduceDIte]
          apply Fin.ext
          simp only [Fin.val_cast]
          exact hch_val (Fin.ext h1.symm)
        · by_cases h2 : idx.val < 2 * d
          · simp only [h1, h2, ↓reduceDIte]
            apply Fin.ext
            simp only [toTree, Fin.val_cast, Equiv.apply_symm_apply]
            exact hch_val (Fin.ext (by dsimp only; omega))
          · simp only [h1, h2, ↓reduceDIte]
            have hlt2 : (ch idx).val < 2 := by
              have := (ch idx).isLt; simp only [sz, h1, h2, ↓reduceIte] at this; exact this
            have hceq : (ch ⟨2 * d + (idx.val - 2 * d), by dsimp only [P]; omega⟩).val =
                (ch idx).val := hch_val (Fin.ext (by dsimp only; omega))
            apply Fin.ext
            simp only [toBool, hceq, Fin.val_cast]
            split_ifs with h <;> (simp at h ⊢; omega)
      right_inv := fun ⟨r, τ, e⟩ => by
        refine Prod.ext (Fin.ext (by simp)) (Prod.ext (funext fun t => ?_) (funext fun j => ?_))
        · simp [toTree, show 1 + t.val < 2 * d by omega]
        · simp only [toBool, show 2 * d + j.val ≠ 0 by omega, show ¬ 2 * d + j.val < 2 * d by omega,
            ↓reduceDIte, Fin.val_cast, Nat.add_sub_cancel_left]
          cases e j <;> simp }
  rw [← Equiv.sum_comp eqCh.symm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  rw [booleanSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hpoly_sum : c.polynomial 0 =
      ∑ r : Fin (d + 1), homPart r.val (c.polynomial 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => homPart r (c.polynomial 0)) (d + 1)]
    exact (sum_homPart_of_totalDegree_le hdeg).symm
  rw [hpoly_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have htrace_eq : p.trace (arithInterpretationWith K C) X out = c.polynomial 0 := rfl
  rw [← htrace_eq]
  have hterm_simp : ∀ τ : Fin (2 * d - 1) → TreeV (v + M) s d,
      let ch := eqCh.symm (r, τ, e)
      (∏ idx : Fin P, Sum.elim X (fun a => C a) (xProj idx (ch idx))) *
      (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter (fun ab : Fin P × Fin P => ab.1 < ab.2),
        C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2))) =
      (if r.val = 0 then
        (match τ ⟨0, by omega⟩ with
          | .bot => (C (wireConst p out) : MvPolynomial (Fin v) K)
          | _ => 0) *
        (∏ t : Fin (2 * d - 1), if t.val = 0 then (1 : MvPolynomial (Fin v) K) else
          match τ t with | .bot => 1 | _ => 0)
      else
        (C (entryWt p out r.val (τ ⟨0, by omega⟩)) : MvPolynomial (Fin v) K) *
        (∏ t : Fin (2 * d - 1), if t.val < 2 * r.val - 1 then (1 : MvPolynomial (Fin v) K) else
          match τ t with | .bot => 1 | _ => 0)) *
      (∏ t : Fin (2 * d - 1), Sum.elim X (fun a => C a) (treeXProj (τ t))) *
      (∏ t : Fin (2 * d - 1), ∏ j : Fin M, C (treeBoolEdge (τ t) j (e j))) *
      (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2),
        C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2))) := by
    intro τ ch
    have hch0 : (ch ⟨0, by omega⟩).val = r.val := by simp [ch, eqCh]
    have hchT (t : Fin (2 * d - 1)) :
        toTree ⟨1 + t.val, by dsimp only [P]; omega⟩ (by simp) (by dsimp only; omega)
          (ch ⟨1 + t.val, by dsimp only [P]; omega⟩) = τ t := by
      simp [ch, eqCh, toTree, show 1 + t.val < 2 * d by omega]
    have hchB (j : Fin M) :
        toBool ⟨2 * d + j.val, by dsimp only [P]; omega⟩ (by dsimp only; omega)
          (by dsimp only; omega) (ch ⟨2 * d + j.val, by dsimp only [P]; omega⟩) = e j := by
      have h1 : 2 * d + j.val ≠ 0 := by omega
      have h2 : ¬ 2 * d + j.val < 2 * d := by omega
      simp only [ch, eqCh, Equiv.coe_fn_symm_mk, toBool, h1, h2, ↓reduceDIte, Fin.val_cast,
        Nat.add_sub_cancel_left]
      cases e j <;> simp
    let embT : Fin (2 * d - 1) → Fin P := fun t => ⟨1 + t.val, by dsimp only [P]; omega⟩
    let embB : Fin M → Fin P := fun j => ⟨2 * d + j.val, by dsimp only [P]; omega⟩
    have hembT_inj : Function.Injective embT := fun _ _ h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp only [embT] at this; omega)
    have hembB_inj : Function.Injective embB := fun _ _ h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp only [embB] at this; omega)
    have hV_prod : (∏ idx : Fin P, Sum.elim X (fun a => C a) (xProj idx (ch idx))) =
        ∏ t : Fin (2 * d - 1), Sum.elim X (fun a => C a) (treeXProj (τ t)) := by
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image embT))]
      · rw [Finset.prod_image (fun _ _ _ _ h => hembT_inj h)]
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [xProj, embT, show 1 + t.val ≠ 0 by omega, show 1 + t.val < 2 * d by omega,
          ↓reduceDIte]
        rw [hchT t]
      · intro idx _ hnot
        by_cases h1 : idx.val = 0
        · simp [xProj, h1]
        · by_cases h2 : idx.val < 2 * d
          · exfalso; apply hnot
            exact Finset.mem_image.mpr ⟨⟨idx.val - 1, by omega⟩, Finset.mem_univ _,
              Fin.ext (by dsimp only [embT]; omega)⟩
          · simp [xProj, h1, h2]
    let allE := (Finset.univ ×ˢ Finset.univ).filter (fun ab : Fin P × Fin P => ab.1 < ab.2)
    let e0T : Finset (Fin P × Fin P) := Finset.univ.image fun t => (⟨0, by omega⟩, embT t)
    let eTT : Finset (Fin P × Fin P) :=
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2)).image
        (fun ab => (embT ab.1, embT ab.2))
    let eTB : Finset (Fin P × Fin P) :=
      (Finset.univ ×ˢ Finset.univ).image fun tj : Fin (2 * d - 1) × Fin M => (embT tj.1, embB tj.2)
    have hsub : e0T ∪ eTT ∪ eTB ⊆ allE := by
      intro ab hab
      simp only [Finset.mem_union] at hab
      rcases hab with (h | h) | h
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
        simp only [allE, embT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Fin.lt_def]; omega
      · obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp h
        have hlt := (Finset.mem_filter.mp hcd).2
        simp only [allE, embT, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Fin.lt_def]; omega
      · obtain ⟨tj, _, rfl⟩ := Finset.mem_image.mp h
        simp only [allE, embT, embB, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, Fin.lt_def]; omega
    have hrest1 : ∀ ab ∈ allE, ab ∉ e0T ∪ eTT ∪ eTB →
        C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2)) = (1 : MvPolynomial (Fin v) K) := by
      intro ab hab hnot
      have hlt : ab.1.val < ab.2.val := (Finset.mem_filter.mp hab).2
      by_cases h10 : ab.1.val = 0
      · by_cases h2T : ab.2.val < 2 * d
        · exfalso; apply hnot
          refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr ⟨⟨ab.2.val - 1, by omega⟩, Finset.mem_univ _,
            Prod.ext (Fin.ext h10.symm) (Fin.ext (by dsimp only [embT]; omega))⟩
        · simp only [eWt, h10, show ab.2.val ≠ 0 by omega, h2T, ↓reduceDIte, map_one]
      · by_cases h1T : ab.1.val < 2 * d
        · by_cases h2T : ab.2.val < 2 * d
          · exfalso; apply hnot
            refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            exact Finset.mem_image.mpr ⟨(⟨ab.1.val - 1, by omega⟩, ⟨ab.2.val - 1, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                by simp only [Fin.lt_def]; omega⟩,
              Prod.ext (Fin.ext (by dsimp only [embT]; omega))
                (Fin.ext (by dsimp only [embT]; omega))⟩
          · exfalso; apply hnot
            refine Finset.mem_union_right _ ?_
            exact Finset.mem_image.mpr
              ⟨(⟨ab.1.val - 1, by omega⟩, ⟨ab.2.val - 2 * d, by
                have := ab.2.isLt; dsimp only [P] at this; omega⟩),
                Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                Prod.ext (Fin.ext (by dsimp only [embT]; omega))
                  (Fin.ext (by dsimp only [embB]; omega))⟩
        · simp only [eWt, h10, h1T, ↓reduceDIte, map_one]
    have hd0TT : Disjoint e0T eTT := by
      rw [Finset.disjoint_left]; intro ab h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg (fun x => x.1.val) h; dsimp only [embT] at this; omega
    have hd0TB : Disjoint e0T eTB := by
      rw [Finset.disjoint_left]; intro ab h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg (fun x => x.1.val) h; dsimp only [embT] at this; omega
    have hdTTB : Disjoint eTT eTB := by
      rw [Finset.disjoint_left]; intro ab h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      have := congrArg (fun x => x.2.val) h; dsimp only [embT, embB] at this; omega
    have hE_prod : (∏ ab ∈ allE, (C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2)) : MvPolynomial (Fin v) K)) =
        (∏ ab ∈ e0T, C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2))) *
        (∏ ab ∈ eTT, C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2))) *
        (∏ ab ∈ eTB, C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2))) := by
      rw [← Finset.prod_subset hsub hrest1,
        Finset.prod_union (Finset.disjoint_union_left.mpr ⟨hd0TB, hdTTB⟩),
        Finset.prod_union hd0TT]
    have hP0T : (∏ ab ∈ e0T, (C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2)) : MvPolynomial (Fin v) K)) =
        if r.val = 0 then
          (match τ ⟨0, by omega⟩ with
            | .bot => (C (wireConst p out) : MvPolynomial (Fin v) K)
            | _ => 0) *
          (∏ t : Fin (2 * d - 1), if t.val = 0 then (1 : MvPolynomial (Fin v) K) else
            match τ t with | .bot => 1 | _ => 0)
        else
          (C (entryWt p out r.val (τ ⟨0, by omega⟩)) : MvPolynomial (Fin v) K) *
          (∏ t : Fin (2 * d - 1), if t.val < 2 * r.val - 1 then (1 : MvPolynomial (Fin v) K) else
            match τ t with | .bot => 1 | _ => 0) := by
      rw [Finset.prod_image (fun _ _ _ _ h => hembT_inj (congrArg Prod.snd h))]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * d - 1)))]
      have h0fac : (C (eWt ⟨0, by omega⟩ (ch ⟨0, by omega⟩) (embT ⟨0, by omega⟩)
            (ch (embT ⟨0, by omega⟩))) : MvPolynomial (Fin v) K) =
          if r.val = 0 then (match τ ⟨0, by omega⟩ with | .bot => C (wireConst p out) | _ => 0)
          else C (entryWt p out r.val (τ ⟨0, by omega⟩)) := by
        simp only [eWt, embT, ↓reduceDIte, show 1 + 0 ≠ 0 by omega, show 1 + 0 < 2 * d by omega,
          hch0, Nat.add_sub_cancel_left, ↓reduceIte]
        have htr := hchT ⟨0, by omega⟩
        simp only [Nat.add_zero] at htr ⊢
        rw [htr]
        split_ifs
        · cases τ ⟨0, by omega⟩ <;> simp
        · rfl
      rw [h0fac]
      split_ifs with hr0
      · congr 1
        rw [← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * d - 1)))]
        simp only [↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun t ht => ?_
        have htne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        simp only [eWt, embT, ↓reduceDIte, show 1 + t.val ≠ 0 by omega,
          show 1 + t.val < 2 * d by omega, hch0, Nat.add_sub_cancel_left, htne, hr0, ↓reduceIte]
        have hnotlt : ¬ t.val < 2 * 0 - 1 := by omega
        simp only [hnotlt, ↓reduceIte]
        rw [hchT t]; cases τ t <;> simp
      · congr 1
        rw [← Finset.mul_prod_erase Finset.univ _
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * d - 1)))]
        have h0lt : (0 : ℕ) < 2 * r.val - 1 := by omega
        simp only [h0lt, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun t ht => ?_
        have htne : t.val ≠ 0 := fun h => (Finset.mem_erase.mp ht).1 (Fin.ext h)
        simp only [eWt, embT, ↓reduceDIte, show 1 + t.val ≠ 0 by omega,
          show 1 + t.val < 2 * d by omega, hch0, Nat.add_sub_cancel_left, htne, ↓reduceIte]
        rw [hchT t]
        split_ifs
        · simp
        · cases τ t <;> simp
    have hPTT : (∏ ab ∈ eTT, (C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2)) : MvPolynomial (Fin v) K)) =
        ∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2),
          C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2)) := by
      rw [Finset.prod_image (fun a _ b _ h => Prod.ext (hembT_inj (congrArg Prod.fst h))
        (hembT_inj (congrArg Prod.snd h)))]
      refine Finset.prod_congr rfl fun ab _ => ?_
      simp only [eWt, embT, show 1 + ab.1.val ≠ 0 by omega, show 1 + ab.1.val < 2 * d by omega,
        show 1 + ab.2.val ≠ 0 by omega, show 1 + ab.2.val < 2 * d by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]
      rw [hchT ab.1, hchT ab.2]
    have hPTB : (∏ ab ∈ eTB, (C (eWt ab.1 (ch ab.1) ab.2 (ch ab.2)) : MvPolynomial (Fin v) K)) =
        ∏ t : Fin (2 * d - 1), ∏ j : Fin M, C (treeBoolEdge (τ t) j (e j)) := by
      rw [Finset.prod_image (fun a _ b _ h => Prod.ext (hembT_inj (congrArg Prod.fst h))
        (hembB_inj (congrArg Prod.snd h))), Finset.prod_product]
      refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun j _ => ?_
      simp only [eWt, embT, embB, show 1 + t.val ≠ 0 by omega, show 1 + t.val < 2 * d by omega,
        show 2 * d + j.val ≠ 0 by omega, show ¬ 2 * d + j.val < 2 * d by omega, ↓reduceDIte,
        Nat.add_sub_cancel_left]
      rw [hchT t, hchB j]
    rw [hV_prod, hE_prod, hP0T, hPTT, hPTB]
    ring
  simp_rw [hterm_simp]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte, homPart_zero_eq_C_eval, projection_C]
    rw [Finset.sum_eq_single (fun _ => TreeV.bot)]
    · have h1 : (∏ t : Fin (2 * d - 1), if t.val = 0 then (1 : MvPolynomial (Fin v) K) else 1) =
      1 :=
        Finset.prod_eq_one fun t _ => by split_ifs <;> rfl
      have h2 : (∏ t : Fin (2 * d - 1),
          (Sum.elim X (fun a => C a) (treeXProj (v := v) (M := M) (s := s) (d := d) .bot) :
            MvPolynomial (Fin v) K)) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [treeXProj_bot]
      have h3 : (∏ t : Fin (2 * d - 1), ∏ j : Fin M,
          (C (treeBoolEdge (v := v) (M := M) (s := s) (d := d) .bot j (e j)) :
            MvPolynomial (Fin v) K)) = 1 :=
        Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => by simp [treeBoolEdge_bot]
      have h4 : (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
            (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2),
          (C (treeTreeEdge p ab.1.val (TreeV.bot : TreeV (v + M) s d) ab.2.val TreeV.bot) :
            MvPolynomial (Fin v) K)) = 1 :=
        Finset.prod_eq_one fun _ _ => by simp [treeTreeEdge_bot]
      simp only [h1, h2, h3, h4, mul_one]
      rfl
    · intro τ _ hne
      have hex : ∃ t : Fin (2 * d - 1), τ t ≠ .bot := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨t, ht⟩ := hex
      by_cases ht0 : t.val = 0
      · have hteq : t = ⟨0, by omega⟩ := Fin.ext ht0
        rw [hteq] at ht
        cases h : τ ⟨0, by omega⟩ with
        | bot => exact absurd h ht
        | dead => simp
        | leaf _ => simp
        | node _ _ _ => simp
      · have hval : (if t.val = 0 then (1 : MvPolynomial (Fin v) K)
            else match τ t with | .bot => 1 | _ => 0) = 0 := by
          rw [ite_eq_right ht0]
          cases h : τ t with
          | bot => exact absurd h ht
          | dead => rfl
          | leaf _ => rfl
          | node _ _ _ => rfl
        have hprod0 : (∏ t' : Fin (2 * d - 1),
            if t'.val = 0 then (1 : MvPolynomial (Fin v) K)
            else match τ t' with | .bot => 1 | _ => 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t) hval
        rw [hprod0, mul_zero, zero_mul, zero_mul, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · have hr1 : 1 ≤ r.val := by omega
    have hrd : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
    simp only [hr0, ↓reduceIte]
    rw [← sum_subtreeWeight_eq_homogeneous p e r.val hr1 hrd out 0]
    let splitAct : (Fin (2 * d - 1) → TreeV (v + M) s d) ≃
        (Fin (2 * r.val - 1) → TreeV (v + M) s d) ×
        (Fin (2 * d - 2 * r.val) → TreeV (v + M) s d) :=
      { toFun := fun τ =>
          (fun a => τ ⟨a.val, by omega⟩, fun a => τ ⟨2 * r.val - 1 + a.val, by omega⟩)
        invFun := fun ⟨τ₁, τ₂⟩ t =>
          if h : t.val < 2 * r.val - 1 then τ₁ ⟨t.val, h⟩
          else τ₂ ⟨t.val - (2 * r.val - 1), by omega⟩
        left_inv := fun τ => by
          funext t; dsimp only; split_ifs with h
          · rfl
          · congr 1; exact Fin.ext (by dsimp only; omega)
        right_inv := fun ⟨τ₁, τ₂⟩ => by
          refine Prod.ext (funext fun a => by simp [a.isLt])
            (funext fun a => by
              dsimp only
              have hnot : ¬ 2 * r.val - 1 + a.val < 2 * r.val - 1 := by omega
              simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)) }
    rw [← Equiv.sum_comp splitAct.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun τ₁ _ => ?_
    rw [Finset.sum_eq_single (fun _ => TreeV.bot)]
    · set τ := splitAct.symm (τ₁, fun _ => TreeV.bot)
      have hτ_pre (a : Fin (2 * r.val - 1)) : τ ⟨a.val, by omega⟩ = τ₁ a := by
        simp [τ, splitAct, a.isLt]
      have hτ_suf (t : Fin (2 * d - 1)) (hge : ¬ t.val < 2 * r.val - 1) : τ t = .bot := by
        simp [τ, splitAct, hge]
      have hbot_prod : (∏ t : Fin (2 * d - 1),
          if t.val < 2 * r.val - 1 then (1 : MvPolynomial (Fin v) K)
          else match τ t with | .bot => 1 | _ => 0) = 1 :=
        Finset.prod_eq_one fun t _ => by
          split_ifs with hlt
          · rfl
          · rw [hτ_suf t hlt]
      rw [hbot_prod, mul_one]
      have hτ0 : τ ⟨0, by omega⟩ = τ₁ ⟨0, by omega⟩ := hτ_pre ⟨0, by omega⟩
      let embA : Fin (2 * r.val - 1) → Fin (2 * d - 1) := fun a => ⟨a.val, by omega⟩
      have hembA_inj : Function.Injective embA := fun _ _ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp only [embA] at this; exact this)
      have hX_eq : (∏ t : Fin (2 * d - 1),
            (Sum.elim X (fun a => C a) (treeXProj (τ t)) : MvPolynomial (Fin v) K)) =
          ∏ a : Fin (2 * r.val - 1), Sum.elim X (fun a => C a) (treeXProj (τ₁ a)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image embA))]
        · rw [Finset.prod_image (fun _ _ _ _ h => hembA_inj h)]
          exact Finset.prod_congr rfl fun a _ => by rw [hτ_pre a]
        · intro t _ hnot
          have hge : ¬ t.val < 2 * r.val - 1 := fun hlt =>
            hnot (Finset.mem_image.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hτ_suf t hge]; simp [treeXProj_bot]
      have hB_eq : (∏ t : Fin (2 * d - 1),
            ∏ j : Fin M, (C (treeBoolEdge (τ t) j (e j)) : MvPolynomial (Fin v) K)) =
          ∏ a : Fin (2 * r.val - 1), ∏ j : Fin M, C (treeBoolEdge (τ₁ a) j (e j)) := by
        rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image embA))]
        · rw [Finset.prod_image (fun _ _ _ _ h => hembA_inj h)]
          exact Finset.prod_congr rfl fun a _ => by rw [hτ_pre a]
        · intro t _ hnot
          have hge : ¬ t.val < 2 * r.val - 1 := fun hlt =>
            hnot (Finset.mem_image.mpr ⟨⟨t.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          rw [hτ_suf t hge]
          exact Finset.prod_eq_one fun _ _ => by simp [treeBoolEdge_bot]
      let subE := ((Finset.univ ×ˢ Finset.univ).filter
        (fun ab : Fin (2 * r.val - 1) × Fin (2 * r.val - 1) => ab.1 < ab.2)).image
        (fun ab => (embA ab.1, embA ab.2))
      have hsubE : subE ⊆ (Finset.univ ×ˢ Finset.univ).filter
          (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2) := by
        intro ab hab
        obtain ⟨cd, hcd, rfl⟩ := Finset.mem_image.mp hab
        have hlt := (Finset.mem_filter.mp hcd).2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
          Fin.lt_def, embA]; exact hlt
      by_cases hval : ValidTree p r.val τ₁
      · have hbnd := validTree_bounds p r.val τ₁ hval
        have hrest_one : ∀ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2),
            ab ∉ subE → C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2)) =
              (1 : MvPolynomial (Fin v) K) := by
          intro ab hab hnot
          have hlt : ab.1.val < ab.2.val := (Finset.mem_filter.mp hab).2
          by_cases h1lt : ab.1.val < 2 * r.val - 1
          · have h2ge : ¬ ab.2.val < 2 * r.val - 1 := fun h2lt => hnot (Finset.mem_image.mpr
              ⟨(⟨ab.1.val, h1lt⟩, ⟨ab.2.val, h2lt⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
                  Finset.mem_univ _⟩,
                  by simp only [Fin.lt_def]; exact hlt⟩,
                Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
            have ha1 : τ ab.1 = τ₁ ⟨ab.1.val, h1lt⟩ := hτ_pre ⟨ab.1.val, h1lt⟩
            rw [ha1]
            have h := hbnd ⟨ab.1.val, h1lt⟩
            cases hu : τ₁ ⟨ab.1.val, h1lt⟩ with
            | bot => simp [treeTreeEdge_bot]
            | dead => exact False.elim (h.1 hu)
            | leaf _ => simp [treeTreeEdge_leaf]
            | node k' deg' q' =>
              have hn := h.2 k' deg' q' hu
              dsimp only at hn
              have hne1 : ab.2.val ≠ ab.1.val + 1 := by omega
              have hne2 : ab.2.val ≠ ab.1.val + 2 * q'.val := by omega
              rw [treeTreeEdge_node_of_gt p _ _ k' deg' q' _
                ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩ hne1 hne2, map_one]
          · rw [hτ_suf ab.1 h1lt]; simp [treeTreeEdge_bot]
        have hE_eq : (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2),
              (C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2)) :
                MvPolynomial (Fin v) K)) =
            ∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun ab : Fin (2 * r.val - 1) × Fin (2 * r.val - 1) => ab.1 < ab.2),
              C (treeTreeEdge p (0 + ab.1.val) (τ₁ ab.1) (0 + ab.2.val) (τ₁ ab.2)) := by
          rw [← Finset.prod_subset hsubE hrest_one,
            Finset.prod_image (fun a _ b _ h => Prod.ext (hembA_inj (congrArg Prod.fst h))
              (hembA_inj (congrArg Prod.snd h)))]
          refine Finset.prod_congr rfl fun ab _ => ?_
          rw [hτ_pre ab.1, hτ_pre ab.2]; simp [embA]
        rw [hτ0, hX_eq, hB_eq, hE_eq]; rfl
      · have hE_fac : (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2),
              (C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2)) :
                MvPolynomial (Fin v) K)) =
            (∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
              (fun ab : Fin (2 * r.val - 1) × Fin (2 * r.val - 1) => ab.1 < ab.2),
              C (treeTreeEdge p (0 + ab.1.val) (τ₁ ab.1) (0 + ab.2.val) (τ₁ ab.2))) *
            (∏ ab ∈ ((Finset.univ ×ˢ Finset.univ).filter
              (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2)) \ subE,
              C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2))) := by
          rw [← Finset.prod_sdiff hsubE, mul_comm]
          congr 1
          rw [Finset.prod_image (fun a _ b _ h => Prod.ext (hembA_inj (congrArg Prod.fst h))
            (hembA_inj (congrArg Prod.snd h)))]
          refine Finset.prod_congr rfl fun ab _ => ?_
          rw [hτ_pre ab.1, hτ_pre ab.2]; simp [embA]
        rw [hτ0, hX_eq, hB_eq, hE_fac]
        have h0 := subtreeWeight_eq_zero_of_not_valid p e r.val hr1 out 0 τ₁ hval
        have hrew : C (entryWt p out r.val (τ₁ ⟨0, by omega⟩)) *
            (∏ a : Fin (2 * r.val - 1), Sum.elim X (fun a => C a) (treeXProj (τ₁ a))) *
            (∏ a : Fin (2 * r.val - 1), ∏ j : Fin M, C (treeBoolEdge (τ₁ a) j (e j))) *
            ((∏ ab ∈ (Finset.univ ×ˢ Finset.univ).filter
                (fun ab : Fin (2 * r.val - 1) × Fin (2 * r.val - 1) => ab.1 < ab.2),
              C (treeTreeEdge p (0 + ab.1.val) (τ₁ ab.1) (0 + ab.2.val) (τ₁ ab.2))) *
            (∏ ab ∈ ((Finset.univ ×ˢ Finset.univ).filter
                (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2)) \ subE,
              C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2)))) =
            subtreeWeight p e out r.val 0 hr1 τ₁ *
              (∏ ab ∈ ((Finset.univ ×ˢ Finset.univ).filter
                (fun ab : Fin (2 * d - 1) × Fin (2 * d - 1) => ab.1 < ab.2)) \ subE,
              C (treeTreeEdge p ab.1.val (τ ab.1) ab.2.val (τ ab.2))) := by
          rw [subtreeWeight_eq]; ring
        rw [hrew, h0, zero_mul]
    · intro τ₂ _ hne
      have hex : ∃ a : Fin (2 * d - 2 * r.val), τ₂ a ≠ .bot := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨a, ha⟩ := hex
      let t : Fin (2 * d - 1) := ⟨2 * r.val - 1 + a.val, by omega⟩
      have hprod0 : (∏ t' : Fin (2 * d - 1),
          if t'.val < 2 * r.val - 1 then (1 : MvPolynomial (Fin v) K)
          else match splitAct.symm (τ₁, τ₂) t' with | .bot => 1 | _ => 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        have hnotlt : ¬ t.val < 2 * r.val - 1 := by dsimp only [t]; omega
        simp only [hnotlt, ↓reduceIte, splitAct, Equiv.coe_fn_symm_mk, ↓reduceDIte]
        have heq : (⟨t.val - (2 * r.val - 1), by omega⟩ : Fin (2 * d - 2 * r.val)) = a :=
          Fin.ext (by dsimp only [t]; omega)
        rw [heq]
        cases h : τ₂ a
        · exact absurd h ha
        · rfl
        · rfl
        · rfl
      rw [hprod0, mul_zero, zero_mul, zero_mul, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot

end CliqueVNPComplete

/-- Every polynomial family in `VNP K` is a `p`-projection of `cliqueFamily K` over every
commutative ring `K`. -/
theorem isPProjection_cliqueFamily_of_mem_VNP (K : Type*) [CommRing K]
    {f : PolynomialFamily K} (hf : f ∈ VNP K) :
    f.IsPProjection (cliqueFamily K) := by
  obtain ⟨m, h, ⟨⟨hvars, hdeg⟩, c, hc_sz, hc_poly⟩, hfeq⟩ := hf
  let d : ℕ → ℕ := fun n => max 1 (h n).totalDegree
  let V : ℕ → ℕ := fun n =>
    (d n + 1) + (2 * d n - 1) * treeVCard (f.vars n + m n) (c n).size (d n) + 2 * m n
  let P : ℕ → ℕ := fun n => 2 * d n + m n
  let t : ℕ → ℕ := fun n => 2 * (V n - P n)
  have hm_pb : PolynomiallyBounded m := hvars.mono_of_le fun n => Nat.le_add_left _ _
  have hd_pb : PolynomiallyBounded d := by
    dsimp only [d]; fun_prop
  have ht_pb : PolynomiallyBounded t := by
    simp only [t, V, P, treeVCard_eq]; fun_prop
  refine ⟨t, ht_pb, fun n => ?_⟩
  have hcn : (c n).polynomial 0 = h n := hc_poly n
  rw [hfeq n, ← hcn]
  exact isProjection_booleanSum_cliquePoly (c n) (d n) (le_max_left 1 _)
    (by rw [hcn]; exact le_max_right 1 _)

/-- Over every commutative ring `K`, the clique polynomial family `C_{n/2}(x, z)`
(`cliqueFamily K`) is `VNP`-complete under `p`-projections. -/
theorem isVNPComplete_cliqueFamily (K : Type*) [CommRing K] : IsVNPComplete (cliqueFamily K) :=
  ⟨cliqueFamily_mem_VNP K, fun _ hf => isPProjection_cliqueFamily_of_mem_VNP K hf⟩

end CslibFrontier.Computability.Circuit.Arithmetic
