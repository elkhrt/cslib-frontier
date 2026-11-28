module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResParity.UnitProp

import Mathlib.Data.List.Sort
import Mathlib.Tactic.Abel

/-!
# Row-Echelon Gaussian Elimination for Parity Unit Propagation

Computable row-echelon Gaussian elimination over `ZMod 2` and a certified single-clause parity
unit propagation procedure proved sound and complete against the subspace-level specification.

## Main definitions

* `CslibFrontier.Logics.Propositional.ResParity.UnitPropResult`
* `CslibFrontier.Logics.Propositional.ResParity.leadingVar?`,
  `CslibFrontier.Logics.Propositional.ResParity.reduceByEchelon`,
  `CslibFrontier.Logics.Propositional.ResParity.IsRowEchelon`,
  `CslibFrontier.Logics.Propositional.ResParity.insertEchelon`,
  `CslibFrontier.Logics.Propositional.ResParity.toRowEchelon`,
  `CslibFrontier.Logics.Propositional.ResParity.echelonSpan`
* `CslibFrontier.Logics.Propositional.ResParity.algUnitProp`

## Main results

* `CslibFrontier.Logics.Propositional.ResParity.toRowEchelon_spec`: row-echelon invariant and
  subspace span preservation.
* `CslibFrontier.Logics.Propositional.ResParity.algUnitProp_correct`: soundness and completeness
  of computable row-echelon parity unit propagation.
-/

public section

namespace CslibFrontier.Logics.Propositional.ResParity

section RowEchelonAlg

variable {n : ℕ}

/-- Result of running row-echelon parity unit propagation on a clause. -/
inductive UnitPropResult (V : Type*)
  | none
  | bot
  | eq (f : AffineEq V)

/-- The smallest variable index with nonzero coefficient in `f`, or `none` if `f.coeffs = 0`. -/
def leadingVar? (f : AffineEq (Fin n)) : Option (Fin n) :=
  (List.finRange n).find? (fun i ↦ decide (f.coeffs i ≠ 0))

/-- If `leadingVar? f = some p`, then `f.coeffs p = 1` and all earlier coordinates vanish. -/
theorem leadingVar?_eq_some {f : AffineEq (Fin n)} {p : Fin n} (h : leadingVar? f = some p) :
    f.coeffs p = 1 ∧ ∀ j : Fin n, j < p → f.coeffs j = 0 := by
  unfold leadingVar? at h
  have hp : f.coeffs p ≠ 0 := by
    have := List.find?_some h
    simpa using this
  have h1 : f.coeffs p = 1 := by
    rcases AffineEq.zmod2_eq_zero_or_one (f.coeffs p) with hz | ho
    · exact (hp hz).elim
    · exact ho
  refine ⟨h1, fun j hj ↦ ?_⟩
  by_contra hjnz
  have hmem : j ∈ List.finRange n := List.mem_finRange j
  have hbef := List.find?_eq_some_iff_append.mp h
  rcases hbef with ⟨_, xs, ys, hsplit, hnone⟩
  have hidx_j : j ∈ xs := by
    have hsorted : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
    rw [hsplit] at hsorted
    have hmem_split : j ∈ xs ++ p :: ys := hsplit ▸ hmem
    rw [List.mem_append, List.mem_cons] at hmem_split
    rcases hmem_split with hxs | rfl | hys
    · exact hxs
    · exact (lt_irrefl j hj).elim
    · have hp_lt_j : p < j := by
        have h2 := (List.pairwise_append.mp hsorted).2.1
        exact (List.pairwise_cons.mp h2).1 j hys
      exact (lt_asymm hj hp_lt_j).elim
  have hfalse := hnone j hidx_j
  simp [hjnz] at hfalse

/-- If `leadingVar? f = none`, then `f.coeffs = 0`, so `f = 0 ∨ f = eqFalse`. -/
theorem leadingVar?_eq_none {f : AffineEq (Fin n)} (h : leadingVar? f = none) :
    f = 0 ∨ f = AffineEq.eqFalse := by
  unfold leadingVar? at h
  have hcoeffs : ∀ i : Fin n, f.coeffs i = 0 := by
    intro i
    have hi := List.find?_eq_none.mp h i (List.mem_finRange i)
    simpa using hi
  rcases AffineEq.zmod2_eq_zero_or_one f.rhs with hr | hr
  · left; ext i
    · exact hcoeffs i
    · exact hr
  · right; ext i
    · simp [hcoeffs i]
    · simp [hr]

/-- Reduce an affine equation `f` modulo a row-echelon list of `(pivot, equation)` pairs. -/
def reduceByEchelon (rows : List (Fin n × AffineEq (Fin n))) (f : AffineEq (Fin n)) :
    AffineEq (Fin n) :=
  rows.foldl (fun cur pu ↦ if cur.coeffs pu.1 ≠ 0 then cur + pu.2 else cur) f

/-- Invariant for a valid row-echelon list: pivots are strictly increasing and each equation has
its paired pivot as its leading variable. -/
def IsRowEchelon (rows : List (Fin n × AffineEq (Fin n))) : Prop :=
  (rows.map Prod.fst).Pairwise (· < ·) ∧
  ∀ pu ∈ rows, leadingVar? pu.2 = some pu.1

/-- Insert `(p, u)` into a row-echelon list maintaining strictly increasing pivot order. -/
def insertEchelon (p : Fin n) (u : AffineEq (Fin n)) :
    List (Fin n × AffineEq (Fin n)) → List (Fin n × AffineEq (Fin n))
  | [] => [(p, u)]
  | (q, v) :: rest =>
    if p < q then (p, u) :: (q, v) :: rest
    else (q, v) :: insertEchelon p u rest

/-- Build a row-echelon basis from a list of affine equations (Gaussian elimination). -/
def toRowEchelon (U : List (AffineEq (Fin n))) : List (Fin n × AffineEq (Fin n)) :=
  U.foldl (fun rows w ↦
    let r := reduceByEchelon rows w
    match leadingVar? r with
    | none => rows
    | some p => insertEchelon p r rows) []

/-- The span of a row-echelon list's equations. -/
def echelonSpan (rows : List (Fin n × AffineEq (Fin n))) :
    Submodule (ZMod 2) (AffineEq (Fin n)) :=
  Submodule.span (ZMod 2) {u | ∃ p, (p, u) ∈ rows}

/-- Reduction preserves membership modulo `echelonSpan rows`. -/
theorem reduceByEchelon_add_mem (rows : List (Fin n × AffineEq (Fin n))) (f : AffineEq (Fin n)) :
    reduceByEchelon rows f + f ∈ echelonSpan rows := by
  suffices h : ∀ (acc : AffineEq (Fin n)), acc + f ∈ echelonSpan rows →
      rows.foldl (fun cur pu ↦ if cur.coeffs pu.1 ≠ 0 then cur + pu.2 else cur) acc + f ∈
        echelonSpan rows by
    exact h f (by simp)
  induction rows with
  | nil => intro acc hacc; exact hacc
  | cons pu rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    suffices hstep : ∀ (r : List (Fin n × AffineEq (Fin n))) (a : AffineEq (Fin n)),
        (∀ x ∈ r, x.2 ∈ echelonSpan (pu :: rest)) →
        a + f ∈ echelonSpan (pu :: rest) →
        r.foldl (fun cur qv ↦ if cur.coeffs qv.1 ≠ 0 then cur + qv.2 else cur) a + f ∈
          echelonSpan (pu :: rest) by
      apply hstep rest _ (fun x hx ↦ Submodule.subset_span ⟨x.1, List.mem_cons_of_mem _ hx⟩)
      split_ifs with hnz
      · have hpu : pu.2 ∈ echelonSpan (pu :: rest) :=
          Submodule.subset_span ⟨pu.1, List.mem_cons_self ..⟩
        have hsum := (echelonSpan (pu :: rest)).add_mem hacc hpu
        have heq : (acc + f) + pu.2 = (acc + pu.2) + f := by abel
        rwa [heq] at hsum
      · exact hacc
    intro r
    induction r with
    | nil => intro a _ ha; exact ha
    | cons qv tl ih2 =>
      intro a hmem ha
      simp only [List.foldl_cons]
      apply ih2 _ (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
      split_ifs with hnz
      · have hqv : qv.2 ∈ echelonSpan (pu :: rest) := hmem qv (List.mem_cons_self ..)
        have hsum := (echelonSpan (pu :: rest)).add_mem ha hqv
        have heq : (a + f) + qv.2 = (a + qv.2) + f := by abel
        rwa [heq] at hsum
      · exact ha

/-- Reduction zeroes out every pivot coordinate present in a valid row-echelon list. -/
theorem reduceByEchelon_coeffs_eq_zero {rows : List (Fin n × AffineEq (Fin n))}
    (hrow : IsRowEchelon rows) (f : AffineEq (Fin n)) :
    ∀ pu ∈ rows, (reduceByEchelon rows f).coeffs pu.1 = 0 := by
  have hgen : ∀ (r : List (Fin n × AffineEq (Fin n))) (acc : AffineEq (Fin n)),
      IsRowEchelon r →
      (∀ q : Fin n, (∀ pu ∈ r, q < pu.1) → acc.coeffs q = 0 →
        (r.foldl (fun cur pu ↦ if cur.coeffs pu.1 ≠ 0 then cur + pu.2 else cur) acc).coeffs q = 0) ∧
      (∀ pu ∈ r,
        (r.foldl (fun cur pu ↦ if cur.coeffs pu.1 ≠ 0 then cur + pu.2 else cur) acc).coeffs pu.1 =
          0) := by
    intro r
    induction r with
    | nil =>
      intro acc _
      exact ⟨fun q _ hq ↦ hq, fun _ hm ↦ (List.not_mem_nil hm).elim⟩
    | cons pu rest ih =>
      intro acc hre
      rcases hre with ⟨hpw, hlead⟩
      have hpw' := List.pairwise_cons.mp hpw
      have hre_rest : IsRowEchelon rest :=
        ⟨hpw'.2, fun qv hqv ↦ hlead qv (List.mem_cons_of_mem _ hqv)⟩
      have hpu_lead := leadingVar?_eq_some (hlead pu (List.mem_cons_self ..))
      let acc' := if acc.coeffs pu.1 ≠ 0 then acc + pu.2 else acc
      have hacc'_p : acc'.coeffs pu.1 = 0 := by
        dsimp only [acc']
        split_ifs with hnz
        · simp only [AffineEq.add_coeffs, Pi.add_apply, hpu_lead.1]
          rcases AffineEq.zmod2_eq_zero_or_one (acc.coeffs pu.1) with hz | ho
          · exact (hnz hz).elim
          · rw [ho]; decide
        · exact not_ne_iff.mp hnz
      have hih := ih acc' hre_rest
      constructor
      · intro q hq haccq
        simp only [List.foldl_cons]
        apply hih.1 q (fun qv hqv ↦ hq qv (List.mem_cons_of_mem _ hqv))
        dsimp only [acc']
        split_ifs with hnz
        · simp only [AffineEq.add_coeffs, Pi.add_apply,
            hpu_lead.2 q (hq pu (List.mem_cons_self ..)), haccq, add_zero]
        · exact haccq
      · intro qv hqv
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hqv with rfl | hqv_rest
        · exact hih.1 qv.1 (fun x hx ↦ hpw'.1 x.1 (List.mem_map_of_mem hx)) hacc'_p
        · exact hih.2 qv hqv_rest
  exact (hgen rows f hrow).2

/-- Any element of `echelonSpan rows` whose entries vanish at all pivot coordinates of `rows`
must be `0`. -/
theorem eq_zero_of_mem_echelonSpan_of_pivots_zero {rows : List (Fin n × AffineEq (Fin n))}
    (hrow : IsRowEchelon rows) {v : AffineEq (Fin n)} (hv : v ∈ echelonSpan rows)
    (hzero : ∀ pu ∈ rows, v.coeffs pu.1 = 0) : v = 0 := by
  induction rows generalizing v with
  | nil =>
    have hbot : echelonSpan ([] : List (Fin n × AffineEq (Fin n))) = ⊥ := by
      simp [echelonSpan]
    simpa [hbot] using hv
  | cons pu rest ih =>
    rcases hrow with ⟨hpw, hlead⟩
    have hpw' := List.pairwise_cons.mp hpw
    have hre_rest : IsRowEchelon rest :=
      ⟨hpw'.2, fun qv hqv ↦ hlead qv (List.mem_cons_of_mem _ hqv)⟩
    have hspan_cons : echelonSpan (pu :: rest) =
        echelonSpan rest ⊔ Submodule.span (ZMod 2) {pu.2} := by
      simp only [echelonSpan, ← Submodule.span_union]
      congr 1; ext w
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, h | h⟩
        · right; exact congrArg Prod.snd h
        · left; exact ⟨p, h⟩
      · rintro (⟨p, hp⟩ | rfl)
        · exact ⟨p, Or.inr hp⟩
        · exact ⟨pu.1, Or.inl rfl⟩
    rw [hspan_cons, mem_sup_span_singleton_iff] at hv
    have hrest_zero_p : ∀ w ∈ echelonSpan rest, w.coeffs pu.1 = 0 := by
      intro w hw
      have hle : echelonSpan rest ≤ LinearMap.ker
          ({ toFun := fun f : AffineEq (Fin n) ↦ f.coeffs pu.1
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } : AffineEq (Fin n) →ₗ[ZMod 2] ZMod 2) := by
        rw [echelonSpan, Submodule.span_le]
        rintro u ⟨q, hq⟩
        have hqlead := leadingVar?_eq_some (hlead (q, u) (List.mem_cons_of_mem _ hq))
        have hlt : pu.1 < q := hpw'.1 q (List.mem_map_of_mem (f := Prod.fst) hq)
        exact hqlead.2 pu.1 hlt
      exact hle hw
    rcases hv with hv_rest | hv_add
    · exact ih hre_rest hv_rest (fun qv hqv ↦ hzero qv (List.mem_cons_of_mem _ hqv))
    · exfalso
      have h0 := hrest_zero_p (v + pu.2) hv_add
      have hvp := hzero pu (List.mem_cons_self ..)
      have hup := (leadingVar?_eq_some (hlead pu (List.mem_cons_self ..))).1
      simp only [AffineEq.add_coeffs, Pi.add_apply, hvp, hup, zero_add] at h0
      exact one_ne_zero h0

private theorem mem_insertEchelon (p : Fin n) (u : AffineEq (Fin n))
    (rows : List (Fin n × AffineEq (Fin n))) (x : Fin n × AffineEq (Fin n)) :
    x ∈ insertEchelon p u rows ↔ x = (p, u) ∨ x ∈ rows := by
  induction rows with
  | nil => simp [insertEchelon]
  | cons ab tl ih =>
    by_cases h : p < ab.1
    · simp [insertEchelon, h]
    · simp only [insertEchelon, h, ↓reduceIte, List.mem_cons, ih]
      tauto

/-- Insertion preserves `IsRowEchelon` when `p` is fresh and `leadingVar? u = some p`. -/
private theorem isRowEchelon_insert {rows : List (Fin n × AffineEq (Fin n))}
    (hrow : IsRowEchelon rows) {p : Fin n} {u : AffineEq (Fin n)}
    (hlead : leadingVar? u = some p) (hfresh : p ∉ rows.map Prod.fst) :
    IsRowEchelon (insertEchelon p u rows) := by
  induction rows with
  | nil =>
    exact ⟨by simp [insertEchelon], fun qv hqv ↦ by
      simp only [insertEchelon, List.mem_singleton] at hqv
      subst hqv; exact hlead⟩
  | cons qv rest ih =>
    rcases hrow with ⟨hpw, hleads⟩
    have hpw' := List.pairwise_cons.mp hpw
    have hne : p ≠ qv.1 := fun h ↦ hfresh (by simp [h])
    have hfresh' : p ∉ rest.map Prod.fst := fun h ↦ hfresh (List.mem_cons_of_mem _ h)
    have hre_rest : IsRowEchelon rest :=
      ⟨hpw'.2, fun x hx ↦ hleads x (List.mem_cons_of_mem _ hx)⟩
    by_cases hlt : p < qv.1
    · simp only [insertEchelon, hlt, ↓reduceIte]
      refine ⟨List.pairwise_cons.mpr ⟨?_, hpw⟩, fun x hx ↦ ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hlt
        · exact lt_trans hlt (hpw'.1 r hr')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlead
        · exact hleads x hx'
    · simp only [insertEchelon, hlt, ↓reduceIte]
      have hgt : qv.1 < p := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      have hih := ih hre_rest hfresh'
      refine ⟨List.pairwise_cons.mpr ⟨?_, hih.1⟩, fun x hx ↦ ?_⟩
      · intro r hr
        rcases List.mem_map.mp hr with ⟨y, hy, rfl⟩
        rcases (mem_insertEchelon p u rest y).mp hy with rfl | hy'
        · exact hgt
        · exact hpw'.1 y.1 (List.mem_map_of_mem hy')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hleads qv (List.mem_cons_self ..)
        · exact hih.2 x hx'

/-- Insertion into a row-echelon list adjoins `u` to its span. -/
private theorem echelonSpan_insert (rows : List (Fin n × AffineEq (Fin n))) (p : Fin n)
    (u : AffineEq (Fin n)) :
    echelonSpan (insertEchelon p u rows) =
      echelonSpan rows ⊔ Submodule.span (ZMod 2) {u} := by
  simp only [echelonSpan, ← Submodule.span_union]
  congr 1; ext w
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, mem_insertEchelon]
  constructor
  · rintro ⟨q, h | h⟩
    · right; exact congrArg Prod.snd h
    · left; exact ⟨q, h⟩
  · rintro (⟨q, hq⟩ | rfl)
    · exact ⟨q, Or.inr hq⟩
    · exact ⟨p, Or.inl rfl⟩

/-- `toRowEchelon U` produces a valid row-echelon basis whose span equals `span U` whenever `U` is
consistent. -/
theorem toRowEchelon_spec {U : List (AffineEq (Fin n))}
    (hcons : AffineEq.eqFalse ∉ Submodule.span (ZMod 2) {u | u ∈ U}) :
    IsRowEchelon (toRowEchelon U) ∧
      echelonSpan (toRowEchelon U) = Submodule.span (ZMod 2) {u | u ∈ U} := by
  suffices h : ∀ (W : List (AffineEq (Fin n))) (rows : List (Fin n × AffineEq (Fin n))),
      IsRowEchelon rows →
      AffineEq.eqFalse ∉ echelonSpan rows ⊔ Submodule.span (ZMod 2) {u | u ∈ W} →
      let res := W.foldl (fun rs w ↦
        let r := reduceByEchelon rs w
        match leadingVar? r with
        | none => rs
        | some p => insertEchelon p r rs) rows
      IsRowEchelon res ∧
        echelonSpan res = echelonSpan rows ⊔ Submodule.span (ZMod 2) {u | u ∈ W} by
    have h0 := h U [] ⟨by simp, fun _ hm ↦ (List.not_mem_nil hm).elim⟩ (by
      have hbot : echelonSpan ([] : List (Fin n × AffineEq (Fin n))) = ⊥ := by simp [echelonSpan]
      simpa [hbot] using hcons)
    have hbot : echelonSpan ([] : List (Fin n × AffineEq (Fin n))) = ⊥ := by simp [echelonSpan]
    simpa [toRowEchelon, hbot] using h0
  intro W
  induction W with
  | nil =>
    intro rows hrow _
    exact ⟨hrow, by simp⟩
  | cons w tl ih =>
    intro rows hrow hcons_all
    have hspan_cons : Submodule.span (ZMod 2) {u | u ∈ w :: tl} =
        Submodule.span (ZMod 2) {w} ⊔ Submodule.span (ZMod 2) {u | u ∈ tl} := by
      rw [← Submodule.span_union]
      congr 1; ext u; simp
    let r := reduceByEchelon rows w
    have hrw : r + w ∈ echelonSpan rows := reduceByEchelon_add_mem rows w
    have hspan_rw : echelonSpan rows ⊔ Submodule.span (ZMod 2) {r} =
        echelonSpan rows ⊔ Submodule.span (ZMod 2) {w} := by
      apply le_antisymm
      · refine sup_le le_sup_left ?_
        rw [Submodule.span_singleton_le_iff_mem, mem_sup_span_singleton_iff]
        exact Or.inr hrw
      · refine sup_le le_sup_left ?_
        rw [Submodule.span_singleton_le_iff_mem, mem_sup_span_singleton_iff]
        exact Or.inr (add_comm r w ▸ hrw)
    cases hlv : leadingVar? r with
    | none =>
      rcases leadingVar?_eq_none hlv with hr0 | hr1
      · have hw_mem : w ∈ echelonSpan rows := by simpa [hr0] using hrw
        have heq_sp : echelonSpan rows ⊔ Submodule.span (ZMod 2) {u | u ∈ tl} =
            echelonSpan rows ⊔ Submodule.span (ZMod 2) {u | u ∈ w :: tl} := by
          rw [hspan_cons, ← sup_assoc,
            sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem)]
        simpa [List.foldl_cons, r, hlv, heq_sp] using ih rows hrow (heq_sp.symm ▸ hcons_all)
      · exfalso
        apply hcons_all
        rw [hspan_cons, ← sup_assoc, ← hspan_rw, hr1]
        exact Submodule.mem_sup_left
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    | some p =>
      have hfresh : p ∉ rows.map Prod.fst := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨qu, hqu, rfl⟩
        have h0 := reduceByEchelon_coeffs_eq_zero hrow w qu hqu
        have h1 := (leadingVar?_eq_some hlv).1
        exact one_ne_zero (h1.symm.trans h0)
      have hrow' : IsRowEchelon (insertEchelon p r rows) := isRowEchelon_insert hrow hlv hfresh
      have heq_sp : echelonSpan (insertEchelon p r rows) ⊔ Submodule.span (ZMod 2) {u | u ∈ tl} =
          echelonSpan rows ⊔ Submodule.span (ZMod 2) {u | u ∈ w :: tl} := by
        rw [echelonSpan_insert, hspan_rw, hspan_cons, sup_assoc]
      simpa [List.foldl_cons, r, hlv, heq_sp] using
        ih (insertEchelon p r rows) hrow' (heq_sp.symm ▸ hcons_all)

/-- Given a consistent list of starting
units `U` and a linear clause `C`, reduce each `f_i = e_i + 1` in `neg(C)` modulo the row-echelon
form of `U`:
1. if some `g_i = 1`, return `.none`;
2. else if every `g_i = 0`, return `.bot`;
3. else if every `g_i` is `0` or equals a single nonzero `g_k`, return `.eq e_k`;
4. else return `.none`. -/
def algUnitProp (U : List (AffineEq (Fin n))) (C : LinearClause (Fin n)) :
    UnitPropResult (Fin n) :=
  let rows := toRowEchelon U
  let gs := C.eqs.map (fun e ↦ (e, reduceByEchelon rows (e + AffineEq.eqFalse)))
  if gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) then .none
  else if gs.all (fun p ↦ decide (p.2 = 0)) then .bot
  else match gs.find? (fun p ↦ decide (p.2 ≠ 0)) with
    | none => .bot
    | some (ek, gk) =>
      if gs.all (fun p ↦ decide (p.2 = 0 ∨ p.2 = gk)) then .eq ek
      else .none

/-- Key equivalences for row-echelon reduction relative to a consistent subspace. -/
private theorem reduce_eq_iff {rows : List (Fin n × AffineEq (Fin n))}
    (hrow : IsRowEchelon rows) (a b : AffineEq (Fin n)) :
    reduceByEchelon rows a = reduceByEchelon rows b ↔ a + b ∈ echelonSpan rows := by
  have ha := reduceByEchelon_add_mem rows a
  have hb := reduceByEchelon_add_mem rows b
  constructor
  · intro heq
    have hsum := (echelonSpan rows).add_mem ha hb
    rw [heq] at hsum
    have hsimp : (reduceByEchelon rows b + a) + (reduceByEchelon rows b + b) = a + b := by
      calc (reduceByEchelon rows b + a) + (reduceByEchelon rows b + b)
          = (reduceByEchelon rows b + reduceByEchelon rows b) + (a + b) := by abel
        _ = a + b := by simp
    rwa [hsimp] at hsum
  · intro hab
    have hmem : reduceByEchelon rows a + reduceByEchelon rows b ∈ echelonSpan rows := by
      have h1 := (echelonSpan rows).add_mem ((echelonSpan rows).add_mem ha hb) hab
      have hsimp : (reduceByEchelon rows a + a) + (reduceByEchelon rows b + b) + (a + b) =
          reduceByEchelon rows a + reduceByEchelon rows b := by
        calc (reduceByEchelon rows a + a) + (reduceByEchelon rows b + b) + (a + b)
            = (a + a) + (b + b) + (reduceByEchelon rows a + reduceByEchelon rows b) := by abel
          _ = reduceByEchelon rows a + reduceByEchelon rows b := by simp
      rwa [hsimp] at h1
    have hzero :
        ∀ pu ∈ rows, (reduceByEchelon rows a + reduceByEchelon rows b).coeffs pu.1 = 0 := by
      intro pu hpu
      simp only [AffineEq.add_coeffs, Pi.add_apply, reduceByEchelon_coeffs_eq_zero hrow a pu hpu,
        reduceByEchelon_coeffs_eq_zero hrow b pu hpu, add_zero]
    have hdiff := eq_zero_of_mem_echelonSpan_of_pivots_zero hrow hmem hzero
    have := congrArg (· + reduceByEchelon rows b) hdiff
    simpa using this

private theorem reduce_eq_zero_iff {rows : List (Fin n × AffineEq (Fin n))}
    (hrow : IsRowEchelon rows) (a : AffineEq (Fin n)) :
    reduceByEchelon rows a = 0 ↔ a ∈ echelonSpan rows := by
  have h0 : reduceByEchelon rows 0 = 0 := by
    have hmem := reduceByEchelon_add_mem rows 0
    rw [add_zero] at hmem
    exact eq_zero_of_mem_echelonSpan_of_pivots_zero hrow hmem
      (reduceByEchelon_coeffs_eq_zero hrow 0)
  simpa [h0] using reduce_eq_iff hrow a 0

private theorem reduce_eq_eqFalse_iff {rows : List (Fin n × AffineEq (Fin n))}
    (hrow : IsRowEchelon rows) (a : AffineEq (Fin n)) :
    reduceByEchelon rows a = AffineEq.eqFalse ↔ a + AffineEq.eqFalse ∈ echelonSpan rows := by
  have h1 : reduceByEchelon rows AffineEq.eqFalse = AffineEq.eqFalse := by
    have hmem := reduceByEchelon_add_mem rows AffineEq.eqFalse
    have hzero : ∀ pu ∈ rows,
        (reduceByEchelon rows AffineEq.eqFalse + AffineEq.eqFalse).coeffs pu.1 = 0 := by
      intro pu hpu
      simp [reduceByEchelon_coeffs_eq_zero hrow AffineEq.eqFalse pu hpu]
    have hdiff := eq_zero_of_mem_echelonSpan_of_pivots_zero hrow hmem hzero
    have := congrArg (· + AffineEq.eqFalse) hdiff
    simpa using this
  simpa [h1] using reduce_eq_iff hrow a AffineEq.eqFalse

/-- For any consistent list of units `U`
and clause `C`, `algUnitProp U C` implements parity unit propagation up to equivalent span:
1. `algUnitProp U C =.bot ↔ UnitPropBot (span U) C`;
2. `algUnitProp U C =.eq f → UnitPropEq (span U) C f`;
3. `(∃ f, UnitPropEq (span U) C f) → ∃ f, algUnitProp U C =.eq f ∧ UnitPropEq (span U) C f`
   (and by `prop_eff_up_unique_span`, `span(U, f) = span(U, g)` for every deducible `g`). -/
theorem algUnitProp_correct {U : List (AffineEq (Fin n))}
    (hcons : AffineEq.eqFalse ∉ Submodule.span (ZMod 2) {u | u ∈ U}) (C : LinearClause (Fin n)) :
    let S := Submodule.span (ZMod 2) {u | u ∈ U}
    (algUnitProp U C = .bot ↔ UnitPropBot S C) ∧
    (∀ f, algUnitProp U C = .eq f → UnitPropEq S C f) ∧
    ((∃ f, UnitPropEq S C f) → ∃ f, algUnitProp U C = .eq f ∧ UnitPropEq S C f) := by
  intro S
  obtain ⟨hrow, hspan⟩ := toRowEchelon_spec hcons
  let rows := toRowEchelon U
  let g : AffineEq (Fin n) → AffineEq (Fin n) := fun e ↦ reduceByEchelon rows (e + AffineEq.eqFalse)
  have hg0 : ∀ e, g e = 0 ↔ e + AffineEq.eqFalse ∈ S := fun e ↦ by
    dsimp only [g, rows]; rw [reduce_eq_zero_iff hrow, hspan]
  have hg1 : ∀ e, g e = AffineEq.eqFalse ↔ e ∈ S := fun e ↦ by
    dsimp only [g, rows]
    rw [reduce_eq_eqFalse_iff hrow, hspan]
    have : e + AffineEq.eqFalse + AffineEq.eqFalse = e := by simp
    rw [this]
  have hgeq : ∀ e₁ e₂, g e₁ = g e₂ ↔ e₁ + e₂ ∈ S := fun e₁ e₂ ↦ by
    dsimp only [g, rows]; rw [reduce_eq_iff hrow, hspan]
    have heq : (e₁ + AffineEq.eqFalse) + (e₂ + AffineEq.eqFalse) = e₁ + e₂ := by
      calc (e₁ + AffineEq.eqFalse) + (e₂ + AffineEq.eqFalse)
          = e₁ + e₂ + (AffineEq.eqFalse + AffineEq.eqFalse) := by abel
        _ = e₁ + e₂ := by simp
    rw [heq]
  have hbot_iff : UnitPropBot S C ↔ ∀ e ∈ C.eqs, g e = 0 := by
    rw [unitPropBot_iff, LinearClause.linneg_le_iff]
    constructor
    · intro h e he; exact (hg0 e).mpr (h e he)
    · intro h e he; exact (hg0 e).mp (h e he)
  let gs := C.eqs.map (fun e ↦ (e, g e))
  have hany : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) = true ↔ ∃ e ∈ C.eqs, e ∈ S := by
    simp only [gs, List.any_eq_true, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, h1⟩; exact ⟨e, he, (hg1 e).mp h1⟩
    · rintro ⟨e, he, hS⟩; exact ⟨(e, g e), ⟨e, he, rfl⟩, (hg1 e).mpr hS⟩
  have hall0 : gs.all (fun p ↦ decide (p.2 = 0)) = true ↔ ∀ e ∈ C.eqs, g e = 0 := by
    simp only [gs, List.all_eq_true, List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  have hno_any_of_bot : UnitPropBot S C → ¬ ∃ e ∈ C.eqs, e ∈ S := by
    rintro hbot ⟨e, he, heS⟩
    have he1S : e + AffineEq.eqFalse ∈ S := (hg0 e).mp ((hbot_iff.mp hbot) e he)
    have hsum := S.add_mem heS he1S
    have : e + (e + AffineEq.eqFalse) = AffineEq.eqFalse := AffineEq.add_add_cancel_left ..
    exact hcons (this ▸ hsum)
  have hno_any_of_eq : (∃ f, UnitPropEq S C f) → ¬ ∃ e ∈ C.eqs, e ∈ S := by
    rintro ⟨f, _, hle, hfS, _⟩ ⟨e, he, heS⟩
    have he1notS : e + AffineEq.eqFalse ∉ S := fun he1S ↦ by
      have hsum := S.add_mem heS he1S
      exact hcons ((AffineEq.add_add_cancel_left e AffineEq.eqFalse) ▸ hsum)
    rcases mem_sup_span_singleton_iff.mp (hle (LinearClause.add_eqFalse_mem_linneg he)) with
      h | h
    · exact he1notS h
    · have hf' := S.add_mem heS h
      have heq : e + ((e + AffineEq.eqFalse) + (f + AffineEq.eqFalse)) = f := by
        calc e + ((e + AffineEq.eqFalse) + (f + AffineEq.eqFalse))
            = (e + e) + (AffineEq.eqFalse + AffineEq.eqFalse) + f := by abel
          _ = f := by simp
      exact hfS (heq ▸ hf')
  have hstep_eq : ∀ f, algUnitProp U C = .eq f → UnitPropEq S C f := by
    intro f hres
    unfold algUnitProp at hres
    change (if gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) then UnitPropResult.none
      else if gs.all (fun p ↦ decide (p.2 = 0)) then .bot
      else match gs.find? (fun p ↦ decide (p.2 ≠ 0)) with
        | none => .bot
        | some (ek, gk) =>
          if gs.all (fun p ↦ decide (p.2 = 0 ∨ p.2 = gk)) then .eq ek else .none) = .eq f at hres
    by_cases h1 : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) = true
    · simp [h1] at hres
    · simp only [Bool.not_eq_true] at h1
      by_cases h2 : gs.all (fun p ↦ decide (p.2 = 0)) = true
      · simp [h1, h2] at hres
      · simp only [Bool.not_eq_true] at h2
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hres
        cases hfind : gs.find? (fun p ↦ decide (p.2 ≠ 0)) with
        | none =>
          simp only [hfind] at hres
          cases hres
        | some p =>
          rcases p with ⟨ek, gk⟩
          simp only [hfind] at hres
          by_cases h3 : gs.all (fun q ↦ decide (q.2 = 0 ∨ q.2 = gk)) = true
          · simp only [h3, ↓reduceIte, UnitPropResult.eq.injEq] at hres
            subst hres
            have hpmem := List.mem_of_find?_eq_some hfind
            have hpne : gk ≠ 0 := by simpa using List.find?_some hfind
            rcases List.mem_map.mp hpmem with ⟨e0, he0, he0eq⟩
            have hek_eq : e0 = ek := congrArg Prod.fst he0eq
            have hgk_eq : g ek = gk := hek_eq ▸ congrArg Prod.snd he0eq
            have hek_mem : ek ∈ C.eqs := hek_eq ▸ he0
            have hnot1 : ek ∉ S := fun hS ↦ by
              have : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) = true :=
                hany.mpr ⟨ek, hek_mem, hS⟩
              simp [h1] at this
            have hnot0 : ek + AffineEq.eqFalse ∉ S := fun hS ↦ hpne (hgk_eq ▸ (hg0 ek).mpr hS)
            refine ⟨?_, ?_, hnot1, hnot0⟩
            · intro hbot
              exact hnot0 ((hg0 ek).mp ((hbot_iff.mp (UnitPropBot.of_le hbot)) ek hek_mem))
            · rw [LinearClause.linneg_le_iff]
              intro e he
              have hall := List.all_eq_true.mp h3 (e, g e) (List.mem_map.mpr ⟨e, he, rfl⟩)
              simp only [decide_eq_true_eq] at hall
              rcases hall with h0 | heqk
              · exact Submodule.mem_sup_left ((hg0 e).mp h0)
              · rw [mem_sup_span_singleton_iff]
                right
                have heek : e + ek ∈ S := (hgeq e ek).mp (heqk.trans hgk_eq.symm)
                have hsimp : (e + AffineEq.eqFalse) + (ek + AffineEq.eqFalse) = e + ek := by
                  calc (e + AffineEq.eqFalse) + (ek + AffineEq.eqFalse)
                      = e + ek + (AffineEq.eqFalse + AffineEq.eqFalse) := by abel
                    _ = e + ek := by simp
                rwa [hsimp]
          · simp only [Bool.not_eq_true] at h3
            simp only [h3, Bool.false_eq_true, ↓reduceIte] at hres
            cases hres
  refine ⟨?_, hstep_eq, ?_⟩
  · constructor
    · intro hres
      unfold algUnitProp at hres
      change (if gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) then UnitPropResult.none
        else if gs.all (fun p ↦ decide (p.2 = 0)) then .bot
        else match gs.find? (fun p ↦ decide (p.2 ≠ 0)) with
          | none => .bot
          | some (ek, gk) =>
            if gs.all (fun p ↦ decide (p.2 = 0 ∨ p.2 = gk)) then .eq ek else .none) = .bot at hres
      by_cases h1 : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) = true
      · simp only [h1, ↓reduceIte] at hres
        cases hres
      · simp only [Bool.not_eq_true] at h1
        by_cases h2 : gs.all (fun p ↦ decide (p.2 = 0)) = true
        · exact hbot_iff.mpr (hall0.mp h2)
        · simp only [Bool.not_eq_true] at h2
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hres
          cases hfind : gs.find? (fun p ↦ decide (p.2 ≠ 0)) with
          | none =>
            rw [hbot_iff]
            intro e he
            have := List.find?_eq_none.mp hfind (e, g e) (List.mem_map.mpr ⟨e, he, rfl⟩)
            simpa using this
          | some p =>
            rcases p with ⟨ek, gk⟩
            simp only [hfind] at hres
            by_cases h3 : gs.all (fun q ↦ decide (q.2 = 0 ∨ q.2 = gk)) = true
            · simp only [h3, ↓reduceIte] at hres; cases hres
            · simp only [Bool.not_eq_true] at h3
              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hres
              cases hres
    · intro hbot
      have h1 : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) = false := by
        cases hb : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse))
        · rfl
        · exact (hno_any_of_bot hbot (hany.mp hb)).elim
      have h2 : gs.all (fun p ↦ decide (p.2 = 0)) = true := hall0.mpr (hbot_iff.mp hbot)
      unfold algUnitProp
      change (if gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) then UnitPropResult.none
        else if gs.all (fun p ↦ decide (p.2 = 0)) then .bot else _) = .bot
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  · intro hex
    have h1 : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) = false := by
      cases hb : gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse))
      · rfl
      · exact (hno_any_of_eq hex (hany.mp hb)).elim
    rcases hex with ⟨f, hf⟩
    obtain ⟨ek0, hek0, hek0up⟩ := prop_eff_up_mem hf
    have h2 : gs.all (fun p ↦ decide (p.2 = 0)) = false := by
      cases hb : gs.all (fun p ↦ decide (p.2 = 0))
      · rfl
      · exact (hf.not_le (hbot_iff.mpr (hall0.mp hb)).le).elim
    cases hfind : gs.find? (fun p ↦ decide (p.2 ≠ 0)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hfind (ek0, g ek0) (List.mem_map.mpr ⟨ek0, hek0, rfl⟩)
      have hz : g ek0 = 0 := by simpa using this
      exact hek0up.add_eqFalse_notMem ((hg0 ek0).mp hz)
    | some p =>
      rcases p with ⟨ek, gk⟩
      have hpmem := List.mem_of_find?_eq_some hfind
      have hpne : gk ≠ 0 := by simpa using List.find?_some hfind
      rcases List.mem_map.mp hpmem with ⟨e0, he0, he0eq⟩
      have hek_eq : e0 = ek := congrArg Prod.fst he0eq
      have hgk_eq : g ek = gk := hek_eq ▸ congrArg Prod.snd he0eq
      have hek_mem : ek ∈ C.eqs := hek_eq ▸ he0
      have hgk_eq_ek0 : g ek = g ek0 := by
        rw [hgeq]
        have hek_nS : ek + AffineEq.eqFalse ∉ S := fun hS ↦ hpne (hgk_eq ▸ (hg0 ek).mpr hS)
        rcases mem_sup_span_singleton_iff.mp
          (hek0up.le_sup (LinearClause.add_eqFalse_mem_linneg hek_mem)) with h | h
        · exact (hek_nS h).elim
        · have hsimp : (ek + AffineEq.eqFalse) + (ek0 + AffineEq.eqFalse) = ek + ek0 := by
            calc (ek + AffineEq.eqFalse) + (ek0 + AffineEq.eqFalse)
                = ek + ek0 + (AffineEq.eqFalse + AffineEq.eqFalse) := by abel
              _ = ek + ek0 := by simp
          rwa [hsimp] at h
      have h3 : gs.all (fun q ↦ decide (q.2 = 0 ∨ q.2 = gk)) = true := by
        rw [List.all_eq_true]
        intro q hq
        rcases List.mem_map.mp hq with ⟨e, he, rfl⟩
        simp only [decide_eq_true_eq]
        rcases mem_sup_span_singleton_iff.mp
          (hek0up.le_sup (LinearClause.add_eqFalse_mem_linneg he)) with h | h
        · left; exact (hg0 e).mpr h
        · right
          have hsimp : (e + AffineEq.eqFalse) + (ek0 + AffineEq.eqFalse) = e + ek0 := by
            calc (e + AffineEq.eqFalse) + (ek0 + AffineEq.eqFalse)
                = e + ek0 + (AffineEq.eqFalse + AffineEq.eqFalse) := by abel
              _ = e + ek0 := by simp
          rw [hsimp] at h
          exact ((hgeq e ek0).mpr h).trans (hgk_eq_ek0.symm.trans hgk_eq)
      have hres : algUnitProp U C = .eq ek := by
        unfold algUnitProp
        change (if gs.any (fun p ↦ decide (p.2 = AffineEq.eqFalse)) then UnitPropResult.none
          else if gs.all (fun p ↦ decide (p.2 = 0)) then .bot
          else match gs.find? (fun p ↦ decide (p.2 ≠ 0)) with
            | none => .bot
            | some (ek, gk) =>
              if gs.all (fun p ↦ decide (p.2 = 0 ∨ p.2 = gk)) then .eq ek else .none) = .eq ek
        simp only [h1, h2, hfind, h3, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ek, hres, hstep_eq ek hres⟩

end RowEchelonAlg

end CslibFrontier.Logics.Propositional.ResParity
