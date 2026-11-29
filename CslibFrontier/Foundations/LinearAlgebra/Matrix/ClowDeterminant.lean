module
-- upstream: candidate

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ClowSeq

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic

/-!
# Mahajan–Vinay Clow-Sequence Determinant Expansion

Proves the Mahajan–Vinay determinant expansion over any commutative ring `R`:
`M.det = ∑ C : ClowSeq n, ((-1 : ℤ) ^ (n + C.clows.length)) • C.weight M`,
via the sign-reversing weight-preserving involution `clowSeqInv` on non-simple clow sequences
and the explicit bijection between simple clow sequences and permutations of `Fin n`.
-/

public section

namespace Matrix

open Finset Matrix Equiv Equiv.Perm

private theorem disjoint_iff_ne {α : Type*} {l₁ l₂ : List α} :
    l₁.Disjoint l₂ ↔ ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b :=
  ⟨fun h _ ha _ hb hab => h ha (hab ▸ hb), fun h _ ha hb => h _ ha _ hb rfl⟩

private theorem head_eq_of_verts_eq_cons {n : ℕ} {c : Clow n} {y : Fin n} {ys : List (Fin n)}
    (h : c.verts = y :: ys) : c.head = y := by
  have h0 : (y :: ys).head? = some y := rfl
  have h1 : c.verts.head? = some c.head := rfl
  rw [h, h0] at h1
  exact Option.some.inj h1.symm

private theorem tail_eq_of_verts_eq_cons {n : ℕ} {c : Clow n} {y : Fin n} {ys : List (Fin n)}
    (h : c.verts = y :: ys) : c.tail = ys := by
  have := congrArg List.tail h
  simpa [Clow.verts] using this

private noncomputable def mergeStep {n : ℕ} (C : ClowSeq n)
    (P : List (Clow n)) (cur : Clow n) (after : List (Clow n))
    (hC : C.clows = P ++ [cur] ++ after)
    (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))
    (hcur : cur.verts = pref ++ x :: rest) (hx : x ∈ after.flatMap Clow.verts) :
    ClowSeq n :=
  let hsp := splitClowWith_spec hx
  let l := Classical.choose hsp
  let tgt := Classical.choose (Classical.choose_spec hsp)
  let r := Classical.choose (Classical.choose_spec (Classical.choose_spec hsp))
  have hsp_spec : splitClowWith x after = some (l, tgt, r) ∧ after = l ++ [tgt] ++ r ∧
      x ∈ tgt.verts ∧ x ∉ l.flatMap Clow.verts :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsp))
  let W := rotateTo x tgt.verts
  have hcur_lt_after : ∀ d ∈ after, cur.head < d.head := by
    intro d hd
    have hsorted := C.sorted
    rw [hC, List.append_assoc, List.singleton_append, List.pairwise_append] at hsorted
    exact (List.pairwise_cons.mp hsorted.2.1).1 d hd
  have hlt_tgt : cur.head < tgt.head :=
    hcur_lt_after tgt (by rw [hsp_spec.2.1]; simp)
  have hpref_ne : pref ≠ [] := by
    intro hp0
    rw [hp0, List.nil_append] at hcur
    have hx_eq : cur.head = x := head_eq_of_verts_eq_cons hcur
    have htgt_le : tgt.head ≤ x := by
      rcases List.mem_cons.mp hsp_spec.2.2.1 with h | h
      · exact h.symm.le
      · exact (tgt.gt_head x h).le
    exact absurd (lt_of_lt_of_le hlt_tgt htgt_le).ne (fun h => h hx_eq)
  have hpref_tail : cur.tail = pref.tail ++ x :: rest := by
    cases hp : pref with
    | nil => contradiction
    | cons y ys =>
      rw [hp, List.cons_append] at hcur
      have ht := tail_eq_of_verts_eq_cons hcur
      rw [ht]; rfl
  have hcM_gt : ∀ v ∈ pref.tail ++ W ++ x :: rest, cur.head < v := by
    intro v hv
    rw [List.append_assoc, List.mem_append] at hv
    rcases hv with hv1 | hv2
    · exact cur.gt_head v (by rw [hpref_tail]; exact List.mem_append_left _ hv1)
    · rcases List.mem_append.mp hv2 with hvW | hvr
      · have hvt : v ∈ tgt.verts := (rotateTo_isRotated hsp_spec.2.2.1).mem_iff.mpr hvW
        rcases List.mem_cons.mp hvt with rfl | htl
        · exact hlt_tgt
        · exact hlt_tgt.trans (tgt.gt_head v htl)
      · exact cur.gt_head v (by rw [hpref_tail]; exact List.mem_append_right _ hvr)
  let cMerged : Clow n := ⟨cur.head, pref.tail ++ W ++ x :: rest, hcM_gt⟩
  { clows := P ++ [cMerged] ++ (l ++ r)
    sorted := by
      have hsorted := C.sorted
      rw [hC] at hsorted
      have hp_sub : List.Sublist (P ++ [cur]) C.clows := by
        rw [hC]; exact List.sublist_append_left _ _
      have hp_cur : (P ++ [cur]).Pairwise (fun a b => a.head < b.head) := C.sorted.sublist hp_sub
      have hp_m : (P ++ [cMerged]).Pairwise (fun a b => a.head < b.head) := by
        have heq_map : (P ++ [cMerged]).map Clow.head = (P ++ [cur]).map Clow.head := by
          simp [cMerged]
        rw [← List.pairwise_map] at hp_cur ⊢
        rwa [heq_map]
      have ha_sub : List.Sublist (l ++ r) C.clows := by
        rw [hC, hsp_spec.2.1]
        have hlr_sub' : List.Sublist (l ++ r) (l ++ [tgt] ++ r) := by
          simp [List.append_assoc]
        simpa [List.append_assoc] using
          hlr_sub'.trans (List.sublist_append_right (P ++ [cur]) (l ++ [tgt] ++ r))
      have ha_sorted : (l ++ r).Pairwise (fun a b => a.head < b.head) := C.sorted.sublist ha_sub
      rw [List.pairwise_append]
      refine ⟨hp_m, ha_sorted, fun a ha b hb => ?_⟩
      have ha_le : a.head ≤ cur.head := by
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact ((List.pairwise_append.mp hp_cur).2.2 a ha1 cur List.mem_cons_self).le
        · simp only [List.mem_singleton] at ha2; rw [ha2]
      have hb_after : b ∈ after := by
        rw [hsp_spec.2.1]
        rcases List.mem_append.mp hb with h | h <;> simp [h]
      exact lt_of_le_of_lt ha_le (hcur_lt_after b hb_after)
    sum_len := by
      have hlen_W : W.length = tgt.length := by
        simpa [W, Clow.verts, Clow.length] using
          (rotateTo_isRotated hsp_spec.2.2.1).perm.length_eq.symm
      have hpref_len : pref.tail.length + 1 = pref.length := by
        cases hp : pref with
        | nil => contradiction
        | cons y ys => simp
      have hc_len : cur.length = pref.length + rest.length + 1 := by
        have h1 := congrArg List.length hcur
        simp only [Clow.verts, List.length_cons, List.length_append] at h1
        dsimp only [Clow.length]
        omega
      have hc_tl : cur.length = cur.tail.length + 1 := rfl
      have ht_tl : tgt.length = tgt.tail.length + 1 := rfl
      have hcM_len : cMerged.length = cur.length + tgt.length := by
        dsimp only [cMerged, Clow.length]
        simp only [List.length_append, List.length_cons]
        omega
      have hsum_orig := C.sum_len
      rw [hC, hsp_spec.2.1] at hsum_orig
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero] at hsum_orig ⊢
      have hsum_cM : Clow.length cMerged = Clow.length cur + Clow.length tgt := hcM_len
      change (List.map Clow.length P).sum + Clow.length cMerged +
          ((List.map Clow.length l).sum + (List.map Clow.length r).sum) = n
      rw [hsum_cM]
      omega }

private theorem mergeStep_spec {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (C : ClowSeq n) (P : List (Clow n)) (cur : Clow n) (after : List (Clow n))
    (hC : C.clows = P ++ [cur] ++ after) (hA_nd : (after.flatMap Clow.verts).Nodup)
    (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))
    (hcur : cur.verts = pref ++ x :: rest) (hp_nd : pref.Nodup)
    (hp_disj : pref.Disjoint (after.flatMap Clow.verts)) (hx : x ∈ after.flatMap Clow.verts) :
    let C' := mergeStep C P cur after hC pref x rest hcur hx
    let hsp := splitClowWith_spec hx
    let l := Classical.choose hsp
    let tgt := Classical.choose (Classical.choose_spec hsp)
    let r := Classical.choose (Classical.choose_spec (Classical.choose_spec hsp))
    C'.clows.length + 1 = C.clows.length ∧
      C'.weight M = C.weight M ∧
      ∃ cMerged : Clow n,
        C'.clows = P ++ [cMerged] ++ (l ++ r) ∧
        cMerged.verts = pref ++ rotateTo x tgt.verts ++ x :: rest ∧
        scanClows C'.clows.reverse [] [] =
          some ⟨P.reverse, cMerged, l ++ r, .split (pref ++ rotateTo x tgt.verts) x rest⟩ := by
  intro C' hsp l tgt r
  have hsp_spec : splitClowWith x after = some (l, tgt, r) ∧ after = l ++ [tgt] ++ r ∧
      x ∈ tgt.verts ∧ x ∉ l.flatMap Clow.verts :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsp))
  let W := rotateTo x tgt.verts
  have hcur_lt_after : ∀ d ∈ after, cur.head < d.head := by
    intro d hd
    have hsorted := C.sorted
    rw [hC, List.append_assoc, List.singleton_append, List.pairwise_append] at hsorted
    exact (List.pairwise_cons.mp hsorted.2.1).1 d hd
  have hlt_tgt : cur.head < tgt.head :=
    hcur_lt_after tgt (by rw [hsp_spec.2.1]; simp)
  have hpref_ne : pref ≠ [] := by
    intro hp0
    rw [hp0, List.nil_append] at hcur
    have hx_eq : cur.head = x := head_eq_of_verts_eq_cons hcur
    have htgt_le : tgt.head ≤ x := by
      rcases List.mem_cons.mp hsp_spec.2.2.1 with h | h
      · exact h.symm.le
      · exact (tgt.gt_head x h).le
    exact absurd (lt_of_lt_of_le hlt_tgt htgt_le).ne (fun h => h hx_eq)
  have hpref_head : pref = cur.head :: pref.tail := by
    cases hp : pref with
    | nil => contradiction
    | cons y ys =>
      rw [hp, List.cons_append] at hcur
      have hy := head_eq_of_verts_eq_cons hcur
      simp [hy]
  obtain ⟨hgt, hC'_eq⟩ : ∃ hgt, C'.clows = P ++ [⟨cur.head, pref.tail ++ W ++ x :: rest, hgt⟩] ++
      (l ++ r) := ⟨_, rfl⟩
  let cMerged : Clow n := ⟨cur.head, pref.tail ++ W ++ x :: rest, hgt⟩
  have hcM_verts : cMerged.verts = pref ++ W ++ x :: rest := by
    dsimp only [cMerged, Clow.verts]
    conv_rhs => rw [hpref_head]
    simp [List.cons_append, List.append_assoc]
  have hlen : C'.clows.length + 1 = C.clows.length := by
    rw [hC'_eq, hC, hsp_spec.2.1]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hweight : C'.weight M = C.weight M := by
    rw [clowSeq_weight_eq_flatMap, clowSeq_weight_eq_flatMap]
    refine List.Perm.prod_eq (List.Perm.map _ ?_)
    rw [hC'_eq, hC, hsp_spec.2.1]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.append_assoc (P.flatMap Clow.adjPairs), List.append_assoc (P.flatMap Clow.adjPairs)]
    refine List.Perm.append_left _ ?_
    have h1 : cMerged.adjPairs.Perm (cur.adjPairs ++ tgt.adjPairs) := by
      have hW_head : W = x :: ((splitAtElem x tgt.verts).2 ++ (splitAtElem x tgt.verts).1) := rfl
      have hcM_rw : cMerged.verts =
          pref ++ x :: ((splitAtElem x tgt.verts).2 ++ (splitAtElem x tgt.verts).1) ++
            x :: rest := by
        rw [hcM_verts, hW_head]
      have hcp_cM : cMerged.adjPairs = cyclePairs cMerged.verts := adjPairs_eq_cyclePairs cMerged
      have hcp_cur : cur.adjPairs = cyclePairs cur.verts := adjPairs_eq_cyclePairs cur
      have hcp_tgt : tgt.adjPairs = cyclePairs tgt.verts := adjPairs_eq_cyclePairs tgt
      rw [hcp_cM, hcp_cur, hcp_tgt, hcM_rw, hcur]
      have hsp_perm := cyclePairs_splice_perm pref
        ((splitAtElem x tgt.verts).2 ++ (splitAtElem x tgt.verts).1) rest x
      have hrot : (cyclePairs W).Perm (cyclePairs tgt.verts) :=
        cyclePairs_perm_of_isRotated (rotateTo_isRotated hsp_spec.2.2.1).symm
      rw [← hW_head] at hsp_perm
      exact hsp_perm.trans ((List.Perm.append_right _ hrot).trans List.perm_append_comm)
    have hp1 : (cMerged.adjPairs ++ (l.flatMap Clow.adjPairs ++ r.flatMap Clow.adjPairs)).Perm
        ((cur.adjPairs ++ tgt.adjPairs) ++ (l.flatMap Clow.adjPairs ++ r.flatMap Clow.adjPairs)) :=
      List.Perm.append_right _ h1
    have hp2 :
        ((cur.adjPairs ++ tgt.adjPairs) ++
            (l.flatMap Clow.adjPairs ++ r.flatMap Clow.adjPairs)).Perm
          (cur.adjPairs ++
            (l.flatMap Clow.adjPairs ++ tgt.adjPairs ++ r.flatMap Clow.adjPairs)) := by
      rw [List.append_assoc cur.adjPairs, List.append_assoc (l.flatMap Clow.adjPairs)]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc tgt.adjPairs, ← List.append_assoc (l.flatMap Clow.adjPairs)]
      have hp_comm : (tgt.adjPairs ++ l.flatMap Clow.adjPairs).Perm
          (l.flatMap Clow.adjPairs ++ tgt.adjPairs) := List.perm_append_comm
      exact List.Perm.append_right (r.flatMap Clow.adjPairs) hp_comm
    exact hp1.trans hp2
  refine ⟨hlen, hweight, cMerged, hC'_eq, hcM_verts, ?_⟩
  have hA_split : ((l.flatMap Clow.verts ++ tgt.verts) ++ r.flatMap Clow.verts).Nodup := by
    rw [hsp_spec.2.1] at hA_nd
    simpa [List.flatMap_append, List.flatMap_cons, List.append_assoc] using hA_nd
  have htgt_nd : tgt.verts.Nodup := (List.nodup_append.mp (List.nodup_append.mp hA_split).1).2.1
  have hl_nd : (l.flatMap Clow.verts).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp hA_split).1).1
  have hr_nd : (r.flatMap Clow.verts).Nodup := (List.nodup_append.mp hA_split).2.1
  have hl_tgt : ∀ a ∈ l.flatMap Clow.verts, ∀ b ∈ tgt.verts, a ≠ b :=
    (List.nodup_append.mp (List.nodup_append.mp hA_split).1).2.2
  have hlt_r : ∀ a ∈ l.flatMap Clow.verts ++ tgt.verts, ∀ b ∈ r.flatMap Clow.verts, a ≠ b :=
    (List.nodup_append.mp hA_split).2.2
  have hB_nd : ((l ++ r).flatMap Clow.verts).Nodup := by
    rw [List.flatMap_append]
    exact List.nodup_append.mpr ⟨hl_nd, hr_nd, fun v hv1 u hu2 heq =>
      hlt_r v (List.mem_append_left _ hv1) u hu2 heq⟩
  have hW_nd : W.Nodup := ((rotateTo_isRotated hsp_spec.2.2.1).nodup_iff).mp htgt_nd
  have hW_disj : W.Disjoint ((l ++ r).flatMap Clow.verts) := by
    intro v hvW hvB
    have hvt : v ∈ tgt.verts := (rotateTo_isRotated hsp_spec.2.2.1).mem_iff.mpr hvW
    rw [List.flatMap_append, List.mem_append] at hvB
    rcases hvB with hvl | hvr
    · exact hl_tgt v hvl v hvt rfl
    · exact hlt_r v (List.mem_append_right _ hvt) v hvr rfl
  have hp_disj_lr : pref.Disjoint ((l ++ r).flatMap Clow.verts) := by
    intro v hvp hvB
    refine hp_disj hvp ?_
    rw [hsp_spec.2.1]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_append] at hvB ⊢
    tauto
  have hp_disj_W : pref.Disjoint W := by
    intro v hvp hvW
    refine hp_disj hvp ?_
    rw [hsp_spec.2.1]
    have hvt : v ∈ tgt.verts := (rotateTo_isRotated hsp_spec.2.2.1).mem_iff.mpr hvW
    simp [List.flatMap_append, List.flatMap_cons, hvt]
  have hpW_nd : (pref ++ W).Nodup :=
    List.nodup_append.mpr ⟨hp_nd, hW_nd, disjoint_iff_ne.mp hp_disj_W⟩
  have hpW_disj : (pref ++ W).Disjoint ((l ++ r).flatMap Clow.verts) :=
    List.disjoint_append_left.mpr ⟨hp_disj_lr, hW_disj⟩
  have hx_ns : x ∉ (l ++ r).flatMap Clow.verts := by
    refine hW_disj ?_
    simp [W, rotateTo]
  have hx_pW : x ∈ pref ++ W := List.mem_append_right _ (by simp [W, rotateTo])
  have hsv' : scanVerts ((l ++ r).flatMap Clow.verts) [] cMerged.verts =
      some (.split (pref ++ W) x rest) := by
    rw [hcM_verts, List.append_assoc]
    simpa using scanVerts_split_eq ((l ++ r).flatMap Clow.verts) [] (pref ++ W) x rest
      hpW_nd hpW_disj hx_ns hx_pW
  have hrev' : C'.clows.reverse = (l ++ r).reverse ++ [cMerged] ++ P.reverse := by
    rw [hC'_eq]
    simp [cMerged, List.append_assoc]
  rw [hrev']
  exact scanClows_prefix_eq P (l ++ r) cMerged (.split (pref ++ W) x rest) hB_nd hsv'

private def splitStep {n : ℕ} (C : ClowSeq n)
    (P : List (Clow n)) (cur : Clow n) (after : List (Clow n))
    (hC : C.clows = P ++ [cur] ++ after)
    (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))
    (hcur : cur.verts = pref ++ x :: rest) (hp_nd : pref.Nodup)
    (hp_disj : pref.Disjoint (after.flatMap Clow.verts)) (hx_p : x ∈ pref) : ClowSeq n :=
  let sp := splitAtElem x pref
  have hsp := splitAtElem_spec hx_p
  have hpref_eq : sp.1 ++ x :: sp.2 = pref := hsp.1
  have hpref_ne : pref ≠ [] := List.ne_nil_of_mem hx_p
  have hx_tail : x ∈ cur.tail := by
    have ht := congrArg List.tail hcur
    cases hp : pref with
    | nil => contradiction
    | cons y ys =>
      rw [hp] at ht
      simp only [Clow.verts, List.tail_cons] at ht
      rw [ht]; simp
  have hx_gt : cur.head < x := cur.gt_head x hx_tail
  have hsp1_ne : sp.1 ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at hpref_eq
    have hcur' : cur.verts = (x :: sp.2) ++ x :: rest := by rwa [← hpref_eq] at hcur
    rw [List.cons_append] at hcur'
    exact hx_gt.ne (head_eq_of_verts_eq_cons hcur')
  have hsp1_head : sp.1 = cur.head :: sp.1.tail := by
    cases hs1 : sp.1 with
    | nil => contradiction
    | cons y ys =>
      have hcur' : cur.verts = (y :: ys ++ x :: sp.2) ++ x :: rest := by
        rw [← hpref_eq, hs1] at hcur; exact hcur
      rw [List.append_assoc, List.cons_append] at hcur'
      have hy : y = cur.head := (head_eq_of_verts_eq_cons hcur').symm
      simp [hy]
  let W := x :: sp.2
  have hW_ne : W ≠ [] := by simp [W]
  have hW_nd : W.Nodup := by
    have hp_split : (sp.1 ++ W).Nodup := by simpa [W, hpref_eq] using hp_nd
    exact (List.nodup_append.mp hp_split).2.1
  let cNew := rotateToMin W hW_ne hW_nd
  have hW_gt : ∀ v ∈ W, cur.head < v := by
    intro v hv
    have hv_pref : v ∈ pref := by rw [← hpref_eq]; exact List.mem_append_right sp.1 hv
    have hv_tail : v ∈ cur.tail := by
      cases hp : pref with
      | nil => contradiction
      | cons y ys =>
        have hcur' : cur.verts = (y :: ys) ++ x :: rest := by rwa [hp] at hcur
        rw [List.cons_append] at hcur'
        have ht := tail_eq_of_verts_eq_cons hcur'
        have hy_eq : y = cur.head := (head_eq_of_verts_eq_cons hcur').symm
        rcases List.mem_cons.mp (hp ▸ hv_pref) with rfl | hvy
        · have hnodup_s : (sp.1 ++ W).Nodup := by simpa [W, hpref_eq] using hp_nd
          have hhc : cur.head ∈ sp.1 := by rw [hsp1_head]; simp
          exact False.elim ((List.nodup_append.mp hnodup_s).2.2 cur.head hhc v hv hy_eq.symm)
        · rw [ht]
          exact List.mem_append_left _ hvy
    exact cur.gt_head v hv_tail
  have hrem_gt : ∀ v ∈ sp.1.tail ++ x :: rest, cur.head < v := by
    intro v hv
    have hv_tail : v ∈ cur.tail := by
      have hpref_t : pref.tail = sp.1.tail ++ W := by
        rw [← hpref_eq, hsp1_head]; simp [W]
      cases hp : pref with
      | nil => contradiction
      | cons y ys =>
        have hcur' : cur.verts = (y :: ys) ++ x :: rest := by rwa [hp] at hcur
        rw [List.cons_append] at hcur'
        have ht := tail_eq_of_verts_eq_cons hcur'
        rw [ht]
        rcases List.mem_append.mp hv with hv1 | hv2
        · apply List.mem_append_left
          have hys : ys = pref.tail := by rw [hp]; rfl
          rw [hys, hpref_t]
          exact List.mem_append_left _ hv1
        · exact List.mem_append_right _ hv2
    exact cur.gt_head v hv_tail
  let cRem : Clow n := ⟨cur.head, sp.1.tail ++ x :: rest, hrem_gt⟩
  { clows := P ++ [cRem] ++ insertSortedClow cNew after
    sorted := by
      have hsorted := C.sorted
      rw [hC] at hsorted
      have hcnew_lt : cur.head < cNew.head := hW_gt cNew.head (rotateToMin_head_mem W hW_ne hW_nd)
      have hcnew_ne : ∀ d ∈ after, cNew.head ≠ d.head := by
        intro d hd heq
        have hm1 : cNew.head ∈ W := rotateToMin_head_mem W hW_ne hW_nd
        have hm2 : d.head ∈ after.flatMap Clow.verts :=
          List.mem_flatMap.mpr ⟨d, hd, List.mem_cons_self⟩
        have hm_pref : cNew.head ∈ pref := by rw [← hpref_eq]; exact List.mem_append_right _ hm1
        exact hp_disj hm_pref (heq ▸ hm2)
      have ha_sorted : (insertSortedClow cNew after).Pairwise (fun a b => a.head < b.head) :=
        insertSortedClow_pairwise (List.pairwise_append.mp hsorted).2.1 hcnew_ne
      have hp_rem : (P ++ [cRem]).Pairwise (fun a b => a.head < b.head) := by
        have hsub : List.Sublist (P ++ [cur]) C.clows := by
          rw [hC]; exact List.sublist_append_left _ _
        have hp0 := C.sorted.sublist hsub
        have heq_map : (P ++ [cRem]).map Clow.head = (P ++ [cur]).map Clow.head := by simp [cRem]
        rw [← List.pairwise_map] at hp0 ⊢
        rwa [heq_map]
      rw [List.pairwise_append]
      refine ⟨hp_rem, ha_sorted, fun a ha b hb => ?_⟩
      have hb' := (insertSortedClow_perm cNew after).mem_iff.mp hb
      have ha_le : a.head ≤ cRem.head := by
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact ((List.pairwise_append.mp hp_rem).2.2 a ha1 cRem List.mem_cons_self).le
        · simp only [List.mem_singleton] at ha2; rw [ha2]
      rcases List.mem_cons.mp hb' with rfl | hb_after
      · exact lt_of_le_of_lt ha_le hcnew_lt
      · exact lt_of_le_of_lt ha_le
          ((List.pairwise_append.mp hsorted).2.2 cur (by simp) b hb_after)
    sum_len := by
      have hlen_new : cNew.length = W.length := by
        simpa [Clow.verts, Clow.length] using
          (rotateToMin_verts_isRotated W hW_ne hW_nd).perm.length_eq.symm
      have hlen_rem : cRem.length + cNew.length = cur.length := by
        have hcNew_len : cNew.tail.length + 1 = W.length := hlen_new
        have h1 : pref.length = sp.1.length + W.length := by
          simpa [W, List.length_append] using congrArg List.length hpref_eq.symm
        have h2 : sp.1.tail.length + 1 = sp.1.length := by rw [hsp1_head]; simp
        have h3 : cur.length = pref.length + rest.length + 1 := by
          have h := congrArg List.length hcur
          simp only [Clow.verts, List.length_cons, List.length_append] at h
          dsimp only [Clow.length]
          omega
        have hcl : cur.length = cur.tail.length + 1 := rfl
        dsimp only [cRem, Clow.length]
        simp only [List.length_append, List.length_cons]
        omega
      have hsum_orig := C.sum_len
      rw [hC] at hsum_orig
      have hperm := (insertSortedClow_perm cNew after).map Clow.length
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, add_zero, hperm.sum_eq] at hsum_orig ⊢
      omega }

private theorem splitStep_spec {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (C : ClowSeq n) (P : List (Clow n)) (cur : Clow n) (after : List (Clow n))
    (hC : C.clows = P ++ [cur] ++ after) (hA_nd : (after.flatMap Clow.verts).Nodup)
    (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))
    (hcur : cur.verts = pref ++ x :: rest) (hp_nd : pref.Nodup)
    (hp_disj : pref.Disjoint (after.flatMap Clow.verts)) (hx_p : x ∈ pref) :
    let C' := splitStep C P cur after hC pref x rest hcur hp_nd hp_disj hx_p
    let sp := splitAtElem x pref
    let W := x :: sp.2
    have hW_ne : W ≠ [] := by simp [W]
    have hW_nd : W.Nodup := by
      have hpref_eq : sp.1 ++ W = pref := (splitAtElem_spec hx_p).1
      exact (List.nodup_append.mp (hpref_eq.symm ▸ hp_nd)).2.1
    let cNew := rotateToMin W hW_ne hW_nd
    let after' := insertSortedClow cNew after
    C'.clows.length = C.clows.length + 1 ∧
      C'.weight M = C.weight M ∧
      ∃ cRem : Clow n,
        C'.clows = P ++ [cRem] ++ after' ∧
        cRem.verts = sp.1 ++ x :: rest ∧
        scanClows C'.clows.reverse [] [] =
          some ⟨P.reverse, cRem, after', .merge sp.1 x rest⟩ := by
  intro C' sp W hW_ne hW_nd cNew after'
  have hsp := splitAtElem_spec hx_p
  have hpref_eq : sp.1 ++ x :: sp.2 = pref := hsp.1
  have hx_tail : x ∈ cur.tail := by
    have ht := congrArg List.tail hcur
    cases hp : pref with
    | nil => rw [hp] at hx_p; simp at hx_p
    | cons y ys =>
      rw [hp] at ht
      simp only [Clow.verts, List.tail_cons] at ht
      rw [ht]; simp
  have hx_gt : cur.head < x := cur.gt_head x hx_tail
  have hsp1_ne : sp.1 ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at hpref_eq
    have hcur' : cur.verts = (x :: sp.2) ++ x :: rest := by rwa [← hpref_eq] at hcur
    rw [List.cons_append] at hcur'
    exact hx_gt.ne (head_eq_of_verts_eq_cons hcur')
  have hsp1_head : sp.1 = cur.head :: sp.1.tail := by
    cases hs1 : sp.1 with
    | nil => contradiction
    | cons y ys =>
      have hcur' : cur.verts = (y :: ys ++ x :: sp.2) ++ x :: rest := by
        rw [← hpref_eq, hs1] at hcur; exact hcur
      rw [List.append_assoc, List.cons_append] at hcur'
      have hy : y = cur.head := (head_eq_of_verts_eq_cons hcur').symm
      simp [hy]
  obtain ⟨hgt, hC'_eq⟩ : ∃ hgt, C'.clows = P ++ [⟨cur.head, sp.1.tail ++ x :: rest, hgt⟩] ++
      after' := ⟨_, rfl⟩
  let cRem : Clow n := ⟨cur.head, sp.1.tail ++ x :: rest, hgt⟩
  have hrem_verts : cRem.verts = sp.1 ++ x :: rest := by
    dsimp only [cRem, Clow.verts]
    conv_rhs => rw [hsp1_head]
    simp [List.cons_append]
  have hlen : C'.clows.length = C.clows.length + 1 := by
    have hperm_len : after'.length = after.length + 1 := by
      simpa [after'] using (insertSortedClow_perm cNew after).length_eq
    rw [hC'_eq, hC]
    simp only [List.length_append, List.length_cons, List.length_nil, hperm_len]
    omega
  have hweight : C'.weight M = C.weight M := by
    rw [clowSeq_weight_eq_flatMap, clowSeq_weight_eq_flatMap]
    refine List.Perm.prod_eq (List.Perm.map _ ?_)
    rw [hC'_eq, hC]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.append_assoc, List.append_assoc]
    refine List.Perm.append_left _ ?_
    have hperm_a : (after'.flatMap Clow.adjPairs).Perm
        (cNew.adjPairs ++ after.flatMap Clow.adjPairs) :=
      perm_flatMap Clow.adjPairs (insertSortedClow_perm cNew after)
    have hperm_c : cur.adjPairs.Perm (cRem.adjPairs ++ cNew.adjPairs) := by
      rw [adjPairs_eq_cyclePairs, adjPairs_eq_cyclePairs, adjPairs_eq_cyclePairs,
        hcur, ← hpref_eq, hrem_verts]
      have hrot : (cyclePairs W).Perm (cyclePairs cNew.verts) :=
        cyclePairs_perm_of_isRotated (rotateToMin_verts_isRotated W hW_ne hW_nd)
      exact ((cyclePairs_splice_perm sp.1 sp.2 rest x).trans
        (List.Perm.append_right _ hrot)).trans List.perm_append_comm
    have h1 := List.Perm.append_left cRem.adjPairs hperm_a
    rw [← List.append_assoc] at h1
    exact h1.trans (List.Perm.append_right _ hperm_c.symm)
  refine ⟨hlen, hweight, cRem, hC'_eq, hrem_verts, ?_⟩
  have hflat_perm : (after'.flatMap Clow.verts).Perm (W ++ after.flatMap Clow.verts) := by
    have h1 := perm_flatMap Clow.verts (insertSortedClow_perm cNew after)
    have h2 : cNew.verts.Perm W := (rotateToMin_verts_isRotated W hW_ne hW_nd).symm.perm
    exact h1.trans (List.Perm.append_right _ h2)
  have hW_disj_after : ∀ a ∈ W, ∀ b ∈ after.flatMap Clow.verts, a ≠ b := by
    intro v hvW u hua heq
    exact hp_disj (by rw [← hpref_eq]; exact List.mem_append_right _ hvW) (heq ▸ hua)
  have hB'_nd : (after'.flatMap Clow.verts).Nodup := by
    rw [hflat_perm.nodup_iff]
    exact List.nodup_append.mpr ⟨hW_nd, hA_nd, hW_disj_after⟩
  have hsp1_nd : sp.1.Nodup :=
    (List.nodup_append.mp (hpref_eq.symm ▸ hp_nd)).1
  have hsp1_disj_W : ∀ a ∈ sp.1, ∀ b ∈ W, a ≠ b :=
    (List.nodup_append.mp (hpref_eq.symm ▸ hp_nd)).2.2
  have hsp1_disj_after : sp.1.Disjoint (after.flatMap Clow.verts) := fun v hv1 hva =>
    hp_disj (by rw [← hpref_eq]; exact List.mem_append_left _ hv1) hva
  have hsp1_disj' : sp.1.Disjoint (after'.flatMap Clow.verts) := by
    intro v hv1 hvB
    rw [hflat_perm.mem_iff, List.mem_append] at hvB
    rcases hvB with hvW | hva
    · exact hsp1_disj_W v hv1 v hvW rfl
    · exact hsp1_disj_after hv1 hva
  have hx_in' : x ∈ after'.flatMap Clow.verts := by
    rw [hflat_perm.mem_iff, List.mem_append]
    exact Or.inl (by simp [W])
  have hsv' : scanVerts (after'.flatMap Clow.verts) [] cRem.verts = some (.merge sp.1 x rest) := by
    rw [hrem_verts]
    simpa using scanVerts_merge_eq (after'.flatMap Clow.verts) [] sp.1 x rest
      hsp1_nd hsp1_disj' hx_in'
  have hrev' : C'.clows.reverse = after'.reverse ++ [cRem] ++ P.reverse := by
    rw [hC'_eq]
    simp [cRem, List.append_assoc]
  rw [hrev']
  exact scanClows_prefix_eq P after' cRem (.merge sp.1 x rest) hB'_nd hsv'

private noncomputable def clowSeqInv {n : ℕ} (C : ClowSeq n) : ClowSeq n :=
  match hK : scanClows C.clows.reverse [] [] with
  | none => C
  | some K =>
    have hspec := scanClows_eq_some_spec C.clows.reverse [] [] List.nodup_nil rfl K hK
    have hC : C.clows = K.prefixRev.reverse ++ [K.cur] ++ K.after := by simpa using hspec.1
    match hhit : K.hit with
    | .merge pref x rest =>
      have hm := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
        (.merge pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
      mergeStep C K.prefixRev.reverse K.cur K.after hC pref x rest (by simpa using hm.1) hm.2.2.2
    | .split pref x rest =>
      have hs := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
        (.split pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
      splitStep C K.prefixRev.reverse K.cur K.after hC pref x rest (by simpa using hs.1)
        hs.2.1 hs.2.2.1 hs.2.2.2.2

private theorem clowSeqInv_eq_merge {n : ℕ} (C : ClowSeq n) (K : Conflict n)
    (hK : scanClows C.clows.reverse [] [] = some K)
    (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))
    (hhit : K.hit = .merge pref x rest) :
    have hspec := scanClows_eq_some_spec C.clows.reverse [] [] List.nodup_nil rfl K hK
    have hC : C.clows = K.prefixRev.reverse ++ [K.cur] ++ K.after := by simpa using hspec.1
    have hm := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.merge pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    clowSeqInv C = mergeStep C K.prefixRev.reverse K.cur K.after hC pref x rest
      (by simpa using hm.1) hm.2.2.2 := by
  dsimp only [clowSeqInv]
  split
  · rename_i h0; rw [h0] at hK; cases hK
  · rename_i K' hK'
    rw [hK] at hK'; cases hK'
    split
    · rename_i p₁ x₁ r₁ h1; rw [hhit] at h1; cases h1; rfl
    · rename_i p₁ x₁ r₁ h1; rw [hhit] at h1; cases h1

private theorem clowSeqInv_eq_split {n : ℕ} (C : ClowSeq n) (K : Conflict n)
    (hK : scanClows C.clows.reverse [] [] = some K)
    (pref : List (Fin n)) (x : Fin n) (rest : List (Fin n))
    (hhit : K.hit = .split pref x rest) :
    have hspec := scanClows_eq_some_spec C.clows.reverse [] [] List.nodup_nil rfl K hK
    have hC : C.clows = K.prefixRev.reverse ++ [K.cur] ++ K.after := by simpa using hspec.1
    have hs := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.split pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    clowSeqInv C = splitStep C K.prefixRev.reverse K.cur K.after hC pref x rest
      (by simpa using hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.2 := by
  dsimp only [clowSeqInv]
  split
  · rename_i h0; rw [h0] at hK; cases hK
  · rename_i K' hK'
    rw [hK] at hK'; cases hK'
    split
    · rename_i p₁ x₁ r₁ h1; rw [hhit] at h1; cases h1
    · rename_i p₁ x₁ r₁ h1; rw [hhit] at h1; cases h1; rfl

private theorem scanClows_eq_none_of_simple {n : ℕ} {C : ClowSeq n} (hs : C.IsSimple) :
    scanClows C.clows.reverse [] [] = none := by
  rw [scanClows_none_iff C.clows.reverse [] [] List.nodup_nil, List.append_nil]
  have hperm : C.allVerts.Perm (C.clows.reverse.flatMap Clow.verts) :=
    perm_flatMap Clow.verts (List.reverse_perm C.clows).symm
  exact hperm.nodup_iff.mp hs

private theorem scanClows_ne_none_of_not_simple {n : ℕ} {C : ClowSeq n} (hns : ¬ C.IsSimple) :
    scanClows C.clows.reverse [] [] ≠ none := by
  intro h0
  rw [scanClows_none_iff C.clows.reverse [] [] List.nodup_nil, List.append_nil] at h0
  have hperm : C.allVerts.Perm (C.clows.reverse.flatMap Clow.verts) :=
    perm_flatMap Clow.verts (List.reverse_perm C.clows).symm
  exact hns (hperm.nodup_iff.mpr h0)

private theorem clowSeqInv_ne_of_not_simple {n : ℕ} {C : ClowSeq n} (hns : ¬ C.IsSimple) :
    clowSeqInv C ≠ C := by
  obtain ⟨K, hK⟩ := Option.ne_none_iff_exists'.mp (scanClows_ne_none_of_not_simple hns)
  intro heq
  have hlen := congrArg (fun x : ClowSeq n => x.clows.length) heq
  have hspec := scanClows_eq_some_spec C.clows.reverse [] [] List.nodup_nil rfl K hK
  have hA_nd : (K.after.flatMap Clow.verts).Nodup := hspec.2.1
  have hC : C.clows = K.prefixRev.reverse ++ [K.cur] ++ K.after := by simpa using hspec.1
  cases hhit : K.hit with
  | merge pref x rest =>
    rw [clowSeqInv_eq_merge C K hK pref x rest hhit] at hlen
    have hm := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.merge pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    have hms := (mergeStep_spec (R := ℤ) 0 C K.prefixRev.reverse K.cur K.after hC hA_nd
      pref x rest (by simpa using hm.1) hm.2.1 hm.2.2.1 hm.2.2.2).1
    omega
  | split pref x rest =>
    rw [clowSeqInv_eq_split C K hK pref x rest hhit] at hlen
    have hs := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.split pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    have hss := (splitStep_spec (R := ℤ) 0 C K.prefixRev.reverse K.cur K.after hC hA_nd
      pref x rest (by simpa using hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.2).1
    omega

private theorem clowSeqInv_weight_and_sign {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) {C : ClowSeq n} (hns : ¬ C.IsSimple) :
    ((-1 : ℤ) ^ (n + (clowSeqInv C).clows.length)) • (clowSeqInv C).weight M =
      - (((-1 : ℤ) ^ (n + C.clows.length)) • C.weight M) ∧
    ¬ (clowSeqInv C).IsSimple := by
  obtain ⟨K, hK⟩ := Option.ne_none_iff_exists'.mp (scanClows_ne_none_of_not_simple hns)
  have hspec := scanClows_eq_some_spec C.clows.reverse [] [] List.nodup_nil rfl K hK
  have hA_nd : (K.after.flatMap Clow.verts).Nodup := hspec.2.1
  have hC : C.clows = K.prefixRev.reverse ++ [K.cur] ++ K.after := by simpa using hspec.1
  cases hhit : K.hit with
  | merge pref x rest =>
    rw [clowSeqInv_eq_merge C K hK pref x rest hhit]
    have hm := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.merge pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    obtain ⟨hlen, hw, cMerged, hC', hcMv, hsc'⟩ :=
      mergeStep_spec M C K.prefixRev.reverse K.cur K.after hC hA_nd pref x rest
        (by simpa using hm.1) hm.2.1 hm.2.2.1 hm.2.2.2
    refine ⟨?_, ?_⟩
    · have hsign : (-1 : ℤ) ^ (n + C.clows.length) =
          -((-1 : ℤ) ^ (n + (mergeStep C K.prefixRev.reverse K.cur K.after hC pref x rest
            (by simpa using hm.1) hm.2.2.2).clows.length)) := by
        rw [← hlen]; ring_nf
      rw [hw, hsign]
      simp [neg_smul]
    · intro hsimp
      have hnone' := scanClows_eq_none_of_simple hsimp
      rw [hnone'] at hsc'
      cases hsc'
  | split pref x rest =>
    rw [clowSeqInv_eq_split C K hK pref x rest hhit]
    have hs := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.split pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    obtain ⟨hlen, hw, cRem, hC', hrv, hsc'⟩ :=
      splitStep_spec M C K.prefixRev.reverse K.cur K.after hC hA_nd pref x rest
        (by simpa using hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.2
    refine ⟨?_, ?_⟩
    · have hsign : (-1 : ℤ) ^ (n + (splitStep C K.prefixRev.reverse K.cur K.after hC pref x rest
          (by simpa using hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.2).clows.length) =
          -((-1 : ℤ) ^ (n + C.clows.length)) := by
        rw [hlen]; ring_nf
      rw [hw, hsign]
      simp [neg_smul]
    · intro hsimp
      have hnone' := scanClows_eq_none_of_simple hsimp
      rw [hnone'] at hsc'
      cases hsc'

private theorem clowSeqInv_invol {n : ℕ} {C : ClowSeq n} (hns : ¬ C.IsSimple) :
    clowSeqInv (clowSeqInv C) = C := by
  obtain ⟨K, hK⟩ := Option.ne_none_iff_exists'.mp (scanClows_ne_none_of_not_simple hns)
  have hspec := scanClows_eq_some_spec C.clows.reverse [] [] List.nodup_nil rfl K hK
  have hA_nd : (K.after.flatMap Clow.verts).Nodup := hspec.2.1
  have hC : C.clows = K.prefixRev.reverse ++ [K.cur] ++ K.after := by simpa using hspec.1
  apply clowSeq_ext_clows
  cases hhit : K.hit with
  | merge pref x rest =>
    rw [clowSeqInv_eq_merge C K hK pref x rest hhit]
    have hm := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.merge pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    set C' := mergeStep C K.prefixRev.reverse K.cur K.after hC pref x rest
      (by simpa using hm.1) hm.2.2.2
    obtain ⟨_, _, cMerged, hC', hcMv, hsc'⟩ :=
      mergeStep_spec (R := ℤ) 0 C K.prefixRev.reverse K.cur K.after hC hA_nd pref x rest
        (by simpa using hm.1) hm.2.1 hm.2.2.1 hm.2.2.2
    have hsp := splitClowWith_spec hm.2.2.2
    set l := Classical.choose hsp
    set tgt := Classical.choose (Classical.choose_spec hsp)
    set r := Classical.choose (Classical.choose_spec (Classical.choose_spec hsp))
    have hsp_spec : splitClowWith x K.after = some (l, tgt, r) ∧ K.after = l ++ [tgt] ++ r ∧
        x ∈ tgt.verts ∧ x ∉ l.flatMap Clow.verts :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsp))
    rw [clowSeqInv_eq_split C' _ hsc' (pref ++ rotateTo x tgt.verts) x rest rfl]
    have hs2 := scanVerts_some_spec ((l ++ r).flatMap Clow.verts) [] cMerged.verts
      (.split (pref ++ rotateTo x tgt.verts) x rest) List.nodup_nil (List.disjoint_nil_left _)
      (scanClows_eq_some_spec C'.clows.reverse [] [] List.nodup_nil rfl _ hsc').2.2
    let spW := splitAtElem x (pref ++ rotateTo x tgt.verts)
    have htgt_nd : tgt.verts.Nodup := by
      rw [hsp_spec.2.1] at hA_nd
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hA_nd
      exact (List.nodup_append.mp (List.nodup_append.mp hA_nd).1).2.1
    have hW_tail : rotateTo x tgt.verts =
        x :: ((splitAtElem x tgt.verts).2 ++ (splitAtElem x tgt.verts).1) := rfl
    have hspW_eq : spW = (pref, (splitAtElem x tgt.verts).2 ++ (splitAtElem x tgt.verts).1) := by
      dsimp only [spW]
      rw [hW_tail]
      exact splitAtElem_nodup_append (by simpa [hW_tail] using hs2.2.1)
    have hcNew_eq : rotateToMin (x :: spW.2) (by simp)
        (by
          have := (splitAtElem_spec hs2.2.2.2.2).1
          have hpnd := hs2.2.1
          rw [← this] at hpnd
          exact (List.nodup_append.mp hpnd).2.1) = tgt := by
      have h1 : x :: spW.2 = rotateTo x tgt.verts := by
        rw [hspW_eq]; exact hW_tail.symm
      have hrot_eq := rotateToMin_rotateTo_eq tgt htgt_nd hsp_spec.2.2.1
      simpa [h1] using hrot_eq
    have hsorted_after : (l ++ tgt :: r).Pairwise (fun a b => a.head < b.head) := by
      have hsorted := C.sorted
      rw [hC, hsp_spec.2.1] at hsorted
      have h1 := (List.pairwise_append.mp hsorted).2.1
      simpa [List.append_assoc] using h1
    have hins_eq : insertSortedClow tgt (l ++ r) = K.after := by
      rw [hsp_spec.2.1]
      simpa [List.append_assoc] using insertSortedClow_of_split hsorted_after
    have hm1 : K.cur.verts = pref ++ x :: rest := by simpa using hm.1
    have hpref_ne : pref ≠ [] := by
      intro hp0
      rw [hp0, List.nil_append] at hm1
      have hc1 : K.cur.head = x := head_eq_of_verts_eq_cons hm1
      have hlt_t : K.cur.head < tgt.head := by
        have hsorted := C.sorted
        rw [hC, List.append_assoc, List.singleton_append, List.pairwise_append] at hsorted
        exact (List.pairwise_cons.mp hsorted.2.1).1 tgt (by rw [hsp_spec.2.1]; simp)
      have hlt : K.cur.head < x := by
        rcases List.mem_cons.mp hsp_spec.2.2.1 with h | h
        · exact h ▸ hlt_t
        · exact hlt_t.trans (tgt.gt_head x h)
      exact hlt.ne hc1
    have hrem_tail : spW.1.tail ++ x :: rest = K.cur.tail := by
      have hsp1_eq : spW.1 = pref := by rw [hspW_eq]
      cases hp : pref with
      | nil => contradiction
      | cons y ys =>
        have hm1' : K.cur.verts = y :: (ys ++ x :: rest) := by simpa [hp] using hm1
        have ht := tail_eq_of_verts_eq_cons hm1'
        rw [hsp1_eq, hp, List.tail_cons, ht]
    have hhead_cM : cMerged.head = K.cur.head := by
      cases hp : pref with
      | nil => contradiction
      | cons y ys =>
        have hm1' : K.cur.verts = y :: (ys ++ x :: rest) := by simpa [hp] using hm1
        have hcM' : cMerged.verts = y :: (ys ++ rotateTo x tgt.verts ++ x :: rest) := by
          simpa [hp, List.append_assoc] using hcMv
        exact (head_eq_of_verts_eq_cons hcM').trans (head_eq_of_verts_eq_cons hm1').symm
    have hrem_eq : ∀ hgt, (⟨cMerged.head, spW.1.tail ++ x :: rest, hgt⟩ : Clow n) = K.cur :=
      fun hgt => Clow.ext hhead_cM hrem_tail
    rw [hC]
    simp only [splitStep, List.reverse_reverse]
    congr 1
    · congr 1
      congr 1
      exact hrem_eq _
    · rw [hcNew_eq, hins_eq]
  | split pref x rest =>
    rw [clowSeqInv_eq_split C K hK pref x rest hhit]
    have hs := scanVerts_some_spec (K.after.flatMap Clow.verts) [] K.cur.verts
      (.split pref x rest) List.nodup_nil (List.disjoint_nil_left _) (hhit ▸ hspec.2.2)
    set C' := splitStep C K.prefixRev.reverse K.cur K.after hC pref x rest
      (by simpa using hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.2
    obtain ⟨_, _, cRem, hC', hrv, hsc'⟩ :=
      splitStep_spec (R := ℤ) 0 C K.prefixRev.reverse K.cur K.after hC hA_nd pref x rest
        (by simpa using hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.2
    set sp := splitAtElem x pref
    set W := x :: sp.2
    have hW_ne : W ≠ [] := by simp [W]
    have hW_nd : W.Nodup := by
      have hpref_eq : sp.1 ++ W = pref := (splitAtElem_spec hs.2.2.2.2).1
      exact (List.nodup_append.mp (hpref_eq.symm ▸ hs.2.1)).2.1
    set cNew := rotateToMin W hW_ne hW_nd
    set after' := insertSortedClow cNew K.after
    have hx_notin_after : x ∉ K.after.flatMap Clow.verts := hs.2.2.2.1
    have hxc : x ∈ cNew.verts :=
      ((rotateToMin_verts_isRotated W hW_ne hW_nd).mem_iff).mp (by simp [W])
    obtain ⟨l', r', hsp_eq', hlr'⟩ :=
      splitClowWith_insertSortedClow hxc hx_notin_after
    have hrot_W : rotateTo x cNew.verts = W := by
      have hrot1 : W ~r rotateTo x cNew.verts :=
        (rotateToMin_verts_isRotated W hW_ne hW_nd).trans (rotateTo_isRotated hxc)
      exact (isRotated_eq_of_head_eq hW_nd hrot1 sp.2 _ x rfl rfl).symm
    have hsp_C' := scanClows_eq_some_spec C'.clows.reverse [] [] List.nodup_nil rfl _ hsc'
    have hm2 := scanVerts_some_spec (after'.flatMap Clow.verts) [] cRem.verts
      (.merge sp.1 x rest) List.nodup_nil (List.disjoint_nil_left _) hsp_C'.2.2
    obtain ⟨_, _, cMerged2, hC''_eq, hcM2_verts, _⟩ :=
      mergeStep_spec (R := ℤ) 0 C' K.prefixRev.reverse cRem after'
        (by simpa using hsp_C'.1) hsp_C'.2.1 sp.1 x rest (by simpa using hm2.1)
        hm2.2.1 hm2.2.2.1 hm2.2.2.2
    have hsp2_spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (splitClowWith_spec hm2.2.2.2)))
    have hpair2_eq : splitClowWith x after' = some (l', cNew, r') := hsp_eq'
    rw [hsp2_spec.1] at hpair2_eq
    injection hpair2_eq with htuple2
    have hl2 : Classical.choose (splitClowWith_spec hm2.2.2.2) = l' :=
      (Prod.ext_iff.mp htuple2).1
    have htgt2 : Classical.choose (Classical.choose_spec (splitClowWith_spec hm2.2.2.2)) = cNew :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp htuple2).2).1
    have hr2 : Classical.choose (Classical.choose_spec (Classical.choose_spec
        (splitClowWith_spec hm2.2.2.2))) = r' :=
      (Prod.ext_iff.mp (Prod.ext_iff.mp htuple2).2).2
    have hlr2 : Classical.choose (splitClowWith_spec hm2.2.2.2) ++
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (splitClowWith_spec hm2.2.2.2))) = K.after := by
      rw [← hlr']
      exact congrArg₂ (· ++ ·) hl2 hr2
    have hcM2_verts' : cMerged2.verts = K.cur.verts := by
      have hs1 : K.cur.verts = pref ++ x :: rest := by simpa using hs.1
      have hpref_eq : sp.1 ++ W = pref := (splitAtElem_spec hs.2.2.2.2).1
      rw [hcM2_verts, htgt2, hrot_W, hs1, ← hpref_eq, List.append_assoc]
    have hcM2_eq : cMerged2 = K.cur :=
      Clow.ext (head_eq_of_verts_eq_cons hcM2_verts') (tail_eq_of_verts_eq_cons hcM2_verts')
    rw [clowSeqInv_eq_merge C' _ hsc' sp.1 x rest rfl]
    change (mergeStep C' (⟨K.prefixRev.reverse.reverse, cRem, after',
        HitData.merge sp.1 x rest⟩ : Conflict n).prefixRev.reverse cRem after' _ sp.1 x rest
        _ _).clows = C.clows
    simp only [List.reverse_reverse]
    rw [hC''_eq, hlr2, hcM2_eq, ← hC]

private theorem pairwise_symm_forall {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List α} (hp : l.Pairwise R) (hnd : l.Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp
    rw [List.nodup_cons] at hnd
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with hax | ha' <;> rcases List.mem_cons.mp hb with hbx | hb'
    · exact absurd (hax.trans hbx.symm) hne
    · exact hax ▸ hp.1 b hb'
    · exact hsym _ _ (hbx ▸ hp.1 a ha')
    · exact ih hp.2 hnd.2 a ha' b hb' hne

private noncomputable def permOfSimpleClowSeq {n : ℕ} (C : ClowSeq n) : Equiv.Perm (Fin n) :=
  (C.clows.map fun c => c.verts.formPerm).prod

private theorem clow_verts_nodup_of_simple {n : ℕ} {C : ClowSeq n} (hC : C.IsSimple)
    {c : Clow n} (hc : c ∈ C.clows) : c.verts.Nodup := by
  obtain ⟨l₁, l₂, hC_eq⟩ := List.append_of_mem hc
  have h1 : (l₁.flatMap Clow.verts ++ c.verts ++ l₂.flatMap Clow.verts).Nodup := by
    have : C.allVerts = l₁.flatMap Clow.verts ++ c.verts ++ l₂.flatMap Clow.verts := by
      simp [ClowSeq.allVerts, hC_eq, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    rw [← this]
    exact hC
  exact (List.nodup_append.mp (List.nodup_append.mp h1).1).2.1

private theorem disjoint_verts_of_simple {n : ℕ} {C : ClowSeq n} (hC : C.IsSimple) :
    C.clows.Pairwise (fun c₁ c₂ => c₁.verts.Disjoint c₂.verts) := by
  dsimp only [ClowSeq.IsSimple, ClowSeq.allVerts] at hC
  generalize C.clows = cs at hC ⊢
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.nodup_append] at hC
    refine List.pairwise_cons.mpr ⟨fun d hd v hvc hvd => ?_, ih hC.2.1⟩
    exact hC.2.2 v hvc v (List.mem_flatMap.mpr ⟨d, hd, hvd⟩) rfl

private theorem permOfSimpleClowSeq_apply_pair {n : ℕ} {C : ClowSeq n} (hC : C.IsSimple)
    {c : Clow n} (hc : c ∈ C.clows) {p : Fin n × Fin n} (hp : p ∈ c.adjPairs) :
    permOfSimpleClowSeq C p.1 = p.2 := by
  have hp_mem : p.1 ∈ c.verts := by
    change p ∈ c.verts.zip (c.tail ++ [c.head]) at hp
    exact (List.of_mem_zip hp).1
  have hnd_c : c.verts.Nodup := clow_verts_nodup_of_simple hC hc
  have hform_p : c.verts.formPerm p.1 = p.2 := by
    obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (by simpa [Clow.adjPairs] using hp)
    have hlen_zip : c.adjPairs.length = c.verts.length := by simp [Clow.adjPairs, Clow.verts]
    have hk' : k < c.verts.length := hlen_zip ▸ hk
    have hget1 : p.1 = c.verts[k]'hk' := by
      have := congrArg Prod.fst hget
      simpa [Clow.adjPairs, Clow.verts] using this.symm
    have hget2 : p.2 = c.verts[(k + 1) % c.verts.length]'(Nat.mod_lt _ (by omega)) := by
      have hsnd := congrArg Prod.snd hget
      simp only [List.getElem_zip] at hsnd
      rw [← hsnd]
      have hk_le : k < c.tail.length + 1 := by simpa [Clow.verts] using hk'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_le) with hk_lt | hlast
      · have hmod : (k + 1) % c.verts.length = k + 1 :=
          Nat.mod_eq_of_lt (by simpa [Clow.verts] using Nat.succ_lt_succ hk_lt)
        have hidx : ∀ (l : List (Fin n)) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
            a = b → l[a]'ha = l[b]'hb := fun _ _ _ _ _ h => by subst h; rfl
        have hk1_lt : k + 1 < c.verts.length := by simpa [Clow.verts] using Nat.succ_lt_succ hk_lt
        have h1 : (c.tail ++ [c.head])[k]'(by simp; omega) = c.verts[k + 1]'hk1_lt := by
          simp [Clow.verts, List.getElem_append_left hk_lt]
        exact h1.trans (hidx _ _ _ _ _ hmod.symm)
      · simp [Clow.verts, hlast]
    rw [hget1, hget2]
    exact List.formPerm_apply_getElem c.verts hnd_c k hk'
  have hnd_clows : C.clows.Nodup :=
    C.sorted.imp fun h heq => h.ne (congrArg Clow.head heq)
  have hdisj_all : ∀ d ∈ C.clows, d ≠ c → c.verts.Disjoint d.verts := by
    intro d hd hne
    exact pairwise_symm_forall (fun _ _ h => h.symm) (disjoint_verts_of_simple hC)
      hnd_clows c hc d hd hne.symm
  have hprod : ∀ cs : List (Clow n), cs.Nodup →
      (∀ d ∈ cs, d ≠ c → c.verts.Disjoint d.verts) →
      (c ∈ cs → (cs.map fun d => d.verts.formPerm).prod p.1 = c.verts.formPerm p.1) ∧
      (c ∉ cs → (cs.map fun d => d.verts.formPerm).prod p.1 = p.1) := by
    intro cs hnd_cs hdisj
    induction cs with
    | nil => simp
    | cons d ds ih =>
      have hds := ih (List.nodup_cons.mp hnd_cs).2 fun e he hne =>
        hdisj e (List.mem_cons_of_mem _ he) hne
      rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem_ds
        · rw [hds.2 (List.nodup_cons.mp hnd_cs).1]
        · have hne : d ≠ c := fun h => (List.nodup_cons.mp hnd_cs).1 (h ▸ hmem_ds)
          have hdisj_dc := hdisj d List.mem_cons_self hne
          rw [hds.1 hmem_ds]
          have hc_form_mem : c.verts.formPerm p.1 ∈ c.verts :=
            List.formPerm_mem_iff_mem.mpr hp_mem
          exact List.formPerm_apply_of_notMem fun h => hdisj_dc hc_form_mem h
      · intro hnmem
        have hne : d ≠ c := fun h => hnmem (h ▸ List.mem_cons_self)
        have hdisj_dc := hdisj d List.mem_cons_self hne
        rw [hds.2 (fun h => hnmem (List.mem_cons_of_mem _ h))]
        exact List.formPerm_apply_of_notMem fun h => hdisj_dc hp_mem h
  rw [permOfSimpleClowSeq, (hprod C.clows hnd_clows hdisj_all).1 hc, hform_p]

private theorem allVerts_toFinset_eq_univ_of_simple {n : ℕ} {C : ClowSeq n} (hC : C.IsSimple) :
    C.allVerts.toFinset = Finset.univ := by
  have hlen : C.allVerts.length = n := by
    have hmap_len : C.clows.map (fun c => c.verts.length) = C.clows.map Clow.length := rfl
    have h1 : (C.clows.map fun c => c.verts.length).sum = n := hmap_len.symm ▸ C.sum_len
    simpa [ClowSeq.allVerts, List.length_flatMap] using h1
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup hC, hlen, Fintype.card_fin]

private theorem permOfSimpleClowSeq_weight {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) {C : ClowSeq n} (hC : C.IsSimple) :
    C.weight M = ∏ i : Fin n, M i (permOfSimpleClowSeq C i) := by
  let σ := permOfSimpleClowSeq C
  have hweight_flat := clowSeq_weight_eq_flatMap M C
  have hmap_cong :
      (C.clows.flatMap Clow.adjPairs).map (fun p => M p.1 p.2) =
        (C.clows.flatMap Clow.adjPairs).map (fun p => M p.1 (σ p.1)) := by
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨c, hc, hpc⟩ := List.mem_flatMap.mp hp
    rw [permOfSimpleClowSeq_apply_pair hC hc hpc]
  have hfst : (C.clows.flatMap Clow.adjPairs).map Prod.fst = C.allVerts := by
    dsimp only [ClowSeq.allVerts]
    induction C.clows with
    | nil => simp
    | cons c cs ih =>
      have hzip_fst : c.adjPairs.map Prod.fst = c.verts :=
        List.map_fst_zip (by simp)
      simp [List.flatMap_cons, List.map_append, hzip_fst, ih]
  rw [hweight_flat, hmap_cong, show (C.clows.flatMap Clow.adjPairs).map (fun p => M p.1 (σ p.1)) =
      ((C.clows.flatMap Clow.adjPairs).map Prod.fst).map (fun i => M i (σ i)) from by
    simp [List.map_map, Function.comp_def], hfst]
  rw [← List.prod_toFinset _ hC, allVerts_toFinset_eq_univ_of_simple hC]

private theorem sign_formPerm_clow {n : ℕ} (c : Clow n) (hnd : c.verts.Nodup) :
    ((Equiv.Perm.sign c.verts.formPerm : ℤˣ) : ℤ) = (-1 : ℤ) ^ (c.length + 1) := by
  have hlen1 : 1 ≤ c.verts.length := by simp [Clow.verts]
  rcases Nat.eq_or_lt_of_le hlen1 with h1 | h2
  · have ht0 : c.tail = [] := by
      have : c.tail.length + 1 = 1 := by simpa [Clow.verts] using h1.symm
      exact List.length_eq_zero_iff.mp (by omega)
    have hv1 : c.verts = [c.head] := by simp [Clow.verts, ht0]
    have hcl1 : c.length = 1 := by simp [Clow.length, ht0]
    rw [hv1, hcl1]
    simp
  · have hlen2 : 2 ≤ c.verts.length := h2
    have hcyc : c.verts.formPerm.IsCycle := List.isCycle_formPerm hnd hlen2
    have hne1 : ∀ x : Fin n, c.verts ≠ [x] := fun x h => by
      have := congrArg List.length h
      simp at this
      omega
    have hsupp : c.verts.formPerm.support = c.verts.toFinset :=
      List.support_formPerm_of_nodup c.verts hnd hne1
    have hcard : c.verts.formPerm.support.card = c.length := by
      rw [hsupp, List.toFinset_card_of_nodup hnd]
      rfl
    have hsign_cyc := Equiv.Perm.IsCycle.sign hcyc
    have hz : ((Equiv.Perm.sign c.verts.formPerm : ℤˣ) : ℤ) =
        -((-1 : ℤ) ^ c.verts.formPerm.support.card) := by
      have := congrArg (fun u : ℤˣ => (u : ℤ)) hsign_cyc
      simpa using this
    rw [hz, hcard, pow_succ', neg_one_mul]

private theorem permOfSimpleClowSeq_sign {n : ℕ} {C : ClowSeq n} (hC : C.IsSimple) :
    ((Equiv.Perm.sign (permOfSimpleClowSeq C) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (n + C.clows.length) := by
  have hcoe_prod : ∀ l : List ℤˣ, ((l.prod : ℤˣ) : ℤ) = (l.map fun u : ℤˣ => (u : ℤ)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons u us ih => simp [ih]
  have hsign : ((Equiv.Perm.sign (permOfSimpleClowSeq C) : ℤˣ) : ℤ) =
      (C.clows.map fun c => (-1 : ℤ) ^ (c.length + 1)).prod := by
    dsimp only [permOfSimpleClowSeq]
    rw [map_list_prod Equiv.Perm.sign, hcoe_prod, List.map_map, List.map_map]
    simp only [Function.comp_def]
    congr 1
    refine List.map_congr_left fun c hc => ?_
    exact sign_formPerm_clow c (clow_verts_nodup_of_simple hC hc)
  have hprod_pow : ∀ (l : List ℕ), (l.map fun k => (-1 : ℤ) ^ k).prod = (-1 : ℤ) ^ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih => simp [ih, pow_add]
  rw [hsign]
  have hmap_eq : (C.clows.map fun c => (-1 : ℤ) ^ (c.length + 1)) =
      (C.clows.map fun c => c.length + 1).map fun k => (-1 : ℤ) ^ k := by
    simp [List.map_map, Function.comp_def]
  have hsum_eq : (C.clows.map fun c => c.length + 1).sum = n + C.clows.length := by
    have h1 : ∀ cs : List (Clow n), (cs.map fun c => c.length + 1).sum =
        (cs.map Clow.length).sum + cs.length := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih => simp [ih]; omega
    rw [h1, C.sum_len]
  rw [hmap_eq, hprod_pow, hsum_eq]

private theorem minimalPeriod_perm_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    0 < Function.minimalPeriod σ h :=
  Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts h)

private noncomputable def orbitList {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n) : List (Fin n) :=
  List.ofFn fun i : Fin (Function.minimalPeriod σ h) => (σ^[i.val]) h

private theorem orbitList_length {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    (orbitList σ h).length = Function.minimalPeriod σ h := by
  simp [orbitList]

private theorem orbitList_nodup {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    (orbitList σ h).Nodup := by
  dsimp only [orbitList]
  rw [List.nodup_ofFn]
  intro i j hij
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)

private theorem mem_orbitList_iff_sameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (h y : Fin n) :
    y ∈ orbitList σ h ↔ σ.SameCycle h y := by
  dsimp only [orbitList]
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(i.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  · rintro ⟨k, rfl⟩
    set p := Function.minimalPeriod σ h
    have hp : 0 < p := minimalPeriod_perm_pos σ h
    have hper : Function.IsPeriodicPt σ p h := Function.isPeriodicPt_minimalPeriod σ h
    have hzpow_per : ∀ m : ℤ, (σ ^ (m + (p : ℤ))) h = (σ ^ m) h := by
      intro m
      rw [_root_.zpow_add, Equiv.Perm.mul_apply, zpow_natCast, Equiv.Perm.coe_pow]
      rw [show (σ^[p]) h = h from hper]
    have hmod_eq : (σ ^ (k % (p : ℤ))) h = (σ ^ k) h := by
      have hdiv := Int.mul_ediv_add_emod k (p : ℤ)
      have hind : ∀ (q : ℤ) (r : ℤ), (σ ^ ((p : ℤ) * q + r)) h = (σ ^ r) h := by
        intro q r
        induction q using Int.induction_on with
        | zero => simp
        | succ q ih =>
          rw [show (p : ℤ) * ((q : ℤ) + 1) + r = (p : ℤ) * q + r + (p : ℤ) by ring,
            hzpow_per, ih]
        | pred q ih =>
          have h1 := hzpow_per ((p : ℤ) * (-(q : ℤ) - 1) + r)
          rw [show (p : ℤ) * (-(q : ℤ) - 1) + r + (p : ℤ) = (p : ℤ) * (-(q : ℤ)) + r by ring]
            at h1
          rw [← h1, ih]
      conv_rhs => rw [← hdiv]
      exact (hind (k / (p : ℤ)) (k % (p : ℤ))).symm
    have hrem_nn : 0 ≤ k % (p : ℤ) := Int.emod_nonneg k (by omega)
    have hrem_lt_z : k % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hrem_lt : (k % (p : ℤ)).toNat < p := (Int.toNat_lt hrem_nn).mpr hrem_lt_z
    refine ⟨⟨(k % (p : ℤ)).toNat, hrem_lt⟩, ?_⟩
    dsimp only
    rw [← Equiv.Perm.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hrem_nn, hmod_eq]

private noncomputable def clowOfHead {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n)
    (hh : ∀ y : Fin n, σ.SameCycle h y → h ≤ y) : Clow n where
  head := h
  tail := (orbitList σ h).tail
  gt_head := by
    intro v hv
    have hpos : 0 < Function.minimalPeriod σ h := minimalPeriod_perm_pos σ h
    have h0 : (orbitList σ h)[0]'(by rw [orbitList_length]; exact hpos) = h := by
      simp [orbitList]
    have hv_mem : v ∈ orbitList σ h := List.mem_of_mem_tail hv
    have hv_le : h ≤ v := hh v ((mem_orbitList_iff_sameCycle σ h v).mp hv_mem)
    have hv_ne : h ≠ v := by
      intro heq
      subst heq
      have hnd := orbitList_nodup σ h
      have hcons : orbitList σ h = h :: (orbitList σ h).tail := by
        cases ho : orbitList σ h with
        | nil =>
          have hlen := orbitList_length σ h
          rw [ho, List.length_nil] at hlen
          exact absurd hlen.symm hpos.ne'
        | cons x xs =>
          have hx : x = h := by simpa [ho] using h0
          simp [hx]
      rw [hcons, List.nodup_cons] at hnd
      exact hnd.1 hv
    exact lt_of_le_of_ne hv_le hv_ne

private theorem clowOfHead_verts {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n)
    (hh : ∀ y : Fin n, σ.SameCycle h y → h ≤ y) :
    (clowOfHead σ h hh).verts = orbitList σ h := by
  have hpos : 0 < Function.minimalPeriod σ h := minimalPeriod_perm_pos σ h
  cases ho : orbitList σ h with
  | nil =>
    have hlen := orbitList_length σ h
    rw [ho, List.length_nil] at hlen
    exact absurd hlen.symm hpos.ne'
  | cons x xs =>
    have hx : x = h := by
      have h0 : (orbitList σ h)[0]'(by rw [orbitList_length]; exact hpos) = h := by
        simp [orbitList]
      simp only [ho, List.getElem_cons_zero] at h0
      exact h0
    simp [clowOfHead, Clow.verts, ho, hx]

private noncomputable def clowSeqOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    { C : ClowSeq n // C.IsSimple } :=
  let heads : List (Fin n) :=
    (List.finRange n).filter
      (fun h => @decide (∀ y : Fin n, σ.SameCycle h y → h ≤ y) (Classical.propDecidable _))
  have hheads_pw : heads.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
  have hheads_ok : ∀ h ∈ heads, ∀ y : Fin n, σ.SameCycle h y → h ≤ y := fun h hh => by
    have := (List.mem_filter.mp hh).2
    simpa [decide_eq_true_eq] using this
  let clows : List (Clow n) := heads.attach.map fun ⟨h, hh⟩ => clowOfHead σ h (hheads_ok h hh)
  have hclows_sorted : clows.Pairwise (fun c₁ c₂ => c₁.head < c₂.head) := by
    dsimp only [clows]
    rw [List.pairwise_map]
    have hmap_att : heads.attach.map Subtype.val = heads := by simp
    have hp' : heads.attach.Pairwise (fun a b => a.1 < b.1) := by
      rw [← List.pairwise_map]
      simpa [hmap_att] using hheads_pw
    exact hp'.imp fun h => h
  have hall_nd : (clows.flatMap Clow.verts).Nodup := by
    dsimp only [clows]
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨h, hh⟩ _
      simpa [clowOfHead_verts] using orbitList_nodup σ h
    · have hnd_att : heads.attach.Nodup := by
        have h1 : (heads.attach.map Subtype.val).Nodup := by
          rw [show heads.attach.map Subtype.val = heads by simp]
          exact hheads_pw.imp fun h => h.ne
        exact h1.of_map _
      exact List.Pairwise.imp (fun {a b} hab => by
        intro v hva hvb
        dsimp only at hva hvb
        rw [clowOfHead_verts, mem_orbitList_iff_sameCycle] at hva hvb
        have hsc : σ.SameCycle a.1 b.1 := hva.trans hvb.symm
        have h1 : a.1 ≤ b.1 := hheads_ok a.1 a.2 b.1 hsc
        have h2 : b.1 ≤ a.1 := hheads_ok b.1 b.2 a.1 hsc.symm
        exact hab (Subtype.ext (le_antisymm h1 h2))) (List.nodup_iff_pairwise_ne.mp hnd_att)
  have hcov : ∀ v : Fin n, v ∈ clows.flatMap Clow.verts := by
    intro v
    set S := Finset.univ.filter (fun y : Fin n => σ.SameCycle v y)
    have hSne : S.Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ v⟩⟩
    set h := S.min' hSne
    have hh_sc : σ.SameCycle v h := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hh_min : ∀ y : Fin n, σ.SameCycle h y → h ≤ y := fun y hy =>
      S.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh_sc.trans hy⟩)
    have hh_heads : h ∈ heads := by
      refine List.mem_filter.mpr ⟨List.mem_finRange h, ?_⟩
      simpa [decide_eq_true_eq] using hh_min
    refine List.mem_flatMap.mpr ⟨clowOfHead σ h (hheads_ok h hh_heads), ?_, ?_⟩
    · refine List.mem_map.mpr ⟨⟨h, hh_heads⟩, List.mem_attach _ _, rfl⟩
    · rw [clowOfHead_verts, mem_orbitList_iff_sameCycle]
      exact hh_sc.symm
  have hsum_len : (clows.map Clow.length).sum = n := by
    have h1 : (clows.map Clow.length).sum = (clows.flatMap Clow.verts).length := by
      induction clows with
      | nil => simp
      | cons c cs ih => simp [List.flatMap_cons, Clow.verts, Clow.length, ih]; omega
    rw [h1]
    have hcard : (clows.flatMap Clow.verts).toFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun v => List.mem_toFinset.mpr (hcov v)
    rw [← List.toFinset_card_of_nodup hall_nd, hcard, Finset.card_univ, Fintype.card_fin]
  ⟨⟨clows, hclows_sorted, hsum_len⟩, hall_nd⟩

private theorem permOfSimpleClowSeq_clowSeqOfPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permOfSimpleClowSeq (clowSeqOfPerm σ).1 = σ := by
  refine Equiv.Perm.ext fun v => ?_
  obtain ⟨c, hc, hv⟩ := List.mem_flatMap.mp (by
    have h := allVerts_toFinset_eq_univ_of_simple (clowSeqOfPerm σ).2
    exact List.mem_toFinset.mp (h ▸ Finset.mem_univ v))
  dsimp only [clowSeqOfPerm] at hc
  obtain ⟨⟨h, hh⟩, _, rfl⟩ := List.mem_map.mp hc
  rw [clowOfHead_verts] at hv
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hv
  have hk' : k < Function.minimalPeriod σ h := by simpa [orbitList_length] using hk
  have hv_eq : v = (σ^[k]) h := by
    dsimp only [orbitList] at hk hget
    rw [List.getElem_ofFn] at hget
    exact hget.symm
  have hh_min : ∀ y : Fin n, σ.SameCycle h y → h ≤ y := by
    simpa [List.mem_filter, decide_eq_true_eq] using hh
  let c₀ := clowOfHead σ h hh_min
  have hc₀_verts : c₀.verts = orbitList σ h := clowOfHead_verts σ h hh_min
  have hk_c : k < c₀.verts.length := by rw [hc₀_verts, orbitList_length]; exact hk'
  have hk_zip : k < c₀.adjPairs.length := by
    have hlen : c₀.adjPairs.length = c₀.verts.length := by
      simp [Clow.adjPairs, Clow.verts]
    omega
  have hpair_mem : c₀.adjPairs[k]'hk_zip ∈ c₀.adjPairs := List.getElem_mem hk_zip
  have hpair_eq : c₀.adjPairs[k]'hk_zip = (v, σ v) := by
    have hfst : (c₀.adjPairs[k]'hk_zip).1 = v := by
      simp only [Clow.adjPairs, List.getElem_zip]
      have h1 : (c₀.head :: c₀.tail)[k]'(by simpa [Clow.verts] using hk_c) =
          c₀.verts[k]'hk_c := rfl
      rw [h1]
      convert hget using 1
      simp [hc₀_verts]
    have hsnd : (c₀.adjPairs[k]'hk_zip).2 = σ v := by
      simp only [Clow.adjPairs, List.getElem_zip]
      have hk_le : k < c₀.tail.length + 1 := by simpa [Clow.verts] using hk_c
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk_le) with hk_lt | hlast
      · have hk1 : k + 1 < c₀.verts.length := by simpa [Clow.verts] using Nat.succ_lt_succ hk_lt
        have h1 : (c₀.tail ++ [c₀.head])[k]'(by simp; omega) = c₀.verts[k + 1]'hk1 := by
          simp [Clow.verts, List.getElem_append_left hk_lt]
        rw [h1]
        have h2 : c₀.verts[k + 1]'hk1 = (σ^[k + 1]) h := by
          simp [hc₀_verts, orbitList]
        rw [h2, Function.iterate_succ_apply', hv_eq]
      · have h1 : (c₀.tail ++ [c₀.head])[k]'(by simp; omega) = c₀.head := by
          simp [hlast]
        rw [h1, show c₀.head = h from rfl, hv_eq, ← Function.iterate_succ_apply' σ k h]
        have hp_eq : k + 1 = Function.minimalPeriod σ h := by
          have hcl : c₀.verts.length = c₀.tail.length + 1 := by simp [Clow.verts]
          rw [hc₀_verts, orbitList_length] at hcl
          omega
        change h = (σ^[k + 1]) h
        rw [hp_eq]
        exact (Function.isPeriodicPt_minimalPeriod σ h).symm
    exact Prod.ext hfst hsnd
  have hp1 : (c₀.adjPairs[k]'hk_zip).1 = v := congrArg Prod.fst hpair_eq
  have hp2 : (c₀.adjPairs[k]'hk_zip).2 = σ v := congrArg Prod.snd hpair_eq
  rw [← hp2, ← hp1]
  exact permOfSimpleClowSeq_apply_pair (clowSeqOfPerm σ).2 hc hpair_mem

private theorem list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr List.mem_cons_self) (by simp)
  | cons x xs ih =>
    cases l₂ with
    | nil => exact absurd ((hmem x).mp List.mem_cons_self) (by simp)
    | cons y ys =>
      rw [List.pairwise_cons] at h₁ h₂
      have hx_le : y ≤ x := by
        rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with rfl | hxs
        · exact le_rfl
        · exact (h₂.1 x hxs).le
      have hy_le : x ≤ y := by
        rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with rfl | hys
        · exact le_rfl
        · exact (h₁.1 y hys).le
      obtain rfl : x = y := le_antisymm hy_le hx_le
      congr 1
      refine ih h₁.2 h₂.2 fun z => ?_
      have hx_xs : x ∉ xs := fun h => (h₁.1 x h).ne rfl
      have hx_ys : x ∉ ys := fun h => (h₂.1 x h).ne rfl
      have hz := hmem z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        rcases hz.mp (Or.inr hzx) with rfl | hzy
        · exact absurd hzx hx_xs
        · exact hzy
      · intro hzy
        rcases hz.mpr (Or.inr hzy) with rfl | hzx
        · exact absurd hzy hx_ys
        · exact hzx

private theorem clowSeqOfPerm_permOfSimpleClowSeq {n : ℕ} (C : { C : ClowSeq n // C.IsSimple }) :
    clowSeqOfPerm (permOfSimpleClowSeq C.1) = C := by
  let σ := permOfSimpleClowSeq C.1
  have hstep : ∀ c ∈ C.1.clows, ∀ k : ℕ,
      (σ^[k]) c.head = c.verts[k % c.verts.length]'(Nat.mod_lt _ (by simp [Clow.verts])) := by
    intro c hc k
    induction k with
    | zero => simp [Clow.verts]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      set i := k % c.verts.length
      have hi : i < c.verts.length := Nat.mod_lt _ (by simp [Clow.verts])
      have hi_zip : i < c.adjPairs.length := by simpa [Clow.adjPairs, Clow.verts] using hi
      have hpair_mem : c.adjPairs[i]'hi_zip ∈ c.adjPairs := List.getElem_mem hi_zip
      have hfst : (c.adjPairs[i]'hi_zip).1 = c.verts[i]'hi := by
        simp [Clow.adjPairs, Clow.verts]
      have hsnd : (c.adjPairs[i]'hi_zip).2 =
          c.verts[(i + 1) % c.verts.length]'(Nat.mod_lt _ (by simp [Clow.verts])) := by
        simp only [Clow.adjPairs, List.getElem_zip]
        have hi_le : i < c.tail.length + 1 := by simpa [Clow.verts] using hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi_le) with hi_lt | hlast
        · have hmod : (i + 1) % c.verts.length = i + 1 :=
            Nat.mod_eq_of_lt (by simpa [Clow.verts] using Nat.succ_lt_succ hi_lt)
          have hidx : ∀ (l : List (Fin n)) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
              a = b → l[a]'ha = l[b]'hb := fun _ _ _ _ _ h => by subst h; rfl
          have hi1_lt : i + 1 < c.verts.length := by
            simpa [Clow.verts] using Nat.succ_lt_succ hi_lt
          have h1 : (c.tail ++ [c.head])[i]'(by simp; omega) = c.verts[i + 1]'hi1_lt := by
            simp [Clow.verts, List.getElem_append_left hi_lt]
          exact h1.trans (hidx _ _ _ _ _ hmod.symm)
        · simp [Clow.verts, hlast]
      have happ := permOfSimpleClowSeq_apply_pair C.2 hc hpair_mem
      rw [hfst, hsnd] at happ
      rw [happ]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hper_len : ∀ c ∈ C.1.clows, Function.minimalPeriod σ c.head = c.verts.length := by
    intro c hc
    have hnd := clow_verts_nodup_of_simple C.2 hc
    have hlen_pos : 0 < c.verts.length := by simp [Clow.verts]
    have hper : Function.IsPeriodicPt σ c.verts.length c.head := by
      dsimp only [Function.IsPeriodicPt, Function.IsFixedPt]
      rw [hstep c hc]
      simp only [Nat.mod_self]
      simp [Clow.verts]
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le hlen_pos hper) ?_
    by_contra! hlt
    have hmp := Function.isPeriodicPt_minimalPeriod σ c.head
    have hpos := minimalPeriod_perm_pos σ c.head
    dsimp only [Function.IsPeriodicPt, Function.IsFixedPt] at hmp
    have hidx :
        Function.minimalPeriod σ c.head % c.verts.length = Function.minimalPeriod σ c.head :=
      Nat.mod_eq_of_lt hlt
    rw [hstep c hc] at hmp
    simp only [hidx] at hmp
    have h0_eq : c.verts[0]'hlen_pos = c.verts[Function.minimalPeriod σ c.head]'hlt := by
      simpa [Clow.verts] using hmp.symm
    have h0 := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨0, hlen_pos⟩) (a₂ := ⟨Function.minimalPeriod σ c.head, hlt⟩) h0_eq
    have hval := congrArg Fin.val h0
    dsimp only at hval
    omega
  have horb_eq : ∀ c ∈ C.1.clows, orbitList σ c.head = c.verts := by
    intro c hc
    refine List.ext_getElem (by rw [orbitList_length, hper_len c hc]) fun i hi1 hi2 => ?_
    have hget : (orbitList σ c.head)[i]'hi1 = (σ^[i]) c.head := by simp [orbitList]
    rw [hget, hstep c hc]
    simp only [Nat.mod_eq_of_lt hi2]
  have hsame_iff :
      ∀ c ∈ C.1.clows, ∀ y : Fin n, σ.SameCycle c.head y ↔ y ∈ c.verts := fun c hc y => by
    rw [← mem_orbitList_iff_sameCycle, horb_eq c hc]
  have hheads_eq : ((List.finRange n).filter fun h =>
      @decide (∀ y : Fin n, σ.SameCycle h y → h ≤ y) (Classical.propDecidable _)) =
        C.1.clows.map Clow.head := by
    refine list_eq_of_pairwise_lt ((List.pairwise_lt_finRange n).filter _)
      (List.pairwise_map.mpr C.1.sorted) fun h => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · intro hmin
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp (by
        have h1 := allVerts_toFinset_eq_univ_of_simple C.2
        exact List.mem_toFinset.mp (h1 ▸ Finset.mem_univ h))
      have hsc : σ.SameCycle h c.head := ((hsame_iff c hc h).mpr hvc).symm
      have hle1 : h ≤ c.head := hmin c.head hsc
      have hle2 : c.head ≤ h := by
        rcases List.mem_cons.mp hvc with rfl | htl
        · exact le_rfl
        · exact (c.gt_head h htl).le
      exact ⟨c, hc, (le_antisymm hle1 hle2).symm⟩
    · rintro ⟨c, hc, rfl⟩ y hy
      rw [hsame_iff c hc y] at hy
      rcases List.mem_cons.mp hy with rfl | htl
      · exact le_rfl
      · exact (c.gt_head y htl).le
  apply Subtype.ext
  apply clowSeq_ext_clows
  dsimp only [clowSeqOfPerm]
  have hclow_eq : ∀ c ∈ C.1.clows, ∀ hh, clowOfHead σ c.head hh = c := by
    intro c hc hh
    have hv := (clowOfHead_verts σ c.head hh).trans (horb_eq c hc)
    have htail : (clowOfHead σ c.head hh).tail = c.tail := by
      have := congrArg List.tail hv
      simpa [Clow.verts] using this
    exact Clow.ext rfl htail
  have hcongr : ∀ l : List (Fin n), ∀ (hl : ∀ h ∈ l, ∀ y, σ.SameCycle h y → h ≤ y),
      l = C.1.clows.map Clow.head →
      (l.attach.map fun ⟨h, hh⟩ => clowOfHead σ h (hl h hh)) = C.1.clows := by
    intro l hl hleq
    subst hleq
    rw [List.attach_map, List.map_map]
    have hm2 : (C.1.clows.attach.map fun x => clowOfHead σ x.1.head
        (hl x.1.head (List.mem_map_of_mem x.2))) = C.1.clows.attach.map Subtype.val :=
      List.map_congr_left fun ⟨c, hc⟩ _ => hclow_eq c hc _
    simpa [Function.comp_def] using hm2.trans (by simp)
  exact hcongr _ _ hheads_eq

private noncomputable def simpleClowSeqEquivPerm (n : ℕ) :
    { C : ClowSeq n // C.IsSimple } ≃ Equiv.Perm (Fin n) where
  toFun C := permOfSimpleClowSeq C.1
  invFun σ := clowSeqOfPerm σ
  left_inv := clowSeqOfPerm_permOfSimpleClowSeq
  right_inv := permOfSimpleClowSeq_clowSeqOfPerm

/-- **Mahajan–Vinay Clow-Sequence Determinant Expansion**:
Over any commutative ring `R`, the determinant of an `n × n` matrix `M` equals the alternating
sum of clow-sequence weights over all `C : ClowSeq n`. -/
theorem det_eq_sum_clowSeq {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    M.det = ∑ C : ClowSeq n, ((-1 : ℤ) ^ (n + C.clows.length)) • C.weight M := by
  let f : ClowSeq n → R := fun C => ((-1 : ℤ) ^ (n + C.clows.length)) • C.weight M
  have hsplit : (∑ C : ClowSeq n, f C) =
      (∑ C ∈ Finset.univ.filter ClowSeq.IsSimple, f C) +
      ∑ C ∈ Finset.univ.filter (fun C : ClowSeq n => ¬ C.IsSimple), f C :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ ClowSeq.IsSimple f).symm
  have hnon : (∑ C ∈ Finset.univ.filter (fun C : ClowSeq n => ¬ C.IsSimple), f C) = 0 := by
    refine Finset.sum_involution (fun C _ => clowSeqInv C) ?_ ?_ ?_ ?_
    · intro C hC
      have hns : ¬ C.IsSimple := (Finset.mem_filter.mp hC).2
      dsimp only [f]
      rw [(clowSeqInv_weight_and_sign M hns).1, add_neg_cancel]
    · intro C hC _
      exact clowSeqInv_ne_of_not_simple (Finset.mem_filter.mp hC).2
    · intro C hC
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (clowSeqInv_weight_and_sign M (Finset.mem_filter.mp hC).2).2⟩
    · intro C hC
      exact clowSeqInv_invol (Finset.mem_filter.mp hC).2
  have hsimp : (∑ C ∈ Finset.univ.filter ClowSeq.IsSimple, f C) =
      ∑ C : { C : ClowSeq n // C.IsSimple }, f C.1 :=
    Finset.sum_subtype (Finset.univ.filter ClowSeq.IsSimple)
      (p := ClowSeq.IsSimple) (fun C => by simp) f
  have hperm_sum : (∑ C : { C : ClowSeq n // C.IsSimple }, f C.1) =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ∏ i : Fin n, M i (σ i) := by
    refine Fintype.sum_equiv (simpleClowSeqEquivPerm n) _ _ fun C => ?_
    dsimp only [f, simpleClowSeqEquivPerm, Equiv.coe_fn_mk]
    rw [← permOfSimpleClowSeq_sign C.2, ← permOfSimpleClowSeq_weight M C.2]
  have hinv_sum :
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • ∏ i : Fin n, M i (σ i)) =
        M.det := by
    rw [Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    have hprod_eq : (∏ i : Fin n, M i (σ i)) = ∏ x : Fin n, M (σ⁻¹ x) x :=
      Fintype.prod_equiv σ _ _ fun i => by simp
    have hsign_coe : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (∏ x : Fin n, M (σ⁻¹ x) x) =
        Equiv.Perm.sign σ • (∏ x : Fin n, M (σ⁻¹ x) x) := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
    rw [hprod_eq]
    exact hsign_coe
  rw [hsplit, hnon, add_zero, hsimp, hperm_sum, hinv_sum]

end Matrix
