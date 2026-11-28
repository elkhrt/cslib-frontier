module
public import CslibFrontier.Computability.Complexity.Problems.UnaryBinPacking.Core

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Completeness and Correctness of the Clique-to-Unary-Bin-Packing Reduction

Decodes synchronized active bins to a sorted `k`-clique and constructs an explicit
`(k * (k - 1) + 1)`-bin packing from any `k`-clique, proving full equivalence
(`buildCoreBP_props` and `cliqueToExactBP_mem_iff`) for `ExactUnaryBinPacking` and
`UnaryBinPacking`.
-/

public section

open Cslib Cslib.Complexity Cslib.Algorithms.Lean.BinPacking
open scoped List

namespace CslibFrontier.Complexity.UnaryBP

/-! ### Stage 3: Decoding Dual-Rail Synchronization to a Sorted `k`-Clique -/

private theorem buildCoreBP_stage3 {k n : ℕ} {pairs : List (ℕ × ℕ)}
    (hk3 : 3 ≤ k)
    (hpairs_valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < n)
    (rem : Fin (k * (k - 1)) → List ItemDesc)
    (hrem_props : ∀ d : Fin (k * (k - 1)), (rem d).Nodup ∧
      (∀ x ∈ rem d, x ∈ allNonFillerDescs (k * (k - 1)) pairs.length (undirPairsList k).length
        pairs.length.size (k * (k - 2)) n.size))
    (hrem_disj : ∀ d₁ d₂ : Fin (k * (k - 1)), d₁ ≠ d₂ →
      Disjoint (rem d₁).toFinset (rem d₂).toFinset)
    (hrem_edge1 : ∀ d : Fin (k * (k - 1)), ((rem d).filter ItemDesc.isEdgeItem).length = 1)
    (hall_sync_covered : ∀ x ∈ cAllDescs k n pairs, x.isSync = true →
      ∃ d : Fin (k * (k - 1)), x ∈ rem d)
    (hrem_digits : ∀ d : Fin (k * (k - 1)),
      (∀ t < k * (k - 1) + (undirPairsList k).length + k * (k - 2),
        ((rem d).filter fun x => decide (cTagIdx k x = t)).length =
          cTargetTagCoeff k n pairs d.val t) ∧
      ((rem d).map (cSlotA k n pairs)).sum = slotATarget n.size (d.val % (k - 1)) (k - 1) ∧
      ((rem d).map (cSlotB k n pairs)).sum = slotBTarget n.size (d.val % (k - 1)) (k - 1) ∧
      ((rem d).map (cSlotE k pairs)).sum = ones5 pairs.length.size) :
    ∃ f : Fin k → ℕ, ∀ i j : Fin k, i < j → (f i, f j) ∈ pairs := by
  classical
  let m := pairs.length
  let L := n.size
  let Le := m.size
  let D := k * (k - 1)
  let P := (undirPairsList k).length
  let C := k * (k - 2)
  have hex_edge_of : ∀ d : Fin D, ∃ e < m, ItemDesc.edgeItem d.val e ∈ rem d ∧
      ∀ x ∈ rem d, x.isEdgeItem = true → x = .edgeItem d.val e := by
    intro d
    have he1 := hrem_edge1 d
    have htag_d := (hrem_digits d).1
    have hd_tag : ((rem d).filter fun x => decide (cTagIdx k x = d.val)).length = 1 := by
      rw [htag_d d.val (by dsimp [D, P, C]; omega)]
      dsimp only [cTargetTagCoeff]
      simp only [ite_true]
      split_ifs <;> omega
    rcases hf_eq : (rem d).filter (fun x => decide (cTagIdx k x = d.val)) with _ | ⟨x₀, rest⟩
    · simp [hf_eq] at hd_tag
    · have hx₀_mem_f : x₀ ∈ (rem d).filter (fun x => decide (cTagIdx k x = d.val)) := by
        rw [hf_eq]; exact List.mem_cons_self
      have hx₀_mem : x₀ ∈ rem d := List.mem_of_mem_filter hx₀_mem_f
      have hx₀_tag : cTagIdx k x₀ = d.val := of_decide_eq_true (List.mem_filter.mp hx₀_mem_f).2
      rcases mem_allNonFillerDescs_iff.mp ((hrem_props d).2 x₀ hx₀_mem) with
        ⟨d', _, e, he, rfl⟩ | ⟨p, _, b, _, pol, rfl⟩ | ⟨c, _, b, _, pol, rfl⟩
      · dsimp [cTagIdx] at hx₀_tag; subst hx₀_tag
        refine ⟨e, he, hx₀_mem, fun y hy hye => ?_⟩
        have hy_f : y ∈ (rem d).filter ItemDesc.isEdgeItem := List.mem_filter.mpr ⟨hy, hye⟩
        have hx₀_f : ItemDesc.edgeItem d.val e ∈ (rem d).filter ItemDesc.isEdgeItem :=
          List.mem_filter.mpr ⟨hx₀_mem, rfl⟩
        rcases hfe : (rem d).filter ItemDesc.isEdgeItem with _ | ⟨z, _ | _⟩
        · simp [hfe] at he1
        · rw [hfe, List.mem_singleton] at hy_f hx₀_f; exact hy_f.trans hx₀_f.symm
        · simp [hfe] at he1
      · dsimp [cTagIdx] at hx₀_tag; have := d.isLt; dsimp [D] at this; omega
      · dsimp [cTagIdx] at hx₀_tag; have := d.isLt; dsimp [D] at this; omega
  let eOf (d : Fin D) : ℕ := Classical.choose (hex_edge_of d)
  have heOf_lt : ∀ d : Fin D, eOf d < m := fun d => (Classical.choose_spec (hex_edge_of d)).1
  have heOf_mem : ∀ d : Fin D, ItemDesc.edgeItem d.val (eOf d) ∈ rem d :=
    fun d => (Classical.choose_spec (hex_edge_of d)).2.1
  have heOf_uniq : ∀ (d : Fin D) (x : ItemDesc), x ∈ rem d → x.isEdgeItem = true →
      x = .edgeItem d.val (eOf d) :=
    fun d => (Classical.choose_spec (hex_edge_of d)).2.2
  have hswap_indicator : ∀ {W : ℕ} (fn : ItemDesc → ℕ) (mk : ℕ → ItemDesc) (l : List ItemDesc),
      l.Nodup →
      (∀ x ∈ l, fn x = ((List.range W).map fun b => (if x = mk b then 1 else 0) * 5 ^ b).sum) →
      (l.map fn).sum = ((List.range W).map fun b => (if mk b ∈ l then 1 else 0) * 5 ^ b).sum := by
    intro W fn mk l hnd_l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨hx_not_xs, hnd_xs⟩ := List.nodup_cons.mp hnd_l
      rw [List.map_cons, List.sum_cons, hl x List.mem_cons_self,
        ih hnd_xs (fun y hy => hl y (List.mem_cons_of_mem _ hy)), ← baseR_sum_add]
      congr 1; refine List.map_congr_left fun b _ => ?_
      congr 1
      by_cases hxb : x = mk b
      · subst hxb; simp [hx_not_xs]
      · simp [hxb, Ne.symm hxb]
  have hedge_sync_eq : ∀ {i j : ℕ} (hij : i < j) (hjk : j < k),
      eOf ⟨dirIdx k i j, dirIdx_lt (hij.trans hjk) hjk (Nat.ne_of_lt hij)⟩ =
        eOf ⟨dirIdx k j i, dirIdx_lt hjk (hij.trans hjk) (Nat.ne_of_gt hij)⟩ := by
    intro i j hij hjk
    have hi_lt : i < k := hij.trans hjk
    let d₁ : Fin D := ⟨dirIdx k i j, dirIdx_lt hi_lt hjk (Nat.ne_of_lt hij)⟩
    let d₂ : Fin D := ⟨dirIdx k j i, dirIdx_lt hjk hi_lt (Nat.ne_of_gt hij)⟩
    have hd₁_ne_d₂ : d₁ ≠ d₂ := by
      intro h
      have hdiv := congrArg (fun z : Fin D => z.val / (k - 1)) h
      dsimp [d₁, d₂] at hdiv
      rw [dirIdx_div hi_lt hjk (Nat.ne_of_lt hij),
        dirIdx_div hjk hi_lt (Nat.ne_of_gt hij)] at hdiv
      omega
    let p := (undirPairsList k).idxOf (i, j)
    have hp_lt : p < P :=
      List.idxOf_lt_length_of_mem (mem_undirPairsList_iff.mpr ⟨hij, hjk⟩)
    have hsync_p_only : ∀ (b : ℕ) (hb : b < Le) (d : Fin D),
        ItemDesc.edgeSync p b true ∈ rem d → d = d₁ ∨ d = d₂ := by
      intro b hb d hmem
      have hpos_tag : 1 ≤ ((rem d).filter fun x => decide (cTagIdx k x = D + p)).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem
          (List.mem_filter.mpr ⟨hmem, by simp [cTagIdx, D]⟩))
      rw [(hrem_digits d).1 (D + p) (by dsimp [D, P, C] at hp_lt ⊢; omega)] at hpos_tag
      dsimp only [cTargetTagCoeff] at hpos_tag
      set id' := d.val / (k - 1); set rd' := d.val % (k - 1); set jd' := nbrAt id' rd'
      have hid'_lt : id' < k :=
        Nat.div_lt_of_lt_mul (by have := d.isLt; dsimp [D] at this; rwa [Nat.mul_comm])
      have hrd'_lt : rd' < k - 1 := Nat.mod_lt d.val (by omega)
      have hjd'_lt : jd' < k := nbrAt_lt hrd'_lt
      have hp_eq : (undirPairsList k).idxOf (min id' jd', max id' jd') = p := by
        by_contra hne
        have h1 : D + p ≠ d.val := by have := d.isLt; dsimp [D] at this ⊢; omega
        simp [h1, D] at hpos_tag; split_ifs at hpos_tag <;> omega
      have hpair_eq : (min id' jd', max id' jd') = (i, j) := by
        have hm1 : (min id' jd', max id' jd') ∈ undirPairsList k :=
          mem_undirPairsList_iff.mpr ⟨by have := nbrAt_ne id' rd'; omega, by omega⟩
        have hm2 : (i, j) ∈ undirPairsList k := mem_undirPairsList_iff.mpr ⟨hij, hjk⟩
        have hg1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
        have hg2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
        have hget_eq : (undirPairsList k)[(undirPairsList k).idxOf (min id' jd', max id' jd')]'(
            List.idxOf_lt_length_of_mem hm1) =
            (undirPairsList k)[p]'(List.idxOf_lt_length_of_mem hm2) := by
          congr 1
        exact hg1.symm.trans (hget_eq.trans hg2)
      injection hpair_eq with hmin hmax
      have hd_val : d.val = id' * (k - 1) + rd' := by
        rw [Nat.mul_comm id' (k - 1), Nat.div_add_mod]
      have hrd'_eq : rd' = nbrRank id' jd' := (nbrRank_nbrAt id' rd').symm
      rcases lt_or_gt_of_ne (nbrAt_ne id' rd').symm with hlt | hgt
      · have hid_i : id' = i := by rw [min_eq_left hlt.le] at hmin; exact hmin
        have hjd_j : jd' = j := by rw [max_eq_right hlt.le] at hmax; exact hmax
        left; apply Fin.ext; dsimp [d₁, dirIdx]; rw [hd_val, hrd'_eq, hid_i, hjd_j]
      · have hid_j : id' = j := by rw [max_eq_left hgt.le] at hmax; exact hmax
        have hjd_i : jd' = i := by rw [min_eq_right hgt.le] at hmin; exact hmin
        right; apply Fin.ext; dsimp [d₂, dirIdx]; rw [hd_val, hrd'_eq, hid_j, hjd_i]
    let δ (b : ℕ) : ℕ := if hb : b < Le then
      if ItemDesc.edgeSync p b true ∈ rem d₁ then 1 else 0 else 0
    have hδ_le : ∀ b < Le, δ b ≤ 1 := fun b _ => by dsimp [δ]; split_ifs <;> omega
    have hslotE_rem : ∀ (d : Fin D), (d = d₁ ∨ d = d₂) →
        ((rem d).map (cSlotE k pairs)).sum =
          cSlotE k pairs (.edgeItem d.val (eOf d)) +
            ((List.range Le).map fun b =>
              (if ItemDesc.edgeSync p b true ∈ rem d then 1 else 0) * 5 ^ b).sum := by
      intro d hd_or
      have hp_of_d : (undirPairsList k).idxOf
          (min (d.val / (k - 1)) (nbrAt (d.val / (k - 1)) (d.val % (k - 1))),
           max (d.val / (k - 1)) (nbrAt (d.val / (k - 1)) (d.val % (k - 1)))) = p := by
        rcases hd_or with rfl | rfl
        · dsimp only [d₁]
          rw [dirIdx_div hi_lt hjk (Nat.ne_of_lt hij), dirIdx_mod hi_lt hjk (Nat.ne_of_lt hij),
            nbrAt_nbrRank (Nat.ne_of_lt hij), min_eq_left hij.le, max_eq_right hij.le]
        · dsimp only [d₂]
          rw [dirIdx_div hjk hi_lt (Nat.ne_of_gt hij), dirIdx_mod hjk hi_lt (Nat.ne_of_gt hij),
            nbrAt_nbrRank (Nat.ne_of_gt hij), min_eq_right hij.le, max_eq_left hij.le]
      have hperm_e := List.perm_cons_erase (heOf_mem d)
      rw [(hperm_e.map (cSlotE k pairs)).sum_eq, List.map_cons, List.sum_cons]
      congr 1
      let tail := (rem d).erase (.edgeItem d.val (eOf d))
      have htail_nd : tail.Nodup := ((hperm_e.nodup_iff.mp (hrem_props d).1)).of_cons
      have hx_slotE : ∀ x ∈ tail, cSlotE k pairs x =
          ((List.range Le).map fun b =>
            (if x = ItemDesc.edgeSync p b true then 1 else 0) * 5 ^ b).sum := by
        intro x hx
        have hx_rem : x ∈ rem d := List.mem_of_mem_erase hx
        have hx_ne : x ≠ .edgeItem d.val (eOf d) := fun h => by
          subst h; exact (List.nodup_cons.mp (hperm_e.nodup_iff.mp (hrem_props d).1)).1 hx
        rcases mem_allNonFillerDescs_iff.mp ((hrem_props d).2 x hx_rem) with
          ⟨_, _, _, _, rfl⟩ | ⟨q, hq, b, hb, pol, rfl⟩ | ⟨_, _, _, _, pol, rfl⟩
        · exact False.elim (hx_ne (heOf_uniq d _ hx_rem rfl))
        · cases pol
          · simp [cSlotE]
          · have hq_eq : q = p := by
              by_contra hqp
              have hzero : ((rem d).filter fun z => decide (cTagIdx k z = D + q)).length = 0 := by
                rw [(hrem_digits d).1 (D + q) (by dsimp [D, P, C]; omega)]
                dsimp only [cTargetTagCoeff]
                rw [hp_of_d]
                have h1 : D + q ≠ d.val := by have := d.isLt; dsimp [D] at this ⊢; omega
                simp only [h1, D, ite_false, Nat.zero_add]
                split_ifs <;> omega
              have hpos : 1 ≤ ((rem d).filter fun z => decide (cTagIdx k z = D + q)).length :=
                List.length_pos_iff.mpr (List.ne_nil_of_mem
                  (List.mem_filter.mpr ⟨hx_rem, by simp [cTagIdx, D]⟩))
              omega
            subst hq_eq
            have hcongr : ((List.range Le).map fun b' =>
                (if ItemDesc.edgeSync p b true = .edgeSync p b' true then 1 else 0) * 5 ^ b') =
                (List.range Le).map fun b' => (if b' = b then 1 else 0) * 5 ^ b' :=
              List.map_congr_left fun b' _ => by
                by_cases hbb : b' = b
                · subst hbb; simp
                · have hne' : ItemDesc.edgeSync p b true ≠ .edgeSync p b' true := by
                    intro h; injection h with _ h'; exact hbb h'.symm
                  simp [hbb, hne']
            rw [hcongr, baseR_single 5 Le b 1 hb, Nat.one_mul]; rfl
        · cases pol <;> simp [cSlotE]
      rw [hswap_indicator (cSlotE k pairs) (fun b => ItemDesc.edgeSync p b true)
        tail htail_nd hx_slotE]
      congr 1; refine List.map_congr_left fun b _ => ?_
      have hmem_iff : ItemDesc.edgeSync p b true ∈ tail ↔ ItemDesc.edgeSync p b true ∈ rem d :=
        ⟨List.mem_of_mem_erase, fun hm => (List.mem_erase_of_ne (by simp)).mpr hm⟩
      simp [hmem_iff]
    have hd₂_iff : ∀ b < Le, (if ItemDesc.edgeSync p b true ∈ rem d₂ then 1 else 0) = 1 - δ b := by
      intro b hb
      dsimp only [δ]; rw [dite_eq_left hb]
      have hall_mem : ItemDesc.edgeSync p b true ∈ cAllDescs k n pairs :=
        mem_allDescsList_iff.mpr (.inr (.inr (mem_allNonFillerDescs_iff.mpr
          (.inr (.inl ⟨p, hp_lt, b, hb, true, rfl⟩)))))
      obtain ⟨d₀, hd₀_mem⟩ := hall_sync_covered _ hall_mem rfl
      by_cases hm1 : ItemDesc.edgeSync p b true ∈ rem d₁
      · have hm2 : ItemDesc.edgeSync p b true ∉ rem d₂ := fun hm2 =>
          Finset.disjoint_left.mp (hrem_disj d₁ d₂ hd₁_ne_d₂)
            (List.mem_toFinset.mpr hm1) (List.mem_toFinset.mpr hm2)
        simp [hm1, hm2]
      · rcases hsync_p_only b hb d₀ hd₀_mem with rfl | rfl
        · exact False.elim (hm1 hd₀_mem)
        · simp [hm1, hd₀_mem]
    have he1_sum := (hrem_digits d₁).2.2.2
    rw [hslotE_rem d₁ (.inl rfl)] at he1_sum
    have he2_sum := (hrem_digits d₂).2.2.2
    rw [hslotE_rem d₂ (.inr rfl)] at he2_sum
    have hse1 : cSlotE k pairs (.edgeItem d₁.val (eOf d₁)) = enc5 Le (eOf d₁) := by
      dsimp only [cSlotE, d₁]
      rw [dirIdx_div hi_lt hjk (Nat.ne_of_lt hij), dirIdx_mod hi_lt hjk (Nat.ne_of_lt hij),
        nbrAt_nbrRank (Nat.ne_of_lt hij), ite_eq_left hij]
    have hse2 : cSlotE k pairs (.edgeItem d₂.val (eOf d₂)) = enc5Compl Le (eOf d₂) := by
      dsimp only [cSlotE, d₂]
      rw [dirIdx_div hjk hi_lt (Nat.ne_of_gt hij), dirIdx_mod hjk hi_lt (Nat.ne_of_gt hij),
        nbrAt_nbrRank (Nat.ne_of_gt hij), ite_eq_right (by omega)]
    rw [hse1, List.map_congr_left (g := fun b => δ b * 5 ^ b)
      (fun b hb => by simp [δ, List.mem_range.mp hb])] at he1_sum
    rw [hse2, List.map_congr_left (g := fun b => (1 - δ b) * 5 ^ b)
      (fun b hb => by rw [hd₂_iff b (List.mem_range.mp hb)])] at he2_sum
    exact eq_of_enc5_dual_sync
      ((heOf_lt d₁).trans (Nat.lt_size_self m))
      ((heOf_lt d₂).trans (Nat.lt_size_self m))
      hδ_le he1_sum he2_sum
  let endptOf (i r : ℕ) (hi : i < k) (hr : r < k - 1) : ℕ :=
    let j := nbrAt i r
    let d : Fin D := ⟨i * (k - 1) + r, by
      dsimp [D]
      calc i * (k - 1) + r < i * (k - 1) + (k - 1) := by omega
        _ = (i + 1) * (k - 1) := by ring
        _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hi⟩
    let uv := pairs.getD (eOf d) (0, 0)
    if i < j then uv.1 else uv.2
  have hendpt_lt : ∀ (i r : ℕ) (hi : i < k) (hr : r < k - 1), endptOf i r hi hr < n := by
    intro i r hi hr
    dsimp only [endptOf]
    let d : Fin D := ⟨i * (k - 1) + r, by
      dsimp [D]
      calc i * (k - 1) + r < i * (k - 1) + (k - 1) := by omega
        _ = (i + 1) * (k - 1) := by ring
        _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hi⟩
    have he_lt := heOf_lt d
    rw [List.getD_eq_getElem _ _ he_lt]
    obtain ⟨huv1, huv2⟩ := hpairs_valid pairs[eOf d] (List.getElem_mem he_lt)
    split_ifs <;> omega
  have hlink_sync_eq : ∀ (i r : ℕ) (hi : i < k) (hr1 : r + 1 < k - 1),
      endptOf i r hi (by omega) = endptOf i (r + 1) hi hr1 := by
    intro i r hi hr1
    let d₁ : Fin D := ⟨i * (k - 1) + r, by
      dsimp [D]
      calc i * (k - 1) + r < i * (k - 1) + (k - 1) := by omega
        _ = (i + 1) * (k - 1) := by ring
        _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hi⟩
    let d₂ : Fin D := ⟨i * (k - 1) + (r + 1), by
      dsimp [D]
      calc i * (k - 1) + (r + 1) < i * (k - 1) + (k - 1) := by omega
        _ = (i + 1) * (k - 1) := by ring
        _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hi⟩
    have hd₁_ne_d₂ : d₁ ≠ d₂ := Fin.ne_of_val_ne (by dsimp [d₁, d₂]; omega)
    let c := i * (k - 2) + r
    have hc_lt : c < C := by
      dsimp [c, C]
      calc i * (k - 2) + r < i * (k - 2) + (k - 2) := by omega
        _ = (i + 1) * (k - 2) := by ring
        _ ≤ k * (k - 2) := Nat.mul_le_mul_right _ hi
    have hc_mod : c % (k - 2) = r := by
      dsimp [c]; rw [Nat.mul_comm i (k - 2), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hsync_c_only : ∀ (b : ℕ) (hb : b < L) (d : Fin D),
        ItemDesc.linkSync c b true ∈ rem d → d = d₁ ∨ d = d₂ := by
      intro b hb d hmem
      have hpos_tag : 1 ≤ ((rem d).filter fun x => decide (cTagIdx k x = D + P + c)).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem
          (List.mem_filter.mpr ⟨hmem, by simp [cTagIdx, D, P]⟩))
      rw [(hrem_digits d).1 (D + P + c) (by dsimp [D, P, C] at hc_lt ⊢; omega)] at hpos_tag
      dsimp only [cTargetTagCoeff] at hpos_tag
      set id' := d.val / (k - 1); set rd' := d.val % (k - 1)
      have hrd'_lt : rd' < k - 1 := Nat.mod_lt d.val (by omega)
      have hp_lt' : (undirPairsList k).idxOf
          (min id' (nbrAt id' rd'), max id' (nbrAt id' rd')) < P :=
        List.idxOf_lt_length_of_mem (mem_undirPairsList_iff.mpr
          ⟨by have := nbrAt_ne id' rd'; omega,
           by have := Nat.div_lt_of_lt_mul
                (by have := d.isLt; dsimp [D] at this; rwa [Nat.mul_comm])
              have := nbrAt_lt (k := k) (i := id') hrd'_lt; omega⟩)
      have h1 : D + P + c ≠ d.val := by have := d.isLt; dsimp [D, P] at this ⊢; omega
      have h2 : D + P + c ≠
          D + (undirPairsList k).idxOf (min id' (nbrAt id' rd'), max id' (nbrAt id' rd')) := by
        dsimp [D, P] at hp_lt' ⊢; omega
      simp only [h1, h2, D, P, ite_false, Nat.zero_add] at hpos_tag
      have hd_val : d.val = id' * (k - 1) + rd' := by
        rw [Nat.mul_comm id' (k - 1), Nat.div_add_mod]
      by_cases hc_left : 0 < rd' ∧ D + P + c = D + P + (id' * (k - 2) + (rd' - 1))
      · have hce : i * (k - 2) + r = id' * (k - 2) + (rd' - 1) := by
          dsimp [c, D, P] at hc_left; omega
        have hid_eq : id' = i := by
          have hdiv := congrArg (· / (k - 2)) hce
          rw [Nat.mul_comm i (k - 2), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
            Nat.mul_comm id' (k - 2), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
            at hdiv
          simpa using hdiv.symm
        subst hid_eq
        have hrd_eq : rd' = r + 1 := by omega
        right; apply Fin.ext; dsimp [d₂]; rw [hd_val, hrd_eq]
      · rw [ite_eq_right hc_left, Nat.zero_add] at hpos_tag
        by_cases hc_right : rd' + 1 < k - 1 ∧ D + P + c = D + P + (id' * (k - 2) + rd')
        · have hce : i * (k - 2) + r = id' * (k - 2) + rd' := by dsimp [c, D, P] at hc_right; omega
          have hid_eq : id' = i := by
            have hdiv := congrArg (· / (k - 2)) hce
            rw [Nat.mul_comm i (k - 2), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
              Nat.mul_comm id' (k - 2), Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega)] at hdiv
            simpa using hdiv.symm
          subst hid_eq
          have hrd_eq : rd' = r := by omega
          left; apply Fin.ext; dsimp [d₁]; rw [hd_val, hrd_eq]
        · rw [ite_eq_right hc_right] at hpos_tag; omega
    let δ (b : ℕ) : ℕ := if hb : b < L then
      if ItemDesc.linkSync c b true ∈ rem d₁ then 1 else 0 else 0
    have hδ_le : ∀ b < L, δ b ≤ 1 := fun b _ => by dsimp [δ]; split_ifs <;> omega
    have hd₂_iff : ∀ b < L, (if ItemDesc.linkSync c b true ∈ rem d₂ then 1 else 0) = 1 - δ b := by
      intro b hb
      dsimp only [δ]; rw [dite_eq_left hb]
      have hall_mem : ItemDesc.linkSync c b true ∈ cAllDescs k n pairs :=
        mem_allDescsList_iff.mpr (.inr (.inr (mem_allNonFillerDescs_iff.mpr
          (.inr (.inr ⟨c, hc_lt, b, hb, true, rfl⟩)))))
      obtain ⟨d₀, hd₀_mem⟩ := hall_sync_covered _ hall_mem rfl
      by_cases hm1 : ItemDesc.linkSync c b true ∈ rem d₁
      · have hm2 : ItemDesc.linkSync c b true ∉ rem d₂ := fun hm2 =>
          Finset.disjoint_left.mp (hrem_disj d₁ d₂ hd₁_ne_d₂)
            (List.mem_toFinset.mpr hm1) (List.mem_toFinset.mpr hm2)
        simp [hm1, hm2]
      · rcases hsync_c_only b hb d₀ hd₀_mem with rfl | rfl
        · exact False.elim (hm1 hd₀_mem)
        · simp [hm1, hd₀_mem]
    have hd₁_div : d₁.val / (k - 1) = i := by
      dsimp [d₁]; rw [Nat.mul_comm i (k - 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hd₁_mod : d₁.val % (k - 1) = r := by
      dsimp [d₁]; rw [Nat.mul_comm i (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hd₂_div : d₂.val / (k - 1) = i := by
      dsimp [d₂]; rw [Nat.mul_comm i (k - 1), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hd₂_mod : d₂.val % (k - 1) = r + 1 := by
      dsimp [d₂]; rw [Nat.mul_comm i (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    let slotFn : ItemDesc → ℕ := if r % 2 = 0 then cSlotA k n pairs else cSlotB k n pairs
    have hslot_rem : ∀ (d : Fin D), (d = d₁ ∨ d = d₂) →
        ((rem d).map slotFn).sum =
          slotFn (.edgeItem d.val (eOf d)) +
            ((List.range L).map fun b =>
              (if ItemDesc.linkSync c b true ∈ rem d then 1 else 0) * 5 ^ b).sum := by
      intro d hd_or
      have hperm_e := List.perm_cons_erase (heOf_mem d)
      rw [(hperm_e.map slotFn).sum_eq, List.map_cons, List.sum_cons]; congr 1
      let tail := (rem d).erase (.edgeItem d.val (eOf d))
      have htail_nd : tail.Nodup := ((hperm_e.nodup_iff.mp (hrem_props d).1)).of_cons
      have hslot_link : ∀ c' b,
          slotFn (.linkSync c' b true) = if (c' % (k - 2)) % 2 = r % 2 then 5 ^ b else 0 := by
        intro c' b; dsimp only [slotFn]
        by_cases hre : r % 2 = 0
        · simp [hre, cSlotA]
        · have hro : r % 2 = 1 := by omega
          simp [hro, cSlotB]
      have hx_slot : ∀ x ∈ tail, slotFn x =
          ((List.range L).map fun b =>
            (if x = ItemDesc.linkSync c b true then 1 else 0) * 5 ^ b).sum := by
        intro x hx
        have hx_rem : x ∈ rem d := List.mem_of_mem_erase hx
        have hx_ne : x ≠ .edgeItem d.val (eOf d) := fun h => by
          subst h; exact (List.nodup_cons.mp (hperm_e.nodup_iff.mp (hrem_props d).1)).1 hx
        rcases mem_allNonFillerDescs_iff.mp ((hrem_props d).2 x hx_rem) with
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, pol, rfl⟩ | ⟨c', hc', b, hb, pol, rfl⟩
        · exact False.elim (hx_ne (heOf_uniq d _ hx_rem rfl))
        · cases pol <;> dsimp only [slotFn] <;> by_cases hre : r % 2 = 0 <;>
            simp [hre, cSlotA, cSlotB]
        · cases pol
          · dsimp only [slotFn]; by_cases hre : r % 2 = 0 <;> simp [hre, cSlotA, cSlotB]
          · rw [hslot_link]
            by_cases hc'_par : (c' % (k - 2)) % 2 = r % 2
            · have hc'_eq : c' = c := by
                by_contra hcc
                have hzero : ((rem d).filter fun z => decide (cTagIdx k z = D + P + c')).length =
                    0 := by
                  rw [(hrem_digits d).1 (D + P + c') (by dsimp [D, P, C]; omega)]
                  dsimp only [cTargetTagCoeff]
                  set p' := (undirPairsList k).idxOf
                    (min (d.val / (k - 1)) (nbrAt (d.val / (k - 1)) (d.val % (k - 1))),
                     max (d.val / (k - 1)) (nbrAt (d.val / (k - 1)) (d.val % (k - 1))))
                  have hp_lt' : p' < P :=
                    List.idxOf_lt_length_of_mem (mem_undirPairsList_iff.mpr
                      ⟨by have := nbrAt_ne (d.val / (k - 1)) (d.val % (k - 1)); omega,
                       by have := Nat.div_lt_of_lt_mul
                            (by have := d.isLt; dsimp [D] at this; rwa [Nat.mul_comm])
                          have := nbrAt_lt (k := k) (i := d.val / (k - 1))
                            (Nat.mod_lt d.val (by omega)); omega⟩)
                  have h1 : D + P + c' ≠ d.val := by have := d.isLt; dsimp [D, P] at this ⊢; omega
                  have h2 : D + P + c' ≠ D + p' := by
                    dsimp [D, P] at hp_lt' ⊢; omega
                  simp only [h1, h2, p', D, P, ite_false, Nat.zero_add]
                  rcases hd_or with rfl | rfl
                  · rw [hd₁_div, hd₁_mod]
                    have hn2 : ¬ (r + 1 < k - 1 ∧ D + P + c' = D + P + (i * (k - 2) + r)) :=
                      fun ⟨_, heq⟩ => hcc (by dsimp [c, D, P] at heq ⊢; omega)
                    rw [ite_eq_right hn2, Nat.add_zero]
                    by_cases hr0 : 0 < r
                    · have hn1 : D + P + c' ≠ D + P + (i * (k - 2) + (r - 1)) := by
                        intro heq
                        have hce : c' = i * (k - 2) + (r - 1) := by dsimp [D, P] at heq; omega
                        rw [hce, Nat.mul_comm i (k - 2), Nat.mul_add_mod,
                          Nat.mod_eq_of_lt (show r - 1 < k - 2 by omega)] at hc'_par
                        omega
                      simp only [hr0, hn1, D, P, and_false, ite_false]
                    · simp only [hr0, false_and, ite_false]
                  · rw [hd₂_div, hd₂_mod]
                    have hn1 : ¬ (0 < r + 1 ∧ D + P + c' = D + P + (i * (k - 2) + (r + 1 - 1))) :=
                      fun ⟨_, heq⟩ => hcc (by dsimp [c, D, P] at heq ⊢; omega)
                    rw [ite_eq_right hn1, Nat.zero_add]
                    by_cases hr2 : r + 1 + 1 < k - 1
                    · have hn2 : D + P + c' ≠ D + P + (i * (k - 2) + (r + 1)) := by
                        intro heq
                        have hce : c' = i * (k - 2) + (r + 1) := by dsimp [D, P] at heq; omega
                        rw [hce, Nat.mul_comm i (k - 2), Nat.mul_add_mod,
                          Nat.mod_eq_of_lt (show r + 1 < k - 2 by omega)] at hc'_par
                        omega
                      simp only [hr2, hn2, D, P, and_false, ite_false]
                    · simp only [hr2, false_and, ite_false]
                have hpos : 1 ≤
                    ((rem d).filter fun z => decide (cTagIdx k z = D + P + c')).length :=
                  List.length_pos_iff.mpr (List.ne_nil_of_mem
                    (List.mem_filter.mpr ⟨hx_rem, by simp [cTagIdx, D, P]⟩))
                omega
              subst hc'_eq
              have hcongr : ((List.range L).map fun b' =>
                  (if ItemDesc.linkSync c b true = .linkSync c b' true then 1 else 0) * 5 ^ b') =
                  (List.range L).map fun b' => (if b' = b then 1 else 0) * 5 ^ b' :=
                List.map_congr_left fun b' _ => by
                  by_cases hbb : b' = b
                  · subst hbb; simp
                  · have hne' : ItemDesc.linkSync c b true ≠ .linkSync c b' true := by
                      intro h; injection h with _ h'; exact hbb h'.symm
                    simp [hbb, hne']
              rw [hcongr, baseR_single 5 L b 1 hb, Nat.one_mul, ite_eq_left hc'_par]
            · have hne_c : c' ≠ c := fun h => by
                subst h; rw [hc_mod] at hc'_par; exact hc'_par rfl
              have hz : ((List.range L).map fun b' =>
                  (if ItemDesc.linkSync c' b true = .linkSync c b' true then 1 else 0) *
                    5 ^ b').sum = 0 :=
                List.sum_eq_zero fun v hv => by
                  obtain ⟨b', _, rfl⟩ := List.mem_map.mp hv
                  have hne' : ItemDesc.linkSync c' b true ≠ .linkSync c b' true := by
                    intro h; injection h with hc_eq _; exact hne_c hc_eq
                  simp [hne']
              rw [hz, ite_eq_right hc'_par]
      rw [hswap_indicator slotFn (fun b => ItemDesc.linkSync c b true) tail htail_nd hx_slot]
      congr 1; refine List.map_congr_left fun b _ => ?_
      have hmem_iff : ItemDesc.linkSync c b true ∈ tail ↔ ItemDesc.linkSync c b true ∈ rem d :=
        ⟨List.mem_of_mem_erase, fun hm => (List.mem_erase_of_ne (by simp)).mpr hm⟩
      simp [hmem_iff]
    have hsum1 : enc5 L (endptOf i r hi (by omega)) +
        ((List.range L).map fun b => δ b * 5 ^ b).sum = ones5 L := by
      have hraw : ((rem d₁).map slotFn).sum = ones5 L := by
        dsimp only [slotFn]; by_cases hre : r % 2 = 0
        · rw [ite_eq_left hre, (hrem_digits d₁).2.1, hd₁_mod]
          dsimp [slotATarget]; rw [ite_eq_left hre, ite_eq_left hr1]
        · have hro : r % 2 = 1 := by omega
          rw [ite_eq_right hre, (hrem_digits d₁).2.2.1, hd₁_mod]
          dsimp [slotBTarget]; rw [ite_eq_left hro, ite_eq_left hr1]
      rw [hslot_rem d₁ (.inl rfl)] at hraw
      have hs1 : slotFn (.edgeItem d₁.val (eOf d₁)) = enc5 L (endptOf i r hi (by omega)) := by
        dsimp only [slotFn]; by_cases hre : r % 2 = 0
        · rw [ite_eq_left hre]
          dsimp only [cSlotA, endptOf, slotAVal, d₁]
          rw [hd₁_div, hd₁_mod, ite_eq_left hre, ite_eq_left hr1]
        · have hro : r % 2 = 1 := by omega
          rw [ite_eq_right hre]
          dsimp only [cSlotB, endptOf, slotBVal, d₁]
          rw [hd₁_div, hd₁_mod, ite_eq_left hro, ite_eq_left hr1]
      rw [hs1, List.map_congr_left (g := fun b => δ b * 5 ^ b)
        (fun b hb => by simp [δ, List.mem_range.mp hb])] at hraw
      exact hraw
    have hsum2 : enc5Compl L (endptOf i (r + 1) hi hr1) +
        ((List.range L).map fun b => (1 - δ b) * 5 ^ b).sum = ones5 L := by
      have hraw : ((rem d₂).map slotFn).sum = ones5 L := by
        dsimp only [slotFn]; by_cases hre : r % 2 = 0
        · have hro : (r + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_left hre, (hrem_digits d₂).2.1, hd₂_mod]
          dsimp [slotATarget]; rw [ite_eq_right hro]
        · have hre' : (r + 1) % 2 ≠ 1 := by omega
          rw [ite_eq_right hre, (hrem_digits d₂).2.2.1, hd₂_mod]
          dsimp [slotBTarget]; rw [ite_eq_right hre']
      rw [hslot_rem d₂ (.inr rfl)] at hraw
      have hs2 : slotFn (.edgeItem d₂.val (eOf d₂)) = enc5Compl L (endptOf i (r + 1) hi hr1) := by
        dsimp only [slotFn]; by_cases hre : r % 2 = 0
        · have hro : (r + 1) % 2 ≠ 0 := by omega
          rw [ite_eq_left hre]
          dsimp only [cSlotA, endptOf, slotAVal, d₂]
          rw [hd₂_div, hd₂_mod, ite_eq_right hro]
        · have hre' : (r + 1) % 2 ≠ 1 := by omega
          rw [ite_eq_right hre]
          dsimp only [cSlotB, endptOf, slotBVal, d₂]
          rw [hd₂_div, hd₂_mod, ite_eq_right hre', ite_eq_left (by omega)]
      rw [hs2, List.map_congr_left (g := fun b => (1 - δ b) * 5 ^ b)
        (fun b hb => by rw [hd₂_iff b (List.mem_range.mp hb)])] at hraw
      exact hraw
    exact eq_of_enc5_dual_sync
      ((hendpt_lt i r hi (by omega)).trans (Nat.lt_size_self n))
      ((hendpt_lt i (r + 1) hi hr1).trans (Nat.lt_size_self n))
      hδ_le hsum1 hsum2
  have hendpt_const : ∀ (i r : ℕ) (hi : i < k) (hr : r < k - 1),
      endptOf i r hi hr = endptOf i 0 hi (by omega) := by
    intro i r hi
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr1
      exact (hlink_sync_eq i r hi hr1).symm.trans (ih (by omega))
  refine ⟨fun i => endptOf i.val 0 i.isLt (by omega), fun i j hij => ?_⟩
  have hij_val : i.val < j.val := hij
  let d₁ : Fin D := ⟨dirIdx k i.val j.val, dirIdx_lt i.isLt j.isLt (Nat.ne_of_lt hij_val)⟩
  let d₂ : Fin D := ⟨dirIdx k j.val i.val, dirIdx_lt j.isLt i.isLt (Nat.ne_of_gt hij_val)⟩
  have he_eq : eOf d₁ = eOf d₂ := hedge_sync_eq hij_val j.isLt
  have hf_i : endptOf i.val 0 i.isLt (by omega) = (pairs.getD (eOf d₁) (0, 0)).1 := by
    rw [← hendpt_const i.val (nbrRank i.val j.val) i.isLt
      (nbrRank_lt i.isLt j.isLt (Nat.ne_of_lt hij_val))]
    dsimp only [endptOf, d₁, dirIdx]
    rw [nbrAt_nbrRank (Nat.ne_of_lt hij_val), ite_eq_left hij_val]
  have hf_j : endptOf j.val 0 j.isLt (by omega) = (pairs.getD (eOf d₂) (0, 0)).2 := by
    rw [← hendpt_const j.val (nbrRank j.val i.val) j.isLt
      (nbrRank_lt j.isLt i.isLt (Nat.ne_of_gt hij_val))]
    dsimp only [endptOf, d₂, dirIdx]
    rw [nbrAt_nbrRank (Nat.ne_of_gt hij_val), ite_eq_right (by omega)]
  dsimp only
  rw [hf_i, hf_j, ← he_eq]
  have he_lt := heOf_lt d₁
  rw [List.getD_eq_getElem _ _ he_lt]
  exact List.getElem_mem he_lt

/-- Structural invariants and soundness of `buildCoreBP`. -/
theorem buildCoreBP_struct_and_sound {k n : ℕ} {pairs : List (ℕ × ℕ)}
    (hk3 : 3 ≤ k)
    (hm_ge : k * (k - 1) / 2 ≤ pairs.length)
    (hpairs_valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < n) :
    let inst := buildCoreBP k n pairs
    1 ≤ inst.bins ∧ 1 ≤ inst.capacity ∧ (∀ s ∈ inst.items, 1 ≤ s) ∧
      inst.items.sum = inst.bins * inst.capacity ∧
      (inst ∈ UnaryBinPacking →
        ∃ f : Fin k → ℕ, ∀ i j : Fin k, i < j → (f i, f j) ∈ pairs) := by
  obtain ⟨_, _, _, _, _, _, _, _, hpos_all, hsum_all⟩ := buildCoreBP_stage1 (n := n) hk3 hm_ge
  rw [buildCoreBP_eq_core]
  refine ⟨Nat.succ_pos _, by dsimp [cB]; omega, hpos_all, hsum_all, fun hmem => ?_⟩
  rw [← buildCoreBP_eq_core] at hmem
  obtain ⟨rem, h1, h2, h3, h4, h5⟩ := buildCoreBP_stage2 hk3 hm_ge hmem
  exact buildCoreBP_stage3 hk3 hpairs_valid rem h1 h2 h3 h4 h5

/-- Completeness of `buildCoreBP`: every sorted `k`-clique yields a valid `(D + 1)`-bin packing. -/
theorem buildCoreBP_complete {k n : ℕ} {pairs : List (ℕ × ℕ)}
    (hk3 : 3 ≤ k)
    (hm_ge : k * (k - 1) / 2 ≤ pairs.length)
    (hpairs_valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < n)
    (hclique : ∃ f : Fin k → ℕ, ∀ i j : Fin k, i < j → (f i, f j) ∈ pairs) :
    buildCoreBP k n pairs ∈ UnaryBinPacking := by
  classical
  obtain ⟨_, _, hpos_all, hsum_all, _⟩ := buildCoreBP_struct_and_sound hk3 hm_ge hpairs_valid
  dsimp only [buildCoreBP] at hpos_all hsum_all ⊢
  set m := pairs.length
  set L := n.size
  set Le := m.size
  set D := k * (k - 1)
  set P := (undirPairsList k).length
  set C := k * (k - 2)
  set Mtag := D + P + C
  set Rtag := 2 * L + Le + 4
  set BA := Rtag * 5 ^ L
  set BB := Rtag * 5 ^ L
  set BE := Rtag * 5 ^ Le
  set Mdata := BA * BB * BE
  set Mlow := Rtag ^ Mtag * Mdata
  set Nsync := P * (2 * Le) + C * (2 * L)
  set Wsync := (Nsync + 2) * Mlow
  set Wedge := (D + 2) * (Nsync + 2) * Wsync
  let nonFillerWeight : ItemDesc → ℕ
    | .edgeItem d e =>
        let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
        let uv := pairs.getD e (0, 0); let u := if i < j then uv.1 else uv.2
        let se := if i < j then enc5 Le e else enc5Compl Le e
        Wedge + Rtag ^ d * Mdata +
          packData BA BB (slotAVal L r (k - 1) u) (slotBVal L r (k - 1) u) se
    | .edgeSync p b pol =>
        Wsync + Rtag ^ (D + p) * Mdata + (if pol then packData BA BB 0 0 (5 ^ b) else 0)
    | .linkSync c b pol =>
        let r := c % (k - 2)
        let dval := if r % 2 = 0 then packData BA BB (5 ^ b) 0 0 else packData BA BB 0 (5 ^ b) 0
        Wsync + Rtag ^ (D + P + c) * Mdata + (if pol then dval else 0)
    | _ => 0
  let nonFiller := (allNonFillerDescs D m P Le C L).map nonFillerWeight
  let Sall := nonFiller.sum
  let B := 2 * Sall + 1
  let activeTargetFn (d : ℕ) : ℕ :=
    let r := d % (k - 1)
    let dataT := packData BA BB (slotATarget L r (k - 1)) (slotBTarget L r (k - 1)) (ones5 Le)
    Wedge + activeSyncCount k L Le r * Wsync + targetTagVal k L Le Rtag d * Mdata + dataT
  let activeTargets := (List.range D).map activeTargetFn
  let weight : ItemDesc → ℕ
    | .actFiller d => B - activeTargetFn d
    | .gbFiller => B - (Sall - activeTargets.sum)
    | x => nonFillerWeight x
  let allDescs := allDescsList D m P Le C L
  let allItems := allDescs.map weight
  have hm_ge3 : 3 ≤ m := by
    have : 6 ≤ k * (k - 1) := Nat.mul_le_mul hk3 (by omega : 2 ≤ k - 1); omega
  have hsum_syncCount :
      ((List.range D).map fun d => activeSyncCount k L Le (d % (k - 1))).sum = Nsync :=
    sum_activeSyncCount_eq hk3
  have htarget_le_B : ∀ d < D, activeTargetFn d ≤ B := by
    intro d hd
    have hmem : weight (.actFiller d) ∈ allItems :=
      List.mem_map_of_mem (mem_allDescsList_iff.mpr (.inl ⟨d, hd, rfl⟩))
    have h1 : 1 ≤ B - activeTargetFn d := hpos_all _ hmem
    omega
  obtain ⟨f, hf_pairs⟩ := hclique
  have hex_epair : ∀ p : Fin P,
      let ij := (undirPairsList k)[p]
      ∃ (e : ℕ) (he : e < m), pairs[e]'he =
        (f ⟨ij.1, (mem_undirPairsList_iff.mp (List.getElem_mem p.isLt)).1.trans
            (mem_undirPairsList_iff.mp (List.getElem_mem p.isLt)).2⟩,
         f ⟨ij.2, (mem_undirPairsList_iff.mp (List.getElem_mem p.isLt)).2⟩) := by
    intro p
    have hmem_ij := mem_undirPairsList_iff.mp (List.getElem_mem p.isLt)
    have hmem_pair := hf_pairs ⟨_, hmem_ij.1.trans hmem_ij.2⟩ ⟨_, hmem_ij.2⟩ hmem_ij.1
    obtain ⟨e, he_lt, he_eq⟩ := List.mem_iff_getElem.mp hmem_pair
    exact ⟨e, he_lt, he_eq⟩
  let ePair (p : ℕ) : ℕ :=
    if hp : p < P then Classical.choose (hex_epair ⟨p, hp⟩) else 0
  have hePair_lt : ∀ p < P, ePair p < m := fun p hp => by
    dsimp [ePair]; rw [dite_eq_left hp]; exact (Classical.choose_spec (hex_epair ⟨p, hp⟩)).1
  have hePair_eq : ∀ (i j : ℕ) (hij : i < j) (hjk : j < k),
      let p := (undirPairsList k).idxOf (i, j)
      pairs.getD (ePair p) (0, 0) = (f ⟨i, hij.trans hjk⟩, f ⟨j, hjk⟩) := by
    intro i j hij hjk
    dsimp only
    have hm_ij : (i, j) ∈ undirPairsList k := mem_undirPairsList_iff.mpr ⟨hij, hjk⟩
    have hp_lt : (undirPairsList k).idxOf (i, j) < P := List.idxOf_lt_length_of_mem hm_ij
    set p := (undirPairsList k).idxOf (i, j)
    have hget_ij : (undirPairsList k)[p] = (i, j) := List.getElem_idxOf hp_lt
    have he_lt := hePair_lt p hp_lt
    rw [List.getD_eq_getElem _ _ he_lt]
    have he_eq : ePair p = Classical.choose (hex_epair ⟨p, hp_lt⟩) := by
      dsimp only [ePair]; rw [dite_eq_left hp_lt]
    have hspec := (Classical.choose_spec (hex_epair ⟨p, hp_lt⟩)).2
    have hget_eq : pairs[ePair p]'he_lt =
        pairs[Classical.choose (hex_epair ⟨p, hp_lt⟩)]'(
          (Classical.choose_spec (hex_epair ⟨p, hp_lt⟩)).1) := by
      congr 1
    refine hget_eq.trans (hspec.trans ?_)
    congr 1
    · congr 1; exact Fin.ext (congrArg Prod.fst hget_ij)
    · congr 1; exact Fin.ext (congrArg Prod.snd hget_ij)
  let pOfDir (d : ℕ) : ℕ :=
    let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
    (undirPairsList k).idxOf (min i j, max i j)
  let fVal (i : ℕ) : ℕ := if hi : i < k then f ⟨i, hi⟩ else 0
  let actBin (d : ℕ) : List ItemDesc :=
    let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
    let p := pOfDir d
    let e := ePair p
    let esync := (List.range Le).map fun b =>
      ItemDesc.edgeSync p b (if i < j then !e.testBit b else e.testBit b)
    let lsync_prev := if 0 < r then
      (List.range L).map fun b =>
        ItemDesc.linkSync (i * (k - 2) + (r - 1)) b ((fVal i).testBit b)
      else []
    let lsync_next := if r + 1 < k - 1 then
      (List.range L).map fun b =>
        ItemDesc.linkSync (i * (k - 2) + r) b (!(fVal i).testBit b)
      else []
    [.actFiller d, .edgeItem d e] ++ esync ++ lsync_prev ++ lsync_next
  let gbBin : List ItemDesc :=
    ItemDesc.gbFiller ::
      ((List.range D).flatMap fun d =>
        ((List.range m).filter fun e => decide (e ≠ ePair (pOfDir d))).map fun e =>
          ItemDesc.edgeItem d e)
  let dbins : List (List ItemDesc) := ((List.range D).map actBin) ++ [gbBin]
  have hpOfDir_lt : ∀ d < D, pOfDir d < P := by
    intro d hd
    dsimp only [pOfDir]
    set i := d / (k - 1); set r := d % (k - 1); set j := nbrAt i r
    have hi_lt : i < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj_lt : j < k := nbrAt_lt (Nat.mod_lt d (by omega))
    exact List.idxOf_lt_length_of_mem
      (mem_undirPairsList_iff.mpr ⟨by have := nbrAt_ne i r; omega, by omega⟩)
  have hallDescs_len : allDescs.length = D + 1 + D * m + Nsync := by
    have h1 : ((List.range D).flatMap fun d =>
        (List.range m).map fun e => ItemDesc.edgeItem d e).length = D * m := by
      have haux : ∀ (l : List ℕ),
          (l.flatMap fun d => (List.range m).map fun e => ItemDesc.edgeItem d e).length =
            l.length * m := by
        intro l; induction l with
        | nil => simp
        | cons _ tl ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
      simpa only [List.length_range] using haux (List.range D)
    have h2 : ∀ a b (mk : ℕ → ℕ → Bool → ItemDesc),
        ((List.range a).flatMap fun x =>
          (List.range b).flatMap fun y => [mk x y true, mk x y false]).length = a * (2 * b) := by
      intro a b mk
      have hin : ∀ x, ((List.range b).flatMap fun y => [mk x y true, mk x y false]).length =
          2 * b := by
        intro x; have haux : ∀ (l : List ℕ),
            (l.flatMap fun y => [mk x y true, mk x y false]).length = 2 * l.length := by
          intro l; induction l with
          | nil => simp
          | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
        simpa using haux (List.range b)
      have hout : ∀ (l : List ℕ),
          (l.flatMap fun x => (List.range b).flatMap fun y =>
            [mk x y true, mk x y false]).length = l.length * (2 * b) := by
        intro l; induction l with
        | nil => simp
        | cons x tl ih => simp [List.flatMap_cons, hin x, ih, Nat.succ_mul]; omega
      simpa using hout (List.range a)
    dsimp only [allDescs, allDescsList, allNonFillerDescs, Nsync]
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
    rw [h1, h2 P Le ItemDesc.edgeSync, h2 C L ItemDesc.linkSync]; omega
  have hdbins_flat_len : dbins.flatten.length = D + 1 + D * m + Nsync := by
    dsimp only [dbins]
    rw [List.flatten_append, List.flatten_singleton, List.length_append]
    have hact_len : ∀ d, (actBin d).length = 2 + activeSyncCount k L Le (d % (k - 1)) := by
      intro d; dsimp only [actBin, activeSyncCount]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range]
      split_ifs <;> simp <;> omega
    have hact_flat_len : (((List.range D).map actBin).flatten).length = 2 * D + Nsync := by
      rw [List.length_flatten, List.map_map]
      have heq : List.map (List.length ∘ actBin) (List.range D) =
          (List.range D).map fun d => 2 + activeSyncCount k L Le (d % (k - 1)) :=
        List.map_congr_left fun d _ => hact_len d
      rw [heq]
      have hadd_sum : ∀ (l : List ℕ),
          (l.map fun d => 2 + activeSyncCount k L Le (d % (k - 1))).sum =
            2 * l.length + (l.map fun d => activeSyncCount k L Le (d % (k - 1))).sum := by
        intro l; induction l with
        | nil => simp
        | cons _ tl ih => simp [ih, Nat.mul_succ]; omega
      rw [hadd_sum, List.length_range, hsum_syncCount]
    have hgb_len : gbBin.length = 1 + D * (m - 1) := by
      dsimp only [gbBin]
      rw [List.length_cons, Nat.add_comm 1]
      congr 1
      have hin : ∀ d < D, (((List.range m).filter fun e => decide (e ≠ ePair (pOfDir d))).map
          fun e => ItemDesc.edgeItem d e).length = m - 1 := by
        intro d hd
        rw [List.length_map]
        have he_lt := hePair_lt (pOfDir d) (hpOfDir_lt d hd)
        have hfilt_perm : ((List.range m).filter fun e => decide (e ≠ ePair (pOfDir d))) ~
            (List.range m).erase (ePair (pOfDir d)) :=
          (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _)
            ((List.nodup_range).erase _)).mpr fun e => by
            rw [List.mem_filter, decide_eq_true_eq, (List.nodup_range).mem_erase_iff]; tauto
        rw [hfilt_perm.length_eq, List.length_erase_of_mem (List.mem_range.mpr he_lt),
          List.length_range]
      have hout : ∀ (l : List ℕ), (∀ d ∈ l, d < D) →
          (l.flatMap fun d =>
            ((List.range m).filter fun e => decide (e ≠ ePair (pOfDir d))).map
              fun e => ItemDesc.edgeItem d e).length = l.length * (m - 1) := by
        intro l hl; induction l with
        | nil => simp
        | cons d ds ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          rw [hin d (hl d List.mem_cons_self), ih fun x hx => hl x (List.mem_cons_of_mem _ hx)]
          omega
      simpa only [List.length_range] using hout (List.range D) fun d hd => List.mem_range.mp hd
    rw [hact_flat_len, hgb_len]
    have : D + D * (m - 1) = D * m := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have : D ≤ D * m := Nat.le_mul_of_pos_right D (by omega)
      omega
    omega
  have hallDescs_sub_flat : ∀ x ∈ allDescs, x ∈ dbins.flatten := by
    intro x hx
    dsimp only [dbins]
    rw [List.flatten_append, List.flatten_singleton, List.mem_append]
    rcases mem_allDescsList_iff.mp hx with ⟨d, hd, rfl⟩ | rfl | hnf
    · left; exact List.mem_flatten.mpr ⟨actBin d,
        List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩, by dsimp [actBin]; simp⟩
    · right; exact List.mem_cons_self
    · rcases mem_allNonFillerDescs_iff.mp hnf with ⟨d, hd, e, he, rfl⟩ |
        ⟨p, hp, b, hb, pol, rfl⟩ | ⟨c, hc, b, hb, pol, rfl⟩
      · by_cases hee : e = ePair (pOfDir d)
        · subst hee; left
          exact List.mem_flatten.mpr ⟨actBin d,
            List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩, by dsimp [actBin]; simp⟩
        · right; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨d, List.mem_range.mpr hd, List.mem_map.mpr
              ⟨e, List.mem_filter.mpr ⟨List.mem_range.mpr he, decide_eq_true hee⟩, rfl⟩⟩)
      · left
        set ij := (undirPairsList k)[p]
        have hij_mem := mem_undirPairsList_iff.mp (List.getElem_mem hp)
        have hij_lt : ij.1 < ij.2 := hij_mem.1
        have hjk_lt : ij.2 < k := hij_mem.2
        have hik_lt : ij.1 < k := hij_lt.trans hjk_lt
        have hp_idx : (undirPairsList k).idxOf (ij.1, ij.2) = p :=
          (nodup_undirPairsList k).idxOf_getElem p hp
        by_cases hpol : pol = !(ePair p).testBit b
        · subst hpol
          let d := dirIdx k ij.1 ij.2
          have hd_lt : d < D := dirIdx_lt hik_lt hjk_lt (Nat.ne_of_lt hij_lt)
          refine List.mem_flatten.mpr ⟨actBin d,
            List.mem_map.mpr ⟨d, List.mem_range.mpr hd_lt, rfl⟩, ?_⟩
          dsimp only [actBin, pOfDir, d]
          rw [dirIdx_div hik_lt hjk_lt (Nat.ne_of_lt hij_lt),
            dirIdx_mod hik_lt hjk_lt (Nat.ne_of_lt hij_lt),
            nbrAt_nbrRank (Nat.ne_of_lt hij_lt), min_eq_left hij_lt.le, max_eq_right hij_lt.le,
            hp_idx]
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          refine List.mem_map.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
          rw [ite_eq_left hij_lt]
        · have hpol' : pol = (ePair p).testBit b := by
            cases pol <;> cases htb : (ePair p).testBit b <;> simp [htb] at hpol ⊢
          subst hpol'
          let d := dirIdx k ij.2 ij.1
          have hd_lt : d < D := dirIdx_lt hjk_lt hik_lt (Nat.ne_of_gt hij_lt)
          refine List.mem_flatten.mpr ⟨actBin d,
            List.mem_map.mpr ⟨d, List.mem_range.mpr hd_lt, rfl⟩, ?_⟩
          dsimp only [actBin, pOfDir, d]
          rw [dirIdx_div hjk_lt hik_lt (Nat.ne_of_gt hij_lt),
            dirIdx_mod hjk_lt hik_lt (Nat.ne_of_gt hij_lt),
            nbrAt_nbrRank (Nat.ne_of_gt hij_lt), min_eq_right hij_lt.le, max_eq_left hij_lt.le,
            hp_idx]
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          refine List.mem_map.mpr ⟨b, List.mem_range.mpr hb, ?_⟩
          rw [ite_eq_right (by omega)]
      · left
        let i := c / (k - 2)
        let r := c % (k - 2)
        have hi_lt : i < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hr_lt : r < k - 2 := Nat.mod_lt c (by omega)
        have hc_eq : i * (k - 2) + r = c := by rw [Nat.mul_comm i (k - 2), Nat.div_add_mod]
        by_cases hpol : pol = !(fVal i).testBit b
        · subst hpol
          let d := i * (k - 1) + r
          have hd_lt : d < D := by
            dsimp [d, D]
            calc i * (k - 1) + r < i * (k - 1) + (k - 1) := by omega
              _ = (i + 1) * (k - 1) := by ring
              _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hi_lt
          refine List.mem_flatten.mpr ⟨actBin d,
            List.mem_map.mpr ⟨d, List.mem_range.mpr hd_lt, rfl⟩, ?_⟩
          dsimp only [actBin, d]
          have hdiv : (i * (k - 1) + r) / (k - 1) = i := by
            rw [Nat.mul_comm i (k - 1), Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (i * (k - 1) + r) % (k - 1) = r := by
            rw [Nat.mul_comm i (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hdiv, hmod, ite_eq_left (show r + 1 < k - 1 by omega), hc_eq]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)
        · have hpol' : pol = (fVal i).testBit b := by
            cases pol <;> cases htb : (fVal i).testBit b <;> simp [htb] at hpol ⊢
          subst hpol'
          let d := i * (k - 1) + (r + 1)
          have hd_lt : d < D := by
            dsimp [d, D]
            calc i * (k - 1) + (r + 1) < i * (k - 1) + (k - 1) := by omega
              _ = (i + 1) * (k - 1) := by ring
              _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hi_lt
          refine List.mem_flatten.mpr ⟨actBin d,
            List.mem_map.mpr ⟨d, List.mem_range.mpr hd_lt, rfl⟩, ?_⟩
          dsimp only [actBin, d]
          have hdiv : (i * (k - 1) + (r + 1)) / (k - 1) = i := by
            rw [Nat.mul_comm i (k - 1), Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (i * (k - 1) + (r + 1)) % (k - 1) = r + 1 := by
            rw [Nat.mul_comm i (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hdiv, hmod, ite_eq_left (Nat.succ_pos r), Nat.add_sub_cancel, hc_eq]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩))
  have hdbins_perm : dbins.flatten ~ allDescs := by
    have hall_nd := nodup_allDescsList D m P Le C L
    have hsub_fin : allDescs.toFinset ⊆ dbins.flatten.toFinset := fun x hx =>
      List.mem_toFinset.mpr (hallDescs_sub_flat x (List.mem_toFinset.mp hx))
    have hcard_ge : allDescs.length ≤ dbins.flatten.toFinset.card := by
      rw [← List.toFinset_card_of_nodup hall_nd]
      exact Finset.card_le_card hsub_fin
    have hcard_le : dbins.flatten.toFinset.card ≤ dbins.flatten.length :=
      List.toFinset_card_le _
    have hlen_eq : dbins.flatten.length = allDescs.length :=
      hdbins_flat_len.trans hallDescs_len.symm
    have hcard_eq_len : dbins.flatten.toFinset.card = dbins.flatten.length := by omega
    have hflat_nd : dbins.flatten.Nodup := by
      have hdedup : dbins.flatten.dedup.length = dbins.flatten.length := by
        rw [← List.card_toFinset, hcard_eq_len]
      have heq_list := List.Sublist.eq_of_length (List.dedup_sublist dbins.flatten) hdedup
      rw [← heq_list]
      exact List.nodup_dedup _
    have hfin_eq : dbins.flatten.toFinset = allDescs.toFinset :=
      (Finset.eq_of_subset_of_card_le hsub_fin (by
        rw [List.toFinset_card_of_nodup hall_nd, hcard_eq_len, hlen_eq])).symm
    exact (List.perm_ext_iff_of_nodup hflat_nd hall_nd).mpr fun x => by
      rw [← List.mem_toFinset, ← List.mem_toFinset, hfin_eq]
  have hactBin_sum : ∀ d < D, ((actBin d).map weight).sum = B := by
    intro d hd
    set i := d / (k - 1); set r := d % (k - 1); set j := nbrAt i r
    set p := pOfDir d; set e := ePair p
    have hi_lt : i < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr_lt : r < k - 1 := Nat.mod_lt d (by omega)
    have hj_lt : j < k := nbrAt_lt hr_lt
    have hij_ne : i ≠ j := (nbrAt_ne i r).symm
    have hendpt_eq : (if i < j then (pairs.getD e (0, 0)).1 else (pairs.getD e (0, 0)).2) =
        fVal i := by
      dsimp only [e, p, pOfDir, fVal]; rw [dite_eq_left hi_lt]
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      · rw [ite_eq_left hlt, min_eq_left hlt.le, max_eq_right hlt.le, hePair_eq i j hlt hj_lt]
      · rw [ite_eq_right (by omega), min_eq_right hgt.le, max_eq_left hgt.le,
          hePair_eq j i hgt hi_lt]
    let nfList := [.edgeItem d e] ++
      ((List.range Le).map fun b =>
        ItemDesc.edgeSync p b (if i < j then !e.testBit b else e.testBit b)) ++
      (if 0 < r then
        (List.range L).map fun b =>
          ItemDesc.linkSync (i * (k - 2) + (r - 1)) b ((fVal i).testBit b)
        else []) ++
      (if r + 1 < k - 1 then
        (List.range L).map fun b =>
          ItemDesc.linkSync (i * (k - 2) + r) b (!(fVal i).testBit b)
        else [])
    have hmap_nf : nfList.map weight = nfList.map nonFillerWeight := by
      refine List.map_congr_left fun x hx => ?_
      simp only [nfList, List.mem_append, List.mem_singleton, List.mem_map] at hx
      rcases hx with ((rfl | ⟨_, _, rfl⟩) | hx1) | hx2
      · rfl
      · rfl
      · by_cases hr0 : 0 < r
        · rw [ite_eq_left hr0, List.mem_map] at hx1; obtain ⟨_, _, rfl⟩ := hx1; rfl
        · rw [ite_eq_right hr0] at hx1; simp at hx1
      · by_cases hr1 : r + 1 < k - 1
        · rw [ite_eq_left hr1, List.mem_map] at hx2; obtain ⟨_, _, rfl⟩ := hx2; rfl
        · rw [ite_eq_right hr1] at hx2; simp at hx2
    have hact_eq_cons : actBin d = .actFiller d :: nfList := by
      dsimp only [actBin, nfList, i, r, j, p, e]; simp [List.cons_append]
    rw [hact_eq_cons, List.map_cons, List.sum_cons, hmap_nf]
    have hw_fil : weight (.actFiller d) = B - activeTargetFn d := rfl
    rw [hw_fil]
    have ht_le : activeTargetFn d ≤ B := htarget_le_B d hd
    suffices hnf_sum : (nfList.map nonFillerWeight).sum = activeTargetFn d by omega
    have hesync_sum : (((List.range Le).map fun b =>
        ItemDesc.edgeSync p b (if i < j then !e.testBit b else e.testBit b)).map
          nonFillerWeight).sum =
        Le * Wsync + Le * Rtag ^ (D + p) * Mdata +
          packData BA BB 0 0 (if i < j then enc5Compl Le e else enc5 Le e) := by
      rw [List.map_map]
      have haux : ∀ (w : ℕ), (((List.range w).map
          (nonFillerWeight ∘ fun b =>
            ItemDesc.edgeSync p b (if i < j then !e.testBit b else e.testBit b)))).sum =
          w * Wsync + w * Rtag ^ (D + p) * Mdata +
            packData BA BB 0 0 (if i < j then enc5Compl w e else enc5 w e) := by
        intro w; induction w with
        | zero => simp [enc5, enc5Compl, packData]
        | succ w ih =>
          simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, Function.comp_apply, nonFillerWeight, Nat.succ_mul]
          rw [ih]
          by_cases hij : i < j
          · simp only [hij, ite_true, enc5Compl, List.range_succ, List.map_append,
              List.sum_append, List.map_singleton, List.sum_singleton]
            cases e.testBit w <;> simp [packData] <;> ring
          · simp only [hij, ite_false, enc5, List.range_succ, List.map_append,
              List.sum_append, List.map_singleton, List.sum_singleton]
            cases e.testBit w <;> simp [packData] <;> ring
      exact haux Le
    have hprev_sum : ((if 0 < r then
        (List.range L).map fun b =>
          ItemDesc.linkSync (i * (k - 2) + (r - 1)) b ((fVal i).testBit b)
        else []).map nonFillerWeight).sum =
        (if 0 < r then L * Wsync + L * Rtag ^ (D + P + (i * (k - 2) + (r - 1))) * Mdata +
          (if (r - 1) % 2 = 0 then packData BA BB (enc5 L (fVal i)) 0 0
           else packData BA BB 0 (enc5 L (fVal i)) 0) else 0) := by
      by_cases hr0 : 0 < r
      · simp only [hr0, ite_true, List.map_map]
        have hc_mod : (i * (k - 2) + (r - 1)) % (k - 2) = r - 1 := by
          rw [Nat.mul_comm i (k - 2), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have haux : ∀ (w : ℕ), (((List.range w).map
            (nonFillerWeight ∘ fun b =>
              ItemDesc.linkSync (i * (k - 2) + (r - 1)) b ((fVal i).testBit b)))).sum =
            w * Wsync + w * Rtag ^ (D + P + (i * (k - 2) + (r - 1))) * Mdata +
              (if (r - 1) % 2 = 0 then packData BA BB (enc5 w (fVal i)) 0 0
               else packData BA BB 0 (enc5 w (fVal i)) 0) := by
          intro w; induction w with
          | zero => split_ifs <;> simp [enc5, packData]
          | succ w ih =>
            simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, Function.comp_apply, nonFillerWeight, hc_mod, Nat.succ_mul]
            rw [ih]
            simp only [enc5, List.range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            by_cases hr_p : (r - 1) % 2 = 0 <;> simp only [hr_p, ite_true, ite_false] <;>
              cases (fVal i).testBit w <;> simp [packData] <;> ring
        exact haux L
      · simp [hr0]
    have hnext_sum : ((if r + 1 < k - 1 then
        (List.range L).map fun b =>
          ItemDesc.linkSync (i * (k - 2) + r) b (!(fVal i).testBit b)
        else []).map nonFillerWeight).sum =
        (if r + 1 < k - 1 then L * Wsync + L * Rtag ^ (D + P + (i * (k - 2) + r)) * Mdata +
          (if r % 2 = 0 then packData BA BB (enc5Compl L (fVal i)) 0 0
           else packData BA BB 0 (enc5Compl L (fVal i)) 0) else 0) := by
      by_cases hr1 : r + 1 < k - 1
      · simp only [hr1, ite_true, List.map_map]
        have hc_mod : (i * (k - 2) + r) % (k - 2) = r := by
          rw [Nat.mul_comm i (k - 2), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have haux : ∀ (w : ℕ), (((List.range w).map
            (nonFillerWeight ∘ fun b =>
              ItemDesc.linkSync (i * (k - 2) + r) b (!(fVal i).testBit b)))).sum =
            w * Wsync + w * Rtag ^ (D + P + (i * (k - 2) + r)) * Mdata +
              (if r % 2 = 0 then packData BA BB (enc5Compl w (fVal i)) 0 0
               else packData BA BB 0 (enc5Compl w (fVal i)) 0) := by
          intro w; induction w with
          | zero => split_ifs <;> simp [enc5Compl, packData]
          | succ w ih =>
            simp only [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton, Function.comp_apply, nonFillerWeight, hc_mod, Nat.succ_mul]
            rw [ih]
            simp only [enc5Compl, List.range_succ, List.map_append, List.sum_append,
              List.map_singleton, List.sum_singleton]
            by_cases hr_p : r % 2 = 0 <;> simp only [hr_p, ite_true, ite_false] <;>
              cases (fVal i).testBit w <;> simp [packData] <;> ring
        exact haux L
      · simp [hr1]
    dsimp only [nfList]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    rw [hesync_sum, hprev_sum, hnext_sum]
    dsimp only [nonFillerWeight]
    rw [hendpt_eq]
    dsimp only [activeTargetFn, activeSyncCount, targetTagVal]
    have hse_eq : (if i < j then enc5 Le e else enc5Compl Le e) +
        (if i < j then enc5Compl Le e else enc5 Le e) = ones5 Le := by
      split_ifs
      · exact enc5_add_enc5Compl Le e
      · rw [Nat.add_comm]; exact enc5_add_enc5Compl Le e
    have hsab_eq :
        packData BA BB (slotAVal L r (k - 1) (fVal i)) (slotBVal L r (k - 1) (fVal i))
          (if i < j then enc5 Le e else enc5Compl Le e) +
        packData BA BB 0 0 (if i < j then enc5Compl Le e else enc5 Le e) +
        (if 0 < r then
          (if (r - 1) % 2 = 0 then packData BA BB (enc5 L (fVal i)) 0 0
           else packData BA BB 0 (enc5 L (fVal i)) 0) else 0) +
        (if r + 1 < k - 1 then
          (if r % 2 = 0 then packData BA BB (enc5Compl L (fVal i)) 0 0
           else packData BA BB 0 (enc5Compl L (fVal i)) 0) else 0) =
        packData BA BB (slotATarget L r (k - 1)) (slotBTarget L r (k - 1)) (ones5 Le) := by
      have hadd_pd : ∀ a₁ b₁ e₁ a₂ b₂ e₂,
          packData BA BB a₁ b₁ e₁ + packData BA BB a₂ b₂ e₂ =
            packData BA BB (a₁ + a₂) (b₁ + b₂) (e₁ + e₂) := by
        intros; unfold packData; ring
      rw [hadd_pd, Nat.add_zero, Nat.add_zero, hse_eq]
      unfold slotAVal slotBVal slotATarget slotBTarget
      have henc := enc5_add_enc5Compl L (fVal i)
      by_cases hr_even : r % 2 = 0
      · have hr1_not_even : 0 < r → (r - 1) % 2 ≠ 0 := by omega
        by_cases hr0 : 0 < r <;> by_cases hr1 : r + 1 < k - 1 <;>
          simp [hr_even, hr0, hr1, hr1_not_even, packData, ← henc] <;> ring
      · have hr_odd : r % 2 = 1 := by omega
        have hr0 : 0 < r := by omega
        have hr1_even : (r - 1) % 2 = 0 := by omega
        by_cases hr1 : r + 1 < k - 1 <;>
          simp [hr_odd, hr0, hr1, hr1_even, packData, ← henc] <;> ring
    have hlin : ∀ (we ws1 ws2 ws3 tg1 tg2 tg3 tg4 pd1 pd2 pd3 pd4 pdT : ℕ),
        pd1 + pd2 + pd3 + pd4 = pdT →
        (we + tg1 * Mdata + pd1) + (ws1 * Wsync + tg2 * Mdata + pd2) +
          (ws2 * Wsync + tg3 * Mdata + pd3) + (ws3 * Wsync + tg4 * Mdata + pd4) =
        we + (ws1 + ws2 + ws3) * Wsync + (tg1 + tg2 + tg3 + tg4) * Mdata + pdT := by
      intro we ws1 ws2 ws3 tg1 tg2 tg3 tg4 pd1 pd2 pd3 pd4 pdT hpd
      rw [← hpd]; ring
    have hprev_split :
        (if 0 < r then L * Wsync + L * Rtag ^ (D + P + (i * (k - 2) + (r - 1))) * Mdata +
          (if (r - 1) % 2 = 0 then packData BA BB (enc5 L (fVal i)) 0 0
           else packData BA BB 0 (enc5 L (fVal i)) 0) else 0) =
        (if 0 < r then L else 0) * Wsync +
          (if 0 < r then L * Rtag ^ (D + P + (i * (k - 2) + (r - 1))) else 0) * Mdata +
          (if 0 < r then
            (if (r - 1) % 2 = 0 then packData BA BB (enc5 L (fVal i)) 0 0
             else packData BA BB 0 (enc5 L (fVal i)) 0) else 0) := by
      split_ifs <;> simp
    have hnext_split :
        (if r + 1 < k - 1 then L * Wsync + L * Rtag ^ (D + P + (i * (k - 2) + r)) * Mdata +
          (if r % 2 = 0 then packData BA BB (enc5Compl L (fVal i)) 0 0
           else packData BA BB 0 (enc5Compl L (fVal i)) 0) else 0) =
        (if r + 1 < k - 1 then L else 0) * Wsync +
          (if r + 1 < k - 1 then L * Rtag ^ (D + P + (i * (k - 2) + r)) else 0) * Mdata +
          (if r + 1 < k - 1 then
            (if r % 2 = 0 then packData BA BB (enc5Compl L (fVal i)) 0 0
             else packData BA BB 0 (enc5Compl L (fVal i)) 0) else 0) := by
      split_ifs <;> simp
    rw [hprev_split, hnext_split]
    exact hlin _ _ _ _ _ _ _ _ _ _ _ _ _ hsab_eq
  let bins : List (List ℕ) := dbins.map (List.map weight)
  have hbins_flat_perm : bins.flatten ~ allItems := by
    have hflat : bins.flatten = dbins.flatten.map weight := by
      dsimp [bins]; rw [← List.map_flatten]
    rw [hflat]; exact hdbins_perm.map weight
  have hact_bins_sum : (((List.range D).map actBin).map (fun b => (b.map weight).sum)).sum =
      D * B := by
    rw [List.map_map]
    have heq : List.map ((fun b => (b.map weight).sum) ∘ actBin) (List.range D) =
        (List.range D).map fun _ => B :=
      List.map_congr_left fun d hd => hactBin_sum d (List.mem_range.mp hd)
    rw [heq]
    clear * -
    induction D with
    | zero => simp
    | succ d _ => simp [List.range_succ, Nat.succ_mul]
  have hgb_sum : (gbBin.map weight).sum = B := by
    have htot := hbins_flat_perm.sum_eq
    have hsum_all' : allItems.sum = (D + 1) * B := hsum_all
    rw [List.sum_flatten, hsum_all'] at htot
    dsimp only [bins, dbins] at htot
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at htot
    rw [List.map_map] at htot
    change (((List.range D).map actBin).map (fun b => (b.map weight).sum)).sum +
        (gbBin.map weight).sum = (D + 1) * B at htot
    rw [hact_bins_sum, Nat.succ_mul] at htot; omega
  rw [mem_UnaryBinPacking_iff]
  refine ⟨bins, by simp [bins, dbins], ⟨hbins_flat_perm, ?_⟩⟩
  intro b hb
  dsimp only [bins, dbins] at hb
  simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_map,
    List.mem_range, List.mem_singleton] at hb
  rcases hb with ⟨_, ⟨d, hd, rfl⟩, rfl⟩ | rfl
  · exact (hactBin_sum d hd).le
  · exact hgb_sum.le

/-- Combined structural invariants and iff correctness of `buildCoreBP`. -/
theorem buildCoreBP_props {k n : ℕ} {pairs : List (ℕ × ℕ)}
    (hk3 : 3 ≤ k)
    (hm_ge : k * (k - 1) / 2 ≤ pairs.length)
    (hpairs_valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < n) :
    let inst := buildCoreBP k n pairs
    1 ≤ inst.bins ∧ 1 ≤ inst.capacity ∧ (∀ s ∈ inst.items, 1 ≤ s) ∧
      inst.items.sum = inst.bins * inst.capacity ∧
      (inst ∈ UnaryBinPacking ↔
        ∃ f : Fin k → ℕ, ∀ i j : Fin k, i < j → (f i, f j) ∈ pairs) := by
  obtain ⟨h1, h2, h3, h4, hsound⟩ := buildCoreBP_struct_and_sound hk3 hm_ge hpairs_valid
  exact ⟨h1, h2, h3, h4, ⟨hsound, buildCoreBP_complete hk3 hm_ge hpairs_valid⟩⟩

/-- Structural invariants of `cliqueToExactBP x` (hold unconditionally for every `x`). -/
theorem cliqueToExactBP_struct (x : CliqueInstance) :
    1 ≤ (cliqueToExactBP x).bins ∧ 1 ≤ (cliqueToExactBP x).capacity ∧
      (∀ s ∈ (cliqueToExactBP x).items, 1 ≤ s) ∧
      (cliqueToExactBP x).items.sum =
        (cliqueToExactBP x).bins * (cliqueToExactBP x).capacity := by
  have hyes_mem := mem_ExactUnaryBinPacking_iff.mp yesBP_mem
  have hyes_struct : 1 ≤ yesBP.bins ∧ 1 ≤ yesBP.capacity ∧ (∀ s ∈ yesBP.items, 1 ≤ s) ∧
      yesBP.items.sum = yesBP.bins * yesBP.capacity :=
    ⟨hyes_mem.2.1, hyes_mem.2.2.1, hyes_mem.2.2.2.1, hyes_mem.2.2.2.2⟩
  have hno_struct : 1 ≤ noBP.bins ∧ 1 ≤ noBP.capacity ∧ (∀ s ∈ noBP.items, 1 ≤ s) ∧
      noBP.items.sum = noBP.bins * noBP.capacity := by
    refine ⟨by decide, by decide, ?_, by decide⟩
    intro s hs
    simp only [noBP, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  unfold cliqueToExactBP
  by_cases h0 : x.m = 0
  · simp only [h0, ↓reduceIte]; exact hyes_struct
  · simp only [h0, ↓reduceIte]
    by_cases h1 : x.m = 1
    · simp only [h1, ↓reduceIte]
      by_cases hn1 : 1 ≤ x.graph.distinctVertices.length
      · simp only [hn1, ↓reduceIte]; exact hyes_struct
      · simp only [hn1, ↓reduceIte]; exact hno_struct
    · simp only [h1, ↓reduceIte]
      by_cases h2 : x.m = 2
      · simp only [h2, ↓reduceIte]
        by_cases hp1 : 1 ≤ (canonicalEdgePairs x.graph).length
        · simp only [hp1, ↓reduceIte]; exact hyes_struct
        · simp only [hp1, ↓reduceIte]; exact hno_struct
      · simp only [h2, ↓reduceIte]
        by_cases hbad : (decide (x.graph.distinctVertices.length < x.m) ||
            decide ((canonicalEdgePairs x.graph).length < x.m * (x.m - 1) / 2)) = true
        · simp only [hbad, ↓reduceIte]; exact hno_struct
        · simp only [hbad]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
          have hp := buildCoreBP_props (by omega) hbad.2 fun p hp =>
            ⟨(mem_canonicalEdgePairs_iff.mp hp).1, (mem_canonicalEdgePairs_iff.mp hp).2.1⟩
          exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩

/-- Full correctness of `cliqueToExactBP` for both `UnaryBinPacking` and `ExactUnaryBinPacking`. -/
theorem cliqueToExactBP_mem_iff (x : CliqueInstance) :
    cliqueToExactBP x ∈ UnaryBinPacking ↔ x ∈ Clique := by
  classical
  unfold cliqueToExactBP
  set V := x.graph.distinctVertices
  set n := V.length
  set pairs := canonicalEdgePairs x.graph
  set m := pairs.length
  have hclique_iff_sorted :
      x ∈ Clique ↔ ∃ f : Fin x.m → ℕ, (∀ i : Fin x.m, f i < n) ∧
        ∀ i j : Fin x.m, i < j → (f i, f j) ∈ pairs := by
    rw [mem_Clique_iff]
    constructor
    · rintro ⟨S, hSV, hclq, hcard⟩
      let idxEmb : {v // v ∈ S} ↪ Fin n :=
        ⟨fun v => ⟨V.idxOf v.val, List.idxOf_lt_length_of_mem
          (Graph.mem_distinctVertices.mpr (hSV v.val v.prop))⟩,
         fun v₁ v₂ h => by
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem
            (Graph.mem_distinctVertices.mpr (hSV v₁.val v₁.prop)))
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem
            (Graph.mem_distinctVertices.mpr (hSV v₂.val v₂.prop)))
          injection h with hval
          have hget : V[V.idxOf v₁.val]'(List.idxOf_lt_length_of_mem
              (Graph.mem_distinctVertices.mpr (hSV v₁.val v₁.prop))) =
              V[V.idxOf v₂.val]'(List.idxOf_lt_length_of_mem
              (Graph.mem_distinctVertices.mpr (hSV v₂.val v₂.prop))) := by
            congr 1
          exact Subtype.ext (h1.symm.trans (hget.trans h2))⟩
      let S_idx : Finset (Fin n) := S.attach.map idxEmb
      have hS_idx_card : S_idx.card = x.m := by rw [Finset.card_map, Finset.card_attach, hcard]
      let ord := S_idx.orderEmbOfFin hS_idx_card
      refine ⟨fun i => (ord i).val, fun i => (ord i).isLt, fun i j hij => ?_⟩
      have hlt : (ord i).val < (ord j).val := ord.strictMono hij
      have hmem_i : ord i ∈ S_idx := S_idx.orderEmbOfFin_mem hS_idx_card i
      have hmem_j : ord j ∈ S_idx := S_idx.orderEmbOfFin_mem hS_idx_card j
      obtain ⟨vi, _, hvi⟩ := Finset.mem_map.mp hmem_i
      obtain ⟨vj, _, hvj⟩ := Finset.mem_map.mp hmem_j
      have hget_i : V.getD (ord i).val 0 = vi.val := by
        have hlt_i := (ord i).isLt
        rw [List.getD_eq_getElem _ _ hlt_i]
        have heq_idx : V.idxOf vi.val = (ord i).val := congrArg Fin.val hvi
        have hidx_lt : V.idxOf vi.val < V.length := by rw [heq_idx]; exact hlt_i
        have hget := List.getElem_idxOf hidx_lt
        simpa [heq_idx] using hget
      have hget_j : V.getD (ord j).val 0 = vj.val := by
        have hlt_j := (ord j).isLt
        rw [List.getD_eq_getElem _ _ hlt_j]
        have heq_idx : V.idxOf vj.val = (ord j).val := congrArg Fin.val hvj
        have hidx_lt : V.idxOf vj.val < V.length := by rw [heq_idx]; exact hlt_j
        have hget := List.getElem_idxOf hidx_lt
        simpa [heq_idx] using hget
      have hvi_ne : vi.val ≠ vj.val := fun h => by
        rw [← hget_i, ← hget_j, List.getD_eq_getElem _ _ (ord i).isLt,
          List.getD_eq_getElem _ _ (ord j).isLt] at h
        exact (Nat.ne_of_lt hlt) ((x.graph.nodup_distinctVertices.getElem_inj_iff).mp h)
      exact mem_canonicalEdgePairs_iff.mpr
        ⟨hlt, (ord j).isLt, by rw [hget_i, hget_j]; exact hclq vi.prop vj.prop hvi_ne⟩
    · rintro ⟨f, hfn, hfpairs⟩
      have hf_inj : Function.Injective f := by
        intro i j heq
        rcases lt_trichotomy i j with hij | rfl | hji
        · have := (mem_canonicalEdgePairs_iff.mp (hfpairs i j hij)).1; omega
        · rfl
        · have := (mem_canonicalEdgePairs_iff.mp (hfpairs j i hji)).1; omega
      let valEmb : Fin x.m ↪ ℕ :=
        ⟨fun i => V.getD (f i) 0, fun i j heq => by
          dsimp only at heq
          rw [List.getD_eq_getElem _ _ (hfn i), List.getD_eq_getElem _ _ (hfn j)] at heq
          exact hf_inj ((x.graph.nodup_distinctVertices.getElem_inj_iff).mp heq)⟩
      let S : Finset ℕ := Finset.univ.map valEmb
      refine ⟨S, ?_, ?_, by simp [S]⟩
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
        change V.getD (f i) 0 ∈ x.graph.vertices
        rw [List.getD_eq_getElem _ _ (hfn i)]
        exact Graph.mem_distinctVertices.mp (List.getElem_mem (hfn i))
      · intro u hu v hv huv
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
        have hij_ne : i ≠ j := fun h => huv (congrArg valEmb h)
        rcases lt_or_gt_of_ne hij_ne with hij | hji
        · exact (mem_canonicalEdgePairs_iff.mp (hfpairs i j hij)).2.2
        · exact ((mem_canonicalEdgePairs_iff.mp (hfpairs j i hji)).2.2).symm
  have hyes_u : yesBP ∈ UnaryBinPacking := (mem_ExactUnaryBinPacking_iff.mp yesBP_mem).1
  by_cases hm0 : x.m = 0
  · rw [ite_eq_left hm0]
    refine iff_of_true hyes_u ?_
    rw [hclique_iff_sorted]
    exact ⟨fun i => (hm0 ▸ i).elim0, fun i => (hm0 ▸ i).elim0, fun i => (hm0 ▸ i).elim0⟩
  · rw [ite_eq_right hm0]
    by_cases hm1 : x.m = 1
    · rw [ite_eq_left hm1]
      by_cases hn1 : 1 ≤ n
      · rw [ite_eq_left hn1]
        refine iff_of_true hyes_u ?_
        rw [hclique_iff_sorted]
        exact ⟨fun _ => 0, fun _ => hn1, fun i j hij => by omega⟩
      · rw [ite_eq_right hn1]
        refine iff_of_false noBP_notMem_unary ?_
        rw [hclique_iff_sorted]
        rintro ⟨f, hfn, _⟩
        have := hfn ⟨0, by omega⟩; omega
    · rw [ite_eq_right hm1]
      by_cases hm2 : x.m = 2
      · rw [ite_eq_left hm2]
        by_cases hp1 : 1 ≤ m
        · rw [ite_eq_left hp1]
          refine iff_of_true hyes_u ?_
          rw [hclique_iff_sorted]
          obtain ⟨⟨u, v⟩, huv_mem⟩ := List.exists_mem_of_ne_nil pairs (List.length_pos_iff.mp hp1)
          obtain ⟨huv_lt, hv_lt, _⟩ := mem_canonicalEdgePairs_iff.mp huv_mem
          refine ⟨fun i => if i.val = 0 then u else v,
            fun i => by dsimp only [n, V]; split_ifs <;> omega, ?_⟩
          intro i j hij
          have hi0 : i.val = 0 := by omega
          have hj1 : j.val = 1 := by omega
          simpa [hi0, hj1] using huv_mem
        · rw [ite_eq_right hp1]
          refine iff_of_false noBP_notMem_unary ?_
          rw [hclique_iff_sorted]
          rintro ⟨f, _, hfp⟩
          have h01 : (⟨0, by omega⟩ : Fin x.m) < ⟨1, by omega⟩ := by simp [Fin.lt_def]
          have hmem := hfp ⟨0, by omega⟩ ⟨1, by omega⟩ h01
          have : 1 ≤ m := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
          omega
      · rw [ite_eq_right hm2]
        have hk3 : 3 ≤ x.m := by omega
        by_cases hbad : (decide (n < x.m) || decide (m < x.m * (x.m - 1) / 2)) = true
        · rw [ite_eq_left hbad]
          refine iff_of_false noBP_notMem_unary ?_
          rw [hclique_iff_sorted]
          rintro ⟨f, hfn, hfp⟩
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
          rcases hbad with hnk | hmk
          · have hf_inj : Function.Injective (fun i : Fin x.m => (⟨f i, hfn i⟩ : Fin n)) := by
              intro i j heq; injection heq with hval
              rcases lt_trichotomy i j with hij | rfl | hji
              · have := (mem_canonicalEdgePairs_iff.mp (hfp i j hij)).1; omega
              · rfl
              · have := (mem_canonicalEdgePairs_iff.mp (hfp j i hji)).1; omega
            have hle := Fintype.card_le_of_injective _ hf_inj
            simp at hle; omega
          · let pairsIdx : Finset (ℕ × ℕ) :=
              (Finset.range x.m ×ˢ Finset.range x.m).filter fun p => p.1 < p.2
            have hcard_u : (undirPairsList x.m).length = pairsIdx.card := by
              rw [← List.toFinset_card_of_nodup (nodup_undirPairsList x.m)]
              congr 1; ext ⟨i, j⟩; simp [pairsIdx, mem_undirPairsList_iff]; omega
            have hP2 := two_mul_undirPairsList_length x.m
            have hcard_p : pairsIdx.card = x.m * (x.m - 1) / 2 := by omega
            have hle_m : pairsIdx.card ≤ pairs.toFinset.card := by
              refine Finset.card_le_card_of_injOn (fun p =>
                if hp : p.1 < x.m ∧ p.2 < x.m then (f ⟨p.1, hp.1⟩, f ⟨p.2, hp.2⟩) else (0, 0)) ?_ ?_
              · intro p hp
                simp only [pairsIdx, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range] at hp
                dsimp only
                rw [dite_eq_left hp.1]
                exact List.mem_toFinset.mpr (hfp ⟨p.1, hp.1.1⟩ ⟨p.2, hp.1.2⟩ hp.2)
              · intro p₁ hp₁ p₂ hp₂ heq
                simp only [pairsIdx, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
                  Finset.mem_range] at hp₁ hp₂
                dsimp only at heq
                rw [dite_eq_left hp₁.1, dite_eq_left hp₂.1] at heq
                injection heq with hf1 hf2
                have hf_inj : Function.Injective f := by
                  intro i j h; rcases lt_trichotomy i j with hij | rfl | hji
                  · have := (mem_canonicalEdgePairs_iff.mp (hfp i j hij)).1; omega
                  · rfl
                  · have := (mem_canonicalEdgePairs_iff.mp (hfp j i hji)).1; omega
                exact Prod.ext (congrArg Fin.val (hf_inj hf1)) (congrArg Fin.val (hf_inj hf2))
            have := List.toFinset_card_le pairs
            omega
        · rw [ite_eq_right hbad]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
          obtain ⟨_, hm_ge⟩ := hbad
          have hpairs_valid : ∀ p ∈ pairs, p.1 < p.2 ∧ p.2 < n := fun p hp =>
            ⟨(mem_canonicalEdgePairs_iff.mp hp).1, (mem_canonicalEdgePairs_iff.mp hp).2.1⟩
          obtain ⟨_, _, _, _, hpack_iff⟩ := buildCoreBP_props hk3 hm_ge hpairs_valid
          refine hpack_iff.trans ?_
          rw [hclique_iff_sorted]
          refine ⟨fun ⟨f, hfp⟩ => ⟨f, fun i => ?_, hfp⟩, fun ⟨f, _, hfp⟩ => ⟨f, hfp⟩⟩
          by_cases hi0 : i.val = 0
          · have hlt : i < ⟨1, by omega⟩ := by simp [Fin.lt_def, hi0]
            have := hpairs_valid _ (hfp i ⟨1, by omega⟩ hlt); omega
          · have hlt : ⟨0, by omega⟩ < i := by simp [Fin.lt_def]; omega
            have := hpairs_valid _ (hfp ⟨0, by omega⟩ i hlt); omega

end CslibFrontier.Complexity.UnaryBP
