/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.ZModLinear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Basic

/-!
# Soundness, Completeness, and Chinese Remainder Lifting for `ZMod` Linear Solving

This module proves soundness and completeness of `solveLinearModQ` against `ModSysSol q n M b`,
defines `solveLinearMod d n M b` over arbitrary modulus `d ≥ 1` via prime-power factorization and
Chinese Remainder lifting, and proves both `computableInPolyTime_solveLinearMod` and
`solveLinearMod_eq_true_iff`.
-/

@[expose] public section

namespace CslibFrontier.ZModLinear

open Cslib Turing.MultiTapeTM ComputableInPolyTime

/-! ### Modular Linear System Semantics and Diagonalization Invariant -/

/-- Evaluate linear form `∑ j, row[j] * x_j` in `ZMod q`. -/
def RowEvalMod (q n : ℕ) (row : List ℕ) (x : Fin n → ZMod q) : ZMod q :=
  ∑ j : Fin n, (row.getD j.1 0 : ZMod q) * x j

/-- Assignment `x : Fin n → ZMod q` satisfies `M x = b` modulo `q`. -/
def ModSysSol (q n : ℕ) (M : List (List ℕ)) (b : List ℕ) (x : Fin n → ZMod q) : Prop :=
  ∀ i : Fin M.length, RowEvalMod q n M[i.1] x = (b.getD i.1 0 : ZMod q)

theorem modSysSol_mod_iff (q n : ℕ) (M : List (List ℕ)) (b : List ℕ)
    (x : Fin n → ZMod q) :
    ModSysSol q n (M.map (·.map (· % q))) (b.map (· % q)) x ↔ ModSysSol q n M b x := by
  have hEq (i : ℕ) (hi : i < M.length) :
      RowEvalMod q n (M[i].map (· % q)) x = RowEvalMod q n M[i] x ∧
        ((b.map (· % q)).getD i 0 : ZMod q) = (b.getD i 0 : ZMod q) := by
    refine ⟨Finset.sum_congr rfl fun j _ => ?_, ?_⟩
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases M[i][j.1]? with
      | none => simp
      | some a => simp [ZMod.natCast_mod]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases b[i]? with
      | none => simp
      | some y => simp [ZMod.natCast_mod]
  constructor
  · intro h i
    have h1 := h ⟨i.1, by simp [i.isLt]⟩
    have h2 := hEq i.1 i.isLt
    dsimp only at h1 ⊢
    rw [List.getElem_map] at h1
    rwa [h2.1, h2.2] at h1
  · intro h i
    have hi : i.1 < M.length := by simpa using i.isLt
    have h1 := h ⟨i.1, hi⟩
    have h2 := hEq i.1 hi
    dsimp only at h1 ⊢
    rw [List.getElem_map, h2.1, h2.2]
    exact h1

/-- Invariant maintained during diagonalization at step `k`. -/
structure DiagInv (q n k : ℕ) (M : List (List ℕ)) (b : List ℕ) : Prop where
  blen : b.length = M.length
  rowlen : ∀ row ∈ M, row.length = n
  modM : ∀ row ∈ M, ∀ x ∈ row, x < q
  modb : ∀ y ∈ b, y < q
  zeros_lt : ∀ i j, i < M.length → j < n → i < k → j ≠ i → (M.getD i []).getD j 0 = 0
  zeros_ge : ∀ i j, i < M.length → j < n → k ≤ i → j < k → (M.getD i []).getD j 0 = 0

private theorem diagInv_init {q n : ℕ} (hq : 0 < q) {M : List (List ℕ)} {b : List ℕ}
    (hblen : b.length = M.length) (hrow : ∀ row ∈ M, row.length = n) :
    DiagInv q n 0 (M.map (·.map (· % q))) (b.map (· % q)) := by
  refine ⟨by simpa using hblen, ?_, ?_, ?_, fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  · intro row hr
    simp only [List.mem_map] at hr
    obtain ⟨row0, hrow0, rfl⟩ := hr
    simpa using hrow _ hrow0
  · intro row hr x hx
    simp only [List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp only [List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    exact Nat.mod_lt _ hq
  · intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact Nat.mod_lt _ hq

/-! ### Properties of Pivot Selection and `pivotParams` -/

private theorem mem_zipIdx_drop_iff {α : Type*} (l : List α) (k : ℕ) (p : α × ℕ) :
    p ∈ l.zipIdx.drop k ↔ k ≤ p.2 ∧ ∃ h : p.2 < l.length, l[p.2]'h = p.1 := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [List.length_drop, List.length_zipIdx] at hm
    rw [List.getElem_drop, List.getElem_zipIdx]
    exact ⟨by simp, by simp; omega, by simp⟩
  · rintro ⟨hk, hlt, hget⟩
    refine ⟨p.2 - k, by rw [List.length_drop, List.length_zipIdx]; omega, ?_⟩
    rw [List.getElem_drop, List.getElem_zipIdx]
    ext
    · simpa [Nat.add_sub_of_le hk] using hget
    · simp [Nat.add_sub_of_le hk]

private theorem foldl_min_cand (init : ℕ × (ℕ × ℕ)) (cs : List (ℕ × (ℕ × ℕ))) :
    let res := cs.foldl (fun b c => if c.1 < b.1 then c else b) init
    (res = init ∨ res ∈ cs) ∧ res.1 ≤ init.1 ∧ ∀ c ∈ cs, res.1 ≤ c.1 := by
  induction cs generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hle, hall⟩ := ih a
      refine ⟨?_, hle.trans hlt.le, ?_⟩
      · rcases hmem with h | ht
        · right; rw [h]; exact List.mem_cons_self
        · right; exact List.mem_cons_of_mem _ ht
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hct
        · exact hle
        · exact hall c hct
    · obtain ⟨hmem, hle, hall⟩ := ih init
      refine ⟨?_, hle, ?_⟩
      · rcases hmem with h | ht
        · left; exact h
        · right; exact List.mem_cons_of_mem _ ht
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hct
        · exact hle.trans (Nat.le_of_not_lt hlt)
        · exact hall c hct

private theorem mem_findPivotCands_iff {p q k n : ℕ} {M : List (List ℕ)}
    (hrow : ∀ row ∈ M, row.length = n) (hM : ∀ row ∈ M, ∀ x ∈ row, x < q)
    (c : ℕ × (ℕ × ℕ)) :
    c ∈ findPivotCands p q k M ↔
      k ≤ c.2.1 ∧ c.2.1 < M.length ∧ k ≤ c.2.2 ∧ c.2.2 < n ∧
      (M.getD c.2.1 []).getD c.2.2 0 ≠ 0 ∧
      c.1 = (padicLoop p q ((M.getD c.2.1 []).getD c.2.2 0)).2 := by
  rcases c with ⟨v, i, j⟩
  simp only [findPivotCands_eq, findPivotCell_eq, List.mem_flatMap]
  constructor
  · rintro ⟨pRow, hpR, pCell, hpC, hmem⟩
    rw [mem_zipIdx_drop_iff] at hpR
    obtain ⟨hki, hiM, hRget⟩ := hpR
    rw [mem_zipIdx_drop_iff] at hpC
    obtain ⟨hkj, hjlen, hCget⟩ := hpC
    have hrow_n : pRow.1.length = n := hRget ▸ hrow _ (List.getElem_mem hiM)
    have hjn_p : pCell.2 < n := hrow_n ▸ hjlen
    have hxlt : pCell.1 < q := by
      have hxmem : pCell.1 ∈ pRow.1 := hCget ▸ List.getElem_mem hjlen
      exact hM _ (hRget ▸ List.getElem_mem hiM) _ hxmem
    have hcell_eq : (M.getD pRow.2 []).getD pCell.2 0 = pCell.1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hiM, Option.getD_some, hRget,
        List.getElem?_eq_getElem hjlen, Option.getD_some, hCget]
    by_cases hz : (pCell.1 % q == 0) = true
    · rw [ite_eq_left hz] at hmem; cases hmem
    · rw [ite_eq_right hz, List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, rfl⟩ := hmem
      have hne0 : (M.getD pRow.2 []).getD pCell.2 0 ≠ 0 := by
        intro heq
        rw [hcell_eq] at heq
        exact hz (by simp [heq])
      refine ⟨hki, hiM, hkj, hjn_p, hne0, ?_⟩
      rw [hcell_eq, Nat.mod_eq_of_lt hxlt]
  · rintro ⟨hki, hiM, hkj, hjn, hne0, rfl⟩
    have hrow_n : M[i].length = n := hrow _ (List.getElem_mem hiM)
    have hjlen : j < M[i].length := hrow_n.symm ▸ hjn
    have hcell_eq : (M.getD i []).getD j 0 = M[i][j] := by
      simp [List.getD_eq_getElem?_getD, hiM, hjlen]
    have hxlt : M[i][j] < q := hM _ (List.getElem_mem hiM) _ (List.getElem_mem hjlen)
    have hz : ¬ (M[i][j] % q == 0) = true := by
      rw [Nat.mod_eq_of_lt hxlt, beq_iff_eq]
      exact hcell_eq ▸ hne0
    refine ⟨(M[i], i), (mem_zipIdx_drop_iff M k _).2 ⟨hki, hiM, rfl⟩,
      (M[i][j], j), (mem_zipIdx_drop_iff M[i] k _).2 ⟨hkj, hjlen, rfl⟩, ?_⟩
    rw [ite_eq_right hz, List.mem_singleton, Nat.mod_eq_of_lt hxlt, hcell_eq]

theorem findPivot_none_spec {p q k n : ℕ} {M : List (List ℕ)}
    (hrow : ∀ row ∈ M, row.length = n) (hM : ∀ row ∈ M, ∀ x ∈ row, x < q)
    (hnone : findPivot p q k M = none) :
    ∀ i j, k ≤ i → i < M.length → k ≤ j → j < n → (M.getD i []).getD j 0 = 0 := by
  intro i j hki hiM hkj hjn
  by_contra hne0
  have hmem := (mem_findPivotCands_iff hrow hM ((padicLoop p q ((M.getD i []).getD j 0)).2,
    (i, j))).2 ⟨hki, hiM, hkj, hjn, hne0, rfl⟩
  rw [findPivot_eq] at hnone
  dsimp only at hnone
  by_cases hempty : (findPivotCands p q k M).isEmpty = true
  · rw [List.isEmpty_iff] at hempty
    rw [hempty] at hmem; cases hmem
  · rw [ite_eq_right hempty] at hnone; cases hnone

theorem findPivot_some_spec {p q k n i0 j0 : ℕ} {M : List (List ℕ)}
    (hrow : ∀ row ∈ M, row.length = n) (hM : ∀ row ∈ M, ∀ x ∈ row, x < q)
    (hsome : findPivot p q k M = some (i0, j0)) :
    k ≤ i0 ∧ i0 < M.length ∧ k ≤ j0 ∧ j0 < n ∧
    (M.getD i0 []).getD j0 0 ≠ 0 ∧
    ∀ i j, k ≤ i → i < M.length → k ≤ j → j < n →
      (M.getD i []).getD j 0 ≠ 0 →
      (padicLoop p q ((M.getD i0 []).getD j0 0)).2 ≤
        (padicLoop p q ((M.getD i []).getD j 0)).2 := by
  rw [findPivot_eq] at hsome
  dsimp only at hsome
  by_cases hempty : (findPivotCands p q k M).isEmpty = true
  · rw [ite_eq_left hempty] at hsome; cases hsome
  · rw [ite_eq_right hempty, Option.some.injEq] at hsome
    rw [List.isEmpty_iff] at hempty
    cases hcs : findPivotCands p q k M with
    | nil => exact absurd hcs hempty
    | cons a tl =>
      have hhead : (findPivotCands p q k M).headD (0, (0, 0)) = a := by simp [hcs]
      have htail : (findPivotCands p q k M).tail = tl := by simp [hcs]
      let best := tl.foldl (fun b c => if c.1 < b.1 then c else b) a
      have hbest_eq : best.2 = (i0, j0) := by
        rw [findPivotBest_eq] at hsome
        rwa [hhead, htail] at hsome
      obtain ⟨hmem_b, hle_a, hle_tl⟩ := foldl_min_cand a tl
      have hbest_mem : best ∈ findPivotCands p q k M := by
        rw [hcs]
        dsimp only [best]
        rcases hmem_b with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      have hbest_min : ∀ c ∈ findPivotCands p q k M, best.1 ≤ c.1 := by
        intro c hc
        rw [hcs] at hc
        rcases List.mem_cons.1 hc with rfl | hct
        · exact hle_a
        · exact hle_tl c hct
      have hspec := (mem_findPivotCands_iff hrow hM best).1 hbest_mem
      rw [hbest_eq] at hspec
      refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, ?_⟩
      intro i j hki hiM hkj hjn hne0
      have hc := (mem_findPivotCands_iff hrow hM
        ((padicLoop p q ((M.getD i []).getD j 0)).2, (i, j))).2
        ⟨hki, hiM, hkj, hjn, hne0, rfl⟩
      exact hspec.2.2.2.2.2 ▸ hbest_min _ hc

theorem pivotParams_spec {p q e x0 : ℕ} (hp : p.Prime) (hq : q = p ^ e) (he : 1 ≤ e)
    (hx0 : 0 < x0) (hxq : x0 < q) :
    let pv := (pivotParams p q x0).1
    let uInv := (pivotParams p q x0).2
    pv = p ^ (padicLoop p q x0).2 ∧ 0 < pv ∧ pv < q ∧ pv ∣ q ∧
    Nat.Coprime uInv q ∧ (uInv * x0) % q = pv ∧
    ∀ y < q, (y ≠ 0 → (padicLoop p q x0).2 ≤ (padicLoop p q y).2) → pv ∣ y := by
  have hq2 : 2 ≤ q := by
    rw [hq]
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hqpos : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hu_pos, hu_le, hx0_eq, hndvd⟩ := padicLoop_spec hp.two_le hx0 hxq
  set u := (padicLoop p q x0).1
  set v := (padicLoop p q x0).2
  have hpv_eq : (pivotParams p q x0).1 = p ^ v := by
    rw [pivotParams_eq]
    change x0 / u = p ^ v
    rw [hx0_eq, mul_comm u (p ^ v), Nat.mul_div_cancel _ hu_pos]
  have hpv_pos : 0 < p ^ v := pow_pos hp.pos v
  have hpv_lt : p ^ v < q := by
    calc p ^ v = 1 * p ^ v := (one_mul _).symm
      _ ≤ u * p ^ v := Nat.mul_le_mul_right _ hu_pos
      _ = x0 := hx0_eq.symm
      _ < q := hxq
  have hv_lt_e : v < e := by
    by_contra hge
    have hle : q ≤ p ^ v := hq ▸ Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hpv_dvd_q : p ^ v ∣ q := hq ▸ Nat.pow_dvd_pow p hv_lt_e.le
  have hcop_u : Nat.Coprime u q := hq ▸ (hp.coprime_iff_not_dvd.2 hndvd).symm.pow_right e
  have hfind_ex : ∃ z, (List.range q).find? (fun z => (u * z) % q == 1) = some z := by
    let z0 := ((u : ZMod q)⁻¹).val
    have hz0_lt : z0 < q := ZMod.val_lt _
    have hmul : ((u * z0 : ℕ) : ZMod q) = (1 : ZMod q) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      exact ZMod.mul_inv_of_unit _ (ZMod.unitOfCoprime u hcop_u).isUnit
    have hmod1 : (u * z0) % q = 1 := by
      have := congrArg ZMod.val hmul
      rw [ZMod.val_natCast, ← Nat.cast_one (R := ZMod q), ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : 1 < q)] at this
      exact this
    by_contra hnone
    have hall : ∀ z ∈ List.range q, ¬ ((u * z) % q == 1) = true := by
      intro z hz
      cases hf : ((List.range q).find? fun z => (u * z) % q == 1) with
      | none => exact List.find?_eq_none.1 hf z hz
      | some w => exact False.elim (hnone ⟨w, hf⟩)
    exact hall z0 (List.mem_range.2 hz0_lt) (by simp [hmod1])
  obtain ⟨z, hz_find⟩ := hfind_ex
  have hz_lt : z < q := List.mem_range.1 (List.mem_of_find?_eq_some hz_find)
  have hzu : (u * z) % q = 1 := by
    simpa using (List.find?_eq_some_iff_append.1 hz_find).1
  have huInv_eq : (pivotParams p q x0).2 = z := by
    rw [pivotParams_eq]
    change ((List.range q).find? fun z => (u * z) % q == 1).getD 0 = z
    rw [hz_find]; rfl
  have hcop_z : Nat.Coprime z q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.dvd_one.1
    have hg1 : Nat.gcd z q ∣ u * z := dvd_mul_of_dvd_right (Nat.gcd_dvd_left z q) u
    have hg2 : Nat.gcd z q ∣ q := Nat.gcd_dvd_right z q
    have hgq : Nat.gcd z q ∣ q * ((u * z) / q) := dvd_mul_of_dvd_left hg2 _
    have hg1' : Nat.gcd z q ∣ q * ((u * z) / q) + (u * z) % q :=
      (Nat.div_add_mod (u * z) q).symm ▸ hg1
    have hadd := (Nat.dvd_add_right hgq).1 hg1'
    rwa [hzu] at hadd
  have huInv_mul : (z * x0) % q = p ^ v := by
    calc (z * x0) % q = ((u * z) * p ^ v) % q := by rw [hx0_eq]; ring_nf
      _ = ((u * z % q) * (p ^ v % q)) % q := Nat.mul_mod (u * z) (p ^ v) q
      _ = p ^ v % q := by rw [hzu, one_mul, Nat.mod_mod]
      _ = p ^ v := Nat.mod_eq_of_lt hpv_lt
  refine ⟨hpv_eq, hpv_eq ▸ hpv_pos, hpv_eq ▸ hpv_lt, hpv_eq ▸ hpv_dvd_q,
    huInv_eq.symm ▸ hcop_z, hpv_eq.symm ▸ huInv_eq.symm ▸ huInv_mul, ?_⟩
  intro y hy hvy
  by_cases hy0 : y = 0
  · subst hy0; exact dvd_zero _
  · have hypos : 0 < y := Nat.pos_of_ne_zero hy0
    obtain ⟨_, _, hy_eq, _⟩ := padicLoop_spec hp.two_le hypos hy
    rw [hpv_eq, hy_eq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (hvy hy0)) _

/-! ### Row Evaluation Preservation Across Elementary Step Operations -/

private theorem rowEvalMod_listSwap {q n : ℕ} (row : List ℕ) (hrow : row.length = n)
    {j0 j1 : ℕ} (hj0 : j0 < n) (hj1 : j1 < n) (x : Fin n → ZMod q) :
    RowEvalMod q n (listSwap 0 row j0 j1) x =
      RowEvalMod q n row
        (fun j => x ⟨if j.1 = j0 then j1 else if j.1 = j1 then j0 else j.1, by
          split_ifs <;> [exact hj1; exact hj0; exact j.isLt]⟩) := by
  let σ : Fin n → Fin n := fun j =>
    ⟨if j.1 = j0 then j1 else if j.1 = j1 then j0 else j.1, by
      split_ifs <;> [exact hj1; exact hj0; exact j.isLt]⟩
  have hσ_inv : Function.Involutive σ := fun j => by
    apply Fin.ext
    dsimp only [σ]
    split_ifs with h1 h2 <;> simp_all
  have hget (j : Fin n) : (listSwap 0 row j0 j1).getD j.1 0 = row.getD (σ j).1 0 := by
    have hlen : (listSwap 0 row j0 j1).length = n := by rw [listSwap_length, hrow]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hrow]; exact (σ j).isLt),
      Option.getD_some]
    exact listSwap_getElem 0 row (by rw [hrow]; exact hj0) (by rw [hrow]; exact hj1)
      (by rw [hrow]; exact j.isLt)
  simp only [RowEvalMod]
  calc ∑ j : Fin n, ((listSwap 0 row j0 j1).getD j.1 0 : ZMod q) * x j
      = ∑ j : Fin n, (row.getD (σ j).1 0 : ZMod q) * x j := by
        refine Finset.sum_congr rfl fun j _ => by rw [hget j]
    _ = ∑ j : Fin n, (row.getD (σ (σ j)).1 0 : ZMod q) * x (σ j) := by
        refine Equiv.sum_comp (hσ_inv.toPerm σ)
          (fun j => (row.getD (σ j).1 0 : ZMod q) * x j) |>.symm
    _ = ∑ j : Fin n, (row.getD j.1 0 : ZMod q) * x (σ j) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hσ_inv j]

private theorem swapPivot_sol_iff {q n k i0 j0 : ℕ} {M : List (List ℕ)} {b : List ℕ}
    (hblen : b.length = M.length) (hrow : ∀ row ∈ M, row.length = n)
    (hkM : k < M.length) (hiM : i0 < M.length) (hkn : k < n) (hjn : j0 < n) :
    (∃ x : Fin n → ZMod q, ModSysSol q n (swapPivot k i0 j0 M b).1 (swapPivot k i0 j0 M b).2 x) ↔
    (∃ x : Fin n → ZMod q, ModSysSol q n M b x) := by
  let τ : Fin M.length → Fin M.length := fun i =>
    ⟨if i.1 = k then i0 else if i.1 = i0 then k else i.1, by
      split_ifs <;> [exact hiM; exact hkM; exact i.isLt]⟩
  let σ : Fin n → Fin n := fun j =>
    ⟨if j.1 = k then j0 else if j.1 = j0 then k else j.1, by
      split_ifs <;> [exact hjn; exact hkn; exact j.isLt]⟩
  have hτ_inv : Function.Involutive τ := fun i => by
    apply Fin.ext; dsimp only [τ]; split_ifs <;> simp_all
  have hσ_inv : Function.Involutive σ := fun j => by
    apply Fin.ext; dsimp only [σ]; split_ifs <;> simp_all
  have hswapM_len : (swapPivot k i0 j0 M b).1.length = M.length := by
    simp [swapPivot_eq, listSwap_length]
  have hEq (i : Fin M.length) (x : Fin n → ZMod q) :
      RowEvalMod q n ((swapPivot k i0 j0 M b).1[i.1]'(hswapM_len.symm ▸ i.isLt)) x =
        RowEvalMod q n M[(τ i).1] (fun j => x (σ j)) ∧
      ((swapPivot k i0 j0 M b).2.getD i.1 0 : ZMod q) = (b.getD (τ i).1 0 : ZMod q) := by
    have hM1 : (listSwap [] M k i0)[i.1]'(by rw [listSwap_length]; exact i.isLt) = M[(τ i).1] :=
      listSwap_getElem [] M hkM hiM i.isLt
    have hb1 : (listSwap 0 b k i0).getD i.1 0 = b.getD (τ i).1 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
        (by rw [listSwap_length, hblen]; exact i.isLt), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hblen]; exact (τ i).isLt),
        Option.getD_some]
      exact listSwap_getElem 0 b (by omega) (by omega) (by omega)
    have hrowτ : M[(τ i).1].length = n := hrow _ (List.getElem_mem _)
    refine ⟨?_, ?_⟩
    · simp only [swapPivot_eq, List.getElem_map, hM1]
      exact rowEvalMod_listSwap M[(τ i).1] hrowτ hkn hjn x
    · simp only [swapPivot_eq, hb1]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x (σ j), fun i => ?_⟩
    have h1 := hx ⟨(τ i).1, hswapM_len.symm ▸ (τ i).isLt⟩
    obtain ⟨hL, hR⟩ := hEq (τ i) x
    rw [hL, hR, hτ_inv i] at h1
    simpa [fun j => hσ_inv j] using h1
  · rintro ⟨x, hx⟩
    refine ⟨fun j => x (σ j), fun i => ?_⟩
    have hi : i.1 < M.length := hswapM_len ▸ i.isLt
    obtain ⟨hL, hR⟩ := hEq ⟨i.1, hi⟩ (fun j => x (σ j))
    have h1 := hx (τ ⟨i.1, hi⟩)
    rw [hL, hR]
    have hσ2 : (fun j => x (σ (σ j))) = x := funext fun j => by rw [hσ_inv]
    rwa [hσ2]

private theorem scaleRow_sol_iff {q n k uInv : ℕ} {M : List (List ℕ)} {b : List ℕ}
    (hcop : Nat.Coprime uInv q) (hblen : b.length = M.length)
    (hrow : ∀ row ∈ M, row.length = n) (x : Fin n → ZMod q) :
    ModSysSol q n (scaleRow q k uInv M b).1 (scaleRow q k uInv M b).2 x ↔
      ModSysSol q n M b x := by
  have hunit : IsUnit (uInv : ZMod q) := by
    simpa [ZMod.coe_unitOfCoprime] using (ZMod.unitOfCoprime uInv hcop).isUnit
  have hlenM : (scaleRow q k uInv M b).1.length = M.length := by simp [scaleRow_eq]
  have hrowEq (i : ℕ) (hi : i < M.length) :
      (RowEvalMod q n ((scaleRow q k uInv M b).1[i]'(hlenM.symm ▸ hi)) x =
        ((scaleRow q k uInv M b).2.getD i 0 : ZMod q)) ↔
      (RowEvalMod q n M[i] x = (b.getD i 0 : ZMod q)) := by
    simp only [scaleRow_eq, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    by_cases hik : i = k
    · subst hik
      simp only [beq_self_eq_true, ↓reduceIte]
      have hL : RowEvalMod q n (M[i].map fun a => (uInv * a) % q) x =
          (uInv : ZMod q) * RowEvalMod q n M[i] x := by
        simp only [RowEvalMod, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlen_i : M[i].length = n := hrow _ (List.getElem_mem hi)
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hlen_i]; exact j.isLt), Option.map_some,
          Option.getD_some, ZMod.natCast_mod, Nat.cast_mul, mul_assoc,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen_i]; exact j.isLt),
          Option.getD_some]
      have hR : (((b.zipIdx.map fun py =>
          if py.2 == i then (uInv * py.1) % q else py.1).getD i 0 : ℕ) : ZMod q) =
          (uInv : ZMod q) * (b.getD i 0 : ZMod q) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
          List.getElem?_eq_getElem (by omega : i < b.length)]
        simp only [Option.map_some, Nat.zero_add, beq_self_eq_true, ↓reduceIte, Option.getD_some,
          ZMod.natCast_mod, Nat.cast_mul]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < b.length),
          Option.getD_some]
      rw [hL, hR]
      exact hunit.mul_right_inj
    · have hbeq : (i == k) = false := beq_false_of_ne hik
      rw [ite_eq_right (by simp [hbeq])]
      have hR : (b.zipIdx.map fun py => if py.2 == k then (uInv * py.1) % q else py.1).getD i 0 =
          b.getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
          List.getElem?_eq_getElem (by omega : i < b.length)]
        simp only [Option.map_some, Nat.zero_add, hbeq, Bool.false_eq_true, ↓reduceIte,
          Option.getD_some]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < b.length),
          Option.getD_some]
      rw [hR]
  constructor
  · intro h i
    exact (hrowEq i.1 i.isLt).1 (h ⟨i.1, hlenM.symm ▸ i.isLt⟩)
  · intro h i
    have hi : i.1 < M.length := hlenM ▸ i.isLt
    exact (hrowEq i.1 hi).2 (h ⟨i.1, hi⟩)

private theorem elimRows_sol_iff {q pv n k : ℕ} {M : List (List ℕ)} {b : List ℕ}
    (hkM : k < M.length) (hblen : b.length = M.length)
    (hrow : ∀ row ∈ M, row.length = n) (x : Fin n → ZMod q) :
    ModSysSol q n (elimRows q pv k M b).1 (elimRows q pv k M b).2 x ↔
      ModSysSol q n M b x := by
  have hlenM : (elimRows q pv k M b).1.length = M.length := by simp [elimRows_eq]
  have hrowk_eq (i : ℕ) (hi : i ≤ k) :
      (elimRows q pv k M b).1[i]'(by rw [hlenM]; omega) = M[i]'(by omega) ∧
        (elimRows q pv k M b).2.getD i 0 = b.getD i 0 := by
    have hnot : ¬ k < i := by omega
    refine ⟨?_, ?_⟩
    · simp [elimRows_eq, hnot]
    · simp only [elimRows_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_getElem (by omega : i < b.length)]
      simp [hnot]
  have hk_sol_iff :
      (RowEvalMod q n ((elimRows q pv k M b).1[k]'(hlenM.symm ▸ hkM)) x =
        ((elimRows q pv k M b).2.getD k 0 : ZMod q)) ↔
      (RowEvalMod q n M[k] x = (b.getD k 0 : ZMod q)) := by
    obtain ⟨h1, h2⟩ := hrowk_eq k le_rfl
    rw [h1, h2]
  have hrow_gt (i : ℕ) (hiM : i < M.length) (hki : k < i) :
      let c : ZMod q := ((q - (M[i].getD k 0 / pv) % q : ℕ) : ZMod q)
      RowEvalMod q n ((elimRows q pv k M b).1[i]'(hlenM.symm ▸ hiM)) x =
        RowEvalMod q n M[i] x + c * RowEvalMod q n M[k] x ∧
      ((elimRows q pv k M b).2.getD i 0 : ZMod q) =
        (b.getD i 0 : ZMod q) + c * (b.getD k 0 : ZMod q) := by
    dsimp only
    have hMk_len : M[k].length = n := hrow _ (List.getElem_mem hkM)
    have hMi_len : M[i].length = n := hrow _ (List.getElem_mem hiM)
    have hget_Mk : M.getD k [] = M[k] := by simp [List.getD_eq_getElem?_getD, hkM]
    have hget_Mi : M.getD i [] = M[i] := by simp [List.getD_eq_getElem?_getD, hiM]
    have hst4i : (elimRows q pv k M b).1[i]'(hlenM.symm ▸ hiM) =
        (M[i].zip M[k]).map fun ar =>
          (ar.1 + (q - M[i].getD k 0 / pv % q) * ar.2) % q := by
      simp only [elimRows_eq, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hki, ↓reduceIte,
        hget_Mk]
    refine ⟨?_, ?_⟩
    · rw [hst4i]
      simp only [RowEvalMod, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hzip_len : (M[i].zip M[k]).length = n := by simp [hMi_len, hMk_len]
      have hMi_j : M[i].getD j.1 0 = M[i][j.1]'(by rw [hMi_len]; exact j.isLt) := by
        simp [List.getD_eq_getElem?_getD, hMi_len]
      have hMk_j : M[k].getD j.1 0 = M[k][j.1]'(by rw [hMk_len]; exact j.isLt) := by
        simp [List.getD_eq_getElem?_getD, hMk_len]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by rw [hzip_len]; exact j.isLt), Option.map_some,
        Option.getD_some, List.getElem_zip, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        ← hMi_j, ← hMk_j]
      ring
    · simp only [elimRows_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_getElem (by omega : i < b.length), Option.map_some, Nat.zero_add, hki,
        ↓reduceIte, Option.getD_some, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
      have hget_Mi' : M[i]?.getD [] = M[i] := by simp [hiM]
      have hbi_eq : b.getD i 0 = b[i]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hblen, hiM]
      have hbk' : b[k]?.getD 0 = b.getD k 0 := by rw [List.getD_eq_getElem?_getD]
      rw [hget_Mi', ← hbi_eq, hbk']
  constructor
  · intro h ⟨i, hi⟩
    by_cases hki : k < i
    · have hk1 := hk_sol_iff.1 (h ⟨k, hlenM.symm ▸ hkM⟩)
      have hi1 := h ⟨i, hlenM.symm ▸ hi⟩
      obtain ⟨hL, hR⟩ := hrow_gt i hi hki
      rw [hL, hR, hk1] at hi1
      exact add_right_cancel hi1
    · obtain ⟨h1, h2⟩ := hrowk_eq i (Nat.le_of_not_lt hki)
      have hi1 := h ⟨i, hlenM.symm ▸ hi⟩
      rwa [h1, h2] at hi1
  · intro h ⟨i, hi⟩
    have hiM : i < M.length := hlenM ▸ hi
    by_cases hki : k < i
    · have hk1 := h ⟨k, hkM⟩
      have hi1 := h ⟨i, hiM⟩
      obtain ⟨hL, hR⟩ := hrow_gt i hiM hki
      rw [hL, hR, hi1, hk1]
    · obtain ⟨h1, h2⟩ := hrowk_eq i (Nat.le_of_not_lt hki)
      have hi1 : RowEvalMod q n M[i] x = (b.getD i 0 : ZMod q) := h ⟨i, hiM⟩
      change RowEvalMod q n ((elimRows q pv k M b).1[i]'hi) x =
        ((elimRows q pv k M b).2.getD i 0 : ZMod q)
      rwa [h1, h2]

private theorem zeroRowTail_sol_iff {q pv n k : ℕ} {M : List (List ℕ)} {b : List ℕ}
    (hkM : k < M.length) (hkn : k < n) (hrow : ∀ row ∈ M, row.length = n)
    (hcol_zero : ∀ i, i < M.length → i ≠ k → (M.getD i []).getD k 0 = 0)
    (hk_diag : (M.getD k []).getD k 0 = pv)
    (hk_dvd : ∀ j, k < j → j < n → pv ∣ (M.getD k []).getD j 0) :
    (∃ x : Fin n → ZMod q, ModSysSol q n (zeroRowTail k M) b x) ↔
      (∃ x : Fin n → ZMod q, ModSysSol q n M b x) := by
  have hlenM : (zeroRowTail k M).length = M.length := by simp [zeroRowTail_eq]
  let c : Fin n → ZMod q := fun j => if k < j.1 then ((M[k].getD j.1 0 / pv : ℕ) : ZMod q) else 0
  have hMk_len : M[k].length = n := hrow _ (List.getElem_mem hkM)
  have hzero_row (i : ℕ) (hiM : i < M.length) (hik : i ≠ k) :
      (zeroRowTail k M)[i]'(hlenM.symm ▸ hiM) = M[i] := by
    simp [zeroRowTail_eq, hik]
  have hrowk_new (x : Fin n → ZMod q) :
      RowEvalMod q n ((zeroRowTail k M)[k]'(hlenM.symm ▸ hkM)) x =
        ∑ j : Fin n, if j.1 ≤ k then (M[k].getD j.1 0 : ZMod q) * x j else 0 := by
    simp only [zeroRowTail_eq, List.getElem_map, List.getElem_zipIdx, Nat.zero_add,
      beq_self_eq_true, ↓reduceIte, RowEvalMod]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj_lt : j.1 < M[k].length := hMk_len.symm ▸ j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
      List.getElem?_eq_getElem hj_lt, Option.map_some, Nat.zero_add]
    by_cases hkj : k < j.1
    · have hle : ¬ j.1 ≤ k := by omega
      simp [hkj, hle]
    · have hle : j.1 ≤ k := by omega
      simp [hkj, hle, List.getD_eq_getElem?_getD, hj_lt]
  have hrowk_new_shift (x : Fin n → ZMod q) (s : ZMod q)
      (_hxs : ∀ j : Fin n, j.1 ≠ k → x j = s * 0 + x j) :
      let x' : Fin n → ZMod q := fun j => if j.1 = k then x j + s else x j
      RowEvalMod q n ((zeroRowTail k M)[k]'(hlenM.symm ▸ hkM)) x' =
        RowEvalMod q n ((zeroRowTail k M)[k]'(hlenM.symm ▸ hkM)) x + (pv : ZMod q) * s := by
    intro x'
    rw [hrowk_new x', hrowk_new x]
    have hk_fin : (⟨k, hkn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
    have hdiff : ∑ j : Fin n,
        (if j.1 ≤ k then (M[k].getD j.1 0 : ZMod q) * x' j else 0) =
        (∑ j : Fin n, if j.1 ≤ k then (M[k].getD j.1 0 : ZMod q) * x j else 0) +
          (M[k].getD k 0 : ZMod q) * s := by
      rw [← Finset.sum_erase_add _ _ hk_fin, ← Finset.sum_erase_add _ _ hk_fin]
      have hsub : ∑ j ∈ Finset.univ.erase ⟨k, hkn⟩,
          (if j.1 ≤ k then (M[k].getD j.1 0 : ZMod q) * x' j else 0) =
          ∑ j ∈ Finset.univ.erase ⟨k, hkn⟩,
            (if j.1 ≤ k then (M[k].getD j.1 0 : ZMod q) * x j else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j.1 ≠ k := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
        simp [x', hne]
      rw [hsub]
      simp only [x', ↓reduceIte, le_rfl]
      ring
    rw [hdiff]
    have hdiag_mk : M[k].getD k 0 = pv := by
      simpa [List.getD_eq_getElem?_getD, hkM] using hk_diag
    rw [hdiag_mk]
  have hshift_nonk (i : ℕ) (hiM : i < M.length) (hik : i ≠ k) (x : Fin n → ZMod q) (s : ZMod q) :
      let x' : Fin n → ZMod q := fun j => if j.1 = k then x j + s else x j
      RowEvalMod q n M[i] x' = RowEvalMod q n M[i] x := by
    intro x'
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j.1 = k
    · have hj_eq : M[i].getD j.1 0 = 0 := by
        have h1 := hcol_zero i hiM hik
        have h2 : M.getD i [] = M[i] := by simp [List.getD_eq_getElem?_getD, hiM]
        rw [h2] at h1
        rwa [hjk]
      rw [hj_eq]; simp
    · simp [x', hjk]
  have hrowk_split (x : Fin n → ZMod q) :
      RowEvalMod q n M[k] x =
        RowEvalMod q n ((zeroRowTail k M)[k]'(hlenM.symm ▸ hkM)) x +
          ∑ j : Fin n, if k < j.1 then (M[k].getD j.1 0 : ZMod q) * x j else 0 := by
    rw [hrowk_new x, RowEvalMod, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hle : j.1 ≤ k
    · have hlt : ¬ k < j.1 := by omega
      simp [hle, hlt]
    · have hlt : k < j.1 := by omega
      simp [hle, hlt]
  have hpv_tail (x : Fin n → ZMod q) :
      (pv : ZMod q) * (∑ j : Fin n, c j * x j) =
        ∑ j : Fin n, if k < j.1 then (M[k].getD j.1 0 : ZMod q) * x j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k < j.1
    · simp only [c, hkj, ↓reduceIte]
      have hdvd : pv ∣ M[k].getD j.1 0 := by
        have := hk_dvd j.1 hkj j.isLt
        simpa [List.getD_eq_getElem?_getD, hkM] using this
      calc (pv : ZMod q) * (((M[k].getD j.1 0 / pv : ℕ) : ZMod q) * x j)
          = ((pv * (M[k].getD j.1 0 / pv) : ℕ) : ZMod q) * x j := by
            rw [Nat.cast_mul, mul_assoc]
        _ = (M[k].getD j.1 0 : ZMod q) * x j := by rw [Nat.mul_div_cancel' hdvd]
    · simp [c, hkj]
  constructor
  · rintro ⟨x', hx'⟩
    let s : ZMod q := ∑ j : Fin n, c j * x' j
    let x : Fin n → ZMod q := fun j => if j.1 = k then x' j - s else x' j
    have hx_sub : x' = fun j => if j.1 = k then x j + s else x j := by
      funext j; dsimp only [x]; split_ifs <;> ring
    have hs_eq : (∑ j : Fin n, c j * x j) = s := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hkj : k < j.1
      · have hjk : j.1 ≠ k := by omega
        simp [x, hjk]
      · simp [c, hkj]
    refine ⟨x, fun i => ?_⟩
    by_cases hik : i.1 = k
    · have h1 : RowEvalMod q n ((zeroRowTail k M)[k]'(hlenM.symm ▸ hkM)) x' =
          (b.getD k 0 : ZMod q) := hik ▸ hx' ⟨i.1, hlenM.symm ▸ i.isLt⟩
      have h2 := hrowk_new_shift x s (fun _ _ => by ring)
      dsimp only at h2
      rw [← hx_sub] at h2
      have hMi : M[i.1] = M[k] := by simp [hik]
      have hbi : b.getD i.1 0 = b.getD k 0 := by simp [hik]
      rw [hMi, hbi, hrowk_split x, ← hpv_tail x, hs_eq, ← h2]
      exact h1
    · have h1 := hx' ⟨i.1, hlenM.symm ▸ i.isLt⟩
      rw [hzero_row i.1 i.isLt hik] at h1
      have h2 := hshift_nonk i.1 i.isLt hik x s
      dsimp only at h2
      rw [← hx_sub] at h2
      rwa [← h2]
  · rintro ⟨x, hx⟩
    let s : ZMod q := ∑ j : Fin n, c j * x j
    let x' : Fin n → ZMod q := fun j => if j.1 = k then x j + s else x j
    refine ⟨x', fun i => ?_⟩
    have hiM : i.1 < M.length := hlenM ▸ i.isLt
    by_cases hik : i.1 = k
    · have h1 : RowEvalMod q n M[k] x = (b.getD k 0 : ZMod q) := by
        simpa [hik] using hx ⟨i.1, hiM⟩
      have h2 := hrowk_new_shift x s (fun _ _ => by ring)
      dsimp only at h2
      change RowEvalMod q n ((zeroRowTail k M)[i.1]'i.isLt) x' = (b.getD i.1 0 : ZMod q)
      simp only [hik]
      rw [h2, hpv_tail x, ← hrowk_split x]
      exact h1
    · rw [hzero_row i.1 hiM hik, hshift_nonk i.1 hiM hik x s]
      exact hx ⟨i.1, hiM⟩

/-! ### Step Preservation and Full Diagonalization Proof -/

private theorem diagInv_elimStep {p q e n k : ℕ} (hp : p.Prime) (hq : q = p ^ e) (he : 1 ≤ e)
    (hkn : k < n) {M : List (List ℕ)} {b : List ℕ} (hinv : DiagInv q n k M b) :
    let st' := elimStep (p, q) (k, (M, b))
    st'.1 = k + 1 ∧ DiagInv q n (k + 1) st'.2.1 st'.2.2 ∧
      ((∃ x : Fin n → ZMod q, ModSysSol q n st'.2.1 st'.2.2 x) ↔
       (∃ x : Fin n → ZMod q, ModSysSol q n M b x)) := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hqpos : 0 < q := by omega
  have hqlt2 : ¬ q < 2 := by omega
  rw [elimStep_eq]; dsimp only
  rw [ite_eq_right hqlt2]
  cases hpiv : findPivot p q k M with
  | none =>
    have hnone := findPivot_none_spec hinv.rowlen hinv.modM hpiv
    dsimp only [Option.isNone]
    rw [ite_eq_left (by trivial)]
    refine ⟨rfl, ⟨hinv.blen, hinv.rowlen, hinv.modM, hinv.modb, ?_, ?_⟩, Iff.rfl⟩
    · intro i j hiM hjn hik hji
      by_cases hik' : i < k
      · exact hinv.zeros_lt i j hiM hjn hik' hji
      · have hik_eq : i = k := by omega
        by_cases hjk : j < k
        · exact hik_eq ▸ hinv.zeros_ge k j (hik_eq ▸ hiM) hjn le_rfl hjk
        · exact hnone i j (by omega) hiM (by omega) hjn
    · intro i j hiM hjn hki hjk
      by_cases hjk' : j < k
      · exact hinv.zeros_ge i j hiM hjn (by omega) hjk'
      · exact hnone i j (by omega) hiM (by omega) hjn
  | some ij =>
    rcases ij with ⟨i0, j0⟩
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    obtain ⟨hki0, hi0M, hkj0, hj0n, hne0, hmin⟩ :=
      findPivot_some_spec hinv.rowlen hinv.modM hpiv
    have hkM : k < M.length := lt_of_le_of_lt hki0 hi0M
    set st2 := swapPivot k i0 j0 M b
    have hst2M_len : st2.1.length = M.length := by simp [st2, swapPivot_eq, listSwap_length]
    have hst2b_len : st2.2.length = M.length := by
      simp [st2, swapPivot_eq, listSwap_length, hinv.blen]
    have hst2_rowlen : ∀ row ∈ st2.1, row.length = n := by
      intro row hr
      simp only [st2, swapPivot_eq, List.mem_map] at hr
      obtain ⟨rw1, hrw1, rfl⟩ := hr
      rw [listSwap_length]
      simp only [listSwap_eq, List.mem_map] at hrw1
      obtain ⟨⟨rw0, idx⟩, hrw0, rfl⟩ := hrw1
      split
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0M, Option.getD_some]
        exact hinv.rowlen _ (List.getElem_mem hi0M)
      · split
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkM, Option.getD_some]
          exact hinv.rowlen _ (List.getElem_mem hkM)
        · obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hrw0)
          exact hinv.rowlen _ (hget ▸ List.getElem_mem _)
    have hst2_modM : ∀ row ∈ st2.1, ∀ x ∈ row, x < q := by
      intro row hr x hx
      simp only [st2, swapPivot_eq, List.mem_map] at hr
      obtain ⟨rw1, hrw1, rfl⟩ := hr
      have hx1 : ∀ y ∈ rw1, y < q := by
        simp only [listSwap_eq, List.mem_map] at hrw1
        obtain ⟨⟨rw0, _⟩, hrw0, rfl⟩ := hrw1
        split
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi0M, Option.getD_some]
          exact hinv.modM _ (List.getElem_mem hi0M)
        · split
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkM, Option.getD_some]
            exact hinv.modM _ (List.getElem_mem hkM)
          · obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hrw0)
            exact hinv.modM _ (hget ▸ List.getElem_mem _)
      simp only [listSwap_eq, List.mem_map] at hx
      obtain ⟨⟨x0, _⟩, hx0, rfl⟩ := hx
      split
      · rw [List.getD_eq_getElem?_getD]
        cases hg : rw1[j0]? with
        | none => simpa using hqpos
        | some v => simpa using hx1 v (List.mem_of_getElem? hg)
      · split
        · rw [List.getD_eq_getElem?_getD]
          cases hg : rw1[k]? with
          | none => simpa using hqpos
          | some v => simpa using hx1 v (List.mem_of_getElem? hg)
        · obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hx0)
          exact hx1 _ (hget ▸ List.getElem_mem _)
    have hst2_modb : ∀ y ∈ st2.2, y < q := by
      intro y hy
      simp only [st2, swapPivot_eq, listSwap_eq, List.mem_map] at hy
      obtain ⟨⟨y0, _⟩, hy0, rfl⟩ := hy
      have hbl := hinv.blen
      split
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i0 < b.length),
          Option.getD_some]
        exact hinv.modb _ (List.getElem_mem _)
      · split
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < b.length),
            Option.getD_some]
          exact hinv.modb _ (List.getElem_mem _)
        · obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hy0)
          exact hinv.modb _ (hget ▸ List.getElem_mem _)
    have hst2_get (i j : ℕ) (hiM : i < M.length) (hjn : j < n) :
        (st2.1.getD i []).getD j 0 =
          (M.getD (if i = k then i0 else if i = i0 then k else i) []).getD
            (if j = k then j0 else if j = j0 then k else j) 0 := by
      let i' := if i = k then i0 else if i = i0 then k else i
      let j' := if j = k then j0 else if j = j0 then k else j
      have hi' : i' < M.length := by dsimp only [i']; split_ifs <;> assumption
      have hj' : j' < n := by dsimp only [j']; split_ifs <;> assumption
      have hMi' : M[i'].length = n := hinv.rowlen _ (List.getElem_mem hi')
      have hswapM : (listSwap [] M k i0)[i]'(by rw [listSwap_length]; exact hiM) = M[i'] :=
        listSwap_getElem [] M hkM hi0M hiM
      have hst2i : st2.1[i]'(hst2M_len.symm ▸ hiM) = listSwap 0 M[i'] k j0 := by
        simp [st2, swapPivot_eq, hswapM]
      have hst2_len_i : (st2.1[i]'(hst2M_len.symm ▸ hiM)).length = n :=
        hst2_rowlen _ (List.getElem_mem (hst2M_len.symm ▸ hiM))
      have hst2_get_i : st2.1.getD i [] = st2.1[i]'(hst2M_len.symm ▸ hiM) := by
        simp [List.getD_eq_getElem?_getD, hst2M_len.symm ▸ hiM]
      have hM_get_i' : M.getD i' [] = M[i'] := by
        simp [List.getD_eq_getElem?_getD, hi']
      rw [hst2_get_i, hM_get_i', List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hst2_len_i]; exact hjn), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hMi']; exact hj'),
        Option.getD_some]
      simp only [hst2i]
      exact listSwap_getElem 0 M[i'] (by rw [hMi']; exact hkn) (by rw [hMi']; exact hj0n)
        (by rw [hMi']; exact hjn)
    have hst2_zeros_lt : ∀ i j, i < st2.1.length → j < n → i < k → j ≠ i →
        (st2.1.getD i []).getD j 0 = 0 := by
      intro i j hiM hjn hik hji
      rw [hst2M_len] at hiM
      rw [hst2_get i j hiM hjn]
      have hni1 : i ≠ k := by omega
      have hni2 : i ≠ i0 := by omega
      simp only [hni1, ↓reduceIte, hni2]
      split_ifs with hj1 hj2
      · exact hinv.zeros_lt i j0 hiM hj0n hik (by omega)
      · exact hinv.zeros_lt i k hiM hkn hik (by omega)
      · exact hinv.zeros_lt i j hiM hjn hik hji
    have hst2_zeros_ge : ∀ i j, i < st2.1.length → j < n → k ≤ i → j < k →
        (st2.1.getD i []).getD j 0 = 0 := by
      intro i j hiM hjn hki hjk
      rw [hst2M_len] at hiM
      rw [hst2_get i j hiM hjn]
      have hj1 : j ≠ k := by omega
      have hj2 : j ≠ j0 := by omega
      simp only [hj1, ↓reduceIte, hj2]
      split_ifs <;> exact hinv.zeros_ge _ j (by assumption) hjn (by omega) hjk
    have hx0_eq : ((st2.1.getD k []).getD k 0) % q = (M.getD i0 []).getD j0 0 := by
      have h1 := hst2_get k k hkM hkn
      simp only [↓reduceIte] at h1
      rw [h1]
      have hlen : M[i0].length = n := hinv.rowlen _ (List.getElem_mem hi0M)
      have hlt_q : (M.getD i0 []).getD j0 0 < q := by
        have hmem := hinv.modM _ (List.getElem_mem hi0M) _
          (List.getElem_mem (by rw [hlen]; exact hj0n))
        simpa [List.getD_eq_getElem?_getD, hi0M, hlen, hj0n] using hmem
      exact Nat.mod_eq_of_lt hlt_q
    have hx0_pos : 0 < ((st2.1.getD k []).getD k 0) % q := by
      rw [hx0_eq]; exact Nat.pos_of_ne_zero hne0
    have hx0_lt : ((st2.1.getD k []).getD k 0) % q < q := Nat.mod_lt _ hqpos
    obtain ⟨hpv_eq, hpv_pos, hpv_lt, hpv_dvd_q, hcop_uInv, huInv_mul, hmin_dvd⟩ :=
      pivotParams_spec hp hq he hx0_pos hx0_lt
    set pars := pivotParams p q (((st2.1.getD k []).getD k 0) % q)
    set pv := pars.1
    set uInv := pars.2
    have hst2_min_dvd : ∀ i j, k ≤ i → i < M.length → k ≤ j → j < n →
        pv ∣ (st2.1.getD i []).getD j 0 := by
      intro i j hki hiM hkj hjn
      rw [hst2_get i j hiM hjn]
      let i' := if i = k then i0 else if i = i0 then k else i
      let j' := if j = k then j0 else if j = j0 then k else j
      have hki' : k ≤ i' := by dsimp only [i']; split_ifs <;> omega
      have hi'M : i' < M.length := by dsimp only [i']; split_ifs <;> omega
      have hkj' : k ≤ j' := by dsimp only [j']; split_ifs <;> omega
      have hj'n : j' < n := by dsimp only [j']; split_ifs <;> omega
      have hMi' : M[i'].length = n := hinv.rowlen _ (List.getElem_mem hi'M)
      have hylt : (M.getD i' []).getD j' 0 < q := by
        simpa [List.getD_eq_getElem?_getD, hi'M, hMi', hj'n] using
          hinv.modM _ (List.getElem_mem hi'M) _ (List.getElem_mem (by rw [hMi']; exact hj'n))
      exact hmin_dvd _ hylt fun hne => hx0_eq.symm ▸ hmin i' j' hki' hi'M hkj' hj'n hne
    set st3 := scaleRow q k uInv st2.1 st2.2
    have hst3M_len : st3.1.length = M.length := by simp [st3, scaleRow_eq, hst2M_len]
    have hst3b_len : st3.2.length = M.length := by simp [st3, scaleRow_eq, hst2b_len]
    have hst3_rowlen : ∀ row ∈ st3.1, row.length = n := by
      intro row hr
      simp only [st3, scaleRow_eq, List.mem_map] at hr
      obtain ⟨⟨rw0, _⟩, hrw0, rfl⟩ := hr
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hrw0
      rw [List.length_zipIdx] at hidx
      rw [List.getElem_zipIdx] at hget
      have hst_eq : st2.1[idx] = rw0 := congrArg Prod.fst hget
      have hrw_mem : rw0 ∈ st2.1 := by rw [← hst_eq]; exact List.getElem_mem hidx
      split <;> [simpa using hst2_rowlen _ hrw_mem; exact hst2_rowlen _ hrw_mem]
    have hst3_get (i j : ℕ) (hiM : i < M.length) (hjn : j < n) :
        (st3.1.getD i []).getD j 0 =
          if i = k then (uInv * (st2.1.getD i []).getD j 0) % q
          else (st2.1.getD i []).getD j 0 := by
      have hst3_i : i < st3.1.length := hst3M_len.symm ▸ hiM
      have hst2_i : i < st2.1.length := hst2M_len.symm ▸ hiM
      have hst2_len_i : st2.1[i].length = n := hst2_rowlen _ (List.getElem_mem hst2_i)
      have hget3 : st3.1.getD i [] = st3.1[i] := by simp [List.getD_eq_getElem?_getD, hst3_i]
      have hget2 : st2.1.getD i [] = st2.1[i] := by simp [List.getD_eq_getElem?_getD, hst2_i]
      rw [hget3, hget2]
      simp only [st3, scaleRow_eq]
      by_cases hik : i = k
      · subst hik
        rw [List.getElem_map, List.getElem_zipIdx]
        have hj_lt : j < st2.1[i].length := hst2_len_i.symm ▸ hjn
        simp only [Nat.zero_add, beq_self_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hj_lt, Option.map_some, Option.getD_some]
      · have hbeq : (i == k) = false := beq_false_of_ne hik
        rw [List.getElem_map, List.getElem_zipIdx]
        simp [hik, hbeq]
    have hst3_kk : (st3.1.getD k []).getD k 0 = pv := by
      rw [hst3_get k k hkM hkn, ite_eq_left rfl]
      have hlt : (st2.1.getD k []).getD k 0 < q := by
        have hk_len : (st2.1[k]'(hst2M_len.symm ▸ hkM)).length = n :=
          hst2_rowlen _ (List.getElem_mem (hst2M_len.symm ▸ hkM))
        simpa [List.getD_eq_getElem?_getD, hst2M_len.symm ▸ hkM, hk_len, hkn] using
          hst2_modM _ (List.getElem_mem (hst2M_len.symm ▸ hkM)) _
            (List.getElem_mem (by rw [hk_len]; exact hkn))
      rwa [← Nat.mod_eq_of_lt hlt]
    have hst3_zeros_lt : ∀ i j, i < M.length → j < n → i < k → j ≠ i →
        (st3.1.getD i []).getD j 0 = 0 := by
      intro i j hiM hjn hik hji
      rw [hst3_get i j hiM hjn, ite_eq_right (by omega)]
      exact hst2_zeros_lt i j (hst2M_len.symm ▸ hiM) hjn hik hji
    have hst3_zeros_ge : ∀ i j, i < M.length → j < n → k ≤ i → j < k →
        (st3.1.getD i []).getD j 0 = 0 := by
      intro i j hiM hjn hki hjk
      rw [hst3_get i j hiM hjn]
      split_ifs
      · rw [hst2_zeros_ge i j (hst2M_len.symm ▸ hiM) hjn hki hjk, mul_zero, Nat.zero_mod]
      · exact hst2_zeros_ge i j (hst2M_len.symm ▸ hiM) hjn hki hjk
    have hst3_k_dvd : ∀ j, k ≤ j → j < n → pv ∣ (st3.1.getD k []).getD j 0 := by
      intro j hkj hjn
      rw [hst3_get k j hkM hjn, ite_eq_left rfl]
      rw [Nat.mod_def]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right (hst2_min_dvd k j le_rfl hkM hkj hjn) uInv)
        (dvd_mul_of_dvd_left hpv_dvd_q _)
    set st4 := elimRows q pv k st3.1 st3.2
    have hst4M_len : st4.1.length = M.length := by simp [st4, elimRows_eq, hst3M_len]
    have hst4b_len : st4.2.length = M.length := by simp [st4, elimRows_eq, hst3b_len]
    have hst4_rowlen : ∀ row ∈ st4.1, row.length = n := by
      intro row hr
      simp only [st4, elimRows_eq, List.mem_map] at hr
      obtain ⟨⟨rw0, _⟩, hrw0, rfl⟩ := hr
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hrw0
      rw [List.length_zipIdx] at hidx
      rw [List.getElem_zipIdx] at hget
      have hst_eq : st3.1[idx] = rw0 := congrArg Prod.fst hget
      have hrw_mem : rw0 ∈ st3.1 := by rw [← hst_eq]; exact List.getElem_mem hidx
      split
      · rw [List.length_map, List.length_zip, hst3_rowlen _ hrw_mem]
        have hdk : (st3.1.getD k []).length = n := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hst3M_len]; exact hkM),
            Option.getD_some]
          exact hst3_rowlen _ (List.getElem_mem (by rw [hst3M_len]; exact hkM))
        rw [hdk, min_self]
      · exact hst3_rowlen _ hrw_mem
    have hst4_get (i j : ℕ) (hiM : i < M.length) (hjn : j < n) :
        (st4.1.getD i []).getD j 0 =
          if k < i then
            ((st3.1.getD i []).getD j 0 +
              (q - ((st3.1.getD i []).getD k 0 / pv) % q) * (st3.1.getD k []).getD j 0) % q
          else (st3.1.getD i []).getD j 0 := by
      have hk_len : (st3.1[k]'(hst3M_len.symm ▸ hkM)).length = n :=
        hst3_rowlen _ (List.getElem_mem (hst3M_len.symm ▸ hkM))
      have hi_len : (st3.1[i]'(hst3M_len.symm ▸ hiM)).length = n :=
        hst3_rowlen _ (List.getElem_mem (hst3M_len.symm ▸ hiM))
      have hget4 : st4.1.getD i [] = st4.1[i]'(hst4M_len.symm ▸ hiM) := by
        simp [List.getD_eq_getElem?_getD, hst4M_len.symm ▸ hiM]
      rw [hget4]
      simp only [st4, elimRows_eq]
      by_cases hki : k < i
      · rw [List.getElem_map, List.getElem_zipIdx]
        simp only [Nat.zero_add, hki, ↓reduceIte]
        have hzip_len : (st3.1[i].zip (st3.1.getD k [])).length = n := by
          simp [hi_len, hk_len, List.getD_eq_getElem?_getD, hst3M_len.symm ▸ hkM]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by rw [hzip_len]; exact hjn), Option.map_some,
          Option.getD_some, List.getElem_zip]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hst3M_len.symm ▸ hkM),
          List.getElem?_eq_getElem (hst3M_len.symm ▸ hiM), Option.getD_some,
          List.getElem?_eq_getElem (by rw [hi_len]; exact hjn),
          List.getElem?_eq_getElem (by rw [hk_len]; exact hjn),
          List.getElem?_eq_getElem (by rw [hi_len]; exact hkn)]
      · rw [List.getElem_map, List.getElem_zipIdx]
        simp [hki, List.getD_eq_getElem?_getD, hst3M_len.symm ▸ hiM]
    have hst4_col_zero : ∀ i, i < st4.1.length → i ≠ k → (st4.1.getD i []).getD k 0 = 0 := by
      intro i hiM hik
      rw [hst4M_len] at hiM
      by_cases hki : k < i
      · rw [hst4_get i k hiM hkn, ite_eq_left hki, hst3_kk]
        have hmik_dvd : pv ∣ (st3.1.getD i []).getD k 0 := by
          rw [hst3_get i k hiM hkn, ite_eq_right (by omega)]
          exact hst2_min_dvd i k hki.le hiM le_rfl hkn
        have hmik_lt : (st3.1.getD i []).getD k 0 < q := by
          rw [hst3_get i k hiM hkn, ite_eq_right (by omega)]
          have hi_len : (st2.1[i]'(hst2M_len.symm ▸ hiM)).length = n :=
            hst2_rowlen _ (List.getElem_mem (hst2M_len.symm ▸ hiM))
          simpa [List.getD_eq_getElem?_getD, hst2M_len.symm ▸ hiM, hi_len, hkn] using
            hst2_modM _ (List.getElem_mem (hst2M_len.symm ▸ hiM)) _
              (List.getElem_mem (by rw [hi_len]; exact hkn))
        have hd_lt : (st3.1.getD i []).getD k 0 / pv < q :=
          lt_of_le_of_lt (Nat.div_le_self _ _) hmik_lt
        rw [Nat.mod_eq_of_lt hd_lt]
        have hle_q : (st3.1.getD i []).getD k 0 / pv ≤ q := hd_lt.le
        calc ((st3.1.getD i []).getD k 0 + (q - (st3.1.getD i []).getD k 0 / pv) * pv) % q
            = (pv * ((st3.1.getD i []).getD k 0 / pv) +
                (q * pv - ((st3.1.getD i []).getD k 0 / pv) * pv)) % q := by
              rw [Nat.mul_div_cancel' hmik_dvd, Nat.sub_mul]
          _ = (q * pv) % q := by
              have hle : ((st3.1.getD i []).getD k 0 / pv) * pv ≤ q * pv :=
                Nat.mul_le_mul_right pv hle_q
              rw [mul_comm pv ((st3.1.getD i []).getD k 0 / pv), Nat.add_sub_of_le hle]
          _ = 0 := by simp
      · have hik' : i < k := by omega
        rw [hst4_get i k hiM hkn, ite_eq_right hki]
        exact hst3_zeros_lt i k hiM hkn hik' (by omega)
    have hst4_kk : (st4.1.getD k []).getD k 0 = pv := by
      rw [hst4_get k k hkM hkn, ite_eq_right (lt_irrefl k), hst3_kk]
    have hst4_k_dvd : ∀ j, k < j → j < n → pv ∣ (st4.1.getD k []).getD j 0 := by
      intro j hkj hjn
      rw [hst4_get k j hkM hjn, ite_eq_right (lt_irrefl k)]
      exact hst3_k_dvd j hkj.le hjn
    set st5 := (zeroRowTail k st4.1, st4.2)
    have hst5M_len : st5.1.length = M.length := by simp [st5, zeroRowTail_eq, hst4M_len]
    have hst5b_len : st5.2.length = M.length := by simpa [st5] using hst4b_len
    have hst5_rowlen : ∀ row ∈ st5.1, row.length = n := by
      intro row hr
      simp only [st5, zeroRowTail_eq, List.mem_map] at hr
      obtain ⟨⟨rw0, _⟩, hrw0, rfl⟩ := hr
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hrw0
      rw [List.length_zipIdx] at hidx
      rw [List.getElem_zipIdx] at hget
      have hst_eq : st4.1[idx] = rw0 := congrArg Prod.fst hget
      have hrw_mem : rw0 ∈ st4.1 := by rw [← hst_eq]; exact List.getElem_mem hidx
      split <;> [simpa using hst4_rowlen _ hrw_mem; exact hst4_rowlen _ hrw_mem]
    have hst5_get (i j : ℕ) (hiM : i < M.length) (hjn : j < n) :
        (st5.1.getD i []).getD j 0 =
          if i = k ∧ k < j then 0 else (st4.1.getD i []).getD j 0 := by
      have hi_len : (st4.1[i]'(hst4M_len.symm ▸ hiM)).length = n :=
        hst4_rowlen _ (List.getElem_mem (hst4M_len.symm ▸ hiM))
      have hget5 : st5.1.getD i [] = st5.1[i]'(hst5M_len.symm ▸ hiM) := by
        simp [List.getD_eq_getElem?_getD, hst5M_len.symm ▸ hiM]
      rw [hget5]
      by_cases hik : i = k
      · have hrow_i : st5.1[i]'(hst5M_len.symm ▸ hiM) =
            (st4.1[i]'(hst4M_len.symm ▸ hiM)).zipIdx.map
              fun px => if k < px.2 then 0 else px.1 := by
          simp [st5, zeroRowTail_eq, hik]
        rw [hrow_i]
        have hj_lt : j < (st4.1[i]'(hst4M_len.symm ▸ hiM)).length := hi_len.symm ▸ hjn
        have hst4_i : st4.1.getD i [] = st4.1[i]'(hst4M_len.symm ▸ hiM) := by
          simp [List.getD_eq_getElem?_getD, hst4M_len.symm ▸ hiM]
        rw [hst4_i, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx,
          List.getElem?_eq_getElem hj_lt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj_lt]
        simp only [Option.map_some, Nat.zero_add, Option.getD_some]
        by_cases hkj : k < j <;> simp [hik, hkj]
      · have hbeq : (i == k) = false := beq_false_of_ne hik
        simp only [st5, zeroRowTail_eq, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, hbeq,
          Bool.false_eq_true, ↓reduceIte, hik, false_and, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hst4M_len.symm ▸ hiM), Option.getD_some]
    have hst5_modM : ∀ row ∈ st5.1, ∀ x ∈ row, x < q := by
      intro row hr x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
      have hiM : i < M.length := hst5M_len ▸ hi
      have hjn : j < n := (hst5_rowlen _ (List.getElem_mem hi)) ▸ hj
      have hcell_eq : st5.1[i][j] = (st5.1.getD i []).getD j 0 := by
        simp [List.getD_eq_getElem?_getD, hi, hj]
      rw [hcell_eq, hst5_get i j hiM hjn]
      split_ifs
      · exact hqpos
      · rw [hst4_get i j hiM hjn]
        split_ifs
        · exact Nat.mod_lt _ hqpos
        · rw [hst3_get i j hiM hjn]
          split_ifs
          · exact Nat.mod_lt _ hqpos
          · have hi2_len : (st2.1[i]'(hst2M_len.symm ▸ hiM)).length = n :=
              hst2_rowlen _ (List.getElem_mem (hst2M_len.symm ▸ hiM))
            simpa [List.getD_eq_getElem?_getD, hst2M_len.symm ▸ hiM, hi2_len, hjn] using
              hst2_modM _ (List.getElem_mem (hst2M_len.symm ▸ hiM)) _
                (List.getElem_mem (by rw [hi2_len]; exact hjn))
    have hst5_modb : ∀ y ∈ st5.2, y < q := by
      intro y hy
      simp only [st5, st4, elimRows_eq, List.mem_map] at hy
      obtain ⟨⟨y0, _⟩, hy0, rfl⟩ := hy
      split
      · exact Nat.mod_lt _ hqpos
      · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hy0
        rw [List.length_zipIdx] at hidx
        rw [List.getElem_zipIdx] at hget
        have hst_eq : st3.2[idx] = y0 := congrArg Prod.fst hget
        have hy_mem : y0 ∈ st3.2 := by rw [← hst_eq]; exact List.getElem_mem hidx
        simp only [st3, scaleRow_eq, List.mem_map] at hy_mem
        obtain ⟨⟨y2, _⟩, hy2, rfl⟩ := hy_mem
        split
        · exact Nat.mod_lt _ hqpos
        · obtain ⟨idx2, hidx2, hget2⟩ := List.mem_iff_getElem.1 hy2
          rw [List.length_zipIdx] at hidx2
          rw [List.getElem_zipIdx] at hget2
          have hst_eq2 : st2.2[idx2] = y2 := congrArg Prod.fst hget2
          exact hst2_modb _ (by rw [← hst_eq2]; exact List.getElem_mem hidx2)
    have hst5_zeros_lt : ∀ i j, i < st5.1.length → j < n → i < k + 1 → j ≠ i →
        (st5.1.getD i []).getD j 0 = 0 := by
      intro i j hiM hjn hik hji
      rw [hst5M_len] at hiM
      rw [hst5_get i j hiM hjn]
      by_cases hik' : i = k
      · by_cases hkj : k < j
        · rw [ite_eq_left ⟨hik', hkj⟩]
        · have hjk : j < k := by omega
          rw [ite_eq_right (by omega), hik', hst4_get k j hkM hjn, ite_eq_right (lt_irrefl k)]
          exact hst3_zeros_ge k j hkM hjn le_rfl hjk
      · have hik_lt : i < k := by omega
        rw [ite_eq_right (fun h => hik' h.1), hst4_get i j hiM hjn, ite_eq_right (by omega)]
        exact hst3_zeros_lt i j hiM hjn hik_lt hji
    have hst5_zeros_ge : ∀ i j, i < st5.1.length → j < n → k + 1 ≤ i → j < k + 1 →
        (st5.1.getD i []).getD j 0 = 0 := by
      intro i j hiM hjn hki hjk
      rw [hst5M_len] at hiM
      rw [hst5_get i j hiM hjn, ite_eq_right (by omega)]
      by_cases hjk' : j = k
      · rw [hjk']
        exact hst4_col_zero i (hst4M_len.symm ▸ hiM) (by omega)
      · rw [hst4_get i j hiM hjn]
        have hki' : k < i := by omega
        rw [ite_eq_left hki']
        have hst3_ij : (st3.1.getD i []).getD j 0 = 0 :=
          hst3_zeros_ge i j hiM hjn hki'.le (by omega)
        have hst3_kj : (st3.1.getD k []).getD j 0 = 0 :=
          hst3_zeros_ge k j hkM hjn le_rfl (by omega)
        rw [hst3_ij, hst3_kj]
        simp
    have hsol_iff :
        (∃ x : Fin n → ZMod q, ModSysSol q n st5.1 st5.2 x) ↔
          (∃ x : Fin n → ZMod q, ModSysSol q n M b x) := by
      have h54 := zeroRowTail_sol_iff (q := q) (b := st4.2) (hst4M_len.symm ▸ hkM) hkn hst4_rowlen
        hst4_col_zero hst4_kk hst4_k_dvd
      have h43 : (∃ x : Fin n → ZMod q, ModSysSol q n st4.1 st4.2 x) ↔
          (∃ x : Fin n → ZMod q, ModSysSol q n st3.1 st3.2 x) :=
        exists_congr fun x => elimRows_sol_iff (hst3M_len.symm ▸ hkM) (by omega) hst3_rowlen x
      have h32 : (∃ x : Fin n → ZMod q, ModSysSol q n st3.1 st3.2 x) ↔
          (∃ x : Fin n → ZMod q, ModSysSol q n st2.1 st2.2 x) :=
        exists_congr fun x => scaleRow_sol_iff hcop_uInv (by omega) hst2_rowlen x
      have h21 := swapPivot_sol_iff (q := q) hinv.blen hinv.rowlen hkM hi0M hkn hj0n
      exact h54.trans (h43.trans (h32.trans h21))
    have hinv5 : DiagInv q n (k + 1) st5.1 st5.2 :=
      ⟨by omega, hst5_rowlen, hst5_modM, hst5_modb, hst5_zeros_lt, hst5_zeros_ge⟩
    exact ⟨trivial, hinv5, hsol_iff⟩

/-! ### Diagonal Check Completeness and Full Prime-Power Soundness -/

theorem checkDiag_eq_true_iff {q n : ℕ} (hq : 0 < q) {M : List (List ℕ)} {b : List ℕ}
    (hinv : DiagInv q n n M b) :
    checkDiag q M b = true ↔ ∃ x : Fin n → ZMod q, ModSysSol q n M b x := by
  have : NeZero q := ⟨hq.ne'⟩
  have hrow_eval (i : Fin M.length) (x : Fin n → ZMod q) :
      RowEvalMod q n M[i.1] x =
        if hi : i.1 < n then (M[i.1].getD i.1 0 : ZMod q) * x ⟨i.1, hi⟩ else 0 := by
    simp only [RowEvalMod]
    split_ifs with hin
    · have hi_mem : (⟨i.1, hin⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hzero : ∑ j ∈ Finset.univ.erase ⟨i.1, hin⟩, (M[i.1].getD j.1 0 : ZMod q) * x j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j.1 ≠ i.1 := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
        have hcell : M[i.1].getD j.1 0 = 0 := by
          have h := hinv.zeros_lt i.1 j.1 i.isLt j.isLt hin hne
          simpa [List.getD_eq_getElem?_getD] using h
        rw [hcell, Nat.cast_zero, zero_mul]
      rw [hzero, add_zero]
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hge : n ≤ i.1 := Nat.le_of_not_lt hin
      have hcell : M[i.1].getD j.1 0 = 0 := by
        have h := hinv.zeros_ge i.1 j.1 i.isLt j.isLt hge j.isLt
        simpa [List.getD_eq_getElem?_getD] using h
      rw [hcell, Nat.cast_zero, zero_mul]
  have hcheck_iff : checkDiag q M b = true ↔
      ∀ i : Fin M.length,
        if hi : i.1 < n then ∃ y : ZMod q, (M[i.1].getD i.1 0 : ZMod q) * y =
          (b.getD i.1 0 : ZMod q)
        else (0 : ZMod q) = (b.getD i.1 0 : ZMod q) := by
    simp only [checkDiag_eq, List.all_eq_true]
    constructor
    · intro h i
      have hi := h (M[i.1], i.1) (List.mem_zipIdx_iff_getElem?.2 (by simp))
      have hlen : M[i.1].length = n := hinv.rowlen _ (List.getElem_mem i.isLt)
      dsimp only at hi
      rw [hlen] at hi
      split_ifs with hin
      · rw [ite_eq_left hin, List.any_eq_true] at hi
        obtain ⟨y, hyq, hy⟩ := hi
        rw [List.mem_range] at hyq
        rw [beq_iff_eq] at hy
        refine ⟨(y : ZMod q), ?_⟩
        have hblt : b.getD i.1 0 < q := by
          simpa [List.getD_eq_getElem?_getD, i.isLt, hinv.blen] using
            hinv.modb _ (List.getElem_mem (by rw [hinv.blen]; exact i.isLt))
        have hcast := congrArg (fun z : ℕ => (z : ZMod q)) hy
        simpa [ZMod.natCast_mod, Nat.mod_eq_of_lt hblt] using hcast
      · rw [ite_eq_right hin, beq_iff_eq] at hi
        have hcast := congrArg (fun z : ℕ => (z : ZMod q)) hi
        simpa [ZMod.natCast_mod] using hcast.symm
    · intro h p hp
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
      have hp1 : M[p.2] = p.1 := hget
      have hlen : p.1.length = n := hinv.rowlen _ (hp1 ▸ List.getElem_mem hlt)
      have hi := h ⟨p.2, hlt⟩
      rw [hlen, ← hp1]
      split_ifs with hin
      · simp only [hin, ↓reduceDIte] at hi
        rw [List.any_eq_true]
        obtain ⟨y, hy⟩ := hi
        refine ⟨y.val, List.mem_range.2 (ZMod.val_lt y), beq_iff_eq.2 ?_⟩
        have hy_cast : (((M[p.2].getD p.2 0 % q) * y.val) % q : ℕ) =
            (((((M[p.2].getD p.2 0 : ZMod q) * y : ZMod q)).val)) := by
          simp [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
        have hblt : b.getD p.2 0 < q := by
          simpa [List.getD_eq_getElem?_getD, hlt, hinv.blen] using
            hinv.modb _ (List.getElem_mem (by rw [hinv.blen]; exact hlt))
        rw [hy_cast, hy, ZMod.val_natCast, Nat.mod_eq_of_lt hblt]
      · simp only [hin, ↓reduceDIte] at hi
        rw [beq_iff_eq]
        have := congrArg ZMod.val hi.symm
        simpa [ZMod.val_natCast] using this
  rw [hcheck_iff]
  constructor
  · intro h
    have hsol : ∀ j : Fin n,
        ∃ x : ZMod q, ∀ hj : j.1 < M.length,
          (M[j.1].getD j.1 0 : ZMod q) * x = (b.getD j.1 0 : ZMod q) := by
      intro j
      by_cases hjM : j.1 < M.length
      · have h1 := h ⟨j.1, hjM⟩
        simp only [j.isLt, ↓reduceDIte] at h1
        obtain ⟨y, hy⟩ := h1
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun hc => absurd hc hjM⟩
    choose x hx using hsol
    refine ⟨x, fun i => ?_⟩
    rw [hrow_eval i x]
    split_ifs with hin
    · exact hx ⟨i.1, hin⟩ i.isLt
    · have hi := h i
      simp only [hin, ↓reduceDIte] at hi
      exact hi
  · rintro ⟨x, hx⟩ i
    have hi := hx i
    rw [hrow_eval i x] at hi
    split_ifs with hin
    · simp only [hin, ↓reduceDIte] at hi
      exact ⟨x ⟨i.1, hin⟩, hi⟩
    · simp only [hin, ↓reduceDIte] at hi
      exact hi

theorem solveLinearModQ_eq_true_iff {p q e n : ℕ} (hp : p.Prime) (hq : q = p ^ e) (he : 1 ≤ e)
    {M : List (List ℕ)} {b : List ℕ} (hblen : b.length = M.length)
    (hrow : ∀ row ∈ M, row.length = n) :
    solveLinearModQ p q n M b = true ↔ ∃ x : Fin n → ZMod q, ModSysSol q n M b x := by
  have hq2 : 2 ≤ q := hq ▸ le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hqpos : 0 < q := by omega
  have hqnot2 : ¬ q < 2 := by omega
  rw [solveLinearModQ_eq]; dsimp only
  rw [ite_eq_right hqnot2]
  have htrace (t : ℕ) (ht : t ≤ n) :
      let st := (elimStep (p, q))^[t] (0, (M.map (·.map (· % q)), b.map (· % q)))
      st.1 = t ∧ DiagInv q n t st.2.1 st.2.2 ∧
        ((∃ x : Fin n → ZMod q, ModSysSol q n st.2.1 st.2.2 x) ↔
         (∃ x : Fin n → ZMod q, ModSysSol q n M b x)) := by
    induction t with
    | zero =>
      refine ⟨rfl, diagInv_init hqpos hblen hrow, ?_⟩
      exact exists_congr fun x => modSysSol_mod_iff q n M b x
    | succ t ih =>
      obtain ⟨hk, hinv, hsol⟩ := ih (Nat.le_of_succ_le ht)
      rw [Function.iterate_succ_apply']
      set st := (elimStep (p, q))^[t] (0, (M.map (·.map (· % q)), b.map (· % q)))
      have hst_eta : st = (t, st.2) := Prod.ext hk rfl
      rw [hst_eta]
      obtain ⟨hk', hinv', hstep_sol⟩ := diagInv_elimStep hp hq he (by omega : t < n) hinv
      exact ⟨hk', hinv', hstep_sol.trans hsol⟩
  obtain ⟨_, hinvn, hsoln⟩ := htrace n le_rfl
  exact (checkDiag_eq_true_iff hqpos hinvn).trans hsoln

/-! ### Full `ZMod d` Solver via Prime Powers and Chinese Remainder Theorem -/

/-- Decide solvability of linear system `M x = b` modulo `d ≥ 1` with `n` variables. -/
def solveLinearMod (d n : ℕ) (M : List (List ℕ)) (b : List ℕ) : Bool :=
  (primePowers d).all fun pq => solveLinearModQ pq.1 pq.2 n M b

@[fun_prop]
theorem computableInPolyTime_solveLinearMod :
    ComputableInPolyTime
      (fun r : (ℕ × ℕ) × (List (List ℕ) × List ℕ) =>
        solveLinearMod r.1.1 r.1.2 r.2.1 r.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encUnary)) (encList encUnary))) encBool := by
  unfold solveLinearMod
  let encIn := encPair (encPair encUnary encUnary)
    (encPair (encList (encList encUnary)) (encList encUnary))
  let encPQ := encPair encUnary encUnary
  let encMat := encPair (encList (encList encUnary)) (encList encUnary)
  let encStep := encPair encIn encPQ
  have hpp : ComputableInPolyTime (fun r : (ℕ × ℕ) × (List (List ℕ) × List ℕ) => primePowers r.1.1)
      encIn (encList encPQ) :=
    computableInPolyTime_primePowers.comp (fst' (fst (encPair encUnary encUnary) encMat))
  refine allWithInput hpp ?_
  have harg : ComputableInPolyTime
      (fun w : ((ℕ × ℕ) × (List (List ℕ) × List ℕ)) × (ℕ × ℕ) =>
        ((w.2, w.1.1.2), w.1.2))
      encStep (encPair (encPair encPQ encUnary) encMat) := by fun_prop
  exact (computableInPolyTime_solveLinearModQ.comp harg).of_enc_eq fun _ => by
    dsimp only [Function.comp_apply]

private theorem modSysSol_castHom {d q n : ℕ} (hq : q ∣ d) {M : List (List ℕ)} {b : List ℕ}
    {x : Fin n → ZMod d} (hx : ModSysSol d n M b x) :
    ModSysSol q n M b (fun j => ZMod.castHom hq (ZMod q) (x j)) := by
  intro i
  have hi := hx i
  have hmap := congrArg (ZMod.castHom hq (ZMod q)) hi
  simpa only [RowEvalMod, map_sum, map_mul, map_natCast] using hmap

theorem solveLinearMod_eq_true_iff {d n : ℕ} (hd : 1 ≤ d) {M : List (List ℕ)} {b : List ℕ}
    (hblen : b.length = M.length) (hrow : ∀ row ∈ M, row.length = n) :
    solveLinearMod d n M b = true ↔ ∃ x : Fin n → ZMod d, ModSysSol d n M b x := by
  obtain ⟨hprimes, hpair, hprod⟩ := primePowers_spec hd
  have hd_dvd (pq : ℕ × ℕ) (hpq : pq ∈ primePowers d) : pq.2 ∣ d := by
    rw [← hprod]
    exact List.dvd_prod (List.mem_map.2 ⟨pq, hpq, rfl⟩)
  have h_all : solveLinearMod d n M b = true ↔
      ∀ pq ∈ primePowers d, ∃ x : Fin n → ZMod pq.2, ModSysSol pq.2 n M b x := by
    simp only [solveLinearMod, List.all_eq_true]
    constructor
    · intro h pq hpq
      obtain ⟨hp, e, he, hq⟩ := hprimes pq hpq
      exact (solveLinearModQ_eq_true_iff hp hq he hblen hrow).1 (h pq hpq)
    · intro h pq hpq
      obtain ⟨hp, e, he, hq⟩ := hprimes pq hpq
      exact (solveLinearModQ_eq_true_iff hp hq he hblen hrow).2 (h pq hpq)
  rw [h_all]
  constructor
  · intro h
    choose x_pq hx_pq using fun pq : {pq // pq ∈ primePowers d} => h pq.1 pq.2
    let lift_val : Fin n → ℕ := fun v =>
      (Nat.chineseRemainderOfList
        (fun pq => if hpq : pq ∈ primePowers d then (x_pq ⟨pq, hpq⟩ v).val else 0)
        Prod.snd (primePowers d) hpair).1
    let X : Fin n → ZMod d := fun v => (lift_val v : ZMod d)
    have hX_cast (pq : ℕ × ℕ) (hpq : pq ∈ primePowers d) (v : Fin n) :
        ZMod.castHom (hd_dvd pq hpq) (ZMod pq.2) (X v) = x_pq ⟨pq, hpq⟩ v := by
      have hcong := (Nat.chineseRemainderOfList
        (fun pq => if hpq : pq ∈ primePowers d then (x_pq ⟨pq, hpq⟩ v).val else 0)
        Prod.snd (primePowers d) hpair).prop pq hpq
      simp only [hpq, ↓reduceDIte] at hcong
      have hcast : ((lift_val v : ℕ) : ZMod pq.2) = ((x_pq ⟨pq, hpq⟩ v).val : ZMod pq.2) := by
        rw [ZMod.natCast_eq_natCast_iff]
        exact hcong
      have hq0 : pq.2 ≠ 0 := by
        obtain ⟨hp, e, _, hq⟩ := hprimes pq hpq
        rw [hq]; exact pow_ne_zero e hp.ne_zero
      have : NeZero pq.2 := ⟨hq0⟩
      rw [show X v = (lift_val v : ZMod d) from rfl, map_natCast, hcast, ZMod.natCast_zmod_val]
    refine ⟨X, fun i => ?_⟩
    have hmod (pq : ℕ × ℕ) (hpq : pq ∈ primePowers d) :
        ZMod.castHom (hd_dvd pq hpq) (ZMod pq.2)
          (RowEvalMod d n M[i.1] X - (b.getD i.1 0 : ZMod d)) = 0 := by
      simp only [RowEvalMod, map_sub, map_sum, map_mul, map_natCast]
      have hsum : (∑ j : Fin n, (M[i.1].getD j.1 0 : ZMod pq.2) *
          ZMod.castHom (hd_dvd pq hpq) (ZMod pq.2) (X j)) =
          RowEvalMod pq.2 n M[i.1] (x_pq ⟨pq, hpq⟩) := by
        refine Finset.sum_congr rfl fun j _ => by rw [hX_cast pq hpq j]
      rw [hsum, hx_pq ⟨pq, hpq⟩ i, sub_self]
    have : NeZero d := ⟨by omega⟩
    let err : ZMod d := RowEvalMod d n M[i.1] X - (b.getD i.1 0 : ZMod d)
    have herr_mod : ∀ pq ∈ primePowers d, err.val ≡ 0 [MOD pq.2] := by
      intro pq hpq
      have h0 : ((err.val : ℕ) : ZMod pq.2) = (0 : ZMod pq.2) := by
        have := hmod pq hpq
        change ZMod.castHom (hd_dvd pq hpq) (ZMod pq.2) err = 0 at this
        rwa [← ZMod.natCast_zmod_val err, map_natCast] at this
      rw [← Nat.cast_zero (R := ZMod pq.2), ZMod.natCast_eq_natCast_iff] at h0
      exact h0
    have herr_d : err.val ≡ 0 [MOD d] := by
      have herr_prod := (Nat.modEq_list_map_prod_iff hpair).2 herr_mod
      rwa [hprod] at herr_prod
    have herr_lt : err.val < d := ZMod.val_lt err
    have herr0 : err.val = 0 := by
      have := herr_d
      rw [Nat.ModEq, Nat.mod_eq_of_lt herr_lt, Nat.zero_mod] at this
      exact this
    have : err = 0 := by rw [← ZMod.natCast_zmod_val err, herr0, Nat.cast_zero]
    exact sub_eq_zero.1 this
  · rintro ⟨X, hX⟩ pq hpq
    exact ⟨fun j => ZMod.castHom (hd_dvd pq hpq) (ZMod pq.2) (X j), modSysSol_castHom _ hX⟩

end CslibFrontier.ZModLinear
