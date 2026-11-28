module
public import CslibFrontier.Computability.Complexity.Problems.UnaryBinPacking.Defs

import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Structural Invariants and Active-Bin Extraction for Unary Bin Packing

Establishes counting identities (`sum_activeSyncCount_eq`, `filter_isSync_allDescsList_length`),
structural invariants (positive item weights, positive bins/capacity, tight total volume), and
active-bin remainder extraction with exact tag and slot sums (`buildCoreBP_stage1`,
`buildCoreBP_stage2`).
-/

public section

open Cslib Cslib.Complexity Cslib.Algorithms.Lean.BinPacking
open scoped List

namespace CslibFrontier.Complexity.UnaryBP

private theorem list_sum_le_length_mul {l : List ℕ} {c : ℕ} (h : ∀ x ∈ l, x ≤ c) :
    l.sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

private theorem list_sublist_sum_le {l₁ l₂ : List ℕ} (h : l₁ <+ l₂) : l₁.sum ≤ l₂.sum := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

/-- Sum of `activeSyncCount` over all `D = k * (k - 1)` directed edge indices equals the total
number of synchronization items `P * (2 * Le) + C * (2 * L)`. -/
theorem sum_activeSyncCount_eq {k L Le : ℕ} (hk3 : 3 ≤ k) :
    ((List.range (k * (k - 1))).map fun d => activeSyncCount k L Le (d % (k - 1))).sum =
      (undirPairsList k).length * (2 * Le) + k * (k - 2) * (2 * L) := by
  have hinner : ((List.range (k - 1)).map fun r => activeSyncCount k L Le r).sum =
      (k - 1) * Le + 2 * (k - 2) * L := by
    have hsplit : ∀ (l : List ℕ),
        (l.map fun r => activeSyncCount k L Le r).sum =
          (l.map fun _ => Le).sum +
          (l.map fun r => if 0 < r then L else 0).sum +
          (l.map fun r => if r + 1 < k - 1 then L else 0).sum := by
      intro l; induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, activeSyncCount] at ih ⊢; omega
    rw [hsplit]
    have h1 : ((List.range (k - 1)).map fun _ => Le).sum = (k - 1) * Le := by
      have haux : ∀ m, ((List.range m).map fun _ => Le).sum = m * Le := by
        intro m; induction m with
        | zero => simp
        | succ m _ => simp [List.range_succ]; ring
      exact haux (k - 1)
    have h2 : ((List.range (k - 1)).map fun r => if 0 < r then L else 0).sum = (k - 2) * L := by
      have haux : ∀ m, ((List.range (m + 1)).map fun r => if 0 < r then L else 0).sum = m * L := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih]
          simp; ring
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1]; exact haux (k - 2)
    have h3 : ((List.range (k - 1)).map fun r => if r + 1 < k - 1 then L else 0).sum =
        (k - 2) * L := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      rw [hk1, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton]
      simp only [lt_self_iff_false, ite_false, Nat.add_zero]
      have hcongr : ((List.range (k - 2)).map fun r => if r + 1 < k - 2 + 1 then L else 0) =
          (List.range (k - 2)).map fun _ => L :=
        List.map_congr_left fun r hr => by
          have := List.mem_range.mp hr; simp [show r + 1 < k - 2 + 1 by omega]
      rw [hcongr]
      have haux : ∀ m, ((List.range m).map fun _ => L).sum = m * L := by
        intro m; induction m with
        | zero => simp
        | succ m _ => simp [List.range_succ]; ring
      exact haux (k - 2)
    rw [h1, h2, h3]; ring
  have hmul_range : ∀ a b, List.range (a * b) =
      (List.range a).flatMap fun i => (List.range b).map fun r => i * b + r := by
    intro a b; induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]
  rw [hmul_range k (k - 1), List.map_flatMap]
  have hblock : ∀ i, (((List.range (k - 1)).map fun r => i * (k - 1) + r).map
      fun d => activeSyncCount k L Le (d % (k - 1))).sum = (k - 1) * Le + 2 * (k - 2) * L := by
    intro i; rw [List.map_map]
    rw [List.map_congr_left (g := fun r => activeSyncCount k L Le r) fun r hr => by
      simp only [Function.comp_apply]
      rw [Nat.mul_comm i (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (List.mem_range.mp hr)]]
    exact hinner
  have hout : ∀ (l : List ℕ), (l.flatMap fun i =>
      ((List.range (k - 1)).map fun r => i * (k - 1) + r).map
        fun d => activeSyncCount k L Le (d % (k - 1))).sum =
      l.length * ((k - 1) * Le + 2 * (k - 2) * L) := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.sum_append, hblock i, ih, List.length_cons]
      ring
  rw [hout, List.length_range]
  have hP_eq := two_mul_undirPairsList_length k
  nlinarith

/-- Total number of synchronization descriptors in `allDescsList`. -/
theorem filter_isSync_allDescsList_length (D m P Le C L : ℕ) :
    ((allDescsList D m P Le C L).filter ItemDesc.isSync).length = P * (2 * Le) + C * (2 * L) := by
  have h1 : ∀ a b (mk : ℕ → ℕ → Bool → ItemDesc),
      (∀ x y pol, (mk x y pol).isSync = true) →
      (((List.range a).flatMap fun x =>
          (List.range b).flatMap fun y => [mk x y true, mk x y false]).filter
        ItemDesc.isSync).length = a * (2 * b) := by
    intro a b mk hmk
    rw [List.filter_eq_self.mpr fun z hz => by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz
      obtain ⟨x, _, y, _, rfl | rfl⟩ := hz <;> exact hmk ..]
    have hin : ∀ x, ((List.range b).flatMap fun y => [mk x y true, mk x y false]).length =
        2 * b := by
      intro x; have haux : ∀ (l : List ℕ),
          (l.flatMap fun y => [mk x y true, mk x y false]).length = 2 * l.length := by
        intro l; induction l with
        | nil => simp
        | cons _ tl ih => simp [List.flatMap_cons, ih]; omega
      simpa using haux (List.range b)
    have hout : ∀ (l : List ℕ),
        (l.flatMap fun x => (List.range b).flatMap fun y => [mk x y true, mk x y false]).length =
          l.length * (2 * b) := by
      intro l; induction l with
      | nil => simp
      | cons x tl ih => simp [List.flatMap_cons, hin x, ih, Nat.succ_mul]; omega
    simpa using hout (List.range a)
  dsimp only [allDescsList, allNonFillerDescs]
  simp only [List.filter_append, List.length_append]
  have hz1 : (((List.range D).map ItemDesc.actFiller).filter ItemDesc.isSync) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; simp [ItemDesc.isSync]
  have hz2 : (([ItemDesc.gbFiller]).filter ItemDesc.isSync) = [] := by decide
  have hz3 : (((List.range D).flatMap fun d =>
      (List.range m).map fun e => ItemDesc.edgeItem d e).filter ItemDesc.isSync) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨_, _, _, _, rfl⟩ := hx; simp [ItemDesc.isSync]
  rw [hz1, hz2, hz3, h1 P Le ItemDesc.edgeSync (fun _ _ _ => rfl),
    h1 C L ItemDesc.linkSync (fun _ _ _ => rfl)]
  simp

/-! ### Top-level Helpers for `buildCoreBP` Analysis -/

/-- Slot-A component of a non-filler descriptor. -/
@[expose] def cSlotA (k n : ℕ) (pairs : List (ℕ × ℕ)) : ItemDesc → ℕ
  | .edgeItem d e =>
      let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
      let uv := pairs.getD e (0, 0); let u := if i < j then uv.1 else uv.2
      slotAVal n.size r (k - 1) u
  | .linkSync c b true => if (c % (k - 2)) % 2 = 0 then 5 ^ b else 0
  | _ => 0

/-- Slot-B component of a non-filler descriptor. -/
@[expose] def cSlotB (k n : ℕ) (pairs : List (ℕ × ℕ)) : ItemDesc → ℕ
  | .edgeItem d e =>
      let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
      let uv := pairs.getD e (0, 0); let u := if i < j then uv.1 else uv.2
      slotBVal n.size r (k - 1) u
  | .linkSync c b true => if (c % (k - 2)) % 2 = 1 then 5 ^ b else 0
  | _ => 0

/-- Slot-E component of a non-filler descriptor. -/
@[expose] def cSlotE (k : ℕ) (pairs : List (ℕ × ℕ)) : ItemDesc → ℕ
  | .edgeItem d e =>
      let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
      if i < j then enc5 pairs.length.size e else enc5Compl pairs.length.size e
  | .edgeSync _ b true => 5 ^ b
  | _ => 0

/-- Tag index of a non-filler descriptor. -/
@[expose] def cTagIdx (k : ℕ) : ItemDesc → ℕ
  | .edgeItem d _ => d
  | .edgeSync p _ _ => k * (k - 1) + p
  | .linkSync c _ _ => k * (k - 1) + (undirPairsList k).length + c
  | _ => 0

/-- Expected tag multiplicity of tag `t` in active bin `d`. -/
@[expose] def cTargetTagCoeff (k n : ℕ) (pairs : List (ℕ × ℕ)) (d t : ℕ) : ℕ :=
  let D := k * (k - 1)
  let P := (undirPairsList k).length
  let L := n.size
  let Le := pairs.length.size
  let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
  let p := (undirPairsList k).idxOf (min i j, max i j)
  (if t = d then 1 else 0) +
  (if t = D + p then Le else 0) +
  (if 0 < r ∧ t = D + P + (i * (k - 2) + (r - 1)) then L else 0) +
  (if r + 1 < k - 1 ∧ t = D + P + (i * (k - 2) + r) then L else 0)

/-- Non-filler item weight function matching `buildCoreBP`. -/
@[expose] def cNFWeight (k n : ℕ) (pairs : List (ℕ × ℕ)) : ItemDesc → ℕ
  | .edgeItem d e =>
      let m := pairs.length; let L := n.size; let Le := m.size
      let D := k * (k - 1); let P := (undirPairsList k).length; let C := k * (k - 2)
      let Mtag := D + P + C; let Rtag := 2 * L + Le + 4
      let BA := Rtag * 5 ^ L; let BB := Rtag * 5 ^ L; let BE := Rtag * 5 ^ Le
      let Mdata := BA * BB * BE; let Mlow := Rtag ^ Mtag * Mdata
      let Nsync := P * (2 * Le) + C * (2 * L); let Wsync := (Nsync + 2) * Mlow
      let Wedge := (D + 2) * (Nsync + 2) * Wsync
      let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
      let uv := pairs.getD e (0, 0); let u := if i < j then uv.1 else uv.2
      let se := if i < j then enc5 Le e else enc5Compl Le e
      Wedge + Rtag ^ d * Mdata +
        packData BA BB (slotAVal L r (k - 1) u) (slotBVal L r (k - 1) u) se
  | .edgeSync p b pol =>
      let m := pairs.length; let L := n.size; let Le := m.size
      let D := k * (k - 1); let P := (undirPairsList k).length; let C := k * (k - 2)
      let Mtag := D + P + C; let Rtag := 2 * L + Le + 4
      let BA := Rtag * 5 ^ L; let BB := Rtag * 5 ^ L; let BE := Rtag * 5 ^ Le
      let Mdata := BA * BB * BE; let Mlow := Rtag ^ Mtag * Mdata
      let Nsync := P * (2 * Le) + C * (2 * L); let Wsync := (Nsync + 2) * Mlow
      Wsync + Rtag ^ (D + p) * Mdata + (if pol then packData BA BB 0 0 (5 ^ b) else 0)
  | .linkSync c b pol =>
      let m := pairs.length; let L := n.size; let Le := m.size
      let D := k * (k - 1); let P := (undirPairsList k).length; let C := k * (k - 2)
      let Mtag := D + P + C; let Rtag := 2 * L + Le + 4
      let BA := Rtag * 5 ^ L; let BB := Rtag * 5 ^ L; let BE := Rtag * 5 ^ Le
      let Mdata := BA * BB * BE; let Mlow := Rtag ^ Mtag * Mdata
      let Nsync := P * (2 * Le) + C * (2 * L); let Wsync := (Nsync + 2) * Mlow
      let r := c % (k - 2)
      let dval := if r % 2 = 0 then packData BA BB (5 ^ b) 0 0 else packData BA BB 0 (5 ^ b) 0
      Wsync + Rtag ^ (D + P + c) * Mdata + (if pol then dval else 0)
  | _ => 0

/-- Non-filler weight list matching `buildCoreBP`. -/
@[expose] def cNonFiller (k n : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  (allNonFillerDescs (k * (k - 1)) pairs.length (undirPairsList k).length
    pairs.length.size (k * (k - 2)) n.size).map (cNFWeight k n pairs)

/-- Total non-filler weight matching `buildCoreBP`. -/
@[expose] def cSall (k n : ℕ) (pairs : List (ℕ × ℕ)) : ℕ :=
  (cNonFiller k n pairs).sum

/-- Bin capacity matching `buildCoreBP`. -/
@[expose] def cB (k n : ℕ) (pairs : List (ℕ × ℕ)) : ℕ :=
  2 * cSall k n pairs + 1

/-- Target non-filler load of active bin `d`. -/
@[expose] def cActiveTarget (k n : ℕ) (pairs : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  let m := pairs.length; let L := n.size; let Le := m.size
  let D := k * (k - 1); let P := (undirPairsList k).length; let C := k * (k - 2)
  let Mtag := D + P + C; let Rtag := 2 * L + Le + 4
  let BA := Rtag * 5 ^ L; let BB := Rtag * 5 ^ L; let BE := Rtag * 5 ^ Le
  let Mdata := BA * BB * BE; let Mlow := Rtag ^ Mtag * Mdata
  let Nsync := P * (2 * Le) + C * (2 * L); let Wsync := (Nsync + 2) * Mlow
  let Wedge := (D + 2) * (Nsync + 2) * Wsync
  let r := d % (k - 1)
  let dataT := packData BA BB (slotATarget L r (k - 1)) (slotBTarget L r (k - 1)) (ones5 Le)
  Wedge + activeSyncCount k L Le r * Wsync + targetTagVal k L Le Rtag d * Mdata + dataT

/-- List of active bin target loads. -/
@[expose] def cActiveTargets (k n : ℕ) (pairs : List (ℕ × ℕ)) : List ℕ :=
  (List.range (k * (k - 1))).map (cActiveTarget k n pairs)

/-- Full item weight function matching `buildCoreBP`. -/
@[expose] def cWeight (k n : ℕ) (pairs : List (ℕ × ℕ)) : ItemDesc → ℕ
  | .actFiller d => cB k n pairs - cActiveTarget k n pairs d
  | .gbFiller => cB k n pairs - (cSall k n pairs - (cActiveTargets k n pairs).sum)
  | x => cNFWeight k n pairs x

/-- Descriptor list matching `buildCoreBP`. -/
@[expose] def cAllDescs (k n : ℕ) (pairs : List (ℕ × ℕ)) : List ItemDesc :=
  allDescsList (k * (k - 1)) pairs.length (undirPairsList k).length
    pairs.length.size (k * (k - 2)) n.size

/-- Definitional bridge between `buildCoreBP` and the top-level helpers. -/
theorem buildCoreBP_eq_core (k n : ℕ) (pairs : List (ℕ × ℕ)) :
    buildCoreBP k n pairs =
      ⟨(cAllDescs k n pairs).map (cWeight k n pairs), k * (k - 1) + 1, cB k n pairs⟩ := rfl

/-! ### Stage 1: Structural Invariants and Numeric Hierarchy -/

/-- Stage 1: numeric hierarchy, positivity, and tight total volume of `buildCoreBP`. -/
theorem buildCoreBP_stage1 {k n : ℕ} {pairs : List (ℕ × ℕ)}
    (hk3 : 3 ≤ k)
    (hm_ge : k * (k - 1) / 2 ≤ pairs.length) :
    let m := pairs.length; let L := n.size; let Le := m.size
    let D := k * (k - 1); let P := (undirPairsList k).length; let C := k * (k - 2)
    let Mtag := D + P + C; let Rtag := 2 * L + Le + 4
    let BA := Rtag * 5 ^ L; let BB := Rtag * 5 ^ L; let BE := Rtag * 5 ^ Le
    let Mdata := BA * BB * BE; let Mlow := Rtag ^ Mtag * Mdata
    let Nsync := P * (2 * Le) + C * (2 * L); let Wsync := (Nsync + 2) * Mlow
    let Wedge := (D + 2) * (Nsync + 2) * Wsync
    (∀ x ∈ allNonFillerDescs D m P Le C L,
      cNFWeight k n pairs x =
        (if x.isEdgeItem then Wedge else Wsync) +
        Rtag ^ (cTagIdx k x) * Mdata +
        packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x) ∧
      cTagIdx k x < Mtag ∧ cSlotA k n pairs x < 5 ^ L ∧
      cSlotB k n pairs x < 5 ^ L ∧ cSlotE k pairs x < 5 ^ Le) ∧
    (∀ x ∈ allNonFillerDescs D m P Le C L,
      Rtag ^ (cTagIdx k x) * Mdata +
        packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x) < Mlow) ∧
    (∀ d < D, targetTagVal k L Le Rtag d =
      ((List.range Mtag).map fun t => cTargetTagCoeff k n pairs d t * Rtag ^ t).sum) ∧
    (∀ d t, cTargetTagCoeff k n pairs d t < Rtag) ∧
    (∀ d < D, targetTagVal k L Le Rtag d * Mdata +
      packData BA BB (slotATarget L (d % (k - 1)) (k - 1))
        (slotBTarget L (d % (k - 1)) (k - 1)) (ones5 Le) < Mlow) ∧
    (∀ d < D, cActiveTarget k n pairs d < Wedge + (Nsync + 1) * Wsync) ∧
    (∀ d < D, cActiveTarget k n pairs d < cSall k n pairs) ∧
    ((D + 1) * ((Nsync + 1) * Wsync) < Wedge) ∧
    (∀ s ∈ (cAllDescs k n pairs).map (cWeight k n pairs), 1 ≤ s) ∧
    ((cAllDescs k n pairs).map (cWeight k n pairs)).sum = (D + 1) * cB k n pairs := by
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
  have hm_ge3 : 3 ≤ m := by
    have : 6 ≤ k * (k - 1) := Nat.mul_le_mul hk3 (by omega : 2 ≤ k - 1); omega
  have hD_pos : 6 ≤ D := Nat.mul_le_mul hk3 (by omega : 2 ≤ k - 1)
  have h5L_pos : 1 ≤ 5 ^ L := Nat.one_le_pow L 5 (by decide)
  have h5Le_pos : 1 ≤ 5 ^ Le := Nat.one_le_pow Le 5 (by decide)
  have hMdata_pos : 1 ≤ Mdata :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h5L_pos) (Nat.mul_pos (by omega) h5L_pos))
      (Nat.mul_pos (by omega) h5Le_pos)
  have hMlow_pos : 1 ≤ Mlow := Nat.mul_pos (Nat.one_le_pow Mtag Rtag (by omega)) hMdata_pos
  have hWsync_pos : 1 ≤ Wsync := Nat.mul_pos (by omega) hMlow_pos
  have hWedge_pos : 1 ≤ Wedge := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hWsync_pos
  have hnf_decomp : ∀ x ∈ allNonFillerDescs D m P Le C L,
      cNFWeight k n pairs x =
        (if x.isEdgeItem then Wedge else Wsync) +
        Rtag ^ (cTagIdx k x) * Mdata +
        packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x) ∧
      cTagIdx k x < Mtag ∧ cSlotA k n pairs x < 5 ^ L ∧
      cSlotB k n pairs x < 5 ^ L ∧ cSlotE k pairs x < 5 ^ Le := by
    intro x hx
    rcases mem_allNonFillerDescs_iff.mp hx with ⟨d, hd, e, he, rfl⟩ |
      ⟨p, hp, b, hb, pol, rfl⟩ | ⟨c, hc, b, hb, pol, rfl⟩
    · refine ⟨rfl, by dsimp [cTagIdx]; omega, slotAVal_lt .., slotBVal_lt .., ?_⟩
      dsimp only [cSlotE]; split_ifs
      · exact enc5_lt_five_pow Le e
      · exact enc5Compl_lt_five_pow Le e
    · refine ⟨?_, by dsimp [cTagIdx]; omega, h5L_pos, h5L_pos, ?_⟩
      · cases pol <;> simp [cNFWeight, ItemDesc.isEdgeItem, cTagIdx, cSlotA, cSlotB, cSlotE,
          packData, Mdata, BA, BB, BE, Wsync, Nsync, Mlow, Rtag, Mtag, D, P, C, L, Le, m]
      · cases pol
        · exact h5Le_pos
        · exact Nat.pow_lt_pow_right (by decide) hb
    · refine ⟨?_, by dsimp [cTagIdx]; omega, ?_, ?_, h5Le_pos⟩
      · cases pol
        · simp [cNFWeight, ItemDesc.isEdgeItem, cTagIdx, cSlotA, cSlotB, cSlotE, packData,
            Mdata, BA, BB, BE, Wsync, Nsync, Mlow, Rtag, Mtag, D, P, C, L, Le, m]
        · dsimp only [cNFWeight, ItemDesc.isEdgeItem, cTagIdx, cSlotA, cSlotB, cSlotE]
          by_cases hr2 : (c % (k - 2)) % 2 = 0
          · simp [hr2, packData, Mdata, BA, BB, BE, Wsync, Nsync, Mlow, Rtag, Mtag, D, P, C,
              L, Le, m]
          · have hr1 : (c % (k - 2)) % 2 = 1 := by omega
            simp [hr1, packData, Mdata, BA, BB, BE, Wsync, Nsync, Mlow, Rtag, Mtag, D, P, C,
              L, Le, m]
      · cases pol
        · exact h5L_pos
        · dsimp [cSlotA]; split_ifs
          · exact Nat.pow_lt_pow_right (by decide) hb
          · exact h5L_pos
      · cases pol
        · exact h5L_pos
        · dsimp [cSlotB]; split_ifs
          · exact Nat.pow_lt_pow_right (by decide) hb
          · exact h5L_pos
  have hnf_low_lt : ∀ x ∈ allNonFillerDescs D m P Le C L,
      Rtag ^ (cTagIdx k x) * Mdata +
        packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x) < Mlow := by
    intro x hx
    obtain ⟨_, htag, ha, hb, he⟩ := hnf_decomp x hx
    have hpd : packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x) <
        Mdata :=
      packData_lt (lt_of_lt_of_le ha (Nat.le_mul_of_pos_left _ (by omega)))
        (lt_of_lt_of_le hb (Nat.le_mul_of_pos_left _ (by omega)))
        (lt_of_lt_of_le he (Nat.le_mul_of_pos_left _ (by omega)))
    have hmul : (Rtag ^ (cTagIdx k x) + 1) * Mdata ≤ Mlow :=
      Nat.mul_le_mul_right Mdata (Nat.pow_lt_pow_right (by omega) htag)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have htargetTag_eq : ∀ d < D,
      targetTagVal k L Le Rtag d =
        ((List.range Mtag).map fun t => cTargetTagCoeff k n pairs d t * Rtag ^ t).sum := by
    intro d hd
    set i := d / (k - 1); set r := d % (k - 1); set j := nbrAt i r
    have hi_lt : i < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hr_lt : r < k - 1 := Nat.mod_lt d (by omega)
    have hj_lt : j < k := nbrAt_lt hr_lt
    have hij_ne : i ≠ j := (nbrAt_ne i r).symm
    have hp_lt : (undirPairsList k).idxOf (min i j, max i j) < P :=
      List.idxOf_lt_length_of_mem (mem_undirPairsList_iff.mpr ⟨by omega, by omega⟩)
    set p := (undirPairsList k).idxOf (min i j, max i j)
    have hc1_lt : i * (k - 2) + (r - 1) < C := by
      calc i * (k - 2) + (r - 1) < i * (k - 2) + (k - 2) := by omega
        _ = (i + 1) * (k - 2) := by ring
        _ ≤ k * (k - 2) := Nat.mul_le_mul_right _ hi_lt
    have hc2_lt : r + 1 < k - 1 → i * (k - 2) + r < C := fun h => by
      calc i * (k - 2) + r < i * (k - 2) + (k - 2) := by omega
        _ = (i + 1) * (k - 2) := by ring
        _ ≤ k * (k - 2) := Nat.mul_le_mul_right _ hi_lt
    dsimp only [cTargetTagCoeff, targetTagVal]
    rw [baseR_sum_add, baseR_sum_add, baseR_sum_add,
      baseR_single Rtag Mtag d 1 (by omega), Nat.one_mul,
      baseR_single Rtag Mtag (D + p) Le (by omega)]
    have h3 : ((List.range Mtag).map fun t =>
        (if 0 < r ∧ t = D + P + (i * (k - 2) + (r - 1)) then L else 0) * Rtag ^ t).sum =
        if 0 < r then L * Rtag ^ (D + P + (i * (k - 2) + (r - 1))) else 0 := by
      by_cases hr0 : 0 < r
      · simp only [hr0, true_and, ite_true]; exact baseR_single Rtag Mtag _ L (by omega)
      · simp [hr0]
    have h4 : ((List.range Mtag).map fun t =>
        (if r + 1 < k - 1 ∧ t = D + P + (i * (k - 2) + r) then L else 0) * Rtag ^ t).sum =
        if r + 1 < k - 1 then L * Rtag ^ (D + P + (i * (k - 2) + r)) else 0 := by
      by_cases hr1 : r + 1 < k - 1
      · simp only [hr1, true_and, ite_true]
        have := hc2_lt hr1; exact baseR_single Rtag Mtag _ L (by omega)
      · simp [hr1]
    rw [h3, h4]
  have htargetTagCoeff_lt : ∀ d t, cTargetTagCoeff k n pairs d t < Rtag := by
    intro d t
    have heq : cTargetTagCoeff k n pairs d t =
        (if t = d then 1 else 0) +
        (if t = D + (undirPairsList k).idxOf
          (min (d / (k - 1)) (nbrAt (d / (k - 1)) (d % (k - 1))),
           max (d / (k - 1)) (nbrAt (d / (k - 1)) (d % (k - 1)))) then Le else 0) +
        (if 0 < d % (k - 1) ∧ t = D + P + (d / (k - 1) * (k - 2) + (d % (k - 1) - 1))
          then L else 0) +
        (if d % (k - 1) + 1 < k - 1 ∧ t = D + P + (d / (k - 1) * (k - 2) + d % (k - 1))
          then L else 0) := rfl
    rw [heq]; split_ifs <;> omega
  have htargetTag_lt : ∀ d < D, targetTagVal k L Le Rtag d < Rtag ^ Mtag := by
    intro d hd; rw [htargetTag_eq d hd]
    exact baseR_sum_lt (by omega) Mtag (cTargetTagCoeff k n pairs d)
      fun t _ => htargetTagCoeff_lt d t
  have htarget_low_lt : ∀ d < D,
      targetTagVal k L Le Rtag d * Mdata +
        packData BA BB (slotATarget L (d % (k - 1)) (k - 1))
          (slotBTarget L (d % (k - 1)) (k - 1)) (ones5 Le) < Mlow := by
    intro d hd
    have ht := htargetTag_lt d hd
    have hdT : packData BA BB (slotATarget L (d % (k - 1)) (k - 1))
        (slotBTarget L (d % (k - 1)) (k - 1)) (ones5 Le) < Mdata :=
      packData_lt (lt_of_lt_of_le (slotATarget_lt ..) (Nat.le_mul_of_pos_left _ (by omega)))
        (lt_of_lt_of_le (slotBTarget_lt ..) (Nat.le_mul_of_pos_left _ (by omega)))
        (lt_of_lt_of_le (ones5_lt_five_pow Le) (Nat.le_mul_of_pos_left _ (by omega)))
    have hmul : (targetTagVal k L Le Rtag d + 1) * Mdata ≤ Mlow :=
      Nat.mul_le_mul_right Mdata ht
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hsync_le_Nsync : ∀ r, activeSyncCount k L Le r ≤ Nsync := by
    intro r
    have hP_pos : 1 ≤ P := List.length_pos_iff.mpr
      (List.ne_nil_of_mem ((mem_undirPairsList_iff (k := k) (i := 0) (j := 1)).mpr
        ⟨by omega, by omega⟩))
    have hC_ge : 2 ≤ C := by
      have : 3 ≤ k * (k - 2) := Nat.mul_le_mul hk3 (by omega : 1 ≤ k - 2); omega
    unfold activeSyncCount
    have h1 : Le ≤ P * (2 * Le) := by nlinarith
    have h2 : 2 * L ≤ C * (2 * L) := by nlinarith
    split_ifs <;> omega
  have hact_eq : ∀ d, cActiveTarget k n pairs d =
      Wedge + activeSyncCount k L Le (d % (k - 1)) * Wsync +
        targetTagVal k L Le Rtag d * Mdata +
        packData BA BB (slotATarget L (d % (k - 1)) (k - 1))
          (slotBTarget L (d % (k - 1)) (k - 1)) (ones5 Le) := fun _ => rfl
  have htarget_lt_Wedge : ∀ d < D, cActiveTarget k n pairs d < Wedge + (Nsync + 1) * Wsync := by
    intro d hd; rw [hact_eq d]
    have hlow := htarget_low_lt d hd
    have hlow_Wsync : Mlow ≤ Wsync := Nat.le_mul_of_pos_left _ (by omega)
    have hs := Nat.mul_le_mul_right Wsync (hsync_le_Nsync (d % (k - 1)))
    have hstep : (Nsync + 1) * Wsync = Nsync * Wsync + Wsync := by ring
    omega
  have hSall_ge : 3 * D * Wedge ≤ cSall k n pairs := by
    have hSall_eq : cSall k n pairs =
        ((allNonFillerDescs D m P Le C L).map (cNFWeight k n pairs)).sum := rfl
    rw [hSall_eq]
    dsimp only [allNonFillerDescs]
    simp only [List.map_append, List.sum_append]
    have h1 : D * m * Wedge ≤
        (((List.range D).flatMap fun d => (List.range m).map fun e => ItemDesc.edgeItem d e).map
          (cNFWeight k n pairs)).sum := by
      rw [List.map_flatMap]
      have hin : ∀ d, m * Wedge ≤
          (((List.range m).map fun e => ItemDesc.edgeItem d e).map (cNFWeight k n pairs)).sum := by
        intro d; rw [List.map_map]
        have haux : ∀ (l : List ℕ), l.length * Wedge ≤
            (l.map (cNFWeight k n pairs ∘ ItemDesc.edgeItem d)).sum := by
          intro l; induction l with
          | nil => simp
          | cons e tl ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, Function.comp_apply,
              Nat.succ_mul]
            have hge : Wedge ≤ cNFWeight k n pairs (ItemDesc.edgeItem d e) :=
              Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
            omega
        simpa using haux (List.range m)
      have hout : ∀ (l : List ℕ), l.length * (m * Wedge) ≤
          (l.flatMap fun d => ((List.range m).map fun e => ItemDesc.edgeItem d e).map
            (cNFWeight k n pairs)).sum := by
        intro l; induction l with
        | nil => simp
        | cons d ds ih =>
          simp only [List.length_cons, List.flatMap_cons, List.sum_append, Nat.succ_mul]
          have hd := hin d; omega
      simpa [Nat.mul_assoc] using hout (List.range D)
    have h2 : 3 * D * Wedge ≤ D * m * Wedge := by
      calc 3 * D * Wedge = D * 3 * Wedge := by ring
        _ ≤ D * m * Wedge := Nat.mul_le_mul_right Wedge (Nat.mul_le_mul_left D hm_ge3)
    omega
  have hWedge_gt_sync : (D + 1) * ((Nsync + 1) * Wsync) < Wedge := by
    have h1 : (D + 1) * ((Nsync + 1) * Wsync) < (D + 2) * ((Nsync + 2) * Wsync) :=
      Nat.mul_lt_mul_of_lt_of_lt (by omega)
        (Nat.mul_lt_mul_of_pos_right (by omega) hWsync_pos)
    have h2 : (D + 2) * ((Nsync + 2) * Wsync) = Wedge := by dsimp [Wedge]; ring
    omega
  have hactiveTargets_sum_lt : (cActiveTargets k n pairs).sum < (D + 1) * Wedge := by
    have hbound : ∀ x ∈ cActiveTargets k n pairs, x ≤ Wedge + (Nsync + 1) * Wsync := by
      intro x hx; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      exact (htarget_lt_Wedge d (List.mem_range.mp hd)).le
    have hnsmul : (cActiveTargets k n pairs).sum ≤
        (cActiveTargets k n pairs).length * (Wedge + (Nsync + 1) * Wsync) :=
      list_sum_le_length_mul hbound
    have hlen : (cActiveTargets k n pairs).length = D := by simp [cActiveTargets, D]
    rw [hlen, Nat.mul_add] at hnsmul
    have hstep : D * ((Nsync + 1) * Wsync) < Wedge := by
      have : D * ((Nsync + 1) * Wsync) ≤ (D + 1) * ((Nsync + 1) * Wsync) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hdw : D * Wedge + Wedge = (D + 1) * Wedge := by ring
    omega
  have htarget_lt_Sall : ∀ d < D, cActiveTarget k n pairs d < cSall k n pairs := by
    intro d hd; have := htarget_lt_Wedge d hd
    have h1 : (Nsync + 1) * Wsync ≤ (D + 1) * ((Nsync + 1) * Wsync) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 * Wedge ≤ 3 * D * Wedge :=
      Nat.mul_le_mul_right Wedge (by omega)
    omega
  have hweight_nf_eq : ∀ x ∈ allNonFillerDescs D m P Le C L,
      cWeight k n pairs x = cNFWeight k n pairs x := by
    intro x hx
    rcases mem_allNonFillerDescs_iff.mp hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ <;> rfl
  have hallItems_eq : (cAllDescs k n pairs).map (cWeight k n pairs) =
      ((cActiveTargets k n pairs).map fun T => cB k n pairs - T) ++
        [cB k n pairs - (cSall k n pairs - (cActiveTargets k n pairs).sum)] ++
        cNonFiller k n pairs := by
    dsimp only [cAllDescs, allDescsList, cActiveTargets, cNonFiller]
    simp only [List.map_append, List.map_map, List.map_singleton]
    congr 1
    exact List.map_congr_left hweight_nf_eq
  have hpos_all : ∀ s ∈ (cAllDescs k n pairs).map (cWeight k n pairs), 1 ≤ s := by
    rw [hallItems_eq]
    intro s hs
    simp only [cNonFiller, List.mem_append, List.mem_map, List.mem_singleton] at hs
    rcases hs with (⟨T, hT, rfl⟩ | rfl) | ⟨x, hx, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hT
      have := htarget_lt_Sall d (List.mem_range.mp hd); dsimp [cB]; omega
    · dsimp [cB]; omega
    · obtain ⟨hdec, _⟩ := hnf_decomp x hx
      rw [hdec]; split_ifs <;> omega
  have hsum_all : ((cAllDescs k n pairs).map (cWeight k n pairs)).sum = (D + 1) * cB k n pairs := by
    rw [hallItems_eq, List.sum_append, List.sum_append, List.sum_singleton]
    have hmap_sub : ∀ (l : List ℕ), (∀ t ∈ l, t ≤ cB k n pairs) →
        (l.map fun t => cB k n pairs - t).sum + l.sum = l.length * cB k n pairs := by
      intro l hl; induction l with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have ht := hl t List.mem_cons_self
        have hts := ih fun y hy => hl y (List.mem_cons_of_mem _ hy); omega
    have hact_le : ∀ t ∈ cActiveTargets k n pairs, t ≤ cB k n pairs := by
      intro t ht; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
      have := htarget_lt_Sall d (List.mem_range.mp hd); dsimp [cB]; omega
    have hact_sum := hmap_sub (cActiveTargets k n pairs) hact_le
    have hlen : (cActiveTargets k n pairs).length = D := by simp [cActiveTargets, D]
    rw [hlen] at hact_sum
    have hat_le_Sall : (cActiveTargets k n pairs).sum ≤ cSall k n pairs := by
      have : (D + 1) * Wedge ≤ 3 * D * Wedge := Nat.mul_le_mul_right Wedge (by omega)
      omega
    have hDB : (D + 1) * cB k n pairs = D * cB k n pairs + cB k n pairs := by ring
    have hB_def : cB k n pairs = 2 * cSall k n pairs + 1 := rfl
    have hnf_sum : (cNonFiller k n pairs).sum = cSall k n pairs := rfl
    omega
  exact ⟨hnf_decomp, hnf_low_lt, htargetTag_eq, htargetTagCoeff_lt, htarget_low_lt,
    htarget_lt_Wedge, htarget_lt_Sall, hWedge_gt_sync, hpos_all, hsum_all⟩

/-! ### Stage 2: Extracting Active Bins and Decoding Tag/Slot Constraints -/

/-- Stage 2: any valid `(D + 1)`-bin packing of `buildCoreBP` isolates one active bin per directed
edge with exact tag multiplicities and slot sums. -/
theorem buildCoreBP_stage2 {k n : ℕ} {pairs : List (ℕ × ℕ)}
    (hk3 : 3 ≤ k)
    (hm_ge : k * (k - 1) / 2 ≤ pairs.length)
    (hmem : buildCoreBP k n pairs ∈ UnaryBinPacking) :
    ∃ rem : Fin (k * (k - 1)) → List ItemDesc,
      (∀ d : Fin (k * (k - 1)), (rem d).Nodup ∧
        (∀ x ∈ rem d, x ∈ allNonFillerDescs (k * (k - 1)) pairs.length (undirPairsList k).length
          pairs.length.size (k * (k - 2)) n.size)) ∧
      (∀ d₁ d₂ : Fin (k * (k - 1)), d₁ ≠ d₂ →
        Disjoint (rem d₁).toFinset (rem d₂).toFinset) ∧
      (∀ d : Fin (k * (k - 1)), ((rem d).filter ItemDesc.isEdgeItem).length = 1) ∧
      (∀ x ∈ cAllDescs k n pairs, x.isSync = true → ∃ d : Fin (k * (k - 1)), x ∈ rem d) ∧
      (∀ d : Fin (k * (k - 1)),
        (∀ t < k * (k - 1) + (undirPairsList k).length + k * (k - 2),
          ((rem d).filter fun x => decide (cTagIdx k x = t)).length =
            cTargetTagCoeff k n pairs d.val t) ∧
        ((rem d).map (cSlotA k n pairs)).sum = slotATarget n.size (d.val % (k - 1)) (k - 1) ∧
        ((rem d).map (cSlotB k n pairs)).sum = slotBTarget n.size (d.val % (k - 1)) (k - 1) ∧
        ((rem d).map (cSlotE k pairs)).sum = ones5 pairs.length.size) := by
  classical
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
  obtain ⟨hnf_decomp, hnf_low_lt, htargetTag_eq, htargetTagCoeff_lt, htarget_low_lt,
    htarget_lt_Wedge_raw, htarget_lt_Sall, hWedge_gt_sync_raw, _, hsum_all⟩ :=
    buildCoreBP_stage1 (n := n) hk3 hm_ge
  have hWedge_gt_sync : (D + 1) * ((Nsync + 1) * Wsync) < Wedge := hWedge_gt_sync_raw
  have htarget_lt_Wedge : ∀ d < D, cActiveTarget k n pairs d < Wedge + (Nsync + 1) * Wsync :=
    htarget_lt_Wedge_raw
  have h5L_pos : 1 ≤ 5 ^ L := Nat.one_le_pow L 5 (by decide)
  have h5Le_pos : 1 ≤ 5 ^ Le := Nat.one_le_pow Le 5 (by decide)
  have hMdata_pos : 1 ≤ Mdata :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) h5L_pos) (Nat.mul_pos (by omega) h5L_pos))
      (Nat.mul_pos (by omega) h5Le_pos)
  have hMlow_pos : 1 ≤ Mlow := Nat.mul_pos (Nat.one_le_pow Mtag Rtag (by omega)) hMdata_pos
  have hWsync_pos : 1 ≤ Wsync := Nat.mul_pos (by omega) hMlow_pos
  have hsum_syncCount :
      ((List.range D).map fun d => activeSyncCount k L Le (d % (k - 1))).sum = Nsync :=
    sum_activeSyncCount_eq hk3
  have hsyncDescs_len : ((cAllDescs k n pairs).filter ItemDesc.isSync).length = Nsync :=
    filter_isSync_allDescsList_length D m P Le C L
  have hweight_nf_eq : ∀ x ∈ allNonFillerDescs D m P Le C L,
      cWeight k n pairs x = cNFWeight k n pairs x := by
    intro x hx
    rcases mem_allNonFillerDescs_iff.mp hx with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ <;> rfl
  rw [buildCoreBP_eq_core] at hmem
  obtain ⟨bins, hbins_len, hpack⟩ := mem_UnaryBinPacking_iff.mp hmem
  have hbin_eq : ∀ b ∈ bins, b.sum = cB k n pairs :=
    eq_capacity_of_isPacking_of_sum_eq hpack (by rw [hbins_len]; exact hsum_all)
  obtain ⟨dbins, hdbins_len, hdbins_map, hdbins_perm⟩ :=
    exists_descBins_of_perm (cWeight k n pairs) hpack.perm
  have hdbins_nodup : dbins.flatten.Nodup :=
    hdbins_perm.nodup_iff.mpr (nodup_allDescsList D m P Le C L)
  have hdbins_sum : ∀ b ∈ dbins, (b.map (cWeight k n pairs)).sum = cB k n pairs := by
    intro b hb; rw [← hdbins_map] at hbin_eq
    exact hbin_eq (b.map (cWeight k n pairs)) (List.mem_map_of_mem hb)
  have hfiller_gt : ∀ x ∈ cAllDescs k n pairs, x.isFiller = true →
      cSall k n pairs < cWeight k n pairs x := by
    intro x hx hfil
    rcases mem_allDescsList_iff.mp hx with ⟨d, hd, rfl⟩ | rfl | hnf
    · have := htarget_lt_Sall d hd; dsimp [cWeight, cB]; omega
    · dsimp [cWeight, cB]; omega
    · rcases mem_allNonFillerDescs_iff.mp hnf with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, rfl⟩ <;> simp [ItemDesc.isFiller] at hfil
  have hno_two_fillers : ∀ b ∈ dbins, (b.filter ItemDesc.isFiller).length ≤ 1 := by
    intro b hb
    have hb_sub : ∀ x ∈ b, x ∈ cAllDescs k n pairs := fun x hx =>
      hdbins_perm.subset (List.mem_flatten.mpr ⟨b, hb, hx⟩)
    by_contra hgt
    rcases hf_eq : b.filter ItemDesc.isFiller with _ | ⟨f₁, _ | ⟨f₂, rest⟩⟩
    · simp [hf_eq] at hgt
    · simp [hf_eq] at hgt
    · have hsubl : (b.filter ItemDesc.isFiller).Sublist b := List.filter_sublist
      rw [hf_eq] at hsubl
      have hsum_le : ((f₁ :: f₂ :: rest).map (cWeight k n pairs)).sum ≤
          (b.map (cWeight k n pairs)).sum :=
        list_sublist_sum_le (hsubl.map (cWeight k n pairs))
      have hf₁_gt : cSall k n pairs < cWeight k n pairs f₁ := by
        have hm : f₁ ∈ b.filter ItemDesc.isFiller := by rw [hf_eq]; exact List.mem_cons_self
        exact hfiller_gt f₁ (hb_sub f₁ (List.mem_of_mem_filter hm)) (List.of_mem_filter hm)
      have hf₂_gt : cSall k n pairs < cWeight k n pairs f₂ := by
        have hm : f₂ ∈ b.filter ItemDesc.isFiller := by
          rw [hf_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        exact hfiller_gt f₂ (hb_sub f₂ (List.mem_of_mem_filter hm)) (List.of_mem_filter hm)
      rw [hdbins_sum b hb] at hsum_le
      simp only [List.map_cons, List.sum_cons] at hsum_le
      dsimp [cB] at hsum_le; omega
  have hex_bin : ∀ d < D, ∃ q : Fin dbins.length, ItemDesc.actFiller d ∈ dbins[q] := by
    intro d hd
    have hm : ItemDesc.actFiller d ∈ dbins.flatten :=
      hdbins_perm.mem_iff.mpr (mem_allDescsList_iff.mpr (.inl ⟨d, hd, rfl⟩))
    obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hm
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp hb
    exact ⟨⟨q, hq⟩, hxb⟩
  let binIdx (d : Fin D) : Fin dbins.length := Classical.choose (hex_bin d.val d.isLt)
  have hbinIdx_mem : ∀ d : Fin D, ItemDesc.actFiller d.val ∈ dbins[binIdx d] :=
    fun d => Classical.choose_spec (hex_bin d.val d.isLt)
  have hbin_nodup : ∀ b ∈ dbins, b.Nodup := by
    intro b hb
    obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hb
    rw [hsplit, List.flatten_append, List.flatten_cons] at hdbins_nodup
    exact (List.nodup_append.mp (List.nodup_append.mp hdbins_nodup).2.1).1
  have hbinIdx_inj : Function.Injective binIdx := by
    intro d₁ d₂ heq
    by_contra hne
    have hd_ne : ItemDesc.actFiller d₁.val ≠ ItemDesc.actFiller d₂.val := by
      intro h; injection h with h'; exact hne (Fin.ext h')
    let b := dbins[binIdx d₁]
    have hb_mem : b ∈ dbins := List.getElem_mem _
    have hm1 : ItemDesc.actFiller d₁.val ∈ b.filter ItemDesc.isFiller :=
      List.mem_filter.mpr ⟨hbinIdx_mem d₁, rfl⟩
    have hm2_in : ItemDesc.actFiller d₂.val ∈ b := by
      simpa only [b, heq] using hbinIdx_mem d₂
    have hm2 : ItemDesc.actFiller d₂.val ∈ b.filter ItemDesc.isFiller :=
      List.mem_filter.mpr ⟨hm2_in, rfl⟩
    have hcard2 : 2 ≤ (b.filter ItemDesc.isFiller).toFinset.card :=
      Finset.one_lt_card.mpr ⟨_, List.mem_toFinset.mpr hm1, _, List.mem_toFinset.mpr hm2, hd_ne⟩
    rw [List.toFinset_card_of_nodup ((hbin_nodup b hb_mem).filter _)] at hcard2
    have := hno_two_fillers b hb_mem; omega
  let rem (d : Fin D) : List ItemDesc := (dbins[binIdx d]).erase (.actFiller d.val)
  have hrem_props : ∀ d : Fin D,
      (rem d).Nodup ∧
      (∀ x ∈ rem d, x ∈ allNonFillerDescs D m P Le C L) ∧
      ((rem d).map (cNFWeight k n pairs)).sum = cActiveTarget k n pairs d.val := by
    intro d
    let b := dbins[binIdx d]
    have hb_mem : b ∈ dbins := List.getElem_mem _
    have hb_nodup : b.Nodup := hbin_nodup b hb_mem
    have hperm_erase : b ~ ItemDesc.actFiller d.val :: rem d :=
      List.perm_cons_erase (hbinIdx_mem d)
    have hrem_nodup : (rem d).Nodup := (hperm_erase.nodup_iff.mp hb_nodup).of_cons
    have hrem_nf : ∀ x ∈ rem d, x ∈ allNonFillerDescs D m P Le C L := by
      intro x hx
      have hx_b : x ∈ b := List.mem_of_mem_erase hx
      have hx_ne : x ≠ .actFiller d.val := fun h => by
        subst h; exact (List.nodup_cons.mp (hperm_erase.nodup_iff.mp hb_nodup)).1 hx
      have hx_all : x ∈ cAllDescs k n pairs :=
        hdbins_perm.subset (List.mem_flatten.mpr ⟨b, hb_mem, hx_b⟩)
      rcases mem_allDescsList_iff.mp hx_all with ⟨d', _, rfl⟩ | rfl | hnf
      · exfalso
        have h2 : 2 ≤ (b.filter ItemDesc.isFiller).toFinset.card :=
          Finset.one_lt_card.mpr ⟨.actFiller d.val,
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hbinIdx_mem d, rfl⟩),
            .actFiller d', List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx_b, rfl⟩), hx_ne.symm⟩
        rw [List.toFinset_card_of_nodup (hb_nodup.filter _)] at h2
        have := hno_two_fillers b hb_mem; omega
      · exfalso
        have h2 : 2 ≤ (b.filter ItemDesc.isFiller).toFinset.card :=
          Finset.one_lt_card.mpr ⟨.actFiller d.val,
            List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hbinIdx_mem d, rfl⟩),
            .gbFiller, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx_b, rfl⟩), by simp⟩
        rw [List.toFinset_card_of_nodup (hb_nodup.filter _)] at h2
        have := hno_two_fillers b hb_mem; omega
      · exact hnf
    have hb_sum := hdbins_sum b hb_mem
    rw [(hperm_erase.map (cWeight k n pairs)).sum_eq, List.map_cons, List.sum_cons] at hb_sum
    have hw_act : cWeight k n pairs (.actFiller d.val) =
        cB k n pairs - cActiveTarget k n pairs d.val := rfl
    have hmap_eq : (rem d).map (cWeight k n pairs) = (rem d).map (cNFWeight k n pairs) :=
      List.map_congr_left fun x hx => hweight_nf_eq x (hrem_nf x hx)
    rw [hw_act, hmap_eq] at hb_sum
    have ht_le : cActiveTarget k n pairs d.val ≤ cB k n pairs := by
      have := htarget_lt_Sall d.val d.isLt; dsimp [cB]; omega
    exact ⟨hrem_nodup, hrem_nf, by omega⟩
  have hrem_disj : ∀ (d₁ d₂ : Fin D), d₁ ≠ d₂ → Disjoint (rem d₁).toFinset (rem d₂).toFinset := by
    intro d₁ d₂ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    have hb₁ : x ∈ dbins[binIdx d₁] := List.mem_of_mem_erase (List.mem_toFinset.mp hx₁)
    have hb₂ : x ∈ dbins[binIdx d₂] := List.mem_of_mem_erase (List.mem_toFinset.mp hx₂)
    have hidx_ne : (binIdx d₁).val ≠ (binIdx d₂).val := Fin.val_ne_of_ne (hbinIdx_inj.ne hne)
    have hflat_nodup : ∀ {l : List (List ItemDesc)} {i j : ℕ} (hi : i < l.length)
        (hj : j < l.length), i < j → l.flatten.Nodup →
          Disjoint (l[i]).toFinset (l[j]).toFinset := by
      intro l; induction l with
      | nil => intro _ _ hi; simp at hi
      | cons hd tl ih =>
        intro i j hi hj hij hnd
        rw [List.flatten_cons, List.nodup_append] at hnd
        rcases i with _ | i'
        · rcases j with _ | j'
          · omega
          · refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
            have hz_tl : z ∈ tl.flatten := List.mem_flatten.mpr
              ⟨tl[j']'(by simp at hj; omega), List.getElem_mem _, List.mem_toFinset.mp hz₂⟩
            exact hnd.2.2 z (List.mem_toFinset.mp hz₁) z hz_tl rfl
        · rcases j with _ | j'
          · omega
          · exact ih (by simp at hi; omega) (by simp at hj; omega) (by omega) hnd.2.1
    rcases lt_trichotomy (binIdx d₁).val (binIdx d₂).val with hlt | heq | hgt
    · exact Finset.disjoint_left.mp
        (hflat_nodup (binIdx d₁).isLt (binIdx d₂).isLt hlt hdbins_nodup)
        (List.mem_toFinset.mpr hb₁) (List.mem_toFinset.mpr hb₂)
    · exact hidx_ne heq
    · exact Finset.disjoint_left.mp
        (hflat_nodup (binIdx d₂).isLt (binIdx d₁).isLt hgt hdbins_nodup)
        (List.mem_toFinset.mpr hb₂) (List.mem_toFinset.mpr hb₁)
  have hlen_edge_sync : ∀ (l : List ItemDesc),
      (∀ x ∈ l, x ∈ allNonFillerDescs D m P Le C L) →
      l.length = (l.filter ItemDesc.isEdgeItem).length + (l.filter ItemDesc.isSync).length := by
    intro l hl; induction l with
    | nil => simp
    | cons x xs ih =>
      have hx := hl x List.mem_cons_self
      have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      simp only [List.length_cons, List.filter_cons]
      rcases mem_allNonFillerDescs_iff.mp hx with ⟨_, _, _, _, rfl⟩ |
        ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
        simp [ItemDesc.isEdgeItem, ItemDesc.isSync] <;> omega
  have hact_eq : ∀ d, cActiveTarget k n pairs d =
      Wedge + activeSyncCount k L Le (d % (k - 1)) * Wsync +
        targetTagVal k L Le Rtag d * Mdata +
        packData BA BB (slotATarget L (d % (k - 1)) (k - 1))
          (slotBTarget L (d % (k - 1)) (k - 1)) (ones5 Le) := fun _ => rfl
  have hcAll_eq : cAllDescs k n pairs = allDescsList D m P Le C L := rfl
  have hrem_exact : ∀ d : Fin D,
      ((rem d).filter ItemDesc.isEdgeItem).length = 1 ∧
      ((rem d).filter ItemDesc.isSync).length = activeSyncCount k L Le (d.val % (k - 1)) ∧
      ((rem d).map fun x =>
          Rtag ^ (cTagIdx k x) * Mdata +
            packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x)).sum =
        targetTagVal k L Le Rtag d.val * Mdata +
          packData BA BB (slotATarget L (d.val % (k - 1)) (k - 1))
            (slotBTarget L (d.val % (k - 1)) (k - 1)) (ones5 Le) := by
    intro d
    obtain ⟨hnd, hnf, hsum⟩ := hrem_props d
    let eCnt := ((rem d).filter ItemDesc.isEdgeItem).length
    let sCnt := ((rem d).filter ItemDesc.isSync).length
    let lowFn (x : ItemDesc) : ℕ :=
      Rtag ^ (cTagIdx k x) * Mdata +
        packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x)
    let lowSum := ((rem d).map lowFn).sum
    have hsum_split : ((rem d).map (cNFWeight k n pairs)).sum =
        eCnt * Wedge + sCnt * Wsync + lowSum := by
      have haux : ∀ (l : List ItemDesc), (∀ x ∈ l, x ∈ allNonFillerDescs D m P Le C L) →
          (l.map (cNFWeight k n pairs)).sum =
            (l.filter ItemDesc.isEdgeItem).length * Wedge +
              (l.filter ItemDesc.isSync).length * Wsync + (l.map lowFn).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons x xs ih =>
          have hx_nf := hl x List.mem_cons_self
          have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
          obtain ⟨hdec, _⟩ := hnf_decomp x hx_nf
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          rcases mem_allNonFillerDescs_iff.mp hx_nf with ⟨d', _, e', _, rfl⟩ |
            ⟨p', _, b', _, pol', rfl⟩ | ⟨c', _, b', _, pol', rfl⟩
          · have hdec' : cNFWeight k n pairs (.edgeItem d' e') =
                Wedge + lowFn (.edgeItem d' e') := by
              rw [hdec]
              simp only [ItemDesc.isEdgeItem, ite_true, lowFn, Wedge, Wsync, Mlow,
                Mdata, BA, BB, BE, Rtag, Mtag, Nsync, D, P, C, L, Le, m, Nat.add_assoc]
            simp only [ItemDesc.isEdgeItem, ItemDesc.isSync, ite_true, ite_false,
              Bool.false_eq_true, List.length_cons, Nat.succ_mul]
            rw [hdec', hxs]; ring
          · have hdec' : cNFWeight k n pairs (.edgeSync p' b' pol') =
                Wsync + lowFn (.edgeSync p' b' pol') := by
              rw [hdec]
              simp only [ItemDesc.isEdgeItem, Bool.false_eq_true, ite_false, lowFn,
                Wsync, Mlow, Mdata, BA, BB, BE, Rtag, Mtag, Nsync, D, P, C, L, Le, m,
                Nat.add_assoc]
            simp only [ItemDesc.isEdgeItem, ItemDesc.isSync, ite_true, ite_false,
              Bool.false_eq_true, List.length_cons, Nat.succ_mul]
            rw [hdec', hxs]; ring
          · have hdec' : cNFWeight k n pairs (.linkSync c' b' pol') =
                Wsync + lowFn (.linkSync c' b' pol') := by
              rw [hdec]
              simp only [ItemDesc.isEdgeItem, Bool.false_eq_true, ite_false, lowFn,
                Wsync, Mlow, Mdata, BA, BB, BE, Rtag, Mtag, Nsync, D, P, C, L, Le, m,
                Nat.add_assoc]
            simp only [ItemDesc.isEdgeItem, ItemDesc.isSync, ite_true, ite_false,
              Bool.false_eq_true, List.length_cons, Nat.succ_mul]
            rw [hdec', hxs]; ring
      exact haux (rem d) hnf
    have hsCnt_le : sCnt ≤ Nsync := by
      dsimp only [sCnt]
      have hfilt_nd : ((cAllDescs k n pairs).filter ItemDesc.isSync).Nodup :=
        (hcAll_eq ▸ nodup_allDescsList D m P Le C L).filter _
      rw [← List.toFinset_card_of_nodup (hnd.filter _), ← hsyncDescs_len,
        ← List.toFinset_card_of_nodup hfilt_nd]
      refine Finset.card_le_card fun x hx => ?_
      have hxf := List.mem_toFinset.mp hx
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hcAll_eq ▸ mem_allDescsList_iff.mpr (.inr (.inr (hnf x (List.mem_of_mem_filter hxf)))),
          List.of_mem_filter hxf⟩)
    have hlen_rem_eq := hlen_edge_sync (rem d) hnf
    have heCnt_eq : eCnt = 1 := by
      rcases he_eq : eCnt with _ | _ | e'
      · exfalso
        have hlen_rem : (rem d).length = sCnt := by
          dsimp only [eCnt, sCnt] at he_eq ⊢; omega
        have hlow_le : lowSum ≤ sCnt * Mlow := by
          rw [← hlen_rem]
          simpa only [List.length_map] using list_sum_le_length_mul (l := (rem d).map lowFn)
            (c := Mlow) fun v hv => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
              exact (hnf_low_lt x (hnf x hx)).le
        have hWsync_ge : sCnt * Mlow ≤ Wsync :=
          Nat.mul_le_mul_right Mlow (by omega)
        have hsW_le : sCnt * Wsync ≤ Nsync * Wsync := Nat.mul_le_mul_right Wsync hsCnt_le
        have hWedge_gt : (Nsync + 1) * Wsync < Wedge := by
          have : (Nsync + 1) * Wsync ≤ (D + 1) * ((Nsync + 1) * Wsync) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        have ht_ge : Wedge ≤ cActiveTarget k n pairs d.val := by rw [hact_eq]; omega
        have hstep : Nsync * Wsync + Wsync = (Nsync + 1) * Wsync := by ring
        rw [hsum_split, he_eq, Nat.zero_mul, Nat.zero_add] at hsum; omega
      · rfl
      · exfalso
        have hge : 2 * Wedge ≤ (e' + 1 + 1) * Wedge := Nat.mul_le_mul_right Wedge (by omega)
        have ht_lt := htarget_lt_Wedge d.val d.isLt
        have hWedge_gt : (Nsync + 1) * Wsync < Wedge := by
          have : (Nsync + 1) * Wsync ≤ (D + 1) * ((Nsync + 1) * Wsync) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        rw [hsum_split, he_eq] at hsum; omega
    have hlen_rem : (rem d).length = 1 + sCnt := by
      dsimp only [eCnt, sCnt] at heCnt_eq ⊢; omega
    have hlow_lt : lowSum < Wsync := by
      have hle : lowSum ≤ (rem d).length * Mlow := by
        simpa only [List.length_map] using list_sum_le_length_mul (l := (rem d).map lowFn)
          (c := Mlow) fun v hv => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
            exact (hnf_low_lt x (hnf x hx)).le
      rw [hlen_rem] at hle
      have : (1 + sCnt) * Mlow < (Nsync + 2) * Mlow :=
        Nat.mul_lt_mul_of_pos_right (by omega) hMlow_pos
      dsimp only [Wsync]; omega
    have ht_low_lt : targetTagVal k L Le Rtag d.val * Mdata +
        packData BA BB (slotATarget L (d.val % (k - 1)) (k - 1))
          (slotBTarget L (d.val % (k - 1)) (k - 1)) (ones5 Le) < Wsync :=
      (htarget_low_lt d.val d.isLt).trans_le (Nat.le_mul_of_pos_left _ (by omega))
    rw [hsum_split, heCnt_eq, Nat.one_mul, hact_eq] at hsum
    have heq_rem : sCnt * Wsync + lowSum =
        activeSyncCount k L Le (d.val % (k - 1)) * Wsync +
          (targetTagVal k L Le Rtag d.val * Mdata +
            packData BA BB (slotATarget L (d.val % (k - 1)) (k - 1))
              (slotBTarget L (d.val % (k - 1)) (k - 1)) (ones5 Le)) := by omega
    have hsCnt_eq : sCnt = activeSyncCount k L Le (d.val % (k - 1)) := by
      have hdiv := congrArg (· / Wsync) heq_rem
      rw [Nat.mul_comm sCnt Wsync, Nat.mul_comm _ Wsync,
        Nat.mul_add_div hWsync_pos, Nat.mul_add_div hWsync_pos,
        Nat.div_eq_of_lt hlow_lt, Nat.div_eq_of_lt ht_low_lt] at hdiv
      simpa using hdiv
    refine ⟨heCnt_eq, hsCnt_eq, ?_⟩
    rw [hsCnt_eq] at heq_rem; exact Nat.add_left_cancel heq_rem
  have hall_sync_covered : ∀ x ∈ cAllDescs k n pairs, x.isSync = true → ∃ d : Fin D, x ∈ rem d := by
    let S_all_sync := ((cAllDescs k n pairs).filter ItemDesc.isSync).toFinset
    let S_used_sync :=
      Finset.univ.biUnion fun d : Fin D => ((rem d).filter ItemDesc.isSync).toFinset
    have hdisj_sync : (Set.univ : Set (Fin D)).PairwiseDisjoint
        (fun d : Fin D => ((rem d).filter ItemDesc.isSync).toFinset) := by
      intro d₁ _ d₂ _ hne
      exact Disjoint.mono
        (fun z hz => List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hz)))
        (fun z hz => List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hz)))
        (hrem_disj d₁ d₂ hne)
    have hsub_sync : S_used_sync ⊆ S_all_sync := by
      intro x hx
      obtain ⟨d, _, hxd⟩ := Finset.mem_biUnion.mp hx
      have hxf := List.mem_toFinset.mp hxd
      exact List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨hcAll_eq ▸ mem_allDescsList_iff.mpr
          (.inr (.inr ((hrem_props d).2.1 x (List.mem_of_mem_filter hxf)))),
          List.of_mem_filter hxf⟩)
    have hcard_used : S_used_sync.card = S_all_sync.card := by
      have hfilt_nd : ((cAllDescs k n pairs).filter ItemDesc.isSync).Nodup :=
        (hcAll_eq ▸ nodup_allDescsList D m P Le C L).filter _
      rw [Finset.card_biUnion (fun d₁ _ d₂ _ h => hdisj_sync trivial trivial h),
        List.toFinset_card_of_nodup hfilt_nd, hsyncDescs_len]
      have h1 : ∀ d : Fin D,
          (((rem d).filter ItemDesc.isSync).toFinset).card =
            activeSyncCount k L Le (d.val % (k - 1)) := by
        intro d
        rw [List.toFinset_card_of_nodup (((hrem_props d).1).filter _), (hrem_exact d).2.1]
      have hsum_range : ∀ N (f : ℕ → ℕ),
          ∑ i ∈ Finset.range N, f i = ((List.range N).map f).sum := by
        intro N f; induction N with
        | zero => simp
        | succ N ih => simp [Finset.sum_range_succ, List.range_succ, ih]
      simp_rw [h1]
      rw [Fin.sum_univ_eq_sum_range (fun d => activeSyncCount k L Le (d % (k - 1))) D,
        hsum_range, hsum_syncCount]
    have heq_set : S_used_sync = S_all_sync :=
      Finset.eq_of_subset_of_card_le hsub_sync hcard_used.ge
    intro x hx hxs
    have hx_mem : x ∈ S_used_sync := by
      rw [heq_set]; exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hx, hxs⟩)
    obtain ⟨d, _, hxd⟩ := Finset.mem_biUnion.mp hx_mem
    exact ⟨d, List.mem_of_mem_filter (List.mem_toFinset.mp hxd)⟩
  have hrem_digits : ∀ d : Fin D,
      (∀ t < Mtag, ((rem d).filter fun x => decide (cTagIdx k x = t)).length =
        cTargetTagCoeff k n pairs d.val t) ∧
      ((rem d).map (cSlotA k n pairs)).sum = slotATarget L (d.val % (k - 1)) (k - 1) ∧
      ((rem d).map (cSlotB k n pairs)).sum = slotBTarget L (d.val % (k - 1)) (k - 1) ∧
      ((rem d).map (cSlotE k pairs)).sum = ones5 Le := by
    intro d
    obtain ⟨_, hnf, _⟩ := hrem_props d
    obtain ⟨he1, hs_cnt, hlow_eq⟩ := hrem_exact d
    have hlen_lt_Rtag : (rem d).length < Rtag := by
      rw [hlen_edge_sync (rem d) hnf, he1, hs_cnt]
      unfold activeSyncCount; split_ifs <;> omega
    have hlow_split : ∀ (l : List ItemDesc),
        (l.map fun x => Rtag ^ (cTagIdx k x) * Mdata +
          packData BA BB (cSlotA k n pairs x) (cSlotB k n pairs x) (cSlotE k pairs x)).sum =
        (l.map fun x => Rtag ^ (cTagIdx k x)).sum * Mdata +
          packData BA BB (l.map (cSlotA k n pairs)).sum (l.map (cSlotB k n pairs)).sum
            (l.map (cSlotE k pairs)).sum := by
      intro l; induction l with
      | nil => simp [packData]
      | cons x xs ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
        unfold packData; ring
    rw [hlow_split] at hlow_eq
    have hslotA_lt : ((rem d).map (cSlotA k n pairs)).sum < BA := by
      have hle : ((rem d).map (cSlotA k n pairs)).sum ≤ (rem d).length * 5 ^ L := by
        simpa only [List.length_map] using list_sum_le_length_mul
          (l := (rem d).map (cSlotA k n pairs)) (c := 5 ^ L) fun v hv => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact (hnf_decomp x (hnf x hx)).2.2.1.le
      exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hlen_lt_Rtag h5L_pos)
    have hslotB_lt : ((rem d).map (cSlotB k n pairs)).sum < BB := by
      have hle : ((rem d).map (cSlotB k n pairs)).sum ≤ (rem d).length * 5 ^ L := by
        simpa only [List.length_map] using list_sum_le_length_mul
          (l := (rem d).map (cSlotB k n pairs)) (c := 5 ^ L) fun v hv => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact (hnf_decomp x (hnf x hx)).2.2.2.1.le
      exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hlen_lt_Rtag h5L_pos)
    have hslotE_lt : ((rem d).map (cSlotE k pairs)).sum < BE := by
      have hle : ((rem d).map (cSlotE k pairs)).sum ≤ (rem d).length * 5 ^ Le := by
        simpa only [List.length_map] using list_sum_le_length_mul
          (l := (rem d).map (cSlotE k pairs)) (c := 5 ^ Le) fun v hv => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact (hnf_decomp x (hnf x hx)).2.2.2.2.le
      exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hlen_lt_Rtag h5Le_pos)
    have hpd_lhs_lt : packData BA BB ((rem d).map (cSlotA k n pairs)).sum
        ((rem d).map (cSlotB k n pairs)).sum ((rem d).map (cSlotE k pairs)).sum < Mdata :=
      packData_lt hslotA_lt hslotB_lt hslotE_lt
    have ht_a_lt : slotATarget L (d.val % (k - 1)) (k - 1) < BA :=
      (slotATarget_lt ..).trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have ht_b_lt : slotBTarget L (d.val % (k - 1)) (k - 1) < BB :=
      (slotBTarget_lt ..).trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have ht_e_lt : ones5 Le < BE :=
      (ones5_lt_five_pow Le).trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have hpd_rhs_lt : packData BA BB (slotATarget L (d.val % (k - 1)) (k - 1))
        (slotBTarget L (d.val % (k - 1)) (k - 1)) (ones5 Le) < Mdata :=
      packData_lt ht_a_lt ht_b_lt ht_e_lt
    have htag_sum_eq : ((rem d).map fun x => Rtag ^ (cTagIdx k x)).sum =
        targetTagVal k L Le Rtag d.val := by
      have hdiv := congrArg (· / Mdata) hlow_eq
      rw [Nat.mul_comm _ Mdata, Nat.mul_comm _ Mdata,
        Nat.mul_add_div hMdata_pos, Nat.mul_add_div hMdata_pos,
        Nat.div_eq_of_lt hpd_lhs_lt, Nat.div_eq_of_lt hpd_rhs_lt] at hdiv
      simpa using hdiv
    have hpd_eq : packData BA BB ((rem d).map (cSlotA k n pairs)).sum
        ((rem d).map (cSlotB k n pairs)).sum ((rem d).map (cSlotE k pairs)).sum =
        packData BA BB (slotATarget L (d.val % (k - 1)) (k - 1))
          (slotBTarget L (d.val % (k - 1)) (k - 1)) (ones5 Le) := by
      rw [htag_sum_eq] at hlow_eq; omega
    obtain ⟨hA_eq, hB_eq, hE_eq⟩ := packData_inj hslotA_lt hslotB_lt ht_a_lt ht_b_lt hpd_eq
    have htag_as_poly : ∀ (l : List ItemDesc), (∀ x ∈ l, cTagIdx k x < Mtag) →
        (l.map fun x => Rtag ^ (cTagIdx k x)).sum =
          ((List.range Mtag).map fun t =>
            (l.filter fun x => decide (cTagIdx k x = t)).length * Rtag ^ t).sum := by
      intro l hl; induction l with
      | nil => simp
      | cons x xs ih =>
        have hx_lt := hl x List.mem_cons_self
        have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        simp only [List.map_cons, List.sum_cons, hxs]
        have hstep : ((List.range Mtag).map fun t =>
            ((x :: xs).filter fun y => decide (cTagIdx k y = t)).length * Rtag ^ t).sum =
            ((List.range Mtag).map fun t =>
              ((if t = cTagIdx k x then 1 else 0) +
                (xs.filter fun y => decide (cTagIdx k y = t)).length) * Rtag ^ t).sum := by
          congr 1; refine List.map_congr_left fun t _ => ?_
          simp only [List.filter_cons]
          by_cases htx : cTagIdx k x = t
          · subst htx; simp [Nat.add_comm]
          · have hne : t ≠ cTagIdx k x := Ne.symm htx; simp [htx, hne]
        rw [hstep, baseR_sum_add, baseR_single Rtag Mtag (cTagIdx k x) 1 hx_lt, Nat.one_mul]
    rw [htag_as_poly (rem d) (fun x hx => (hnf_decomp x (hnf x hx)).2.1),
      htargetTag_eq d.val d.isLt] at htag_sum_eq
    have htag_each := baseR_unique (R := Rtag) (by omega) Mtag
      (fun t _ => lt_of_le_of_lt (List.length_filter_le _ _) hlen_lt_Rtag)
      (fun t _ => htargetTagCoeff_lt d.val t) htag_sum_eq
    exact ⟨htag_each, hA_eq, hB_eq, hE_eq⟩
  exact ⟨rem, fun d => ⟨(hrem_props d).1, (hrem_props d).2.1⟩, hrem_disj,
    fun d => (hrem_exact d).1, hall_sync_covered, hrem_digits⟩

end CslibFrontier.Complexity.UnaryBP
