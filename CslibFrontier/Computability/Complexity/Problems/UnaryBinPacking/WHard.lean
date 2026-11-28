module
public import CslibFrontier.Computability.Complexity.Problems.UnaryBinPacking.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import CslibFrontier.Computability.Complexity.Problems.UnaryBinPacking.Complete

/-!
# `W[1]`-Hardness of Unary Bin Packing Parameterized by Number of Bins

Under standard Lean axioms, proves that both `ExactUnaryBinPacking` and `UnaryBinPacking` are
`W[1]`-hard when parameterized by the number of bins (`UnaryBinPackingInstance.bins`), via an FPT
reduction from `(Clique, CliqueInstance.m)` certified through
`ComputableInPolyTime.exists_computableInO_pad`.
-/

public section

open Cslib Cslib.Complexity Cslib.Algorithms.Lean.BinPacking
open Turing Turing.MultiTapeTM ComputableInPolyTime

namespace CslibFrontier.Complexity

open UnaryBP

/-! ### Factored Padded Polynomial-Time Helpers -/

private def capPow (cap base exp : ℕ) : ℕ := min cap (base ^ exp)

private def enc5Un (W cap x : ℕ) : ℕ :=
  ((List.range W).map fun b => (if (encNat x).getD b false then 1 else 0) * capPow cap 5 b).sum

private def enc5ComplUn (W cap x : ℕ) : ℕ :=
  ((List.range W).map fun b => (if (encNat x).getD b false then 0 else 1) * capPow cap 5 b).sum

private def ones5Un (W cap : ℕ) : ℕ :=
  ((List.range W).map fun b => capPow cap 5 b).sum

/-- Precomputed unary-bounded scales for `buildCoreBPPadded`. -/
private structure BPScale where
  k : ℕ
  n : ℕ
  pad : ℕ
  m : ℕ
  L : ℕ
  Le : ℕ
  D : ℕ
  upairs : List (ℕ × ℕ)
  P : ℕ
  C : ℕ
  Mtag : ℕ
  Rtag : ℕ
  cap5L : ℕ
  cap5Le : ℕ
  capTag : ℕ
  BA : ℕ
  BE : ℕ
  Mdata : ℕ
  Mlow : ℕ
  Nsync : ℕ
  Wsync : ℕ
  Wedge : ℕ

private def mkBPScale (k n pad m : ℕ) : BPScale :=
  let L := n.size
  let Le := m.size
  let D := k * (k - 1)
  let upairs := undirPairsList k
  let P := upairs.length
  let C := k * (k - 2)
  let Mtag := D + P + C
  let Rtag := 2 * L + Le + 4
  let cap5L := 8 * (n + 1) ^ 3
  let cap5Le := 8 * (m + 1) ^ 3
  let capTag := 8 * pad * (n + 1) * (m + 1)
  let BA := Rtag * capPow cap5L 5 L
  let BE := Rtag * capPow cap5Le 5 Le
  let Mdata := BA * BA * BE
  let Mlow := capPow capTag Rtag Mtag * Mdata
  let Nsync := P * (2 * Le) + C * (2 * L)
  let Wsync := (Nsync + 2) * Mlow
  let Wedge := (D + 2) * (Nsync + 2) * Wsync
  ⟨k, n, pad, m, L, Le, D, upairs, P, C, Mtag, Rtag, cap5L, cap5Le, capTag,
    BA, BE, Mdata, Mlow, Nsync, Wsync, Wedge⟩

private def edgeItemWtPadded (S : BPScale) (pairs : List (ℕ × ℕ)) (d e : ℕ) : ℕ :=
  let i := d / (S.k - 1)
  let r := d % (S.k - 1)
  let j := nbrAt i r
  let uv := pairs.getD e (0, 0)
  let u := if i < j then uv.1 else uv.2
  let sa := if r % 2 = 0 then (if r + 1 < S.k - 1 then enc5Un S.L S.cap5L u else 0)
            else enc5ComplUn S.L S.cap5L u
  let sb := if r % 2 = 1 then (if r + 1 < S.k - 1 then enc5Un S.L S.cap5L u else 0)
            else (if 0 < r then enc5ComplUn S.L S.cap5L u else 0)
  let se := if i < j then enc5Un S.Le S.cap5Le e else enc5ComplUn S.Le S.cap5Le e
  S.Wedge + capPow S.capTag S.Rtag d * S.Mdata + packData S.BA S.BA sa sb se

private def edgeSyncPairPadded (S : BPScale) (p b : ℕ) : List ℕ :=
  let base := S.Wsync + capPow S.capTag S.Rtag (S.D + p) * S.Mdata
  [base + packData S.BA S.BA 0 0 (capPow S.cap5Le 5 b), base]

private def linkSyncPairPadded (S : BPScale) (c b : ℕ) : List ℕ :=
  let r := c % (S.k - 2)
  let p5 := capPow S.cap5L 5 b
  let dval := if r % 2 = 0 then packData S.BA S.BA p5 0 0 else packData S.BA S.BA 0 p5 0
  let base := S.Wsync + capPow S.capTag S.Rtag (S.D + S.P + c) * S.Mdata
  [base + dval, base]

private def activeTargetPadded (S : BPScale) (d : ℕ) : ℕ :=
  let i := d / (S.k - 1)
  let r := d % (S.k - 1)
  let j := nbrAt i r
  let p := S.upairs.idxOf (min i j, max i j)
  let ttag := capPow S.capTag S.Rtag d + S.Le * capPow S.capTag S.Rtag (S.D + p) +
    (if 0 < r then S.L * capPow S.capTag S.Rtag (S.D + S.P + (i * (S.k - 2) + (r - 1))) else 0) +
    (if r + 1 < S.k - 1 then
      S.L * capPow S.capTag S.Rtag (S.D + S.P + (i * (S.k - 2) + r)) else 0)
  let oL := ones5Un S.L S.cap5L
  let saT := if r % 2 = 0 then (if r + 1 < S.k - 1 then oL else 0) else oL
  let sbT := if r % 2 = 1 then (if r + 1 < S.k - 1 then oL else 0) else (if 0 < r then oL else 0)
  let dataT := packData S.BA S.BA saT sbT (ones5Un S.Le S.cap5Le)
  S.Wedge + activeSyncCount S.k S.L S.Le r * S.Wsync + ttag * S.Mdata + dataT

private def buildCoreBPPadded (k n pad : ℕ) (pairs : List (ℕ × ℕ)) : UnaryBinPackingInstance :=
  let S := mkBPScale k n pad pairs.length
  let edgeItems := (List.range S.D).flatMap fun d =>
    (List.range S.m).map fun e => edgeItemWtPadded S pairs d e
  let edgeSyncItems := (List.range S.P).flatMap fun p =>
    (List.range S.Le).flatMap fun b => edgeSyncPairPadded S p b
  let linkSyncItems := (List.range S.C).flatMap fun c =>
    (List.range S.L).flatMap fun b => linkSyncPairPadded S c b
  let nonFiller := edgeItems ++ edgeSyncItems ++ linkSyncItems
  let Sall := nonFiller.sum
  let B := 2 * Sall + 1
  let activeTargets := (List.range S.D).map fun d => activeTargetPadded S d
  let activeFillers := activeTargets.map fun T => B - T
  let gbFiller := B - (Sall - activeTargets.sum)
  ⟨activeFillers ++ [gbFiller] ++ nonFiller, S.D + 1, B⟩

private def cliqueToExactBPPadded (q : CliqueInstance × ℕ) : UnaryBinPackingInstance :=
  let x := q.1
  let pad := q.2
  let n := x.graph.distinctVertices.length
  let pairs := canonicalEdgePairs x.graph
  let m := pairs.length
  let ku := min n x.m
  if decide (x.m = 0) then yesBP
  else if decide (x.m = 1) then (if decide (1 ≤ n) then yesBP else noBP)
  else if decide (x.m = 2) then (if decide (1 ≤ m) then yesBP else noBP)
  else if decide (n < x.m) || decide (m < ku * (ku - 1) / 2) then noBP
  else buildCoreBPPadded ku n pad pairs

/-- Padding exponent `ν x := (12 * (min n x.m) ^ 2 + 4) ^ 2` (computable in polytime in unary). -/
private def bpPadExp (x : CliqueInstance) : ℕ :=
  let ku := min x.graph.distinctVertices.length x.m
  (12 * ku ^ 2 + 4) ^ 2

private theorem pow_le_two_pow_sq (a : ℕ) : a ^ a ≤ 2 ^ (a ^ 2) := by
  have h1 : a ≤ 2 ^ a := (Nat.lt_two_pow_self (n := a)).le
  calc a ^ a ≤ (2 ^ a) ^ a := Nat.pow_le_pow_left h1 a
    _ = 2 ^ (a * a) := (Nat.pow_mul 2 a a).symm
    _ = 2 ^ (a ^ 2) := by rw [sq]

private theorem enc5Un_eq {W cap u : ℕ} (hcap : ∀ b < W, capPow cap 5 b = 5 ^ b) :
    enc5Un W cap u = enc5 W u := by
  unfold enc5Un enc5; congr 1
  refine List.map_congr_left fun b hb => ?_
  rw [hcap b (List.mem_range.mp hb), encNat_apply, nat_bits_getD]

private theorem enc5ComplUn_eq {W cap u : ℕ} (hcap : ∀ b < W, capPow cap 5 b = 5 ^ b) :
    enc5ComplUn W cap u = enc5Compl W u := by
  unfold enc5ComplUn enc5Compl; congr 1
  refine List.map_congr_left fun b hb => ?_
  rw [hcap b (List.mem_range.mp hb), encNat_apply, nat_bits_getD]

private theorem ones5Un_eq {W cap : ℕ} (hcap : ∀ b < W, capPow cap 5 b = 5 ^ b) :
    ones5Un W cap = ones5 W := by
  unfold ones5Un ones5; congr 1
  exact List.map_congr_left fun b hb => hcap b (List.mem_range.mp hb)

private theorem map_allDescsList (D m P Le C L : ℕ) (w wf : ItemDesc → ℕ)
    (hwf : ∀ x ∈ allNonFillerDescs D m P Le C L, w x = wf x) :
    (allDescsList D m P Le C L).map w =
      ((List.range D).map fun d => w (.actFiller d)) ++ [w .gbFiller] ++
        (allNonFillerDescs D m P Le C L).map wf := by
  unfold allDescsList
  simp only [List.map_append, List.map_map, List.map_singleton, Function.comp_def]
  exact congrArg (((List.range D).map fun d => w (.actFiller d)) ++ [w .gbFiller] ++ ·)
    (List.map_congr_left hwf)

private theorem mk_ubp_eq_of_tail {a b c d : List ℕ} {bins cap : ℕ} (h : c = d) :
    (⟨a ++ b ++ c, bins, cap⟩ : UnaryBinPackingInstance) = ⟨a ++ b ++ d, bins, cap⟩ := by
  rw [h]

private theorem cliqueToExactBPPadded_eq (x : CliqueInstance) :
    cliqueToExactBPPadded (x, 2 ^ bpPadExp x) = cliqueToExactBP x := by
  unfold cliqueToExactBPPadded cliqueToExactBP
  by_cases hm0 : x.m = 0
  · simp only [hm0, decide_true, ↓reduceIte]
  · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hm1 : x.m = 1
    · simp only [hm1, decide_true, ↓reduceIte, decide_eq_true_eq]
    · simp only [hm1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hm2 : x.m = 2
      · simp only [hm2, decide_true, ↓reduceIte, decide_eq_true_eq]
      · simp only [hm2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hnk : x.graph.distinctVertices.length < x.m
        · simp only [hnk, decide_true, Bool.true_or, ↓reduceIte]
        · have hkn : x.m ≤ x.graph.distinctVertices.length := Nat.le_of_not_lt hnk
          have hku : min x.graph.distinctVertices.length x.m = x.m := min_eq_right hkn
          rw [hku]
          by_cases hmk : (canonicalEdgePairs x.graph).length < x.m * (x.m - 1) / 2
          · simp only [hmk, decide_true, Bool.or_true, ↓reduceIte]
          · simp only [hnk, hmk, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
            set n := x.graph.distinctVertices.length
            set pairs := canonicalEdgePairs x.graph
            set m := pairs.length
            set k := x.m
            have hk3 : 3 ≤ k := by omega
            set L := n.size
            set Le := m.size
            set D := k * (k - 1)
            set P := (undirPairsList k).length
            set C := k * (k - 2)
            set Mtag := D + P + C
            set Rtag := 2 * L + Le + 4
            set pad := 2 ^ bpPadExp x
            set S := mkBPScale k n pad m
            have hcap5L : ∀ b ≤ L, capPow S.cap5L 5 b = 5 ^ b := fun b hb =>
              min_eq_right ((Nat.pow_le_pow_right (by decide) hb).trans (five_pow_size_le n))
            have hcap5Le : ∀ b ≤ Le, capPow S.cap5Le 5 b = 5 ^ b := fun b hb =>
              min_eq_right ((Nat.pow_le_pow_right (by decide) hb).trans (five_pow_size_le m))
            have hMtag_le : Mtag ≤ 3 * k ^ 2 := by
              have hP_le : P ≤ k * k := undirPairsList_length_le k
              dsimp only [Mtag, D, C]
              have h1 : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
              have h2 : k * (k - 2) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 2)
              rw [sq]; omega
            have hMtag_pos : 1 ≤ Mtag := by
              dsimp [Mtag, D]; have := Nat.mul_le_mul hk3 (by omega : 2 ≤ k - 1); omega
            have hRtag_pow_le : Rtag ^ Mtag ≤ S.capTag := by
              have hR_le : Rtag ≤ 4 * ((L + Le + 1) + 1) := by dsimp [Rtag]; omega
              have h1 : Rtag ^ Mtag ≤ 4 ^ Mtag * ((L + Le + 1) + 1) ^ Mtag := by
                rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hR_le Mtag
              have h2 : ((L + Le + 1) + 1) ^ Mtag ≤ Mtag ^ Mtag * 2 ^ (L + Le + 1) :=
                add_one_pow_le_pow_mul_two_pow (L + Le + 1) Mtag hMtag_pos
              have h3 : 4 ^ Mtag * Mtag ^ Mtag = (4 * Mtag) ^ Mtag := (Nat.mul_pow 4 Mtag Mtag).symm
              have h4 : (4 * Mtag) ^ Mtag ≤ (12 * k ^ 2 + 4) ^ (12 * k ^ 2 + 4) := by
                have hbase : 4 * Mtag ≤ 12 * k ^ 2 + 4 := by omega
                have hexp : Mtag ≤ 12 * k ^ 2 + 4 := by omega
                exact (Nat.pow_le_pow_left hbase Mtag).trans
                  (Nat.pow_le_pow_right (by omega) hexp)
              have h5 : (12 * k ^ 2 + 4) ^ (12 * k ^ 2 + 4) ≤ pad := by
                dsimp only [pad, bpPadExp]; rw [hku]; exact pow_le_two_pow_sq _
              have h6 : 2 ^ (L + Le + 1) ≤ 8 * (n + 1) * (m + 1) := by
                have hL2 : 2 ^ L ≤ 2 * (n + 1) := (two_pow_size_le n).trans (by omega)
                have hLe2 : 2 ^ Le ≤ 2 * (m + 1) := (two_pow_size_le m).trans (by omega)
                rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
                have := Nat.mul_le_mul hL2 hLe2
                nlinarith
              have h12 : Rtag ^ Mtag ≤ (4 * Mtag) ^ Mtag * 2 ^ (L + Le + 1) := by
                calc Rtag ^ Mtag ≤ 4 ^ Mtag * (Mtag ^ Mtag * 2 ^ (L + Le + 1)) :=
                      h1.trans (Nat.mul_le_mul_left _ h2)
                  _ = (4 * Mtag) ^ Mtag * 2 ^ (L + Le + 1) := by rw [← Nat.mul_assoc, h3]
              calc Rtag ^ Mtag ≤ pad * (8 * (n + 1) * (m + 1)) :=
                    h12.trans (Nat.mul_le_mul (h4.trans h5) h6)
                _ = S.capTag := by dsimp [S, mkBPScale]; ring
            have hcapTag : ∀ t ≤ Mtag, capPow S.capTag Rtag t = Rtag ^ t := fun t ht =>
              min_eq_right ((Nat.pow_le_pow_right (by dsimp [Rtag]; omega) ht).trans hRtag_pow_le)
            -- Show `S` matches the pure scales of `buildCoreBP`
            have hBA : S.BA = Rtag * 5 ^ L := by
              change Rtag * capPow S.cap5L 5 L = Rtag * 5 ^ L; rw [hcap5L L le_rfl]
            have hBE : S.BE = Rtag * 5 ^ Le := by
              change Rtag * capPow S.cap5Le 5 Le = Rtag * 5 ^ Le; rw [hcap5Le Le le_rfl]
            have hMdata : S.Mdata = (Rtag * 5 ^ L) * (Rtag * 5 ^ L) * (Rtag * 5 ^ Le) := by
              change S.BA * S.BA * S.BE = _; rw [hBA, hBE]
            have hMlow : S.Mlow = Rtag ^ Mtag * S.Mdata := by
              change capPow S.capTag Rtag Mtag * S.Mdata = _; rw [hcapTag Mtag le_rfl]
            have hWsync : S.Wsync = (S.Nsync + 2) * (Rtag ^ Mtag * S.Mdata) := by
              change (S.Nsync + 2) * S.Mlow = _; rw [hMlow]
            have hWedge : S.Wedge = (D + 2) * (S.Nsync + 2) * S.Wsync := rfl
            unfold buildCoreBPPadded buildCoreBP
            dsimp only
            have hedge_eq : ∀ d ∈ List.range D, ∀ e ∈ List.range m,
                edgeItemWtPadded S pairs d e =
                  let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
                  let uv := pairs.getD e (0, 0); let u := if i < j then uv.1 else uv.2
                  let se := if i < j then enc5 Le e else enc5Compl Le e
                  S.Wedge + Rtag ^ d * S.Mdata +
                    packData S.BA S.BA (slotAVal L r (k - 1) u) (slotBVal L r (k - 1) u) se := by
              intro d hd e _
              have hd_lt : d < D := List.mem_range.mp hd
              unfold edgeItemWtPadded
              have hS_L : S.L = L := rfl
              have hS_Le : S.Le = Le := rfl
              have hS_k : S.k = k := rfl
              have hS_Rtag : S.Rtag = Rtag := rfl
              simp only [hS_L, hS_Le, hS_k, hS_Rtag, hcapTag d (by omega),
                enc5Un_eq (fun b hb => hcap5L b hb.le),
                enc5ComplUn_eq (fun b hb => hcap5L b hb.le),
                enc5Un_eq (fun b hb => hcap5Le b hb.le),
                enc5ComplUn_eq (fun b hb => hcap5Le b hb.le)]
              rfl
            have hes_eq : ∀ p ∈ List.range P, ∀ b ∈ List.range Le,
                edgeSyncPairPadded S p b =
                  [S.Wsync + Rtag ^ (D + p) * S.Mdata + packData S.BA S.BA 0 0 (5 ^ b),
                   S.Wsync + Rtag ^ (D + p) * S.Mdata + 0] := by
              intro p hp b hb
              have hp_lt : p < P := List.mem_range.mp hp
              have hb_lt : b < Le := List.mem_range.mp hb
              unfold edgeSyncPairPadded
              change [S.Wsync + capPow S.capTag Rtag (D + p) * S.Mdata +
                  packData S.BA S.BA 0 0 (capPow S.cap5Le 5 b),
                S.Wsync + capPow S.capTag Rtag (D + p) * S.Mdata] = _
              rw [hcapTag (D + p) (by omega), hcap5Le b hb_lt.le, Nat.add_zero]
            have hls_eq : ∀ c ∈ List.range C, ∀ b ∈ List.range L,
                linkSyncPairPadded S c b =
                  let dval := if (c % (k - 2)) % 2 = 0 then packData S.BA S.BA (5 ^ b) 0 0
                    else packData S.BA S.BA 0 (5 ^ b) 0
                  [S.Wsync + Rtag ^ (D + P + c) * S.Mdata + dval,
                   S.Wsync + Rtag ^ (D + P + c) * S.Mdata + 0] := by
              intro c hc b hb
              have hc_lt : c < C := List.mem_range.mp hc
              have hb_lt : b < L := List.mem_range.mp hb
              unfold linkSyncPairPadded
              change (let r := c % (k - 2); let p5 := capPow S.cap5L 5 b
                let dval := if r % 2 = 0 then packData S.BA S.BA p5 0 0
                  else packData S.BA S.BA 0 p5 0
                [S.Wsync + capPow S.capTag Rtag (D + P + c) * S.Mdata + dval,
                 S.Wsync + capPow S.capTag Rtag (D + P + c) * S.Mdata]) = _
              rw [hcapTag (D + P + c) (by omega), hcap5L b hb_lt.le, Nat.add_zero]
            have htarg_eq : ∀ d ∈ List.range D,
                activeTargetPadded S d =
                  let r := d % (k - 1)
                  let dataT := packData S.BA S.BA (slotATarget L r (k - 1))
                    (slotBTarget L r (k - 1)) (ones5 Le)
                  S.Wedge + activeSyncCount k L Le r * S.Wsync +
                    targetTagVal k L Le Rtag d * S.Mdata + dataT := by
              intro d hd
              have hd_lt : d < D := List.mem_range.mp hd
              set i := d / (k - 1); set r := d % (k - 1); set j := nbrAt i r
              have hi_lt : i < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              have hr_lt : r < k - 1 := Nat.mod_lt d (by omega)
              have hj_lt : j < k := nbrAt_lt hr_lt
              have hp_lt : (undirPairsList k).idxOf (min i j, max i j) < P :=
                List.idxOf_lt_length_of_mem (mem_undirPairsList_iff.mpr
                  ⟨by have := nbrAt_ne i r; omega, by omega⟩)
              have hc1_lt : i * (k - 2) + (r - 1) < C := by
                calc i * (k - 2) + (r - 1) < i * (k - 2) + (k - 2) := by omega
                  _ = (i + 1) * (k - 2) := by ring
                  _ ≤ k * (k - 2) := Nat.mul_le_mul_right _ hi_lt
              have hc2_lt : r + 1 < k - 1 → i * (k - 2) + r < C := fun h => by
                calc i * (k - 2) + r < i * (k - 2) + (k - 2) := by omega
                  _ = (i + 1) * (k - 2) := by ring
                  _ ≤ k * (k - 2) := Nat.mul_le_mul_right _ hi_lt
              unfold activeTargetPadded
              have hS_fields : S.k = k ∧ S.L = L ∧ S.Le = Le ∧ S.D = D ∧ S.P = P ∧
                  S.Rtag = Rtag ∧ S.upairs = undirPairsList k := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have ht0 : capPow S.capTag Rtag (D + (undirPairsList k).idxOf (min i j, max i j)) =
                  Rtag ^ (D + (undirPairsList k).idxOf (min i j, max i j)) :=
                hcapTag _ (by omega)
              have ht1 : (if 0 < r then L * capPow S.capTag Rtag
                  (D + P + (i * (k - 2) + (r - 1))) else 0) =
                  if 0 < r then L * Rtag ^ (D + P + (i * (k - 2) + (r - 1))) else 0 := by
                split_ifs with h0
                · rw [hcapTag _ (by omega)]
                · rfl
              have ht2 : (if r + 1 < k - 1 then L * capPow S.capTag Rtag
                  (D + P + (i * (k - 2) + r)) else 0) =
                  if r + 1 < k - 1 then L * Rtag ^ (D + P + (i * (k - 2) + r)) else 0 := by
                split_ifs with h1
                · rw [hcapTag _ (by have := hc2_lt h1; omega)]
                · rfl
              simp only [hS_fields.1, hS_fields.2.1, hS_fields.2.2.1, hS_fields.2.2.2.1,
                hS_fields.2.2.2.2.1, hS_fields.2.2.2.2.2.1, hS_fields.2.2.2.2.2.2,
                hcapTag d (by omega), ones5Un_eq (fun b hb => hcap5L b hb.le),
                ones5Un_eq (fun b hb => hcap5Le b hb.le)]
              change S.Wedge + activeSyncCount k L Le r * S.Wsync +
                (Rtag ^ d + Le * capPow S.capTag Rtag
                    (D + (undirPairsList k).idxOf (min i j, max i j)) +
                  (if 0 < r then L * capPow S.capTag Rtag (D + P + (i * (k - 2) +
                    (r - 1))) else 0) +
                  (if r + 1 < k - 1 then
                    L * capPow S.capTag Rtag (D + P + (i * (k - 2) + r)) else 0)) * S.Mdata +
                packData S.BA S.BA (slotATarget L r (k - 1)) (slotBTarget L r (k - 1)) (ones5 Le) =
                  _
              rw [ht0, ht1, ht2]; rfl
            -- Rewrite the LHS lists using `hedge_eq`, `hes_eq`, `hls_eq`, `htarg_eq` and `hBA`,
            -- `hBE`, `hMdata`, `hMlow`
            have hS_D : S.D = D := rfl
            have hS_m : S.m = m := rfl
            have hS_P : S.P = P := rfl
            have hS_Le' : S.Le = Le := rfl
            have hS_C : S.C = C := rfl
            have hS_L' : S.L = L := rfl
            have hnf_eq :
                ((List.range S.D).flatMap fun d =>
                  (List.range S.m).map fun e => edgeItemWtPadded S pairs d e) ++
                ((List.range S.P).flatMap fun p =>
                  (List.range S.Le).flatMap fun b => edgeSyncPairPadded S p b) ++
                ((List.range S.C).flatMap fun c =>
                  (List.range S.L).flatMap fun b => linkSyncPairPadded S c b) =
                (allNonFillerDescs D m P Le C L).map (fun
                  | .edgeItem d e =>
                      let i := d / (k - 1); let r := d % (k - 1); let j := nbrAt i r
                      let uv := pairs.getD e (0, 0); let u := if i < j then uv.1 else uv.2
                      let se := if i < j then enc5 Le e else enc5Compl Le e
                      S.Wedge + Rtag ^ d * S.Mdata +
                        packData S.BA S.BA (slotAVal L r (k - 1) u) (slotBVal L r (k - 1) u) se
                  | .edgeSync p b pol =>
                      S.Wsync + Rtag ^ (D + p) * S.Mdata +
                        (if pol then packData S.BA S.BA 0 0 (5 ^ b) else 0)
                  | .linkSync c b pol =>
                      let r := c % (k - 2)
                      let dval := if r % 2 = 0 then packData S.BA S.BA (5 ^ b) 0 0
                        else packData S.BA S.BA 0 (5 ^ b) 0
                      S.Wsync + Rtag ^ (D + P + c) * S.Mdata + (if pol then dval else 0)
                  | _ => 0) := by
              rw [hS_D, hS_m, hS_P, hS_Le', hS_C, hS_L']
              unfold allNonFillerDescs
              simp only [List.map_append, List.map_flatMap, List.map_map, List.map_cons,
                List.map_nil, Function.comp_def, ite_true]
              refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
              · exact List.flatMap_congr fun d hd =>
                  List.map_congr_left fun e he => hedge_eq d hd e he
              · exact List.flatMap_congr fun p hp =>
                  List.flatMap_congr fun b hb => hes_eq p hp b hb
              · exact List.flatMap_congr fun c hc =>
                  List.flatMap_congr fun b hb => hls_eq c hc b hb
            have hact_eq : (List.range S.D).map (activeTargetPadded S) =
                (List.range D).map fun d =>
                  let r := d % (k - 1)
                  let dataT := packData S.BA S.BA (slotATarget L r (k - 1))
                    (slotBTarget L r (k - 1)) (ones5 Le)
                  S.Wedge + activeSyncCount k L Le r * S.Wsync +
                    targetTagVal k L Le Rtag d * S.Mdata + dataT := by
              rw [hS_D]; exact List.map_congr_left htarg_eq
            have hS_Nsync : S.Nsync = P * (2 * Le) + C * (2 * L) := rfl
            rw [show mkBPScale k n pad pairs.length = S from rfl]
            generalize S = S₀ at hnf_eq hact_eq hS_D hWedge hWsync hMdata hBA hS_Nsync ⊢
            rw [hnf_eq, hact_eq, hS_D, hWedge, hWsync, hMdata, hBA, hS_Nsync]
            unfold allDescsList
            simp only [List.map_append, List.map_map, List.map_singleton, Function.comp_def]
            refine mk_ubp_eq_of_tail (List.map_congr_left fun x hx => ?_)
            rcases mem_allNonFillerDescs_iff.mp hx with ⟨_, _, _, _, rfl⟩ |
              ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> rfl

/-! ### Polynomial-Time Certificates for `bpPadExp` and `cliqueToExactBPPadded` -/

private theorem computableInPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2) (encPair encUnary encUnary) encUnary := by
  have hchar (p : ℕ × ℕ) : p.1 / p.2 =
      if decide (p.2 = 0) then 0
      else ((List.range p.1).filter fun q => decide (p.2 * (q + 1) ≤ p.1)).length := by
    by_cases hb : p.2 = 0
    · simp [hb]
    · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hb_pos : 0 < p.2 := Nat.pos_of_ne_zero hb
      have hdiv_le : p.1 / p.2 ≤ p.1 := Nat.div_le_self p.1 p.2
      have hfilt : (List.range p.1).filter (fun q => decide (p.2 * (q + 1) ≤ p.1)) =
          List.range (p.1 / p.2) := by
        have hlt_iff : ∀ q, q < p.1 ∧ p.2 * (q + 1) ≤ p.1 ↔ q < p.1 / p.2 := by
          intro q; constructor
          · rintro ⟨_, hle⟩
            have := Nat.div_le_div_right (c := p.2) hle
            rw [Nat.mul_div_cancel_left _ hb_pos] at this; omega
          · intro hlt
            refine ⟨hlt.trans_le hdiv_le, ?_⟩
            calc p.2 * (q + 1) ≤ p.2 * (p.1 / p.2) := Nat.mul_le_mul_left p.2 hlt
              _ ≤ p.1 := Nat.mul_div_le p.1 p.2
        have hgen : ∀ n k, k ≤ n → (∀ q < n, (decide (p.2 * (q + 1) ≤ p.1) = true ↔ q < k)) →
            (List.range n).filter (fun q => decide (p.2 * (q + 1) ≤ p.1)) = List.range k := by
          intro n; induction n with
          | zero => intro k hk _; rw [show k = 0 by omega]; rfl
          | succ n ih =>
            intro k hk hiff
            rw [List.range_succ, List.filter_append, List.filter_singleton]
            by_cases hkn : k ≤ n
            · have hf : decide (p.2 * (n + 1) ≤ p.1) = false :=
                Bool.eq_false_iff.mpr fun h => by
                  have := (hiff n (Nat.lt_succ_self n)).mp h; omega
              rw [hf]
              simp only [Bool.cond_false, List.append_nil]
              exact ih k hkn fun q hq => hiff q (Nat.lt_succ_of_lt hq)
            · have hk_eq : k = n + 1 := by omega
              subst hk_eq
              have ht : decide (p.2 * (n + 1) ≤ p.1) = true :=
                (hiff n (Nat.lt_succ_self n)).mpr (Nat.lt_succ_self n)
              rw [ht]
              simp only [Bool.cond_true, List.range_succ]
              congr 1
              exact ih n le_rfl fun q hq => by
                rw [hiff q (Nat.lt_succ_of_lt hq)]
                exact ⟨fun _ => hq, fun h => Nat.lt_succ_of_lt h⟩
        exact hgen p.1 (p.1 / p.2) hdiv_le fun q hq => by
          rw [decide_eq_true_eq]
          exact ⟨fun h => (hlt_iff q).mp ⟨hq, h⟩, fun h => ((hlt_iff q).mpr h).2⟩
      rw [hfilt, List.length_range]
  have hcomp : ComputableInPolyTime
      (fun p : ℕ × ℕ => if decide (p.2 = 0) then 0
        else ((List.range p.1).filter fun q => decide (p.2 * (q + 1) ≤ p.1)).length)
      (encPair encUnary encUnary) encUnary := by
    have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 = 0))
        (encPair encUnary encUnary) encBool := by fun_prop
    have hfilt : ComputableInPolyTime
        (fun p : ℕ × ℕ => (List.range p.1).filter fun q => decide (p.2 * (q + 1) ≤ p.1))
        (encPair encUnary encUnary) (encList encUnary) := by
      refine filterWithInput (ComputableInPolyTime.range.comp (fst _ _)) ?_
      have hb : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.1.2)
          (encPair (encPair encUnary encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
      have ha : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.1.1)
          (encPair (encPair encUnary encUnary) encUnary) encUnary := (fst _ _).comp (fst _ _)
      have hq : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => r.2)
          (encPair (encPair encUnary encUnary) encUnary) encUnary := snd _ _
      exact unary_le' (by fun_prop) ha
    exact hcond.ite' (const 0) ((length_list encUnary).comp hfilt)
  exact hcomp.of_enc_eq fun p => congrArg encUnary (hchar p)

private theorem computableInPolyTime_unary_mod :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 % p.2) (encPair encUnary encUnary) encUnary := by
  have hchar (p : ℕ × ℕ) : p.1 % p.2 = p.1 - p.2 * (p.1 / p.2) := by
    have := Nat.div_add_mod p.1 p.2; omega
  have hcomp : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 - p.2 * (p.1 / p.2))
      (encPair encUnary encUnary) encUnary :=
    unary_sub' (fst _ _) (unary_mul' (snd _ _) computableInPolyTime_unary_div)
  exact hcomp.of_enc_eq fun p => congrArg encUnary (hchar p)

private theorem computableInPolyTime_unary_sum :
    ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have hq := fst (encPair (encList encUnary) encUnary) encUnary
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (par := fun l : List ℕ => l) (list := fun l => l)
    (step := fun _ s a => s + a) id' id' (const 0) (unary_add.comp (hq.snd'.prod (snd _ _)))
    (growth := fun l => (encList encUnary l).length + 1) (.add .self (.const 1))
    (fun l s a ha => by
      have := length_le_encList_of_mem encUnary ha
      simp only [encUnary_apply, List.length_replicate] at this ⊢; omega)
  simpa only [← List.sum_eq_foldl_nat] using h

private theorem computableInPolyTime_capPow {γ : Type} {encG : γ ↪ List Bool}
    {fcap fbase fexp : γ → ℕ}
    (hcap : ComputableInPolyTime fcap encG encUnary)
    (hbase : ComputableInPolyTime fbase encG encUnary)
    (hexp : ComputableInPolyTime fexp encG encUnary) :
    ComputableInPolyTime (fun g => capPow (fcap g) (fbase g) (fexp g)) encG encUnary :=
  binary_min_unary' hcap (binary_pow' (unary_to_binary.comp hbase) hexp)

private theorem computableInPolyTime_enc5Un {γ : Type} {encG : γ ↪ List Bool}
    {fW fcap fx : γ → ℕ}
    (hW : ComputableInPolyTime fW encG encUnary)
    (hcap : ComputableInPolyTime fcap encG encUnary)
    (hx : ComputableInPolyTime fx encG encUnary) :
    ComputableInPolyTime (fun g => enc5Un (fW g) (fcap g) (fx g)) encG encUnary := by
  unfold enc5Un
  refine computableInPolyTime_unary_sum.comp (mapWithInput (ComputableInPolyTime.range.comp hW) ?_)
  have hbit : ComputableInPolyTime
      (fun r : γ × ℕ => (encNat (fx r.1)).getD r.2 false) (encPair encG encUnary) encBool :=
    bitsGetDWithInput (natBits.comp (unary_to_binary.comp (hx.comp (fst _ _)))) (snd _ _) false
  exact unary_mul' (hbit.ite' (const 1) (const 0))
    (computableInPolyTime_capPow (hcap.comp (fst _ _)) (const 5) (snd _ _))

private theorem computableInPolyTime_enc5ComplUn {γ : Type} {encG : γ ↪ List Bool}
    {fW fcap fx : γ → ℕ}
    (hW : ComputableInPolyTime fW encG encUnary)
    (hcap : ComputableInPolyTime fcap encG encUnary)
    (hx : ComputableInPolyTime fx encG encUnary) :
    ComputableInPolyTime (fun g => enc5ComplUn (fW g) (fcap g) (fx g)) encG encUnary := by
  unfold enc5ComplUn
  refine computableInPolyTime_unary_sum.comp (mapWithInput (ComputableInPolyTime.range.comp hW) ?_)
  have hbit : ComputableInPolyTime
      (fun r : γ × ℕ => (encNat (fx r.1)).getD r.2 false) (encPair encG encUnary) encBool :=
    bitsGetDWithInput (natBits.comp (unary_to_binary.comp (hx.comp (fst _ _)))) (snd _ _) false
  exact unary_mul' (hbit.ite' (const 0) (const 1))
    (computableInPolyTime_capPow (hcap.comp (fst _ _)) (const 5) (snd _ _))

private theorem computableInPolyTime_ones5Un {γ : Type} {encG : γ ↪ List Bool}
    {fW fcap : γ → ℕ}
    (hW : ComputableInPolyTime fW encG encUnary)
    (hcap : ComputableInPolyTime fcap encG encUnary) :
    ComputableInPolyTime (fun g => ones5Un (fW g) (fcap g)) encG encUnary := by
  unfold ones5Un
  refine computableInPolyTime_unary_sum.comp (mapWithInput (ComputableInPolyTime.range.comp hW) ?_)
  exact computableInPolyTime_capPow (hcap.comp (fst _ _)) (const 5) (snd _ _)

private theorem computableInPolyTime_packData {γ : Type} {encG : γ ↪ List Bool}
    {fBA fBB fa fb fe : γ → ℕ}
    (hBA : ComputableInPolyTime fBA encG encUnary)
    (hBB : ComputableInPolyTime fBB encG encUnary)
    (ha : ComputableInPolyTime fa encG encUnary)
    (hb : ComputableInPolyTime fb encG encUnary)
    (he : ComputableInPolyTime fe encG encUnary) :
    ComputableInPolyTime (fun g => packData (fBA g) (fBB g) (fa g) (fb g) (fe g)) encG encUnary :=
  unary_add' ha (unary_mul' hBA (unary_add' hb (unary_mul' hBB he)))

private theorem ite_prop {γ α : Type} {encG : γ ↪ List Bool} {encA : α ↪ List Bool}
    {P : γ → Prop} [DecidablePred P] {ft ff : γ → α}
    (hp : ComputableInPolyTime (fun x => decide (P x)) encG encBool)
    (ht : ComputableInPolyTime ft encG encA) (hf : ComputableInPolyTime ff encG encA) :
    ComputableInPolyTime (fun x => if P x then ft x else ff x) encG encA :=
  (hp.ite' ht hf).of_enc_eq fun x => by simp

private theorem computableInPolyTime_nbrAt {γ : Type} {encG : γ ↪ List Bool}
    {fi fr : γ → ℕ}
    (hi : ComputableInPolyTime fi encG encUnary)
    (hr : ComputableInPolyTime fr encG encUnary) :
    ComputableInPolyTime (fun g => nbrAt (fi g) (fr g)) encG encUnary := by
  unfold nbrAt
  exact ite_prop (unary_lt' hr hi) hr (unary_add' hr (const 1))

private theorem computableInPolyTime_canonicalEdgePairs :
    ComputableInPolyTime canonicalEdgePairs encGraph (encList (encPair encUnary encUnary)) := by
  unfold canonicalEdgePairs
  have hV : ComputableInPolyTime (fun G : Graph => G.distinctVertices) encGraph (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hV
  have hcart : ComputableInPolyTime
      (fun G : Graph => (List.range G.distinctVertices.length).flatMap fun u =>
        (List.range G.distinctVertices.length).map fun v => (u, v))
      encGraph (encList (encPair encUnary encUnary)) := by
    refine flatMapWithInput (ComputableInPolyTime.range.comp hn) ?_
    refine mapWithInput (ComputableInPolyTime.range.comp (hn.comp (fst _ _))) ?_
    exact ((snd _ _).comp (fst _ _)).prod (snd _ _)
  refine filterWithInput hcart ?_
  let E := encPair encGraph (encPair encUnary encUnary)
  have hG : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.1) E encGraph := fst _ _
  have hu : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.2.1) E encUnary :=
    (fst _ _).comp (snd _ _)
  have hv : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.2.2) E encUnary :=
    (snd _ _).comp (snd _ _)
  have hVu : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.1.distinctVertices.getD q.2.1 0)
      E encNat := listGetDWithInput (hV.comp hG) hu 0
  have hVv : ComputableInPolyTime (fun q : Graph × (ℕ × ℕ) => q.1.distinctVertices.getD q.2.2 0)
      E encNat := listGetDWithInput (hV.comp hG) hv 0
  exact bool_and' (unary_lt' hu hv) (Graph.computableInPolyTime_adjBool_comp hG hVu hVv)

private theorem computableInPolyTime_undirPairsList :
    ComputableInPolyTime undirPairsList encUnary (encList (encPair encUnary encUnary)) := by
  unfold undirPairsList
  refine flatMapWithInput ComputableInPolyTime.range ?_
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).filter fun j => decide (p.2 < j))
      (encPair encUnary encUnary) (encList encUnary) := by
    refine filterWithInput (ComputableInPolyTime.range.comp (fst _ _)) ?_
    exact unary_lt' ((snd _ _).comp (fst _ _)) (snd _ _)
  refine mapWithInput hfilt ?_
  exact ((snd _ _).comp (fst _ _)).prod (snd _ _)

private theorem computableInPolyTime_bpPadExp :
    ComputableInPolyTime bpPadExp encCliqueInstance encUnary := by
  unfold bpPadExp
  have hn : ComputableInPolyTime (fun x : CliqueInstance => x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp (by fun_prop))
  have hku : ComputableInPolyTime
      (fun x : CliqueInstance => min x.graph.distinctVertices.length x.m)
      encCliqueInstance encUnary :=
    binary_min_unary' hn (by fun_prop)
  fun_prop

private theorem computableInPolyTime_buildCoreBPPadded :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ) => buildCoreBPPadded q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) (encList (encPair encUnary encUnary)))
      encUnaryBinPacking := by
  let E := encPair (encPair (encPair encUnary encUnary) encUnary)
    (encList (encPair encUnary encUnary))
  let Q := ((ℕ × ℕ) × ℕ) × List (ℕ × ℕ)
  let S (q : Q) : BPScale := mkBPScale q.1.1.1 q.1.1.2 q.1.2 q.2.length
  have hk : ComputableInPolyTime (fun q : Q => (S q).k) E encUnary :=
    (fst _ _).comp ((fst _ _).comp (fst _ _))
  have hn : ComputableInPolyTime (fun q : Q => (S q).n) E encUnary :=
    (snd _ _).comp ((fst _ _).comp (fst _ _))
  have hpad : ComputableInPolyTime (fun q : Q => (S q).pad) E encUnary :=
    (snd _ _).comp (fst _ _)
  have hpairs : ComputableInPolyTime (fun q : Q => q.2) E (encList (encPair encUnary encUnary)) :=
    snd _ _
  have hm : ComputableInPolyTime (fun q : Q => (S q).m) E encUnary :=
    (length_list (encPair encUnary encUnary)).comp hpairs
  have hL : ComputableInPolyTime (fun q : Q => (S q).L) E encUnary :=
    binary_size.comp (unary_to_binary.comp hn)
  have hLe : ComputableInPolyTime (fun q : Q => (S q).Le) E encUnary :=
    binary_size.comp (unary_to_binary.comp hm)
  have hD : ComputableInPolyTime (fun q : Q => (S q).D) E encUnary :=
    unary_mul' hk (unary_sub' hk (const 1))
  have hupairs : ComputableInPolyTime (fun q : Q => (S q).upairs) E
      (encList (encPair encUnary encUnary)) := computableInPolyTime_undirPairsList.comp hk
  have hP : ComputableInPolyTime (fun q : Q => (S q).P) E encUnary :=
    (length_list (encPair encUnary encUnary)).comp hupairs
  have hC : ComputableInPolyTime (fun q : Q => (S q).C) E encUnary :=
    unary_mul' hk (unary_sub' hk (const 2))
  have hMtag : ComputableInPolyTime (fun q : Q => (S q).Mtag) E encUnary :=
    unary_add' (unary_add' hD hP) hC
  have hRtag : ComputableInPolyTime (fun q : Q => (S q).Rtag) E encUnary :=
    unary_add' (unary_add' (unary_mul' (const 2) hL) hLe) (const 4)
  have hcap5L : ComputableInPolyTime (fun q : Q => (S q).cap5L) E encUnary :=
    unary_mul' (const 8) ((unary_pow 3).comp (unary_add' hn (const 1)))
  have hcap5Le : ComputableInPolyTime (fun q : Q => (S q).cap5Le) E encUnary :=
    unary_mul' (const 8) ((unary_pow 3).comp (unary_add' hm (const 1)))
  have hcapTag : ComputableInPolyTime (fun q : Q => (S q).capTag) E encUnary :=
    unary_mul' (unary_mul' (unary_mul' (const 8) hpad) (unary_add' hn (const 1)))
      (unary_add' hm (const 1))
  have hBA : ComputableInPolyTime (fun q : Q => (S q).BA) E encUnary :=
    unary_mul' hRtag (computableInPolyTime_capPow hcap5L (const 5) hL)
  have hBE : ComputableInPolyTime (fun q : Q => (S q).BE) E encUnary :=
    unary_mul' hRtag (computableInPolyTime_capPow hcap5Le (const 5) hLe)
  have hMdata : ComputableInPolyTime (fun q : Q => (S q).Mdata) E encUnary :=
    unary_mul' (unary_mul' hBA hBA) hBE
  have hMlow : ComputableInPolyTime (fun q : Q => (S q).Mlow) E encUnary :=
    unary_mul' (computableInPolyTime_capPow hcapTag hRtag hMtag) hMdata
  have hNsync : ComputableInPolyTime (fun q : Q => (S q).Nsync) E encUnary :=
    unary_add' (unary_mul' hP (unary_mul' (const 2) hLe)) (unary_mul' hC (unary_mul' (const 2) hL))
  have hWsync : ComputableInPolyTime (fun q : Q => (S q).Wsync) E encUnary :=
    unary_mul' (unary_add' hNsync (const 2)) hMlow
  have hWedge : ComputableInPolyTime (fun q : Q => (S q).Wedge) E encUnary :=
    unary_mul' (unary_mul' (unary_add' hD (const 2)) (unary_add' hNsync (const 2))) hWsync
  have hdiv : ∀ {γ : Type} {encG : γ ↪ List Bool} {fa fb : γ → ℕ},
      ComputableInPolyTime fa encG encUnary → ComputableInPolyTime fb encG encUnary →
      ComputableInPolyTime (fun g => fa g / fb g) encG encUnary :=
    fun ha hb => computableInPolyTime_unary_div.comp (ha.prod hb)
  have hmod : ∀ {γ : Type} {encG : γ ↪ List Bool} {fa fb : γ → ℕ},
      ComputableInPolyTime fa encG encUnary → ComputableInPolyTime fb encG encUnary →
      ComputableInPolyTime (fun g => fa g % fb g) encG encUnary :=
    fun ha hb => computableInPolyTime_unary_mod.comp (ha.prod hb)
  -- 1. `edgeItems`
  have hedgeItems : ComputableInPolyTime
      (fun q : Q => (List.range (S q).D).flatMap fun d =>
        (List.range (S q).m).map fun e => edgeItemWtPadded (S q) q.2 d e)
      E (encList encUnary) := by
    refine flatMapWithInput (ComputableInPolyTime.range.comp hD) ?_
    refine mapWithInput (ComputableInPolyTime.range.comp (hm.comp (fst _ _))) ?_
    let E2 := encPair (encPair E encUnary) encUnary
    have hq : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.1.1) E2 E := (fst _ _).comp (fst _ _)
    have hd : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.1.2) E2 encUnary :=
      (snd _ _).comp (fst _ _)
    have he : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.2) E2 encUnary := snd _ _
    have hk1 := unary_sub' (hk.comp hq) (const 1)
    have hi := hdiv hd hk1
    have hr := hmod hd hk1
    have hj := computableInPolyTime_nbrAt hi hr
    have huv := listGetDWithInput (hpairs.comp hq) he (0, 0)
    have hu := ite_prop (unary_lt' hi hj) ((fst _ _).comp huv) ((snd _ _).comp huv)
    have hr2 := hmod hr (const 2)
    have hsa := ite_prop (decide_eq' hr2 (const 0))
      (ite_prop (unary_lt' (unary_add' hr (const 1)) hk1)
        (computableInPolyTime_enc5Un (hL.comp hq) (hcap5L.comp hq) hu) (const 0))
      (computableInPolyTime_enc5ComplUn (hL.comp hq) (hcap5L.comp hq) hu)
    have hsb := ite_prop (decide_eq' hr2 (const 1))
      (ite_prop (unary_lt' (unary_add' hr (const 1)) hk1)
        (computableInPolyTime_enc5Un (hL.comp hq) (hcap5L.comp hq) hu) (const 0))
      (ite_prop (unary_lt' (const 0) hr)
        (computableInPolyTime_enc5ComplUn (hL.comp hq) (hcap5L.comp hq) hu) (const 0))
    have hse := ite_prop (unary_lt' hi hj)
      (computableInPolyTime_enc5Un (hLe.comp hq) (hcap5Le.comp hq) he)
      (computableInPolyTime_enc5ComplUn (hLe.comp hq) (hcap5Le.comp hq) he)
    have hres := unary_add'
      (unary_add' (hWedge.comp hq)
        (unary_mul' (computableInPolyTime_capPow (hcapTag.comp hq) (hRtag.comp hq) hd)
          (hMdata.comp hq)))
      (computableInPolyTime_packData (hBA.comp hq) (hBA.comp hq) hsa hsb hse)
    exact hres.of_enc_eq fun _ => rfl
  -- 2. `edgeSyncItems`
  have hedgeSync : ComputableInPolyTime
      (fun q : Q => (List.range (S q).P).flatMap fun p =>
        (List.range (S q).Le).flatMap fun b => edgeSyncPairPadded (S q) p b)
      E (encList encUnary) := by
    refine flatMapWithInput (ComputableInPolyTime.range.comp hP) ?_
    refine flatMapWithInput (ComputableInPolyTime.range.comp (hLe.comp (fst _ _))) ?_
    let E2 := encPair (encPair E encUnary) encUnary
    have hq : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.1.1) E2 E := (fst _ _).comp (fst _ _)
    have hp : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.1.2) E2 encUnary :=
      (snd _ _).comp (fst _ _)
    have hb : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.2) E2 encUnary := snd _ _
    have hbase := unary_add' (hWsync.comp hq)
      (unary_mul' (computableInPolyTime_capPow (hcapTag.comp hq) (hRtag.comp hq)
        (unary_add' (hD.comp hq) hp)) (hMdata.comp hq))
    have hhi := unary_add' hbase
      (computableInPolyTime_packData (hBA.comp hq) (hBA.comp hq) (const 0) (const 0)
        (computableInPolyTime_capPow (hcap5Le.comp hq) (const 5) hb))
    have hres := (cons encUnary).comp (hhi.prod ((cons encUnary).comp (hbase.prod (const []))))
    exact hres.of_enc_eq fun _ => rfl
  -- 3. `linkSyncItems`
  have hlinkSync : ComputableInPolyTime
      (fun q : Q => (List.range (S q).C).flatMap fun c =>
        (List.range (S q).L).flatMap fun b => linkSyncPairPadded (S q) c b)
      E (encList encUnary) := by
    refine flatMapWithInput (ComputableInPolyTime.range.comp hC) ?_
    refine flatMapWithInput (ComputableInPolyTime.range.comp (hL.comp (fst _ _))) ?_
    let E2 := encPair (encPair E encUnary) encUnary
    have hq : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.1.1) E2 E := (fst _ _).comp (fst _ _)
    have hc : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.1.2) E2 encUnary :=
      (snd _ _).comp (fst _ _)
    have hb : ComputableInPolyTime (fun z : (Q × ℕ) × ℕ => z.2) E2 encUnary := snd _ _
    have hr := hmod hc (unary_sub' (hk.comp hq) (const 2))
    have hp5 := computableInPolyTime_capPow (hcap5L.comp hq) (const 5) hb
    have hdval := ite_prop (decide_eq' (hmod hr (const 2)) (const 0))
      (computableInPolyTime_packData (hBA.comp hq) (hBA.comp hq) hp5 (const 0) (const 0))
      (computableInPolyTime_packData (hBA.comp hq) (hBA.comp hq) (const 0) hp5 (const 0))
    have hbase := unary_add' (hWsync.comp hq)
      (unary_mul' (computableInPolyTime_capPow (hcapTag.comp hq) (hRtag.comp hq)
        (unary_add' (unary_add' (hD.comp hq) (hP.comp hq)) hc)) (hMdata.comp hq))
    have hres := (cons encUnary).comp
      ((unary_add' hbase hdval).prod ((cons encUnary).comp (hbase.prod (const []))))
    exact hres.of_enc_eq fun _ => rfl
  have hnonFiller := (listAppend encUnary).comp
    (((listAppend encUnary).comp (hedgeItems.prod hedgeSync)).prod hlinkSync)
  have hSall := computableInPolyTime_unary_sum.comp hnonFiller
  have hB := unary_add' (unary_mul' (const 2) hSall) (const 1)
  -- 4. `activeTargets`
  have hactiveTargets : ComputableInPolyTime
      (fun q : Q => (List.range (S q).D).map fun d => activeTargetPadded (S q) d)
      E (encList encUnary) := by
    refine mapWithInput (ComputableInPolyTime.range.comp hD) ?_
    let E1 := encPair E encUnary
    have hq : ComputableInPolyTime (fun z : Q × ℕ => z.1) E1 E := fst _ _
    have hd : ComputableInPolyTime (fun z : Q × ℕ => z.2) E1 encUnary := snd _ _
    have hk1 := unary_sub' (hk.comp hq) (const 1)
    have hk2 := unary_sub' (hk.comp hq) (const 2)
    have hi := hdiv hd hk1
    have hr := hmod hd hk1
    have hj := computableInPolyTime_nbrAt hi hr
    have hp := idxOfWithInput (hupairs.comp hq)
      ((unary_min.comp (hi.prod hj)).prod (unary_max.comp (hi.prod hj)))
    have httag1 := computableInPolyTime_capPow (hcapTag.comp hq) (hRtag.comp hq) hd
    have httag2 := unary_mul' (hLe.comp hq)
      (computableInPolyTime_capPow (hcapTag.comp hq) (hRtag.comp hq) (unary_add' (hD.comp hq) hp))
    have httag3 := ite_prop (unary_lt' (const 0) hr)
      (unary_mul' (hL.comp hq) (computableInPolyTime_capPow (hcapTag.comp hq) (hRtag.comp hq)
        (unary_add' (unary_add' (hD.comp hq) (hP.comp hq))
          (unary_add' (unary_mul' hi hk2) (unary_sub' hr (const 1))))))
      (const 0)
    have httag4 := ite_prop (unary_lt' (unary_add' hr (const 1)) hk1)
      (unary_mul' (hL.comp hq) (computableInPolyTime_capPow (hcapTag.comp hq) (hRtag.comp hq)
        (unary_add' (unary_add' (hD.comp hq) (hP.comp hq))
          (unary_add' (unary_mul' hi hk2) hr))))
      (const 0)
    have httag := unary_add' (unary_add' (unary_add' httag1 httag2) httag3) httag4
    have honesL := computableInPolyTime_ones5Un (hL.comp hq) (hcap5L.comp hq)
    have honesLe := computableInPolyTime_ones5Un (hLe.comp hq) (hcap5Le.comp hq)
    have hr2 := hmod hr (const 2)
    have hsaT := ite_prop (decide_eq' hr2 (const 0))
      (ite_prop (unary_lt' (unary_add' hr (const 1)) hk1) honesL (const 0)) honesL
    have hsbT := ite_prop (decide_eq' hr2 (const 1))
      (ite_prop (unary_lt' (unary_add' hr (const 1)) hk1) honesL (const 0))
      (ite_prop (unary_lt' (const 0) hr) honesL (const 0))
    have hdataT := computableInPolyTime_packData (hBA.comp hq) (hBA.comp hq) hsaT hsbT honesLe
    have hsc : ComputableInPolyTime
        (fun z : Q × ℕ => activeSyncCount (S z.1).k (S z.1).L (S z.1).Le
          (z.2 % ((S z.1).k - 1))) E1 encUnary := by
      have hsc' := unary_add'
        (unary_add' (hLe.comp hq) (ite_prop (unary_lt' (const 0) hr) (hL.comp hq) (const 0)))
        (ite_prop (unary_lt' (unary_add' hr (const 1)) hk1) (hL.comp hq) (const 0))
      exact hsc'.of_enc_eq fun _ => rfl
    have hres := unary_add'
      (unary_add' (unary_add' (hWedge.comp hq) (unary_mul' hsc (hWsync.comp hq)))
        (unary_mul' httag (hMdata.comp hq)))
      hdataT
    exact hres.of_enc_eq fun _ => rfl
  have hactFillers : ComputableInPolyTime
      (fun q : Q =>
        ((List.range (S q).D).map fun d => activeTargetPadded (S q) d).map fun T =>
          (2 * ((((List.range (S q).D).flatMap fun d =>
              (List.range (S q).m).map fun e => edgeItemWtPadded (S q) q.2 d e) ++
            ((List.range (S q).P).flatMap fun p =>
              (List.range (S q).Le).flatMap fun b => edgeSyncPairPadded (S q) p b)) ++
            ((List.range (S q).C).flatMap fun c =>
              (List.range (S q).L).flatMap fun b => linkSyncPairPadded (S q) c b)).sum + 1) - T)
      E (encList encUnary) :=
    mapWithInput hactiveTargets
      ((unary_sub' (hB.comp (fst E encUnary)) (snd E encUnary)).of_enc_eq fun _ => rfl)
  have hgbFiller :=
    unary_sub' hB (unary_sub' hSall (computableInPolyTime_unary_sum.comp hactiveTargets))
  have hallItems := (listAppend encUnary).comp
    (((listAppend encUnary).comp
      (hactFillers.prod ((cons encUnary).comp (hgbFiller.prod (const []))))).prod hnonFiller)
  have hres := encUnaryBinPacking_mk_polyTime hallItems (unary_add' hD (const 1)) hB
  exact hres.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_cliqueToExactBPPadded :
    ComputableInPolyTime cliqueToExactBPPadded
      (encPair encCliqueInstance encUnary) encUnaryBinPacking := by
  let E := encPair encCliqueInstance encUnary
  have hx : ComputableInPolyTime (fun q : CliqueInstance × ℕ => q.1) E encCliqueInstance := fst _ _
  have hpad : ComputableInPolyTime (fun q : CliqueInstance × ℕ => q.2) E encUnary := snd _ _
  have hG : ComputableInPolyTime (fun q : CliqueInstance × ℕ => q.1.graph) E encGraph := by fun_prop
  have hxm : ComputableInPolyTime (fun q : CliqueInstance × ℕ => q.1.m) E encNat := by fun_prop
  have hn : ComputableInPolyTime (fun q : CliqueInstance × ℕ => q.1.graph.distinctVertices.length)
      E encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hpairs : ComputableInPolyTime (fun q : CliqueInstance × ℕ => canonicalEdgePairs q.1.graph)
      E (encList (encPair encUnary encUnary)) :=
    computableInPolyTime_canonicalEdgePairs.comp hG
  have hm :
      ComputableInPolyTime (fun q : CliqueInstance × ℕ => (canonicalEdgePairs q.1.graph).length)
      E encUnary :=
    (length_list (encPair encUnary encUnary)).comp hpairs
  have hku : ComputableInPolyTime
      (fun q : CliqueInstance × ℕ => min q.1.graph.distinctVertices.length q.1.m) E encUnary :=
    binary_min_unary' hn hxm
  have hhalf : ComputableInPolyTime
      (fun q : CliqueInstance × ℕ =>
        min q.1.graph.distinctVertices.length q.1.m *
          (min q.1.graph.distinctVertices.length q.1.m - 1) / 2) E encUnary :=
    computableInPolyTime_unary_div.comp
      ((unary_mul' hku (unary_sub' hku (const 1))).prod (const 2))
  have hcore : ComputableInPolyTime
      (fun q : CliqueInstance × ℕ =>
        buildCoreBPPadded (min q.1.graph.distinctVertices.length q.1.m)
          q.1.graph.distinctVertices.length q.2 (canonicalEdgePairs q.1.graph))
      E encUnaryBinPacking :=
    (computableInPolyTime_buildCoreBPPadded.comp
      (((hku.prod hn).prod hpad).prod hpairs)).of_enc_eq fun _ => rfl
  have hres := (decide_eq' hxm (const 0)).ite' (const yesBP)
    ((decide_eq' hxm (const 1)).ite'
      ((unary_le' (const 1) hn).ite' (const yesBP) (const noBP))
      ((decide_eq' hxm (const 2)).ite'
        ((unary_le' (const 1) hm).ite' (const yesBP) (const noBP))
        ((bool_or' (binary_lt' (unary_to_binary.comp hn) hxm) (unary_lt' hm hhalf)).ite'
          (const noBP) hcore)))
  exact hres.of_enc_eq fun _ => rfl

private theorem computableInFPTTime_cliqueToExactBP :
    ComputableInFPTTime cliqueToExactBP encCliqueInstance encUnaryBinPacking (·.m) := by
  obtain ⟨C, D, hO⟩ :=
    computableInPolyTime_cliqueToExactBPPadded.exists_computableInO_pad
      computableInPolyTime_bpPadExp
  have heq : (fun x => cliqueToExactBPPadded (x, 2 ^ bpPadExp x)) = cliqueToExactBP :=
    funext cliqueToExactBPPadded_eq
  rw [heq] at hO
  have hbound (x : CliqueInstance) :
      C * 2 ^ (D * bpPadExp x) * ((encCliqueInstance x).length + 1) ^ D ≤
        C * 2 ^ (D * (12 * x.m ^ 2 + 4) ^ 2) * ((encCliqueInstance x).length + 1) ^ D := by
    have hmin : min x.graph.distinctVertices.length x.m ≤ x.m := min_le_right _ _
    have hexp : bpPadExp x ≤ (12 * x.m ^ 2 + 4) ^ 2 := by
      unfold bpPadExp
      exact Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hmin 2)) 4) 2
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D hexp)))
  exact ComputableInO.computableInFPTTime
    (F := fun k => C * 2 ^ (D * (12 * k ^ 2 + 4) ^ 2)) (c := D)
    (hO.mono_le hbound hbound)

private theorem cliqueToExactBP_bins_le (x : CliqueInstance) :
    (cliqueToExactBP x).bins ≤ x.m * x.m + 2 := by
  unfold cliqueToExactBP
  dsimp only
  have hmul : x.m * (x.m - 1) ≤ x.m * x.m := Nat.mul_le_mul_left x.m (Nat.sub_le x.m 1)
  repeat split_ifs
  all_goals simp only [yesBP, noBP, buildCoreBP]
  all_goals omega

/-- FPT reduction from `(Clique, m)` to `(ExactUnaryBinPacking, bins)`. -/
theorem fptReducible_Clique_ExactUnaryBinPacking :
    FPTReducible encCliqueInstance encUnaryBinPacking (·.m) (·.bins)
      Clique ExactUnaryBinPacking := by
  refine ⟨cliqueToExactBP, ⟨computableInFPTTime_cliqueToExactBP, fun k => k * k + 2,
    cliqueToExactBP_bins_le⟩, fun x => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := cliqueToExactBP_struct x
  rw [mem_ExactUnaryBinPacking_iff]
  exact ⟨fun hc => ⟨(cliqueToExactBP_mem_iff x).mpr hc, h1, h2, h3, h4⟩,
    fun he => (cliqueToExactBP_mem_iff x).mp he.1⟩

/-- FPT reduction from `(Clique, m)` to `(UnaryBinPacking, bins)`. -/
theorem fptReducible_Clique_UnaryBinPacking :
    FPTReducible encCliqueInstance encUnaryBinPacking (·.m) (·.bins) Clique UnaryBinPacking :=
  ⟨cliqueToExactBP, ⟨computableInFPTTime_cliqueToExactBP, fun k => k * k + 2,
    cliqueToExactBP_bins_le⟩, fun x => (cliqueToExactBP_mem_iff x).symm⟩

/-- **dual-rail base-5 reduction**: `ExactUnaryBinPacking` is `W[1]`-hard when
parameterized by the number of bins. -/
theorem ExactUnaryBinPacking_wHard :
    WHard 1 encUnaryBinPacking (·.bins) ExactUnaryBinPacking :=
  Clique_wHard.trans fptReducible_Clique_ExactUnaryBinPacking

/-- **dual-rail base-5 reduction**: `UnaryBinPacking` is `W[1]`-hard when parameterized
by the number of bins. -/
theorem UnaryBinPacking_wHard :
    WHard 1 encUnaryBinPacking (·.bins) UnaryBinPacking :=
  Clique_wHard.trans fptReducible_Clique_UnaryBinPacking

end CslibFrontier.Complexity
