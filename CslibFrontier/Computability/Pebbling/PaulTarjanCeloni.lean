module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Combinatorics.Expander.Existence
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Constant-In-Degree DAG Family with `Ω(N / log N)` Black Pebbling Price

This module constructs an explicit family of finite acyclic digraphs `ptcDigraph k` with single
sink `ptcSink k` and maximum in-degree `≤ 2`, having `Θ((k + 1) · 2^k)` vertices and black
pebbling price at least `2^k` — hence `Black(G_k, z_k) = Ω(N_k / log N_k)`.

The construction combines:
1. Constant-degree `1/32`-hitting bipartite expanders obtained by powering the explicit spectral
   expander `Cslib.RotationMap.expander`.
2. A recursive family `PtcRawVertex k` of bounded-in-degree DAGs (`32 * (k + 1) * 2^k` vertices,
   `16 * 2^k` inputs and `16 * 2^k` outputs) formed from two series copies of level `k - 1`
   together with expander connectors and an input-to-output bypass.
3. Constant-factor chain binarization to reduce maximum in-degree to `≤ 2`, topped by a
   single-sink output chain of length `16 * 2^k`.

## Main definitions

* `Cslib.Pebbling.PtcVertex`: vertex type of the `k`-th in-degree-`≤ 2` high-pebbling-cost DAG.
* `Cslib.Pebbling.ptcDigraph`: the `k`-th in-degree-`≤ 2` acyclic digraph.
* `Cslib.Pebbling.ptcSink`: the unique sink of `ptcDigraph k`.

## Main results

* `Cslib.Pebbling.wellFounded_ptcDigraph`: `ptcDigraph k` is acyclic (`WellFounded`).
* `Cslib.Pebbling.inDegree_le_two_ptcDigraph`: every vertex has in-degree `≤ 2`.
* `Cslib.Pebbling.card_ptcVertex_le`: `Fintype.card (PtcVertex k) ≤ ptcSizeConst * (k + 1) * 2 ^ k`.
* `Cslib.Pebbling.blackPebblingPrice_ptcDigraph_ge`:
  `2 ^ k ≤ blackPebblingPrice (ptcDigraph k) (ptcSink k)`.
-/

public section

namespace Cslib.Pebbling

section ExpanderLayer

/-- Fixed constant power so that `(1 - 1 / 360000) ^ expPow < 1 / 32`. -/
private noncomputable def expPow : ℕ :=
  (exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 32)
    (by norm_num : (1 - 1 / 360000 : ℝ) < 1)).choose

private theorem expPow_spec : (1 - 1 / 360000 : ℝ) ^ expPow < 1 / 32 :=
  (exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 32)
    (by norm_num : (1 - 1 / 360000 : ℝ) < 1)).choose_spec

/-- Constant degree `120 ^ expPow` of the powered spectral expander. -/
private noncomputable def expDeg : ℕ := 120 ^ expPow

private theorem expDeg_pos : 0 < expDeg := by
  unfold expDeg; positivity

/-- Uniform constant upper bound on the raw in-degree across all levels `k`. -/
noncomputable def ptcMaxDeg : ℕ := max 16 (2 * expDeg)

private theorem sixteen_le_ptcMaxDeg : 16 ≤ ptcMaxDeg := le_max_left _ _

private theorem two_mul_expDeg_le_ptcMaxDeg : 2 * expDeg ≤ ptcMaxDeg := le_max_right _ _

private theorem ptcMaxDeg_pos : 0 < ptcMaxDeg := by
  have := sixteen_le_ptcMaxDeg; omega

/-- Last index in `Fin ptcMaxDeg`, representing the completed vertex in chain binarization. -/
private noncomputable def ptcLast : Fin ptcMaxDeg :=
  ⟨ptcMaxDeg - 1, by have := ptcMaxDeg_pos; omega⟩

/-- The `j`-th neighbor of `v : Fin n` in the powered constant-degree spectral expander. -/
private noncomputable def expNeighbor (n : ℕ) (v : Fin n) (j : Fin expDeg) : Fin n :=
  let G := (Cslib.RotationMap.expander (Fin n)).pow expPow
  let e := (Fintype.equivFin (Fin expPow → Fin 120)).symm
  G.neighbor v (e (Fin.cast (by simp [expDeg]) j))

/-- Bipartite hitting property of `expNeighbor`: any two subsets `A, B ⊆ Fin n` of density at
least `1 / 32` have an edge `expNeighbor n v j ∈ A` for some `v ∈ B`. -/
private theorem exists_expNeighbor_mem {n : ℕ} (hn : 0 < n) {A B : Finset (Fin n)}
    (hA : n ≤ 32 * A.card) (hB : n ≤ 32 * B.card) :
    ∃ v ∈ B, ∃ j : Fin expDeg, expNeighbor n v j ∈ A := by
  let G := (Cslib.RotationMap.expander (Fin n)).pow expPow
  have hlam : G.spectralExpansion < 1 / 32 := by
    have h1 := (Cslib.RotationMap.expander (Fin n)).spectralExpansion_pow_le expPow
    have h2 : (Cslib.RotationMap.expander (Fin n)).spectralExpansion ^ expPow ≤
        (1 - 1 / 360000 : ℝ) ^ expPow :=
      pow_le_pow_left₀ (by positivity)
        (Cslib.RotationMap.spectralExpansion_expander_le (Fin n)) expPow
    exact (h1.trans h2).trans_lt expPow_spec
  have hmix := G.abs_card_interedges_sub_le_mul_sqrt B A
  have hD : (Fintype.card (Fin expPow → Fin 120) : ℝ) = expDeg := by
    simp [expDeg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hA_pos : (0 : ℝ) < A.card := by
    have : 0 < A.card := by omega
    exact Nat.cast_pos.2 this
  have hB_pos : (0 : ℝ) < B.card := by
    have : 0 < B.card := by omega
    exact Nat.cast_pos.2 this
  have hD_pos : (0 : ℝ) < expDeg := Nat.cast_pos.2 expDeg_pos
  have hsqrt_pos : 0 < Real.sqrt ((B.card : ℝ) * A.card) := Real.sqrt_pos.2 (mul_pos hB_pos hA_pos)
  have hn_le_32sqrt : (n : ℝ) ≤ 32 * Real.sqrt ((B.card : ℝ) * A.card) := by
    have hA' : (n : ℝ) ≤ 32 * A.card := by exact_mod_cast hA
    have hB' : (n : ℝ) ≤ 32 * B.card := by exact_mod_cast hB
    have hsq : (n : ℝ) ^ 2 ≤ (32 * Real.sqrt ((B.card : ℝ) * A.card)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    nlinarith [sq_nonneg ((n : ℝ) - 32 * Real.sqrt ((B.card : ℝ) * A.card))]
  have hmain_gt : G.spectralExpansion * expDeg * Real.sqrt ((B.card : ℝ) * A.card) <
      expDeg * B.card * A.card / n := by
    rw [lt_div_iff₀ hn_pos]
    have h1 : G.spectralExpansion * (n : ℝ) < Real.sqrt ((B.card : ℝ) * A.card) := by
      nlinarith
    have h2 : G.spectralExpansion * Real.sqrt ((B.card : ℝ) * A.card) * n <
        Real.sqrt ((B.card : ℝ) * A.card) * Real.sqrt ((B.card : ℝ) * A.card) := by
      nlinarith
    rw [Real.mul_self_sqrt (by positivity)] at h2
    nlinarith
  have hcard_pos : 0 < (G.interedges B A).card := by
    have hlow := (abs_le.1 hmix).1
    simp only [Fintype.card_fin, hD] at hlow
    have hreal : (0 : ℝ) < (G.interedges B A).card := by linarith
    exact_mod_cast hreal
  obtain ⟨p, hp⟩ := Finset.card_pos.1 hcard_pos
  rw [Cslib.RotationMap.mem_interedges] at hp
  let e := Fintype.equivFin (Fin expPow → Fin 120)
  refine ⟨p.1, hp.1, Fin.cast (by simp [expDeg]) (e p.2), ?_⟩
  unfold expNeighbor
  have h1 : Fin.cast (by simp [expDeg] : expDeg = Fintype.card (Fin expPow → Fin 120))
      (Fin.cast (by simp [expDeg] : Fintype.card (Fin expPow → Fin 120) = expDeg) (e p.2)) =
      e p.2 := Fin.ext rfl
  change G.neighbor p.1 (e.symm _) ∈ A
  rw [h1, e.symm_apply_apply]
  exact hp.2

end ExpanderLayer

section RawPtcGraph

/-- Recursive vertex type of the bounded-in-degree high-pebbling-cost DAG of level `k`
(`16 * 2^k` inputs, `16 * 2^k` outputs, `32 * (k + 1) * 2^k` vertices). -/
inductive PtcRawVertex : ℕ → Type
  | baseIn (i : Fin 16) : PtcRawVertex 0
  | baseOut (i : Fin 16) : PtcRawVertex 0
  | topIn {k : ℕ} (i : Fin (16 * 2 ^ (k + 1))) : PtcRawVertex (k + 1)
  | copy1 {k : ℕ} (v : PtcRawVertex k) : PtcRawVertex (k + 1)
  | copy2 {k : ℕ} (v : PtcRawVertex k) : PtcRawVertex (k + 1)
  | topOut {k : ℕ} (i : Fin (16 * 2 ^ (k + 1))) : PtcRawVertex (k + 1)
  deriving DecidableEq

/-- Equivalence unpacking `PtcRawVertex 0` as `Fin 16 ⊕ Fin 16`. -/
def ptcRawVertexZeroEquiv : PtcRawVertex 0 ≃ Fin 16 ⊕ Fin 16 where
  toFun | .baseIn i => Sum.inl i | .baseOut i => Sum.inr i
  invFun | Sum.inl i => .baseIn i | Sum.inr i => .baseOut i
  left_inv v := by cases v <;> rfl
  right_inv s := by cases s <;> rfl

/-- Equivalence unpacking `PtcRawVertex (k + 1)` as a four-way sum. -/
def ptcRawVertexSuccEquiv (k : ℕ) :
    PtcRawVertex (k + 1) ≃
      (Fin (16 * 2 ^ (k + 1)) ⊕ PtcRawVertex k) ⊕
      (PtcRawVertex k ⊕ Fin (16 * 2 ^ (k + 1))) where
  toFun
    | .topIn i => Sum.inl (Sum.inl i) | .copy1 v => Sum.inl (Sum.inr v)
    | .copy2 v => Sum.inr (Sum.inl v) | .topOut i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl i) => .topIn i | Sum.inl (Sum.inr v) => .copy1 v
    | Sum.inr (Sum.inl v) => .copy2 v | Sum.inr (Sum.inr i) => .topOut i
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with (i | v) | (v | i) <;> rfl

/-- `Fintype` instance for `PtcRawVertex k`. -/
instance instFintypePtcRawVertex : (k : ℕ) → Fintype (PtcRawVertex k)
  | 0 => Fintype.ofEquiv _ ptcRawVertexZeroEquiv.symm
  | k + 1 =>
      let _ := instFintypePtcRawVertex k
      Fintype.ofEquiv _ (ptcRawVertexSuccEquiv k).symm

private theorem card_ptcRawVertex (k : ℕ) :
    Fintype.card (PtcRawVertex k) = 32 * (k + 1) * 2 ^ k := by
  induction k with
  | zero =>
    rw [Fintype.card_congr ptcRawVertexZeroEquiv]
    simp
  | succ k ih =>
    rw [Fintype.card_congr (ptcRawVertexSuccEquiv k)]
    simp only [Fintype.card_sum, Fintype.card_fin, ih]
    ring

/-- The `16 * 2 ^ k` input vertices of level `k`. -/
private def ptcIn : (k : ℕ) → Fin (16 * 2 ^ k) ↪ PtcRawVertex k
  | 0 => ⟨PtcRawVertex.baseIn, fun _ _ h => PtcRawVertex.baseIn.inj h⟩
  | _ + 1 => ⟨PtcRawVertex.topIn, fun _ _ h => PtcRawVertex.topIn.inj h⟩

/-- The `16 * 2 ^ k` output vertices of level `k`. -/
private def ptcOut : (k : ℕ) → Fin (16 * 2 ^ k) ↪ PtcRawVertex k
  | 0 => ⟨PtcRawVertex.baseOut, fun _ _ h => PtcRawVertex.baseOut.inj h⟩
  | _ + 1 => ⟨PtcRawVertex.topOut, fun _ _ h => PtcRawVertex.topOut.inj h⟩

/-- Recognizing whether a vertex of `PtcRawVertex k` is an input vertex, returning its index. -/
private def ptcInIdx : {k : ℕ} → PtcRawVertex k → Option (Fin (16 * 2 ^ k))
  | 0, .baseIn i => some i
  | 0, .baseOut _ => none
  | _ + 1, .topIn i => some i
  | _ + 1, .copy1 _ => none
  | _ + 1, .copy2 _ => none
  | _ + 1, .topOut _ => none

private theorem ptcInIdx_ptcIn (k : ℕ) (i : Fin (16 * 2 ^ k)) :
    ptcInIdx (ptcIn k i) = some i := by
  cases k <;> rfl

private theorem ptcInIdx_eq_some_iff {k : ℕ} {v : PtcRawVertex k} {i : Fin (16 * 2 ^ k)} :
    ptcInIdx v = some i ↔ v = ptcIn k i := by
  cases v with
  | baseIn j => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | baseOut _ => simp [ptcInIdx, ptcIn]
  | topIn j => exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | copy1 _ => simp [ptcInIdx, ptcIn]
  | copy2 _ => simp [ptcInIdx, ptcIn]
  | topOut _ => simp [ptcInIdx, ptcIn]

/-- Explicit incoming-edge table for `PtcRawVertex k` with at most `ptcMaxDeg` incoming edges per
vertex. -/
private noncomputable def ptcRawInEdge :
    {k : ℕ} → PtcRawVertex k → Fin ptcMaxDeg → Option (PtcRawVertex k)
  | 0, .baseIn _, _ => none
  | 0, .baseOut _, j =>
      if h : j.val < 16 then some (.baseIn ⟨j.val, h⟩) else none
  | _ + 1, .topIn _, _ => none
  | k + 1, .copy1 v, j =>
      match ptcInIdx v with
      | some i =>
          if h : j.val < 2 * expDeg then
            let b := j.val / expDeg
            let d : Fin expDeg := ⟨j.val % expDeg, Nat.mod_lt _ expDeg_pos⟩
            let i' : Fin (16 * 2 ^ (k + 1)) :=
              ⟨i.val + b * (16 * 2 ^ k), by
                have hb : b ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
                have hmul : b * (16 * 2 ^ k) ≤ 16 * 2 ^ k := by
                  simpa using Nat.mul_le_mul_right (16 * 2 ^ k) hb
                have hi := i.isLt
                have hpow : 16 * 2 ^ (k + 1) = 16 * 2 ^ k + 16 * 2 ^ k := by ring
                omega⟩
            some (.topIn (expNeighbor (16 * 2 ^ (k + 1)) i' d))
          else none
      | none => (ptcRawInEdge v j).map .copy1
  | k + 1, .copy2 v, j =>
      match ptcInIdx v with
      | some i =>
          if h : j.val < expDeg then
            some (.copy1 (ptcOut k (expNeighbor (16 * 2 ^ k) i ⟨j.val, h⟩)))
          else none
      | none => (ptcRawInEdge v j).map .copy2
  | k + 1, .topOut i, j =>
      if h1 : j.val < expDeg then
        some (.topIn (expNeighbor (16 * 2 ^ (k + 1)) i ⟨j.val, h1⟩))
      else if h2 : j.val < 2 * expDeg then
        let d : Fin expDeg := ⟨j.val - expDeg, by omega⟩
        let u := expNeighbor (16 * 2 ^ (k + 1)) i d
        some (.copy2 (ptcOut k ⟨u.val % (16 * 2 ^ k), Nat.mod_lt _ (by positivity)⟩))
      else none

private theorem ptcRawInEdge_ptcIn (k : ℕ) (i : Fin (16 * 2 ^ k)) (j : Fin ptcMaxDeg) :
    ptcRawInEdge (ptcIn k i) j = none := by
  cases k <;> rfl

private theorem ptcRawInEdge_copy1_of_some {k : ℕ} {u v : PtcRawVertex k} {j : Fin ptcMaxDeg}
    (h : ptcRawInEdge v j = some u) :
    ptcRawInEdge (.copy1 v) j = some (.copy1 u) := by
  have hnone : ptcInIdx v = none := by
    cases hidx : ptcInIdx v with
    | none => rfl
    | some i =>
      rw [ptcInIdx_eq_some_iff.1 hidx, ptcRawInEdge_ptcIn] at h
      cases h
  simp [ptcRawInEdge, hnone, h]

private theorem ptcRawInEdge_copy2_of_some {k : ℕ} {u v : PtcRawVertex k} {j : Fin ptcMaxDeg}
    (h : ptcRawInEdge v j = some u) :
    ptcRawInEdge (.copy2 v) j = some (.copy2 u) := by
  have hnone : ptcInIdx v = none := by
    cases hidx : ptcInIdx v with
    | none => rfl
    | some i =>
      rw [ptcInIdx_eq_some_iff.1 hidx, ptcRawInEdge_ptcIn] at h
      cases h
  simp [ptcRawInEdge, hnone, h]

/-- Strict upper bound on `ptcRawRank` at level `k`. -/
private def ptcRawMaxRank : ℕ → ℕ
  | 0 => 2
  | k + 1 => 2 + 2 * ptcRawMaxRank k

/-- Strictly increasing topological rank for `PtcRawVertex k`. -/
private def ptcRawRank : {k : ℕ} → PtcRawVertex k → ℕ
  | 0, .baseIn _ => 0
  | 0, .baseOut _ => 1
  | _ + 1, .topIn _ => 0
  | _ + 1, .copy1 v => 1 + ptcRawRank v
  | k + 1, .copy2 v => 1 + ptcRawMaxRank k + ptcRawRank v
  | k + 1, .topOut _ => 1 + 2 * ptcRawMaxRank k

private theorem ptcRawRank_lt : {k : ℕ} → (v : PtcRawVertex k) → ptcRawRank v < ptcRawMaxRank k
  | 0, .baseIn _ => by simp [ptcRawRank, ptcRawMaxRank]
  | 0, .baseOut _ => by simp [ptcRawRank, ptcRawMaxRank]
  | k + 1, .topIn _ => by simp [ptcRawRank, ptcRawMaxRank]
  | k + 1, .copy1 v => by
    have := ptcRawRank_lt v
    simp only [ptcRawRank, ptcRawMaxRank]
    omega
  | k + 1, .copy2 v => by
    have := ptcRawRank_lt v
    simp only [ptcRawRank, ptcRawMaxRank]
    omega
  | k + 1, .topOut _ => by simp [ptcRawRank, ptcRawMaxRank]

private theorem ptcRawRank_lt_of_inEdge :
    {k : ℕ} → {u v : PtcRawVertex k} → {j : Fin ptcMaxDeg} →
    ptcRawInEdge v j = some u → ptcRawRank u < ptcRawRank v
  | 0, u, .baseIn _, _, h => by simp [ptcRawInEdge] at h
  | 0, u, .baseOut _, j, h => by
    simp only [ptcRawInEdge] at h
    split_ifs at h with hlt
    · cases h; simp [ptcRawRank]
  | _ + 1, u, .topIn _, _, h => by simp [ptcRawInEdge] at h
  | k + 1, u, .copy1 v, j, h => by
    simp only [ptcRawInEdge] at h
    cases hidx : ptcInIdx v with
    | some i =>
      simp only [hidx] at h
      split_ifs at h with hlt
      · cases h; simp [ptcRawRank]
    | none =>
      simp only [hidx, Option.map_eq_some_iff] at h
      rcases h with ⟨w, hw, rfl⟩
      have := ptcRawRank_lt_of_inEdge hw
      simp only [ptcRawRank]
      omega
  | k + 1, u, .copy2 v, j, h => by
    simp only [ptcRawInEdge] at h
    cases hidx : ptcInIdx v with
    | some i =>
      simp only [hidx] at h
      split_ifs at h with hlt
      · cases h
        have := ptcRawRank_lt (ptcOut k (expNeighbor (16 * 2 ^ k) i ⟨j.val, hlt⟩))
        simp only [ptcRawRank]
        omega
    | none =>
      simp only [hidx, Option.map_eq_some_iff] at h
      rcases h with ⟨w, hw, rfl⟩
      have := ptcRawRank_lt_of_inEdge hw
      simp only [ptcRawRank]
      omega
  | k + 1, u, .topOut i, j, h => by
    simp only [ptcRawInEdge] at h
    split_ifs at h with h1 h2
    · cases h; simp [ptcRawRank]
    · cases h
      have := ptcRawRank_lt (ptcOut k ⟨(expNeighbor (16 * 2 ^ (k + 1)) i
        ⟨j.val - expDeg, by omega⟩).val % (16 * 2 ^ k), Nat.mod_lt _ (by positivity)⟩)
      simp only [ptcRawRank]
      omega

/-- Bypass hitting property `E_0 : topIn → topOut`. -/
private theorem exists_edge_E0 (k : ℕ) {A B : Finset (Fin (16 * 2 ^ (k + 1)))}
    (hA : 2 ^ (k + 1) ≤ A.card) (hB : 2 ^ (k + 1) ≤ B.card) :
    ∃ y ∈ B, ∃ x ∈ A, ∃ j : Fin ptcMaxDeg,
      ptcRawInEdge (k := k + 1) (.topOut y) j = some (.topIn x) := by
  have hn : 0 < 16 * 2 ^ (k + 1) := by positivity
  obtain ⟨y, hyB, d, hdA⟩ := exists_expNeighbor_mem hn (A := A) (B := B)
    (by omega) (by omega)
  let j : Fin ptcMaxDeg := ⟨d.val, lt_of_lt_of_le d.isLt (by
    have := two_mul_expDeg_le_ptcMaxDeg; omega)⟩
  refine ⟨y, hyB, expNeighbor (16 * 2 ^ (k + 1)) y d, hdA, j, ?_⟩
  simp [ptcRawInEdge, j, d.isLt]

/-- Input-connector hitting property `E_1 : topIn → copy1 (ptcIn k _)`. -/
private theorem exists_edge_E1 (k : ℕ) {A : Finset (Fin (16 * 2 ^ (k + 1)))}
    {B : Finset (Fin (16 * 2 ^ k))}
    (hA : 2 ^ (k + 1) ≤ A.card) (hB : 2 ^ k ≤ B.card) :
    ∃ y ∈ B, ∃ x ∈ A, ∃ j : Fin ptcMaxDeg,
      ptcRawInEdge (k := k + 1) (.copy1 (ptcIn k y)) j = some (.topIn x) := by
  let m := 16 * 2 ^ k
  have hm : 16 * 2 ^ (k + 1) = m + m := by dsimp only [m]; ring
  let f0 : Fin m ↪ Fin (16 * 2 ^ (k + 1)) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f1 : Fin m ↪ Fin (16 * 2 ^ (k + 1)) :=
    ⟨fun i => ⟨i.val + m, by omega⟩, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  let B' : Finset (Fin (16 * 2 ^ (k + 1))) := B.map f0 ∪ B.map f1
  have hdisj : Disjoint (B.map f0) (B.map f1) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_map.1 hz0 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.1 hz1 with ⟨b, _, heq⟩
    have hval : b.val + m = a.val := congrArg Fin.val heq
    have ha := a.isLt
    omega
  have hB'_card : B'.card = 2 * B.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]; omega
  obtain ⟨y', hy'B', d, hdA⟩ := exists_expNeighbor_mem (by positivity) (A := A) (B := B')
    (by omega) (by rw [hB'_card]; omega)
  rcases Finset.mem_union.1 hy'B' with hy0 | hy1
  · rcases Finset.mem_map.1 hy0 with ⟨y, hyB, rfl⟩
    let j : Fin ptcMaxDeg := ⟨d.val, lt_of_lt_of_le d.isLt (by
      have := two_mul_expDeg_le_ptcMaxDeg; omega)⟩
    refine ⟨y, hyB, expNeighbor (16 * 2 ^ (k + 1)) (f0 y) d, hdA, j, ?_⟩
    have hjlt : j.val < 2 * expDeg := by have := d.isLt; dsimp [j]; omega
    have hdiv : j.val / expDeg = 0 := Nat.div_eq_of_lt d.isLt
    have hmod : j.val % expDeg = d.val := Nat.mod_eq_of_lt d.isLt
    simp only [ptcRawInEdge, ptcInIdx_ptcIn, hjlt, ↓reduceDIte, hdiv, zero_mul, add_zero]
    congr 2
    exact congrArg (fun d' => expNeighbor (16 * 2 ^ (k + 1)) (f0 y) d') (Fin.ext hmod)
  · rcases Finset.mem_map.1 hy1 with ⟨y, hyB, rfl⟩
    let j : Fin ptcMaxDeg := ⟨expDeg + d.val, lt_of_lt_of_le (by have := d.isLt; omega)
      two_mul_expDeg_le_ptcMaxDeg⟩
    refine ⟨y, hyB, expNeighbor (16 * 2 ^ (k + 1)) (f1 y) d, hdA, j, ?_⟩
    have hjlt : j.val < 2 * expDeg := by have := d.isLt; dsimp [j]; omega
    have hdiv : j.val / expDeg = 1 := by
      dsimp [j]
      rw [Nat.add_comm, Nat.add_div_right _ expDeg_pos, Nat.div_eq_of_lt d.isLt]
    have hmod : j.val % expDeg = d.val := by
      dsimp [j]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt d.isLt]
    simp only [ptcRawInEdge, ptcInIdx_ptcIn, hjlt, ↓reduceDIte, hdiv, one_mul]
    congr 2
    exact congrArg (fun d' => expNeighbor (16 * 2 ^ (k + 1)) (f1 y) d') (Fin.ext hmod)

/-- Middle-connector hitting property `E_mid : copy1 (ptcOut k _) → copy2 (ptcIn k _)`. -/
private theorem exists_edge_Emid (k : ℕ) {A B : Finset (Fin (16 * 2 ^ k))}
    (hA : 2 ^ k ≤ A.card) (hB : 2 ^ k ≤ B.card) :
    ∃ y ∈ B, ∃ x ∈ A, ∃ j : Fin ptcMaxDeg,
      ptcRawInEdge (k := k + 1) (.copy2 (ptcIn k y)) j = some (.copy1 (ptcOut k x)) := by
  obtain ⟨y, hyB, d, hdA⟩ := exists_expNeighbor_mem (by positivity) (A := A) (B := B)
    (by omega) (by omega)
  let j : Fin ptcMaxDeg := ⟨d.val, lt_of_lt_of_le d.isLt (by
    have := two_mul_expDeg_le_ptcMaxDeg; omega)⟩
  refine ⟨y, hyB, expNeighbor (16 * 2 ^ k) y d, hdA, j, ?_⟩
  simp [ptcRawInEdge, ptcInIdx_ptcIn, j, d.isLt]

/-- Output-connector hitting property `E_2 : copy2 (ptcOut k _) → topOut`. -/
private theorem exists_edge_E2 (k : ℕ) {A : Finset (Fin (16 * 2 ^ k))}
    {B : Finset (Fin (16 * 2 ^ (k + 1)))}
    (hA : 2 ^ k ≤ A.card) (hB : 2 ^ (k + 1) ≤ B.card) :
    ∃ y ∈ B, ∃ x ∈ A, ∃ j : Fin ptcMaxDeg,
      ptcRawInEdge (k := k + 1) (.topOut y) j = some (.copy2 (ptcOut k x)) := by
  let m := 16 * 2 ^ k
  have hm : 16 * 2 ^ (k + 1) = m + m := by dsimp only [m]; ring
  let f0 : Fin m ↪ Fin (16 * 2 ^ (k + 1)) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let f1 : Fin m ↪ Fin (16 * 2 ^ (k + 1)) :=
    ⟨fun i => ⟨i.val + m, by omega⟩, fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
  let A' : Finset (Fin (16 * 2 ^ (k + 1))) := A.map f0 ∪ A.map f1
  have hdisj : Disjoint (A.map f0) (A.map f1) := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_map.1 hz0 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.1 hz1 with ⟨b, _, heq⟩
    have hval : b.val + m = a.val := congrArg Fin.val heq
    have ha := a.isLt
    omega
  have hA'_card : A'.card = 2 * A.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]; omega
  obtain ⟨y, hyB, d, hdA'⟩ := exists_expNeighbor_mem (by positivity) (A := A') (B := B)
    (by rw [hA'_card]; omega) (by omega)
  set u := expNeighbor (16 * 2 ^ (k + 1)) y d
  have hu_mod : (⟨u.val % m, Nat.mod_lt _ (by positivity)⟩ : Fin m) ∈ A := by
    rcases Finset.mem_union.1 hdA' with h0 | h1
    · rcases Finset.mem_map.1 h0 with ⟨a, haA, hua⟩
      have hval : u.val = a.val := (congrArg Fin.val hua).symm
      have heq : (⟨u.val % m, Nat.mod_lt _ (by positivity)⟩ : Fin m) = a := by
        ext; dsimp only; rw [hval, Nat.mod_eq_of_lt a.isLt]
      exact heq ▸ haA
    · rcases Finset.mem_map.1 h1 with ⟨a, haA, hua⟩
      have hval : u.val = a.val + m := (congrArg Fin.val hua).symm
      have heq : (⟨u.val % m, Nat.mod_lt _ (by positivity)⟩ : Fin m) = a := by
        ext; dsimp only; rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      exact heq ▸ haA
  let j : Fin ptcMaxDeg := ⟨expDeg + d.val, lt_of_lt_of_le (by have := d.isLt; omega)
    two_mul_expDeg_le_ptcMaxDeg⟩
  have hj1 : ¬ j.val < expDeg := by dsimp [j]; omega
  have hj2 : j.val < 2 * expDeg := by have := d.isLt; dsimp [j]; omega
  refine ⟨y, hyB, ⟨u.val % m, Nat.mod_lt _ (by positivity)⟩, hu_mod, j, ?_⟩
  simp only [ptcRawInEdge, hj1, ↓reduceDIte, hj2]
  have hd_eq : (⟨j.val - expDeg, by omega⟩ : Fin expDeg) = d := by
    ext; dsimp [j]; omega
  congr 3; ext; dsimp only [m, u]; rw [hd_eq]

end RawPtcGraph

section BinarizedPtcDigraph

/-- Vertex type of the `k`-th in-degree-`≤ 2` single-sink high-pebbling-cost DAG: the chain
binarization `PtcRawVertex k × Fin ptcMaxDeg` topped by a single-sink output chain of length
`16 * 2 ^ k`. -/
abbrev PtcVertex (k : ℕ) : Type :=
  (PtcRawVertex k × Fin ptcMaxDeg) ⊕ Fin (16 * 2 ^ k)

/-- The `k`-th in-degree-`≤ 2` single-sink high-pebbling-cost digraph. -/
noncomputable def ptcDigraph (k : ℕ) : Digraph (PtcVertex k) where
  Adj a b :=
    match a, b with
    | Sum.inl (u, i), Sum.inl (v, j) =>
        (u = v ∧ i.val + 1 = j.val) ∨ (i = ptcLast ∧ ptcRawInEdge v j = some u)
    | Sum.inl (u, i), Sum.inr s =>
        i = ptcLast ∧ u = ptcOut k s
    | Sum.inr s₁, Sum.inr s₂ =>
        s₁.val + 1 = s₂.val
    | Sum.inr _, Sum.inl _ => False

/-- The unique sink of `ptcDigraph k`. -/
def ptcSink (k : ℕ) : PtcVertex k :=
  Sum.inr ⟨16 * 2 ^ k - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩

/-- Constant factor `32 * ptcMaxDeg + 16` bounding the size of `PtcVertex k`. -/
noncomputable def ptcSizeConst : ℕ := 32 * ptcMaxDeg + 16

theorem ptcSizeConst_pos : 0 < ptcSizeConst := by
  unfold ptcSizeConst; have := ptcMaxDeg_pos; omega

/-- Exact vertex count of `ptcDigraph k`. -/
theorem card_ptcVertex (k : ℕ) :
    Fintype.card (PtcVertex k) = (32 * ptcMaxDeg * (k + 1) + 16) * 2 ^ k := by
  simp only [PtcVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_ptcRawVertex]
  ring

/-- Upper bound `|V(ptcDigraph k)| ≤ ptcSizeConst * (k + 1) * 2 ^ k`. -/
theorem card_ptcVertex_le (k : ℕ) :
    Fintype.card (PtcVertex k) ≤ ptcSizeConst * (k + 1) * 2 ^ k := by
  rw [card_ptcVertex, ptcSizeConst]
  have h1 : 16 ≤ 16 * (k + 1) := Nat.le_mul_of_pos_right 16 (Nat.succ_pos k)
  calc (32 * ptcMaxDeg * (k + 1) + 16) * 2 ^ k
      ≤ (32 * ptcMaxDeg * (k + 1) + 16 * (k + 1)) * 2 ^ k := by gcongr
    _ = (32 * ptcMaxDeg + 16) * (k + 1) * 2 ^ k := by ring

/-- Lower bound `16 * 2 ^ k ≤ |V(ptcDigraph k)|`. -/
theorem card_ptcVertex_ge (k : ℕ) :
    16 * 2 ^ k ≤ Fintype.card (PtcVertex k) := by
  rw [card_ptcVertex]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Topological rank for `PtcVertex k`. -/
private noncomputable def ptcRank {k : ℕ} : PtcVertex k → ℕ
  | Sum.inl (v, j) => ptcRawRank v * ptcMaxDeg + j.val
  | Sum.inr s => ptcRawMaxRank k * ptcMaxDeg + s.val

/-- `ptcDigraph k` is acyclic (`WellFounded`). -/
theorem wellFounded_ptcDigraph (k : ℕ) : WellFounded (ptcDigraph k).Adj := by
  refine Subrelation.wf (r := InvImage (· < ·) (ptcRank (k := k))) ?_
    (InvImage.wf _ wellFounded_lt)
  intro a b hab
  rcases a with ⟨u, i⟩ | s₁ <;> rcases b with ⟨v, j⟩ | s₂
  · rcases hab with ⟨rfl, hij⟩ | ⟨_, hraw⟩
    · simp only [InvImage, ptcRank]; omega
    · have hlt := ptcRawRank_lt_of_inEdge hraw
      have hi := i.isLt
      simp only [InvImage, ptcRank]
      have hmul : (ptcRawRank u + 1) * ptcMaxDeg ≤ ptcRawRank v * ptcMaxDeg :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.add_mul, one_mul] at hmul
      omega
  · have hlt := ptcRawRank_lt u
    have hi := i.isLt
    simp only [InvImage, ptcRank]
    have hmul : (ptcRawRank u + 1) * ptcMaxDeg ≤ ptcRawMaxRank k * ptcMaxDeg :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  · cases hab
  · simp only [InvImage, ptcRank]
    change s₁.val + 1 = s₂.val at hab
    exact Nat.add_lt_add_left (by omega) _

/-- Every vertex of `ptcDigraph k` has in-degree at most `2`. -/
theorem inDegree_le_two_ptcDigraph (k : ℕ) (v : PtcVertex k)
    [DecidablePred fun u => (ptcDigraph k).Adj u v] :
    (Finset.univ.filter fun u => (ptcDigraph k).Adj u v).card ≤ 2 := by
  rcases v with ⟨x, j⟩ | s
  · let S1 : Finset (PtcVertex k) :=
      if h : 0 < j.val then {Sum.inl (x, ⟨j.val - 1, by omega⟩)} else ∅
    let S2 : Finset (PtcVertex k) :=
      (ptcRawInEdge x j).toFinset.image fun u => Sum.inl (u, ptcLast)
    have hsub : (Finset.univ.filter fun u => (ptcDigraph k).Adj u (Sum.inl (x, j))) ⊆ S1 ∪ S2 := by
      intro a ha
      have hadj : (ptcDigraph k).Adj a (Sum.inl (x, j)) := (Finset.mem_filter.1 ha).2
      rcases a with ⟨u, i⟩ | s
      · rcases hadj with ⟨rfl, hij⟩ | ⟨rfl, hraw⟩
        · refine Finset.mem_union_left _ ?_
          have hpos : 0 < j.val := by omega
          simp only [S1, hpos, ↓reduceDIte, Finset.mem_singleton]
          congr 2; ext; dsimp only; omega
        · refine Finset.mem_union_right _ ?_
          exact Finset.mem_image.2 ⟨u, by simp [hraw], rfl⟩
      · cases hadj
    have hS1 : S1.card ≤ 1 := by dsimp [S1]; split_ifs <;> simp
    have hS2 : S2.card ≤ 1 := by
      refine Finset.card_image_le.trans ?_
      cases ptcRawInEdge x j <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (by omega))
  · let S1 : Finset (PtcVertex k) := {Sum.inl (ptcOut k s, ptcLast)}
    let S2 : Finset (PtcVertex k) :=
      if h : 0 < s.val then {Sum.inr ⟨s.val - 1, by omega⟩} else ∅
    have hsub : (Finset.univ.filter fun u => (ptcDigraph k).Adj u (Sum.inr s)) ⊆ S1 ∪ S2 := by
      intro a ha
      have hadj : (ptcDigraph k).Adj a (Sum.inr s) := (Finset.mem_filter.1 ha).2
      rcases a with ⟨u, i⟩ | s₁
      · obtain ⟨rfl, rfl⟩ := hadj
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      · refine Finset.mem_union_right _ ?_
        change s₁.val + 1 = s.val at hadj
        have hpos : 0 < s.val := by omega
        simp only [S2, hpos, ↓reduceDIte, Finset.mem_singleton]
        congr 1; ext; dsimp only; omega
    have hS1 : S1.card ≤ 1 := by simp [S1]
    have hS2 : S2.card ≤ 1 := by dsimp [S2]; split_ifs <;> simp
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (by omega))

end BinarizedPtcDigraph

section PebblingLowerBound

variable {W : Type*} [DecidableEq W]

/-- A finite black-pebbling trace on `H : Digraph W` of length `T` using at most `s` pebbles. -/
private structure BlackTrace (H : Digraph W) (s : ℕ) where
  T : ℕ
  P : ℕ → Finset W
  step : ∀ t < T, ∃ m : Move W, BlackStep H (P t) m (P (t + 1))
  card_le : ∀ t ≤ T, (P t).card ≤ s

/-- Converting a `blackPebbleGame` reachability proof `MTr A ms B` into an indexed `BlackTrace`. -/
private theorem exists_blackTrace_of_mTr {H : Digraph W} {s : ℕ} {A B : Finset W}
    {ms : List (Move W)} (h : (blackPebbleGame H s).MTr A ms B) (hA : A.card ≤ s) :
    ∃ tr : BlackTrace H s, tr.P 0 = A ∧ tr.P tr.T = B := by
  induction h with
  | @refl C =>
    exact ⟨⟨0, fun _ => C, fun _ hlt => absurd hlt (Nat.not_lt_zero _), fun _ _ => hA⟩, rfl, rfl⟩
  | @stepL C m D rest E hst _ ih =>
    obtain ⟨tr, h0, hT⟩ := ih hst.2
    refine ⟨⟨tr.T + 1, fun t => match t with | 0 => C | n + 1 => tr.P n, ?_, ?_⟩, rfl, hT⟩
    · intro t ht
      cases t with
      | zero => exact ⟨m, by dsimp only; rw [h0]; exact hst.1⟩
      | succ n => exact tr.step n (Nat.lt_of_succ_lt_succ ht)
    · intro t ht
      cases t with
      | zero => exact hA
      | succ n => exact tr.card_le n (Nat.le_of_succ_le_succ ht)

/-- Set of vertices placed at least once during `(u, v]` (i.e., at some step `t → t + 1` with
`u ≤ t < v`). -/
private noncomputable def placed [Fintype W] {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    (u v : ℕ) : Finset W :=
  @Finset.filter _ (fun x => ∃ t, u ≤ t ∧ t < v ∧ x ∈ tr.P (t + 1) ∧ x ∉ tr.P t)
    (Classical.decPred _) Finset.univ

private theorem mem_placed_iff [Fintype W] {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    {u v : ℕ} {x : W} :
    x ∈ placed tr u v ↔ ∃ t, u ≤ t ∧ t < v ∧ x ∈ tr.P (t + 1) ∧ x ∉ tr.P t := by
  classical
  simp [placed]

/-- If `x ∉ tr.P u` and `x ∈ tr.P w` for some `u ≤ w ≤ v`, then `x` was placed during `(u, v]`. -/
private theorem mem_placed_of_notMem_of_mem [Fintype W] {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) {u w v : ℕ} {x : W} (huw : u ≤ w) (hwv : w ≤ v) (hnu : x ∉ tr.P u)
    (hw : x ∈ tr.P w) : x ∈ placed tr u v := by
  classical
  have hex : ∃ d, x ∈ tr.P (u + d) := ⟨w - u, by rwa [Nat.add_sub_of_le huw]⟩
  let d := Nat.find hex
  have hd : x ∈ tr.P (u + d) := Nat.find_spec hex
  have hd_le : d ≤ w - u := Nat.find_min' hex (by rwa [Nat.add_sub_of_le huw])
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, add_zero] at hd
    exact hnu hd
  refine (mem_placed_iff tr).2 ⟨u + (d - 1), by omega, by omega, ?_, ?_⟩
  · have : u + (d - 1) + 1 = u + d := by omega
    rwa [this]
  · exact Nat.find_min hex (by omega)

private theorem placed_mono [Fintype W] {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    {u₁ u₂ v₁ v₂ : ℕ} (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) :
    placed tr u₂ v₂ ⊆ placed tr u₁ v₁ := by
  intro x hx
  obtain ⟨t, ht1, ht2, h1, h2⟩ := (mem_placed_iff tr).1 hx
  exact (mem_placed_iff tr).2 ⟨t, by omega, by omega, h1, h2⟩

private theorem placed_subset_union_split [Fintype W] {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) {u w v : ℕ} :
    placed tr u v ⊆ placed tr u w ∪ placed tr w v := by
  intro x hx
  obtain ⟨t, ht1, ht2, h1, h2⟩ := (mem_placed_iff tr).1 hx
  by_cases htw : t < w
  · exact Finset.mem_union_left _ ((mem_placed_iff tr).2 ⟨t, ht1, htw, h1, h2⟩)
  · exact Finset.mem_union_right _ ((mem_placed_iff tr).2 ⟨t, by omega, ht2, h1, h2⟩)

private theorem card_placed_step_le_one [Fintype W] {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    {t : ℕ} (ht : t < tr.T) : (placed tr t (t + 1)).card ≤ 1 := by
  obtain ⟨m, hm⟩ := tr.step t ht
  refine Finset.card_le_one.2 ?_
  intro x hx y hy
  obtain ⟨t₁, ht1a, ht1b, hx1, hx0⟩ := (mem_placed_iff tr).1 hx
  obtain ⟨t₂, ht2a, ht2b, hy1, hy0⟩ := (mem_placed_iff tr).1 hy
  have heq1 : t₁ = t := by omega
  have heq2 : t₂ = t := by omega
  rw [heq1] at hx1 hx0
  rw [heq2] at hy1 hy0
  have h1 := hm.eq_insert_of_mem hx1 hx0
  have : y ∈ insert x (tr.P t) := h1.2 ▸ hy1
  rcases Finset.mem_insert.1 this with rfl | hyP
  · rfl
  · exact (hy0 hyP).elim

/-- One-edge Path Lemma: if `H.Adj a b`, `b` is placed during `(u, v]`, and `a ∉ tr.P u`, then
`a` is placed during `(u, v]`. -/
private theorem mem_placed_of_adj [Fintype W] {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    {u v : ℕ} (hv : v ≤ tr.T) {a b : W} (hab : H.Adj a b)
    (hb : b ∈ placed tr u v) (ha : a ∉ tr.P u) :
    a ∈ placed tr u v := by
  obtain ⟨t, ht1, ht2, hb1, hb0⟩ := (mem_placed_iff tr).1 hb
  obtain ⟨m, hm⟩ := tr.step t (by omega)
  have ha_t : a ∈ tr.P t := (hm.eq_insert_of_mem hb1 hb0).1 a hab
  exact mem_placed_of_notMem_of_mem tr ht1 (by omega) ha ha_t

/-- Edge-preserving injective embedding of the chain binarization `PtcRawVertex k × Fin ptcMaxDeg`
into a host digraph `H : Digraph W`. -/
private structure BinarizedEmb (k : ℕ) (H : Digraph W) where
  toEmb : (PtcRawVertex k × Fin ptcMaxDeg) ↪ W
  adj_chain : ∀ (v : PtcRawVertex k) (i j : Fin ptcMaxDeg), i.val + 1 = j.val →
    H.Adj (toEmb (v, i)) (toEmb (v, j))
  adj_raw : ∀ (u v : PtcRawVertex k) (j : Fin ptcMaxDeg), ptcRawInEdge v j = some u →
    H.Adj (toEmb (u, ptcLast)) (toEmb (v, j))

/-- Pebble weight of an embedded `PtcRawVertex k` subset `S` at time `t`. -/
private noncomputable def rawWeight {k : ℕ} {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    (e : BinarizedEmb k H) (S : Finset (PtcRawVertex k)) (t : ℕ) : ℕ :=
  (tr.P t ∩ (S ×ˢ (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toEmb).card

private theorem rawWeight_mono {k : ℕ} {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    (e : BinarizedEmb k H) {S₁ S₂ : Finset (PtcRawVertex k)} (h : S₁ ⊆ S₂) (t : ℕ) :
    rawWeight tr e S₁ t ≤ rawWeight tr e S₂ t := by
  refine Finset.card_le_card (Finset.inter_subset_inter_left ?_)
  exact Finset.map_subset_map.2 (Finset.product_subset_product_left h)

private theorem rawWeight_le_card {k : ℕ} {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    (e : BinarizedEmb k H) (S : Finset (PtcRawVertex k)) (t : ℕ) :
    rawWeight tr e S t ≤ (tr.P t).card :=
  Finset.card_le_card Finset.inter_subset_left

/-- Binarized chain Path Lemma: if `ptcRawInEdge x j = some w`, `(x, ptcLast)` is placed during
`(u, v]`, `(w, ptcLast) ∉ tr.P u`, and NO chain vertex `(x, i)` is in `tr.P u`, then
`(w, ptcLast)` is placed during `(u, v]`. -/
private theorem mem_placed_raw_of_inEdge [Fintype W] {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb k H) {u v : ℕ} (hv : v ≤ tr.T)
    {w x : PtcRawVertex k} {j : Fin ptcMaxDeg} (hedge : ptcRawInEdge x j = some w)
    (hx : e.toEmb (x, ptcLast) ∈ placed tr u v)
    (hwu : e.toEmb (w, ptcLast) ∉ tr.P u)
    (hxu : ∀ i : Fin ptcMaxDeg, e.toEmb (x, i) ∉ tr.P u) :
    e.toEmb (w, ptcLast) ∈ placed tr u v := by
  have hchain : ∀ d : ℕ, ∀ i : Fin ptcMaxDeg, ptcLast.val - i.val = d →
      e.toEmb (x, i) ∈ placed tr u v := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have hlast : i = ptcLast := by
        ext; have := i.isLt; simp only [ptcLast] at hi ⊢; omega
      rwa [hlast]
    | succ d ih =>
      intro i hi
      have hlt : i.val + 1 < ptcMaxDeg := by simp only [ptcLast] at hi; omega
      let i' : Fin ptcMaxDeg := ⟨i.val + 1, hlt⟩
      have hi' : ptcLast.val - i'.val = d := by dsimp [i']; omega
      exact mem_placed_of_adj tr hv (e.adj_chain x i i' rfl) (ih i' hi') (hxu i)
  have hxj : e.toEmb (x, j) ∈ placed tr u v := hchain (ptcLast.val - j.val) j rfl
  exact mem_placed_of_adj tr hv (e.adj_raw w x j hedge) hxj hwu

/-- Vertices `x ∈ S` whose completed vertex `(x, ptcLast)` is placed during `(u, v]`. -/
private noncomputable def placedRaw [Fintype W] {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb k H) (S : Finset (PtcRawVertex k)) (u v : ℕ) :
    Finset (PtcRawVertex k) :=
  S.filter fun x => e.toEmb (x, ptcLast) ∈ placed tr u v

private theorem placedRaw_mono [Fintype W] {k : ℕ} {H : Digraph W} {s : ℕ} (tr : BlackTrace H s)
    (e : BinarizedEmb k H) (S : Finset (PtcRawVertex k)) {u₁ u₂ v₁ v₂ : ℕ}
    (hu : u₁ ≤ u₂) (hv : v₂ ≤ v₁) :
    placedRaw tr e S u₂ v₂ ⊆ placedRaw tr e S u₁ v₁ := by
  classical
  intro x hx
  rcases Finset.mem_filter.1 hx with ⟨hxS, hxp⟩
  exact Finset.mem_filter.2 ⟨hxS, placed_mono tr hu hv hxp⟩

private theorem card_placedRaw_split [Fintype W] {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb k H) (S : Finset (PtcRawVertex k)) {u w v : ℕ}
    (hw : w < tr.T) :
    (placedRaw tr e S u v).card ≤
      (placedRaw tr e S u w).card + 1 + (placedRaw tr e S (w + 1) v).card := by
  classical
  have hsub : placedRaw tr e S u v ⊆
      placedRaw tr e S u w ∪ (placedRaw tr e S w (w + 1) ∪ placedRaw tr e S (w + 1) v) := by
    intro x hx
    rcases Finset.mem_filter.1 hx with ⟨hxS, hxp⟩
    rcases Finset.mem_union.1 (placed_subset_union_split tr (w := w) hxp) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, h1⟩)
    · rcases Finset.mem_union.1 (placed_subset_union_split tr (w := w + 1) h2) with h2a | h2b
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxS, h2a⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hxS, h2b⟩))
  have hstep1 : (placedRaw tr e S w (w + 1)).card ≤ 1 := by
    let f : PtcRawVertex k ↪ W :=
      ⟨fun x => e.toEmb (x, ptcLast), fun a b h => (Prod.mk.inj (e.toEmb.inj' h)).1⟩
    have hmap : (placedRaw tr e S w (w + 1)).map f ⊆ placed tr w (w + 1) := by
      intro z hz
      rcases Finset.mem_map.1 hz with ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.1 hx).2
    calc (placedRaw tr e S w (w + 1)).card
        = ((placedRaw tr e S w (w + 1)).map f).card := (Finset.card_map _).symm
      _ ≤ (placed tr w (w + 1)).card := Finset.card_le_card hmap
      _ ≤ 1 := card_placed_step_le_one tr hw
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (placedRaw tr e S u w)
    (placedRaw tr e S w (w + 1) ∪ placedRaw tr e S (w + 1) v)
  have h3 := Finset.card_union_le (placedRaw tr e S w (w + 1)) (placedRaw tr e S (w + 1) v)
  omega

/-- Generic binarized hitting lemma: if `A` and `B` are embedded vertex layers with an edge from
every `X ⊆ A` (`|X| ≥ thrA`) to every `Y ⊆ B` (`|Y| ≥ thrB`), and `B` has enough fresh placed
vertices during `(u, v]`, then `A` receives many placed vertices during `(u, v]`. -/
private theorem binarized_hitting_lemma [Fintype W] {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb k H) (u v : ℕ) (hv : v ≤ tr.T)
    {α β : Type*} [Fintype α] [Fintype β]
    (embA : α ↪ PtcRawVertex k) (embB : β ↪ PtcRawVertex k)
    {thrA thrB : ℕ}
    (hhit : ∀ (X : Finset α) (Y : Finset β), thrA ≤ X.card → thrB ≤ Y.card →
      ∃ y ∈ Y, ∃ x ∈ X, ∃ j : Fin ptcMaxDeg, ptcRawInEdge (embB y) j = some (embA x))
    (hB_placed : thrB + rawWeight tr e (Finset.univ.map embB) u ≤
      (placedRaw tr e (Finset.univ.map embB) u v).card) :
    Fintype.card α <
      (placedRaw tr e (Finset.univ.map embA) u v).card +
      rawWeight tr e (Finset.univ.map embA) u + thrA := by
  classical
  -- Count vertices in `B` whose chain has some pebble at `u`!
  let dirtyB : Finset β :=
    Finset.univ.filter fun y => ∃ i : Fin ptcMaxDeg, e.toEmb (embB y, i) ∈ tr.P u
  have hdirtyB_le : dirtyB.card ≤ rawWeight tr e (Finset.univ.map embB) u := by
    let f : β → W := fun y =>
      if h : ∃ i : Fin ptcMaxDeg, e.toEmb (embB y, i) ∈ tr.P u then
        e.toEmb (embB y, h.choose)
      else e.toEmb (embB y, ptcLast)
    have hinj : Set.InjOn f dirtyB := by
      intro y₁ hy₁ y₂ hy₂ heq
      have h1 := (Finset.mem_filter.1 hy₁).2
      have h2 := (Finset.mem_filter.1 hy₂).2
      simp only [f, h1, h2, ↓reduceDIte] at heq
      exact embB.inj' (Prod.mk.inj (e.toEmb.inj' heq)).1
    have hsub : dirtyB.image f ⊆
        tr.P u ∩ ((Finset.univ.map embB) ×ˢ (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toEmb :=
      by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
      have h1 := (Finset.mem_filter.1 hy).2
      simp only [f, h1, ↓reduceDIte]
      exact Finset.mem_inter.2 ⟨h1.choose_spec, Finset.mem_map.2
        ⟨(embB y, h1.choose), Finset.mem_product.2
          ⟨Finset.mem_map.2 ⟨y, Finset.mem_univ _, rfl⟩, Finset.mem_univ _⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  let Y : Finset β :=
    Finset.univ.filter fun y =>
      e.toEmb (embB y, ptcLast) ∈ placed tr u v ∧
      ∀ i : Fin ptcMaxDeg, e.toEmb (embB y, i) ∉ tr.P u
  have hY_ge : thrB ≤ Y.card := by
    let P_B : Finset β := Finset.univ.filter fun y => e.toEmb (embB y, ptcLast) ∈ placed tr u v
    have hPB_card : P_B.card = (placedRaw tr e (Finset.univ.map embB) u v).card := by
      rw [← Finset.card_map embB]
      congr 1; ext z
      simp only [P_B, placedRaw, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨⟨y, rfl⟩, hy⟩
      · rintro ⟨⟨y, rfl⟩, hy⟩; exact ⟨y, hy, rfl⟩
    have hsub : P_B ⊆ Y ∪ dirtyB := by
      intro y hy
      by_cases hd : y ∈ dirtyB
      · exact Finset.mem_union_right _ hd
      · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Finset.mem_filter.1 hy).2, ?_⟩)
        intro i hi
        exact hd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, hi⟩⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le Y dirtyB)
    omega
  let X : Finset α :=
    Finset.univ.filter fun x =>
      e.toEmb (embA x, ptcLast) ∉ placed tr u v ∧ e.toEmb (embA x, ptcLast) ∉ tr.P u
  have hX_lt : X.card < thrA := by
    by_contra hge
    push Not at hge
    obtain ⟨y, hyY, x, hxX, j, hedge⟩ := hhit X Y hge hY_ge
    obtain ⟨_, hyP, hyU⟩ := Finset.mem_filter.1 hyY
    obtain ⟨_, hxNP, hxNU⟩ := Finset.mem_filter.1 hxX
    exact hxNP (mem_placed_raw_of_inEdge tr e hv hedge hyP hxNU hyU)
  let initA : Finset α := Finset.univ.filter fun x => e.toEmb (embA x, ptcLast) ∈ tr.P u
  have hinitA_le : initA.card ≤ rawWeight tr e (Finset.univ.map embA) u := by
    let g : α ↪ W :=
      ⟨fun x => e.toEmb (embA x, ptcLast), fun a b h => embA.inj' (Prod.mk.inj (e.toEmb.inj' h)).1⟩
    have hsub : initA.map g ⊆
        tr.P u ∩ ((Finset.univ.map embA) ×ˢ (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toEmb :=
      by
      intro z hz
      rcases Finset.mem_map.1 hz with ⟨x, hx, rfl⟩
      exact Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hx).2, Finset.mem_map.2
        ⟨(embA x, ptcLast), Finset.mem_product.2
          ⟨Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩, Finset.mem_univ _⟩, rfl⟩⟩
    rw [← Finset.card_map g]
    exact Finset.card_le_card hsub
  let P_A : Finset α := Finset.univ.filter fun x => e.toEmb (embA x, ptcLast) ∈ placed tr u v
  have hPA_card : P_A.card = (placedRaw tr e (Finset.univ.map embA) u v).card := by
    rw [← Finset.card_map embA]
    congr 1; ext z
    simp only [P_A, placedRaw, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩
  have huniv : (Finset.univ : Finset α) ⊆ P_A ∪ (initA ∪ X) := by
    intro x _
    by_cases h1 : e.toEmb (embA x, ptcLast) ∈ placed tr u v
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    · by_cases h2 : e.toEmb (embA x, ptcLast) ∈ tr.P u
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩))
  have hc := (Finset.card_le_card huniv).trans
    ((Finset.card_union_le P_A (initA ∪ X)).trans
      (Nat.add_le_add_left (Finset.card_union_le initA X) _))
  rw [Finset.card_univ] at hc
  omega

/-- Restricting a level-`(k + 1)` embedding to `copy1`. -/
private def BinarizedEmb.toCopy1 {k : ℕ} {H : Digraph W} (e : BinarizedEmb (k + 1) H) :
    BinarizedEmb k H where
  toEmb :=
    ⟨fun p => e.toEmb (.copy1 p.1, p.2), fun a b h => by
      have h1 := e.toEmb.inj' h
      exact Prod.ext (PtcRawVertex.copy1.inj (Prod.mk.inj h1).1) (Prod.mk.inj h1).2⟩
  adj_chain v i j hij := e.adj_chain (.copy1 v) i j hij
  adj_raw u v j h := e.adj_raw (.copy1 u) (.copy1 v) j (ptcRawInEdge_copy1_of_some h)

/-- Restricting a level-`(k + 1)` embedding to `copy2`. -/
private def BinarizedEmb.toCopy2 {k : ℕ} {H : Digraph W} (e : BinarizedEmb (k + 1) H) :
    BinarizedEmb k H where
  toEmb :=
    ⟨fun p => e.toEmb (.copy2 p.1, p.2), fun a b h => by
      have h1 := e.toEmb.inj' h
      exact Prod.ext (PtcRawVertex.copy2.inj (Prod.mk.inj h1).1) (Prod.mk.inj h1).2⟩
  adj_chain v i j hij := e.adj_chain (.copy2 v) i j hij
  adj_raw u v j h := e.adj_raw (.copy2 u) (.copy2 v) j (ptcRawInEdge_copy2_of_some h)

private theorem card_placedRaw_copy1_map [Fintype W] {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb (k + 1) H) {α : Type*} [Fintype α]
    (g : α ↪ PtcRawVertex k) (u v : ℕ) :
    (placedRaw tr e (Finset.univ.map
      ⟨fun i => .copy1 (g i), fun _ _ h => g.inj' (PtcRawVertex.copy1.inj h)⟩) u v).card =
      (placedRaw tr e.toCopy1 (Finset.univ.map g) u v).card := by
  classical
  let f : PtcRawVertex k ↪ PtcRawVertex (k + 1) :=
    ⟨.copy1, fun _ _ h => PtcRawVertex.copy1.inj h⟩
  rw [← Finset.card_map f]
  congr 1; ext z
  simp only [placedRaw, Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨g i, ⟨⟨i, hi, rfl⟩, hp⟩, rfl⟩
  · rintro ⟨w, ⟨⟨i, hi, rfl⟩, hp⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, hp⟩

private theorem card_placedRaw_copy2_map [Fintype W] {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb (k + 1) H) {α : Type*} [Fintype α]
    (g : α ↪ PtcRawVertex k) (u v : ℕ) :
    (placedRaw tr e (Finset.univ.map
      ⟨fun i => .copy2 (g i), fun _ _ h => g.inj' (PtcRawVertex.copy2.inj h)⟩) u v).card =
      (placedRaw tr e.toCopy2 (Finset.univ.map g) u v).card := by
  classical
  let f : PtcRawVertex k ↪ PtcRawVertex (k + 1) :=
    ⟨.copy2, fun _ _ h => PtcRawVertex.copy2.inj h⟩
  rw [← Finset.card_map f]
  congr 1; ext z
  simp only [placedRaw, Finset.mem_map, Finset.mem_filter]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hp⟩
    exact ⟨g i, ⟨⟨i, hi, rfl⟩, hp⟩, rfl⟩
  · rintro ⟨w, ⟨⟨i, hi, rfl⟩, hp⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, hp⟩

private theorem rawWeight_copy1_add_copy2_le {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb (k + 1) H) (t : ℕ) :
    rawWeight tr e.toCopy1 Finset.univ t + rawWeight tr e.toCopy2 Finset.univ t ≤
      rawWeight tr e Finset.univ t := by
  let S1 : Finset W :=
    tr.P t ∩ ((Finset.univ : Finset (PtcRawVertex k)) ×ˢ
      (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toCopy1.toEmb
  let S2 : Finset W :=
    tr.P t ∩ ((Finset.univ : Finset (PtcRawVertex k)) ×ˢ
      (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toCopy2.toEmb
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_map.1 (Finset.mem_inter.1 hz1).2 with ⟨⟨v₁, i₁⟩, _, rfl⟩
    rcases Finset.mem_map.1 (Finset.mem_inter.1 hz2).2 with ⟨⟨v₂, i₂⟩, _, heq⟩
    have h1 := Prod.mk.inj (e.toEmb.inj' heq)
    cases h1.1
  have hsub : S1 ∪ S2 ⊆
      tr.P t ∩ ((Finset.univ : Finset (PtcRawVertex (k + 1))) ×ˢ
        (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toEmb := by
    intro z hz
    rcases Finset.mem_union.1 hz with hz1 | hz2
    · obtain ⟨hzP, hzM⟩ := Finset.mem_inter.1 hz1
      rcases Finset.mem_map.1 hzM with ⟨⟨v, i⟩, _, rfl⟩
      exact Finset.mem_inter.2 ⟨hzP, Finset.mem_map.2
        ⟨(.copy1 v, i), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩
    · obtain ⟨hzP, hzM⟩ := Finset.mem_inter.1 hz2
      rcases Finset.mem_map.1 hzM with ⟨⟨v, i⟩, _, rfl⟩
      exact Finset.mem_inter.2 ⟨hzP, Finset.mem_map.2
        ⟨(.copy2 v, i), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩
  calc rawWeight tr e.toCopy1 Finset.univ t + rawWeight tr e.toCopy2 Finset.univ t
      = S1.card + S2.card := rfl
    _ = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ rawWeight tr e Finset.univ t := Finset.card_le_card hsub

private theorem rawWeight_copy1_le {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb (k + 1) H) (t : ℕ) :
    rawWeight tr e.toCopy1 Finset.univ t ≤ rawWeight tr e Finset.univ t :=
  Nat.le_trans (Nat.le_add_right _ _) (rawWeight_copy1_add_copy2_le tr e t)

private theorem rawWeight_copy2_le {k : ℕ} {H : Digraph W} {s : ℕ}
    (tr : BlackTrace H s) (e : BinarizedEmb (k + 1) H) (t : ℕ) :
    rawWeight tr e.toCopy2 Finset.univ t ≤ rawWeight tr e Finset.univ t :=
  Nat.le_trans (Nat.le_add_left _ _) (rawWeight_copy1_add_copy2_le tr e t)

/-- Finding the smallest time in `(a, b]` satisfying a predicate `Q`. -/
private theorem exists_min_in_Ioc {a b : ℕ} {Q : ℕ → Prop} (h : ∃ t, a < t ∧ t ≤ b ∧ Q t) :
    ∃ t, a < t ∧ t ≤ b ∧ Q t ∧ ∀ r, a < r → r < t → ¬ Q r := by
  classical
  let S := (Finset.Ioc a b).filter Q
  have hSne : S.Nonempty := let ⟨t, h1, h2, hQ⟩ := h
    ⟨t, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h1, h2⟩, hQ⟩⟩
  have hm := Finset.mem_filter.1 (Finset.min'_mem S hSne)
  have hI := Finset.mem_Ioc.1 hm.1
  refine ⟨S.min' hSne, hI.1, hI.2, hm.2, fun r hr1 hr2 hQr => ?_⟩
  have := Finset.min'_le S r (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hr1, by omega⟩, hQr⟩); omega

/-- Finding the largest time in `[a, b]` satisfying a predicate `Q`. -/
private theorem exists_max_in_Icc {a b : ℕ} {Q : ℕ → Prop} (h : ∃ t, a ≤ t ∧ t ≤ b ∧ Q t) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ Q t ∧ ∀ r, t < r → r ≤ b → ¬ Q r := by
  classical
  let S := (Finset.Icc a b).filter Q
  have hSne : S.Nonempty := let ⟨t, h1, h2, hQ⟩ := h
    ⟨t, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hQ⟩⟩
  have hm := Finset.mem_filter.1 (Finset.max'_mem S hSne)
  have hI := Finset.mem_Icc.1 hm.1
  refine ⟨S.max' hSne, hI.1, hI.2, hm.2, fun r hr1 hr2 hQr => ?_⟩
  have := Finset.le_max' S r (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hr2⟩, hQr⟩); omega

/-- Main recursive pebbling invariant `IH(k)`:
whenever an interval `[u₀, v₀]` starts with at most `2 * 2^k` pebbles on the embedded level-`k`
subgraph and places at least `8 * 2^k` outputs during `(u₀, v₀]`, there is a subinterval
`[u, v] ⊆ [u₀, v₀]` maintaining at least `2^k` pebbles throughout `(u, v]` while placing at least
`8 * 2^k` inputs during `(u, v]`. -/
private theorem ptc_induction [Fintype W] :
    ∀ (k : ℕ) {H : Digraph W} {s : ℕ} (tr : BlackTrace H s) (e : BinarizedEmb k H)
      {u₀ v₀ : ℕ} (_huv : u₀ ≤ v₀) (_hv₀ : v₀ ≤ tr.T)
      (_hinit : rawWeight tr e Finset.univ u₀ ≤ 2 * 2 ^ k)
      (_hout : 8 * 2 ^ k ≤ (placedRaw tr e (Finset.univ.map (ptcOut k)) u₀ v₀).card),
      ∃ u v, u₀ ≤ u ∧ u < v ∧ v ≤ v₀ ∧
        (∀ t, u < t → t ≤ v → 2 ^ k ≤ rawWeight tr e Finset.univ t) ∧
        8 * 2 ^ k ≤ (placedRaw tr e (Finset.univ.map (ptcIn k)) u v).card := by
  intro k
  induction k with
  | zero =>
    intro H s tr e u₀ v₀ huv hv₀ hinit hout
    classical
    simp only [pow_zero, mul_one] at hinit hout ⊢
    -- Find an output `y` placed during `(u₀, v₀]` with NO pebbles on its chain at `u₀`!
    let dirtyO : Finset (Fin 16) :=
      Finset.univ.filter fun y => ∃ i : Fin ptcMaxDeg, e.toEmb (.baseOut y, i) ∈ tr.P u₀
    have hdirtyO_le : dirtyO.card ≤ 2 := by
      let f : Fin 16 → W := fun y =>
        if h : ∃ i : Fin ptcMaxDeg, e.toEmb (.baseOut y, i) ∈ tr.P u₀ then
          e.toEmb (.baseOut y, h.choose)
        else e.toEmb (.baseOut y, ptcLast)
      have hinj : Set.InjOn f dirtyO := by
        intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (Finset.mem_filter.1 hy₁).2
        have h2 := (Finset.mem_filter.1 hy₂).2
        simp only [f, h1, h2, ↓reduceDIte] at heq
        exact PtcRawVertex.baseOut.inj (Prod.mk.inj (e.toEmb.inj' heq)).1
      have hsub : dirtyO.image f ⊆
          tr.P u₀ ∩ ((Finset.univ : Finset (PtcRawVertex 0)) ×ˢ
            (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toEmb := by
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
        have h1 := (Finset.mem_filter.1 hy).2
        simp only [f, h1, ↓reduceDIte]
        exact Finset.mem_inter.2 ⟨h1.choose_spec, Finset.mem_map.2
          ⟨(.baseOut y, h1.choose), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            rfl⟩⟩
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans hinit
    have hy_ex : ∃ y : Fin 16,
        e.toEmb (.baseOut y, ptcLast) ∈ placed tr u₀ v₀ ∧
        ∀ i : Fin ptcMaxDeg, e.toEmb (.baseOut y, i) ∉ tr.P u₀ := by
      by_contra hno
      push Not at hno
      have hsub : placedRaw tr e (Finset.univ.map (ptcOut 0)) u₀ v₀ ⊆
          dirtyO.map (ptcOut 0) := by
        intro z hz
        rcases Finset.mem_filter.1 hz with ⟨hzM, hzp⟩
        rcases Finset.mem_map.1 hzM with ⟨y, _, rfl⟩
        exact Finset.mem_map.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hno y hzp⟩, rfl⟩
      have := (Finset.card_le_card hsub).trans ((Finset.card_map _).le.trans hdirtyO_le)
      omega
    obtain ⟨y, hyP, hyU⟩ := hy_ex
    obtain ⟨t₁, ht1a, ht1b, hy1, _⟩ := (mem_placed_iff tr).1 hyP
    have hwt_t1 : 1 ≤ rawWeight tr e Finset.univ (t₁ + 1) := by
      refine Finset.card_pos.2 ⟨e.toEmb (.baseOut y, ptcLast), Finset.mem_inter.2 ⟨hy1,
        Finset.mem_map.2 ⟨(.baseOut y, ptcLast),
          Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩⟩
    -- Take `u` = last time in `(u₀, t₁ + 1]` with `rawWeight = 0`, or `u₀` if none!
    by_cases hzero : ∃ t, u₀ < t ∧ t ≤ t₁ + 1 ∧ rawWeight tr e Finset.univ t = 0
    · obtain ⟨u, hu1, hu2, hu0, humax⟩ := exists_max_in_Icc (a := u₀) (b := t₁ + 1)
        (Q := fun t => rawWeight tr e Finset.univ t = 0)
        (let ⟨t, h1, h2, h0⟩ := hzero; ⟨t, Nat.le_of_lt h1, h2, h0⟩)
      have hu_lt : u < t₁ + 1 := by
        by_contra hge
        have heq : u = t₁ + 1 := by omega
        rw [heq] at hu0; omega
      refine ⟨u, t₁ + 1, hu1, hu_lt, by omega, fun t ht1 ht2 => ?_, ?_⟩
      · have hne := humax t ht1 ht2; omega
      · -- At time `u`, `rawWeight = 0`, so NO vertex of `G_0 × Fin ptcMaxDeg` is in `tr.P u`!
        have hnone : ∀ (x : PtcRawVertex 0) (i : Fin ptcMaxDeg), e.toEmb (x, i) ∉ tr.P u := by
          intro x i hm
          have hpos : 0 < rawWeight tr e Finset.univ u := Finset.card_pos.2
            ⟨e.toEmb (x, i), Finset.mem_inter.2 ⟨hm, Finset.mem_map.2
              ⟨(x, i), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩⟩⟩
          omega
        have hyP' : e.toEmb (.baseOut y, ptcLast) ∈ placed tr u (t₁ + 1) :=
          mem_placed_of_notMem_of_mem tr (Nat.le_of_lt hu_lt) le_rfl (hnone _ _) hy1
        have hall : Finset.univ.map (ptcIn 0) ⊆
            placedRaw tr e (Finset.univ.map (ptcIn 0)) u (t₁ + 1) := by
          intro z hz
          rcases Finset.mem_map.1 hz with ⟨x, _, rfl⟩
          refine Finset.mem_filter.2 ⟨hz, ?_⟩
          let j : Fin ptcMaxDeg := ⟨x.val, lt_of_lt_of_le x.isLt sixteen_le_ptcMaxDeg⟩
          have hedge : ptcRawInEdge (.baseOut y) j = some (.baseIn x) := by
            simp [ptcRawInEdge, j]
          exact mem_placed_raw_of_inEdge tr e (by omega) hedge hyP' (hnone _ _) (hnone _)
        have hc := Finset.card_le_card hall
        rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
        omega
    · push Not at hzero
      refine ⟨u₀, t₁ + 1, le_rfl, by omega, by omega, fun t ht1 ht2 => ?_, ?_⟩
      · have hne := hzero t ht1 ht2; omega
      · -- At time `u₀`, `rawWeight ≤ 2`, so at least `14 ≥ 8` inputs are not in `tr.P u₀`!
        let initI : Finset (Fin 16) :=
          Finset.univ.filter fun x => e.toEmb (.baseIn x, ptcLast) ∈ tr.P u₀
        have hinitI_le : initI.card ≤ 2 := by
          let g : Fin 16 ↪ W :=
            ⟨fun x => e.toEmb (.baseIn x, ptcLast),
              fun a b h => PtcRawVertex.baseIn.inj (Prod.mk.inj (e.toEmb.inj' h)).1⟩
          have hsub : initI.map g ⊆
              tr.P u₀ ∩ ((Finset.univ : Finset (PtcRawVertex 0)) ×ˢ
                (Finset.univ : Finset (Fin ptcMaxDeg))).map e.toEmb := by
            intro z hz
            rcases Finset.mem_map.1 hz with ⟨x, hx, rfl⟩
            exact Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hx).2, Finset.mem_map.2
              ⟨(.baseIn x, ptcLast), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                rfl⟩⟩
          rw [← Finset.card_map g]
          exact (Finset.card_le_card hsub).trans hinit
        have hyP' : e.toEmb (.baseOut y, ptcLast) ∈ placed tr u₀ (t₁ + 1) :=
          mem_placed_of_notMem_of_mem tr (by omega) le_rfl (hyU ptcLast) hy1
        have hsub : (Finset.univ \ initI).map (ptcIn 0) ⊆
            placedRaw tr e (Finset.univ.map (ptcIn 0)) u₀ (t₁ + 1) := by
          intro z hz
          rcases Finset.mem_map.1 hz with ⟨x, hx, rfl⟩
          have hxnu : e.toEmb (.baseIn x, ptcLast) ∉ tr.P u₀ := fun hm =>
            (Finset.mem_sdiff.1 hx).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
          refine Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
          let j : Fin ptcMaxDeg := ⟨x.val, lt_of_lt_of_le x.isLt sixteen_le_ptcMaxDeg⟩
          have hedge : ptcRawInEdge (.baseOut y) j = some (.baseIn x) := by
            simp [ptcRawInEdge, j]
          exact mem_placed_raw_of_inEdge tr e (by omega) hedge hyP' hxnu hyU
        have hc := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin] at hc
        omega
  | succ k ih =>
    intro H s tr e u₀ v₀ huv hv₀ hinit hout
    classical
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hout' : 16 * 2 ^ k ≤
        (placedRaw tr e (Finset.univ.map (ptcOut (k + 1))) u₀ v₀).card :=
      (by ring : 16 * 2 ^ k = 8 * 2 ^ (k + 1)) ▸ hout
    -- Helper 1: `E_0` closes any interval `[a, b]` with `rawWeight a ≤ 4 * 2^k` and
    -- `≥ 6 * 2^k` outputs placed!
    have hclose_E0 : ∀ {a b : ℕ}, b ≤ tr.T →
        rawWeight tr e Finset.univ a ≤ 4 * 2 ^ k →
        6 * 2 ^ k ≤ (placedRaw tr e (Finset.univ.map (ptcOut (k + 1))) a b).card →
        8 * 2 ^ (k + 1) ≤ (placedRaw tr e (Finset.univ.map (ptcIn (k + 1))) a b).card := by
      intro a b hb hwa hpl
      have hwtO : rawWeight tr e (Finset.univ.map (ptcOut (k + 1))) a ≤ 4 * 2 ^ k :=
        (rawWeight_mono tr e (Finset.subset_univ _) a).trans hwa
      have hwtI : rawWeight tr e (Finset.univ.map (ptcIn (k + 1))) a ≤ 4 * 2 ^ k :=
        (rawWeight_mono tr e (Finset.subset_univ _) a).trans hwa
      have hhit := binarized_hitting_lemma tr e a b hb (ptcIn (k + 1)) (ptcOut (k + 1))
        (thrA := 2 ^ (k + 1)) (thrB := 2 ^ (k + 1))
        (fun X Y hX hY => exists_edge_E0 k hX hY) (by omega)
      rw [Fintype.card_fin] at hhit
      omega
    -- Helper 2: backward extension + `E_1` closes any `[u₁, v₁] ⊆ [t_a, v₀]` maintaining
    -- `rawWeight ≥ 2 * 2^k` on `(u₁, v₁]` and placing `≥ 8 * 2^k` inputs of `copy1`!
    have hclose_copy1 : ∀ {t_a u₁ v₁ : ℕ}, u₀ ≤ t_a → t_a ≤ u₁ → u₁ < v₁ → v₁ ≤ v₀ →
        rawWeight tr e Finset.univ t_a < 2 * 2 ^ k →
        (∀ t, u₁ < t → t ≤ v₁ → 2 * 2 ^ k ≤ rawWeight tr e Finset.univ t) →
        8 * 2 ^ k ≤ (placedRaw tr e.toCopy1 (Finset.univ.map (ptcIn k)) u₁ v₁).card →
        ∃ u v, u₀ ≤ u ∧ u < v ∧ v ≤ v₀ ∧
          (∀ t, u < t → t ≤ v → 2 ^ (k + 1) ≤ rawWeight tr e Finset.univ t) ∧
          8 * 2 ^ (k + 1) ≤ (placedRaw tr e (Finset.univ.map (ptcIn (k + 1))) u v).card := by
      intro t_a u₁ v₁ hta1 hta2 hu1v1 hv1 hta_lt hkeep hI1
      obtain ⟨u', hu'1, hu'2, hu'_lt, hu'_max⟩ := exists_max_in_Icc (a := t_a) (b := u₁)
        (Q := fun t => rawWeight tr e Finset.univ t < 2 * 2 ^ k)
        ⟨t_a, le_rfl, hta2, hta_lt⟩
      refine ⟨u', v₁, by omega, by omega, hv1, fun t ht1 ht2 => ?_, ?_⟩
      · rw [hpow]
        by_cases htu1 : t ≤ u₁
        · have := hu'_max t ht1 htu1; omega
        · exact hkeep t (by omega) ht2
      · let embI1 : Fin (16 * 2 ^ k) ↪ PtcRawVertex (k + 1) :=
          ⟨fun i => .copy1 (ptcIn k i), fun a b h => (ptcIn k).inj' (PtcRawVertex.copy1.inj h)⟩
        have hI1_eq := card_placedRaw_copy1_map tr e (ptcIn k) u' v₁
        have hI1_ge : 8 * 2 ^ k ≤ (placedRaw tr e (Finset.univ.map embI1) u' v₁).card := by
          rw [show embI1 = _ from rfl, hI1_eq]
          exact hI1.trans (Finset.card_le_card (placedRaw_mono tr e.toCopy1 _ hu'2 le_rfl))
        have hwt_I1 : rawWeight tr e (Finset.univ.map embI1) u' < 2 * 2 ^ k :=
          (rawWeight_mono tr e (Finset.subset_univ _) u').trans_lt hu'_lt
        have hwt_topI : rawWeight tr e (Finset.univ.map (ptcIn (k + 1))) u' < 2 * 2 ^ k :=
          (rawWeight_mono tr e (Finset.subset_univ _) u').trans_lt hu'_lt
        have hhit := binarized_hitting_lemma tr e u' v₁ (by omega) (ptcIn (k + 1)) embI1
          (thrA := 2 ^ (k + 1)) (thrB := 2 ^ k)
          (fun X Y hX hY => exists_edge_E1 k hX hY) (by omega)
        rw [Fintype.card_fin] at hhit
        omega
    -- Helper 3: closing any `[u₂, v₂] ⊆ [t_a, v₀]` maintaining `rawWeight ≥ 2 * 2^k` on `(u₂, v₂]`
    -- and placing `≥ 3 * 2^k` inputs of `copy2` via backward extension + `E_mid` + `IH(copy1)`!
    have hclose_copy2 : ∀ {t_a u₂ v₂ : ℕ}, u₀ ≤ t_a → t_a ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ v₀ →
        rawWeight tr e Finset.univ t_a < 2 * 2 ^ k →
        (∀ t, u₂ < t → t ≤ v₂ → 2 * 2 ^ k ≤ rawWeight tr e Finset.univ t) →
        3 * 2 ^ k ≤ (placedRaw tr e.toCopy2 (Finset.univ.map (ptcIn k)) u₂ v₂).card →
        ∃ u v, u₀ ≤ u ∧ u < v ∧ v ≤ v₀ ∧
          (∀ t, u < t → t ≤ v → 2 ^ (k + 1) ≤ rawWeight tr e Finset.univ t) ∧
          8 * 2 ^ (k + 1) ≤ (placedRaw tr e (Finset.univ.map (ptcIn (k + 1))) u v).card := by
      intro t_a u₂ v₂ hta1 hta2 hu2v2 hv2 hta_lt hkeep hI2
      obtain ⟨u', hu'1, hu'2, hu'_lt, hu'_max⟩ := exists_max_in_Icc (a := t_a) (b := u₂)
        (Q := fun t => rawWeight tr e Finset.univ t < 2 * 2 ^ k)
        ⟨t_a, le_rfl, hta2, hta_lt⟩
      have hkeep' : ∀ t, u' < t → t ≤ v₂ → 2 * 2 ^ k ≤ rawWeight tr e Finset.univ t := by
        intro t ht1 ht2
        by_cases htu2 : t ≤ u₂
        · have := hu'_max t ht1 htu2; omega
        · exact hkeep t (by omega) ht2
      let embO1 : Fin (16 * 2 ^ k) ↪ PtcRawVertex (k + 1) :=
        ⟨fun i => .copy1 (ptcOut k i), fun a b h => (ptcOut k).inj' (PtcRawVertex.copy1.inj h)⟩
      let embI2 : Fin (16 * 2 ^ k) ↪ PtcRawVertex (k + 1) :=
        ⟨fun i => .copy2 (ptcIn k i), fun a b h => (ptcIn k).inj' (PtcRawVertex.copy2.inj h)⟩
      have hI2_eq := card_placedRaw_copy2_map tr e (ptcIn k) u' v₂
      have hI2_ge : 3 * 2 ^ k ≤ (placedRaw tr e (Finset.univ.map embI2) u' v₂).card := by
        rw [show embI2 = _ from rfl, hI2_eq]
        exact hI2.trans (Finset.card_le_card (placedRaw_mono tr e.toCopy2 _ hu'2 le_rfl))
      have hwt_I2 : rawWeight tr e (Finset.univ.map embI2) u' < 2 * 2 ^ k :=
        (rawWeight_mono tr e (Finset.subset_univ _) u').trans_lt hu'_lt
      have hwt_O1 : rawWeight tr e (Finset.univ.map embO1) u' < 2 * 2 ^ k :=
        (rawWeight_mono tr e (Finset.subset_univ _) u').trans_lt hu'_lt
      have hhit_mid := binarized_hitting_lemma tr e u' v₂ (by omega) embO1 embI2
        (thrA := 2 ^ k) (thrB := 2 ^ k)
        (fun X Y hX hY => exists_edge_Emid k hX hY) (by omega)
      rw [Fintype.card_fin] at hhit_mid
      have hO1_eq : (placedRaw tr e (Finset.univ.map embO1) u' v₂).card =
          (placedRaw tr e.toCopy1 (Finset.univ.map (ptcOut k)) u' v₂).card :=
        card_placedRaw_copy1_map tr e (ptcOut k) u' v₂
      have hO1_ge : 8 * 2 ^ k ≤ (placedRaw tr e.toCopy1 (Finset.univ.map (ptcOut k)) u' v₂).card :=
        by omega
      obtain ⟨u₁, v₁, hu1a, hu1v1, hv1b, _, hI1⟩ := ih tr e.toCopy1 (by omega) (by omega)
        (Nat.le_of_lt ((rawWeight_copy1_le tr e u').trans_lt hu'_lt)) hO1_ge
      have hI1' : 8 * 2 ^ k ≤ (placedRaw tr e.toCopy1 (Finset.univ.map (ptcIn k)) u' v₂).card :=
        hI1.trans (Finset.card_le_card (placedRaw_mono tr e.toCopy1 _ hu1a hv1b))
      exact hclose_copy1 (by omega) le_rfl (by omega) hv2 hu'_lt hkeep' hI1'
    -- Main Case Split: does `rawWeight` drop below `2 * 2^k` during `(u₀, v₀]`?
    by_cases hdrop : ∃ t, u₀ < t ∧ t ≤ v₀ ∧ rawWeight tr e Finset.univ t < 2 * 2 ^ k
    · -- Case 2: pick earliest drop `t_a ∈ (u₀, v₀]`!
      obtain ⟨t_a, hta1, hta2, hta_lt, hta_min⟩ := exists_min_in_Ioc hdrop
      have hta_sub : t_a - 1 < tr.T := by omega
      have hsplit := card_placedRaw_split tr e (Finset.univ.map (ptcOut (k + 1))) (u := u₀)
        (w := t_a - 1) (v := v₀) hta_sub
      rw [Nat.sub_add_cancel (by omega : 1 ≤ t_a)] at hsplit
      by_cases hprefix : 6 * 2 ^ k ≤
          (placedRaw tr e (Finset.univ.map (ptcOut (k + 1))) u₀ (t_a - 1)).card
      · -- Subcase 2.1: prefix `[u₀, t_a - 1]` places `≥ 6 * 2^k` outputs!
        have hu_lt : u₀ < t_a - 1 := by
          by_contra hle
          have heq : u₀ = t_a - 1 := by omega
          rw [heq] at hprefix
          have hemp : placedRaw tr e (Finset.univ.map (ptcOut (k + 1))) (t_a - 1) (t_a - 1) =
              ∅ := by
            simp only [placedRaw, Finset.filter_eq_empty_iff, mem_placed_iff]
            intro _ _ ⟨t, h1, h2, _, _⟩; omega
          rw [hemp, Finset.card_empty] at hprefix
          have : 0 < 2 ^ k := by positivity
          omega
        refine ⟨u₀, t_a - 1, le_rfl, hu_lt, by omega, fun t ht1 ht2 => ?_,
          hclose_E0 (by omega) (by rw [hpow] at hinit; omega) hprefix⟩
        rw [hpow]
        have := hta_min t ht1 (by omega); omega
      · -- Subcase 2.2: suffix `[t_a, v₀]` places `≥ 10 * 2^k - 1` outputs!
        push Not at hprefix
        have hsuf : 10 * 2 ^ k - 1 ≤
            (placedRaw tr e (Finset.univ.map (ptcOut (k + 1))) t_a v₀).card := by omega
        let embO2 : Fin (16 * 2 ^ k) ↪ PtcRawVertex (k + 1) :=
          ⟨fun i => .copy2 (ptcOut k i), fun a b h => (ptcOut k).inj' (PtcRawVertex.copy2.inj h)⟩
        have hwt_O : rawWeight tr e (Finset.univ.map (ptcOut (k + 1))) t_a < 2 * 2 ^ k :=
          (rawWeight_mono tr e (Finset.subset_univ _) t_a).trans_lt hta_lt
        have hwt_O2 : rawWeight tr e (Finset.univ.map embO2) t_a < 2 * 2 ^ k :=
          (rawWeight_mono tr e (Finset.subset_univ _) t_a).trans_lt hta_lt
        have hhit_E2 := binarized_hitting_lemma tr e t_a v₀ hv₀ embO2 (ptcOut (k + 1))
          (thrA := 2 ^ k) (thrB := 2 ^ (k + 1))
          (fun X Y hX hY => exists_edge_E2 k hX hY) (by omega)
        rw [Fintype.card_fin] at hhit_E2
        have hO2_eq : (placedRaw tr e (Finset.univ.map embO2) t_a v₀).card =
            (placedRaw tr e.toCopy2 (Finset.univ.map (ptcOut k)) t_a v₀).card :=
          card_placedRaw_copy2_map tr e (ptcOut k) t_a v₀
        -- Apply `IH(k)` to `copy2` on `[t_a, v₀]`!
        obtain ⟨u₂, v₂, hu2a, hu2v2, hv2b, hkeep2, hI2⟩ := ih tr e.toCopy2 hta2 hv₀
          (Nat.le_of_lt ((rawWeight_copy2_le tr e t_a).trans_lt hta_lt)) (by omega)
        -- Split on whether total `rawWeight` drops below `2 * 2^k` during `(u₂, v₂]`!
        by_cases hdrop2 : ∃ t, u₂ < t ∧ t ≤ v₂ ∧ rawWeight tr e Finset.univ t < 2 * 2 ^ k
        · -- Case 2.2.B: pick earliest drop `t_b ∈ (u₂, v₂]`!
          obtain ⟨t_b, htb1, htb2, htb_lt, htb_min⟩ := exists_min_in_Ioc hdrop2
          have htb_sub : t_b - 1 < tr.T := by omega
          have hsplit2 := card_placedRaw_split tr e.toCopy2 (Finset.univ.map (ptcIn k))
            (u := u₂) (w := t_b - 1) (v := v₂) htb_sub
          rw [Nat.sub_add_cancel (by omega : 1 ≤ t_b)] at hsplit2
          by_cases hpre2 : 3 * 2 ^ k ≤
              (placedRaw tr e.toCopy2 (Finset.univ.map (ptcIn k)) u₂ (t_b - 1)).card
          · -- Subcase 2.2.B.1: prefix `[u₂, t_b - 1]` places `≥ 3 * 2^k` inputs of `copy2`!
            exact hclose_copy2 (Nat.le_of_lt hta1) hu2a (by omega) (by omega) hta_lt
              (fun t ht1 ht2 => by have := htb_min t ht1 (by omega); omega) hpre2
          · -- Subcase 2.2.B.2: suffix `[t_b, v₂]` places `≥ 5 * 2^k - 1` inputs of `copy2`!
            push Not at hpre2
            have hsuf2 : 5 * 2 ^ k - 1 ≤
                (placedRaw tr e.toCopy2 (Finset.univ.map (ptcIn k)) t_b v₂).card := by omega
            let embO1 : Fin (16 * 2 ^ k) ↪ PtcRawVertex (k + 1) :=
              ⟨fun i => .copy1 (ptcOut k i),
                fun a b h => (ptcOut k).inj' (PtcRawVertex.copy1.inj h)⟩
            let embI2 : Fin (16 * 2 ^ k) ↪ PtcRawVertex (k + 1) :=
              ⟨fun i => .copy2 (ptcIn k i), fun a b h => (ptcIn k).inj' (PtcRawVertex.copy2.inj h)⟩
            have hI2_eq : (placedRaw tr e (Finset.univ.map embI2) t_b v₂).card =
                (placedRaw tr e.toCopy2 (Finset.univ.map (ptcIn k)) t_b v₂).card :=
              card_placedRaw_copy2_map tr e (ptcIn k) t_b v₂
            have hwt_I2 : rawWeight tr e (Finset.univ.map embI2) t_b < 2 * 2 ^ k :=
              (rawWeight_mono tr e (Finset.subset_univ _) t_b).trans_lt htb_lt
            have hwt_O1 : rawWeight tr e (Finset.univ.map embO1) t_b < 2 * 2 ^ k :=
              (rawWeight_mono tr e (Finset.subset_univ _) t_b).trans_lt htb_lt
            have hhit_mid := binarized_hitting_lemma tr e t_b v₂ (by omega) embO1 embI2
              (thrA := 2 ^ k) (thrB := 2 ^ k)
              (fun X Y hX hY => exists_edge_Emid k hX hY) (by omega)
            rw [Fintype.card_fin] at hhit_mid
            have hO1_eq : (placedRaw tr e (Finset.univ.map embO1) t_b v₂).card =
                (placedRaw tr e.toCopy1 (Finset.univ.map (ptcOut k)) t_b v₂).card :=
              card_placedRaw_copy1_map tr e (ptcOut k) t_b v₂
            -- Apply `IH(k)` to `copy1` on `[t_b, v₂]`!
            obtain ⟨u₁, v₁, hu1a, hu1v1, hv1b, hkeep1, hI1⟩ := ih tr e.toCopy1 htb2 (by omega)
              (Nat.le_of_lt ((rawWeight_copy1_le tr e t_b).trans_lt htb_lt)) (by omega)
            -- On `(u₁, v₁] ⊆ (u₂, v₂]`, BOTH `copy1` and `copy2` hold `≥ 2^k` pebbles!
            have hkeep12 : ∀ t, u₁ < t → t ≤ v₁ → 2 * 2 ^ k ≤ rawWeight tr e Finset.univ t := by
              intro t ht1 ht2
              have h1 := hkeep1 t ht1 ht2
              have h2 := hkeep2 t (by omega) (by omega)
              have hsum := rawWeight_copy1_add_copy2_le tr e t
              omega
            exact hclose_copy1 (Nat.le_of_lt hta1) (by omega) hu1v1 (by omega) hta_lt hkeep12 hI1
        · -- Case 2.2.A: total `rawWeight ≥ 2 * 2^k` throughout `(u₂, v₂]`!
          push Not at hdrop2
          exact hclose_copy2 (Nat.le_of_lt hta1) hu2a (Nat.le_of_lt hu2v2) hv2b hta_lt hdrop2
            (by omega)
    · -- Case 1: total `rawWeight ≥ 2 * 2^k` throughout `(u₀, v₀]`!
      push Not at hdrop
      have hu_lt : u₀ < v₀ := by
        by_contra hle
        have heq : u₀ = v₀ := by omega
        rw [heq] at hout
        have hemp : placedRaw tr e (Finset.univ.map (ptcOut (k + 1))) v₀ v₀ = ∅ := by
          simp only [placedRaw, Finset.filter_eq_empty_iff, mem_placed_iff]
          intro _ _ ⟨t, h1, h2, _, _⟩; omega
        rw [hemp, Finset.card_empty] at hout
        have : 0 < 2 ^ (k + 1) := by positivity
        omega
      refine ⟨u₀, v₀, le_rfl, hu_lt, le_rfl, fun t ht1 ht2 => by rw [hpow]; exact hdrop t ht1 ht2,
        hclose_E0 hv₀ (by rw [hpow] at hinit; omega) (by omega)⟩

/-- Canonical embedding of `PtcRawVertex k × Fin ptcMaxDeg` into `ptcDigraph k`. -/
private def ptcCanonicalEmb (k : ℕ) : BinarizedEmb k (ptcDigraph k) where
  toEmb := ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩
  adj_chain _ _ _ hij := Or.inl ⟨rfl, hij⟩
  adj_raw _ _ _ h := Or.inr ⟨rfl, h⟩

/-- **Asymptotically optimal black-pebbling lower bound**:
`2 ^ k ≤ Black(ptcDigraph k, ptcSink k)`. -/
theorem blackPebblingPrice_ptcDigraph_ge (k : ℕ) :
    2 ^ k ≤ blackPebblingPrice (ptcDigraph k) (ptcSink k) := by
  have hpeb : BlackPebblable (ptcDigraph k) (Fintype.card (PtcVertex k)) (ptcSink k) :=
    blackPebblable_fintypeCard (wellFounded_ptcDigraph k) (ptcSink k)
  obtain ⟨ms, S, hm, hsink⟩ := blackPebblable_blackPebblingPrice hpeb
  obtain ⟨tr, h0, hT⟩ := exists_blackTrace_of_mTr hm (by simp)
  have hsinkT : ptcSink k ∈ tr.P tr.T := hT.symm ▸ hsink
  -- Every vertex `Sum.inr s` on the sink chain is placed during `(0, tr.T]`!
  have hchain_placed : ∀ d : ℕ, ∀ s : Fin (16 * 2 ^ k),
      16 * 2 ^ k - 1 - s.val = d → (Sum.inr s : PtcVertex k) ∈ placed tr 0 tr.T := by
    intro d
    induction d with
    | zero =>
      intro s hs
      have hseq : Sum.inr s = ptcSink k := by
        dsimp [ptcSink]; congr 1; ext; dsimp only; have := s.isLt; omega
      rw [hseq]
      exact mem_placed_of_notMem_of_mem tr (Nat.zero_le _) le_rfl (by simp [h0]) hsinkT
    | succ d ih =>
      intro s hs
      have hlt : s.val + 1 < 16 * 2 ^ k := by omega
      let s' : Fin (16 * 2 ^ k) := ⟨s.val + 1, hlt⟩
      have hs' : 16 * 2 ^ k - 1 - s'.val = d := by dsimp [s']; omega
      exact mem_placed_of_adj tr le_rfl (a := Sum.inr s) (b := Sum.inr s') rfl
        (ih s' hs') (by simp [h0])
  -- Hence ALL `16 * 2 ^ k` outputs `(ptcOut k s, ptcLast)` are placed during `(0, tr.T]`!
  have hall_out : Finset.univ.map (ptcOut k) ⊆
      placedRaw tr (ptcCanonicalEmb k) (Finset.univ.map (ptcOut k)) 0 tr.T := by
    intro z hz
    rcases Finset.mem_map.1 hz with ⟨s, _, rfl⟩
    refine Finset.mem_filter.2 ⟨hz, ?_⟩
    have hsP := hchain_placed (16 * 2 ^ k - 1 - s.val) s rfl
    exact mem_placed_of_adj tr le_rfl (a := Sum.inl (ptcOut k s, ptcLast)) (b := Sum.inr s)
      ⟨rfl, rfl⟩ hsP (by simp [h0])
  have hout_card : 8 * 2 ^ k ≤
      (placedRaw tr (ptcCanonicalEmb k) (Finset.univ.map (ptcOut k)) 0 tr.T).card := by
    have hc := Finset.card_le_card hall_out
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hinit : rawWeight tr (ptcCanonicalEmb k) Finset.univ 0 ≤ 2 * 2 ^ k := by
    simp [rawWeight, h0]
  obtain ⟨u, v, _, huv, hvT, hkeep, _⟩ :=
    ptc_induction k tr (ptcCanonicalEmb k) (Nat.zero_le _) le_rfl hinit hout_card
  have hwt := hkeep v huv le_rfl
  exact hwt.trans
    ((rawWeight_le_card tr (ptcCanonicalEmb k) Finset.univ v).trans (tr.card_le v hvT))

end PebblingLowerBound

end Cslib.Pebbling
