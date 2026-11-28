module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noisy Binary Search

This module formalizes the binary-tree random-walk algorithm for searching an ordered finite domain
with independent noisy comparison queries.

## Main definitions

- `CslibFrontier.Computability.QueryComplexity.FRPUState`: state of the tree walk on the depth-`k`
  binary search tree augmented with unary leaf chains.
- `CslibFrontier.Computability.QueryComplexity.FRPUState.step`: one step of the noisy binary search
  walk given three comparison answers (`key > lo`, `key > hi`, `key > mid`).
- `CslibFrontier.Computability.QueryComplexity.NoisyCompAlgo`: adaptive query algorithm in the
  independent noisy comparison model.

## Main results

- `CslibFrontier.Computability.QueryComplexity.frpu_sequential_error_le`: sequential-domination
  failure bound — if each step errs with conditional probability `≤ 1 / 6`, then after
  `T = 3 * k + 12 * s + 30` steps the walk identifies the exact key with probability at least
  `1 - (1 / 12) * (1 / 2) ^ s`.
- `CslibFrontier.Computability.QueryComplexity.exists_noisy_binary_search`: for every `n ≥ 1`,
  there is an adaptive noisy comparison algorithm making at most `225 * Nat.clog 2 n + 2250`
  queries that identifies any unknown key in `Fin n` with probability at least `11 / 12` against
  any independent `(3 / 4)`-accurate comparison oracle.
-/

public section

namespace CslibFrontier.Computability.QueryComplexity

open Cslib Finset
open scoped BigOperators

/-! ### Tree Walk State and Potential Function -/

/-- A node in the depth-`k` complete binary search tree augmented with unary chains below each
leaf: `depth ≤ k`, `idx < 2 ^ depth`, and `chain > 0` only at leaves (`depth = k`).
The dyadic interval of `(depth, idx)` is `(idx * 2^(k - depth), (idx + 1) * 2^(k - depth)]`. -/
@[ext] structure FRPUState (k : ℕ) where
  /-- Current depth in the binary tree (`0 ≤ depth ≤ k`). -/
  depth : ℕ
  /-- Horizontal index at `depth` (`idx < 2 ^ depth`). -/
  idx : ℕ
  /-- Depth along the leaf chain (`0` whenever `depth < k`). -/
  chain : ℕ
  /-- Proof that `depth ≤ k`. -/
  hdepth : depth ≤ k
  /-- Proof that `idx < 2 ^ depth`. -/
  hidx : idx < 2 ^ depth
  /-- Proof that `chain = 0` at internal nodes. -/
  hchain : depth < k → chain = 0

namespace FRPUState

/-- Root state of the depth-`k` tree walk. -/
@[expose] def root (k : ℕ) : FRPUState k where
  depth := 0
  idx := 0
  chain := 0
  hdepth := Nat.zero_le k
  hidx := by simp
  hchain := fun _ => rfl

/-- Left endpoint `lo = idx * 2 ^ (k - depth)` of the dyadic interval `(lo, hi]`. -/
@[expose] def lo {k : ℕ} (st : FRPUState k) : ℕ :=
  st.idx * 2 ^ (k - st.depth)

/-- Right endpoint `hi = (idx + 1) * 2 ^ (k - depth)` of the dyadic interval `(lo, hi]`. -/
@[expose] def hi {k : ℕ} (st : FRPUState k) : ℕ :=
  (st.idx + 1) * 2 ^ (k - st.depth)

/-- Midpoint `mid = (2 * idx + 1) * 2 ^ (k - depth - 1)` when `depth < k`. -/
@[expose] def mid {k : ℕ} (st : FRPUState k) : ℕ :=
  (2 * st.idx + 1) * 2 ^ (k - st.depth - 1)

/-- One step of the FRPU tree walk given answers `ansLo` ("key > lo"), `ansHi` ("key > hi"),
and `ansMid` ("key > mid"). -/
@[expose] def step {k : ℕ} (st : FRPUState k) (ansLo ansHi ansMid : Bool) : FRPUState k :=
  if ansLo && !ansHi then
    if hlt : st.depth < k then
      if ansMid then
        ⟨st.depth + 1, 2 * st.idx + 1, 0, by omega,
          by rw [pow_succ']; have := st.hidx; omega, fun _ => rfl⟩
      else
        ⟨st.depth + 1, 2 * st.idx, 0, by omega,
          by rw [pow_succ']; have := st.hidx; omega, fun _ => rfl⟩
    else
      ⟨st.depth, st.idx, st.chain + 1, st.hdepth, st.hidx, fun h => absurd h hlt⟩
  else
    if hch : 0 < st.chain then
      ⟨st.depth, st.idx, st.chain - 1, st.hdepth, st.hidx,
        fun h => by have := st.hchain h; omega⟩
    else if hd : 0 < st.depth then
      ⟨st.depth - 1, st.idx / 2, 0, by have := st.hdepth; omega, by
        have h2 : 2 ^ st.depth = 2 * 2 ^ (st.depth - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hd]
        have := st.hidx
        rw [h2] at this
        omega, fun _ => rfl⟩
    else
      st

/-- Exact truth value of "key > a" for `target : Fin (2 ^ k)` (where key is `target.1 + 1`):
`a ≤ target.1`. -/
@[expose] def trueAns (target a : ℕ) : Bool :=
  decide (a ≤ target)

/-- Ancestor predicate: `st` is an ancestor of `target` iff
`target / 2 ^ (k - st.depth) = st.idx`. -/
private def isAnc {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) : Prop :=
  target.1 / 2 ^ (k - st.depth) = st.idx

private lemma isAnc_iff_bounds {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) :
    isAnc target st ↔ st.lo ≤ target.1 ∧ target.1 < st.hi := by
  simp only [isAnc, lo, hi]
  have hpos : 0 < 2 ^ (k - st.depth) := Nat.two_pow_pos _
  constructor
  · intro h
    have hdiv := Nat.div_add_mod target.1 (2 ^ (k - st.depth))
    have hmod := Nat.mod_lt target.1 hpos
    rw [h, mul_comm] at hdiv
    constructor
    · omega
    · rw [add_mul, one_mul]; omega
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)

private lemma div_pow_mono_eq {k d₁ d₂ a b : ℕ} (h12 : d₁ ≤ d₂) (hd2 : d₂ ≤ k)
    (heq : a / 2 ^ (k - d₂) = b / 2 ^ (k - d₂)) :
    a / 2 ^ (k - d₁) = b / 2 ^ (k - d₁) := by
  have hsplit : 2 ^ (k - d₁) = 2 ^ (k - d₂) * 2 ^ (d₂ - d₁) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, heq]

/-- Lowest common ancestor depth `d ≤ st.depth` where `target` and `st` share the same ancestor. -/
private def lcaDepth {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) : ℕ :=
  ((range (st.depth + 1)).filter fun d =>
    target.1 / 2 ^ (k - d) = st.idx / 2 ^ (st.depth - d)).max' (by
      refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
      simp [Nat.div_eq_of_lt target.2, Nat.div_eq_of_lt st.hidx])

private lemma lcaDepth_mem {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) :
    lcaDepth target st ≤ st.depth ∧
      target.1 / 2 ^ (k - lcaDepth target st) = st.idx / 2 ^ (st.depth - lcaDepth target st) := by
  have hmem := Finset.max'_mem
    ((range (st.depth + 1)).filter fun d =>
      target.1 / 2 ^ (k - d) = st.idx / 2 ^ (st.depth - d))
    (by
      refine ⟨0, mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _), ?_⟩⟩
      simp [Nat.div_eq_of_lt target.2, Nat.div_eq_of_lt st.hidx])
  change lcaDepth target st ∈ _ at hmem
  simp only [mem_filter, mem_range] at hmem
  exact ⟨Nat.lt_succ_iff.mp hmem.1, hmem.2⟩

private lemma le_lcaDepth {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) {d : ℕ}
    (hd : d ≤ st.depth) (heq : target.1 / 2 ^ (k - d) = st.idx / 2 ^ (st.depth - d)) :
    d ≤ lcaDepth target st :=
  Finset.le_max' _ d (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hd), heq⟩)

private lemma lcaDepth_eq_depth_iff {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) :
    lcaDepth target st = st.depth ↔ isAnc target st := by
  constructor
  · intro h
    have hm := (lcaDepth_mem target st).2
    rw [h, Nat.sub_self, pow_zero, Nat.div_one] at hm
    exact hm
  · intro h
    refine le_antisymm (lcaDepth_mem target st).1 ?_
    exact le_lcaDepth target st le_rfl (by simpa [Nat.sub_self, isAnc] using h)

/-- Signed tree-chain potential `Φ(target, st)`:
- At the target leaf (`depth = k ∧ idx = target.1`): `-(chain : ℤ)`.
- Elsewhere: `(k + depth - 2 * lcaDepth + chain : ℤ) ≥ 1`.
In particular, `Φ < 0` implies `depth = k ∧ idx = target.1`. -/
def potential {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) : ℤ :=
  if st.depth = k ∧ st.idx = target.1 then -(st.chain : ℤ)
  else (k : ℤ) + st.depth - 2 * lcaDepth target st + st.chain

/-- At the root, the potential equals `k`. -/
theorem potential_root {k : ℕ} (target : Fin (2 ^ k)) :
    potential target (root k) = (k : ℤ) := by
  have hlca : lcaDepth target (root k) = 0 :=
    Nat.le_zero.mp (lcaDepth_mem target (root k)).1
  simp only [potential]
  split_ifs with h
  · obtain ⟨hk, _⟩ := h
    change 0 = k at hk
    subst hk; simp [root]
  · rw [hlca]; simp [root]

/-- Negative potential guarantees `st.depth = k` and `st.idx = target.1`. -/
theorem eq_target_of_potential_neg {k : ℕ} {target : Fin (2 ^ k)} {st : FRPUState k}
    (hneg : potential target st < 0) :
    st.depth = k ∧ st.idx = target.1 := by
  by_contra hne
  simp only [potential, hne, ↓reduceIte] at hneg
  have hlca1 := (lcaDepth_mem target st).1
  have hdle := st.hdepth
  omega

/-- Helper: moving from an internal node `st` (`depth < k`) to child `(depth + 1, 2 * idx + b)`
preserves `lcaDepth` if `¬isAnc target st`, and sets `lcaDepth` to `depth + 1` (if child is anc)
or `depth` (otherwise) when `isAnc target st`. -/
private lemma lcaDepth_child {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) (hlt : st.depth < k)
    (b : ℕ) (hb : b < 2) :
    let ch : FRPUState k :=
      ⟨st.depth + 1, 2 * st.idx + b, 0, by omega,
        by rw [pow_succ']; have := st.hidx; omega, fun _ => rfl⟩
    lcaDepth target ch =
      if target.1 / 2 ^ (k - (st.depth + 1)) = 2 * st.idx + b then st.depth + 1
      else lcaDepth target st := by
  intro ch
  have hdiv_ch (d : ℕ) (hd : d ≤ st.depth) :
      ch.idx / 2 ^ (ch.depth - d) = st.idx / 2 ^ (st.depth - d) := by
    simp only [ch]
    have hpow : 2 ^ (st.depth + 1 - d) = 2 * 2 ^ (st.depth - d) := by
      rw [show st.depth + 1 - d = (st.depth - d) + 1 by omega, pow_succ']
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have : (2 * st.idx + b) / 2 = st.idx := by omega
    rw [this]
  split_ifs with hanc
  · refine le_antisymm (lcaDepth_mem target ch).1 ?_
    exact le_lcaDepth target ch le_rfl (by simpa [ch] using hanc)
  · refine le_antisymm ?_ ?_
    · have hm := lcaDepth_mem target ch
      have hne : lcaDepth target ch ≠ st.depth + 1 := by
        intro heq
        have h2 := hm.2
        rw [heq] at h2
        simp only [ch, Nat.sub_self, pow_zero, Nat.div_one] at h2
        exact hanc h2
      have hle : lcaDepth target ch ≤ st.depth := by
        have h1 : lcaDepth target ch ≤ st.depth + 1 := hm.1
        omega
      refine le_lcaDepth target st hle ?_
      have h2 := hm.2
      rwa [hdiv_ch _ hle] at h2
    · have hm := lcaDepth_mem target st
      refine le_lcaDepth target ch (by simp only [ch]; omega) ?_
      rw [hdiv_ch _ hm.1]
      exact hm.2

/-- Helper: moving from `st` (`0 < depth, chain = 0`) to parent `(depth - 1, idx / 2, 0)` has
`lcaDepth target par = min (lcaDepth target st) (st.depth - 1)`. -/
private lemma lcaDepth_parent {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k)
    (hd : 0 < st.depth) :
    let par : FRPUState k :=
      ⟨st.depth - 1, st.idx / 2, 0, by have := st.hdepth; omega, by
        have h2 : 2 ^ st.depth = 2 * 2 ^ (st.depth - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hd]
        have := st.hidx; rw [h2] at this; omega, fun _ => rfl⟩
    lcaDepth target par = min (lcaDepth target st) (st.depth - 1) := by
  intro par
  have hdiv_par (d : ℕ) (hdle : d ≤ st.depth - 1) :
      par.idx / 2 ^ (par.depth - d) = st.idx / 2 ^ (st.depth - d) := by
    simp only [par]
    have hpow : 2 ^ (st.depth - d) = 2 * 2 ^ (st.depth - 1 - d) := by
      rw [show st.depth - d = (st.depth - 1 - d) + 1 by omega, pow_succ']
    rw [hpow, ← Nat.div_div_eq_div_mul]
  refine le_antisymm ?_ ?_
  · have hm := lcaDepth_mem target par
    have hle : lcaDepth target par ≤ st.depth - 1 := hm.1
    refine le_min (le_lcaDepth target st (by omega) ?_) hle
    have h2 := hm.2
    rwa [hdiv_par _ hle] at h2
  · have hm := lcaDepth_mem target st
    by_cases hlt : lcaDepth target st ≤ st.depth - 1
    · rw [min_eq_left hlt]
      refine le_lcaDepth target par hlt ?_
      rw [hdiv_par _ hlt]
      exact hm.2
    · have heq : lcaDepth target st = st.depth := by omega
      rw [min_eq_right (by omega)]
      refine le_lcaDepth target par le_rfl ?_
      rw [hdiv_par _ le_rfl]
      have hanc : target.1 / 2 ^ (k - st.depth) = st.idx := (lcaDepth_eq_depth_iff target st).mp heq
      have hpow : 2 ^ (k - (st.depth - 1)) = 2 ^ (k - st.depth) * 2 := by
        rw [show k - (st.depth - 1) = (k - st.depth) + 1 by have := st.hdepth; omega, pow_succ]
      have hpow2 : 2 ^ (st.depth - (st.depth - 1)) = 2 := by
        rw [show st.depth - (st.depth - 1) = 1 by omega, pow_one]
      rw [hpow, hpow2, ← Nat.div_div_eq_div_mul, hanc]

/-- On an exact (good) step, the potential strictly decreases by `1`. -/
theorem potential_step_good {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k) :
    potential target (st.step (trueAns target.1 st.lo) (trueAns target.1 st.hi)
      (trueAns target.1 st.mid)) = potential target st - 1 := by
  have hverify : (trueAns target.1 st.lo && !trueAns target.1 st.hi) = true ↔ isAnc target st := by
    simp only [trueAns, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_le, isAnc_iff_bounds]
  by_cases hanc : isAnc target st
  · have hv : (trueAns target.1 st.lo && !trueAns target.1 st.hi) = true := hverify.mpr hanc
    have hlca : lcaDepth target st = st.depth := (lcaDepth_eq_depth_iff target st).mpr hanc
    simp only [step, hv, ↓reduceIte]
    by_cases hlt : st.depth < k
    · simp only [hlt, ↓reduceDIte]
      have hch0 : st.chain = 0 := st.hchain hlt
      have hnotleaf : ¬(st.depth = k ∧ st.idx = target.1) := fun h => by omega
      have hdiv_step :
          target.1 / 2 ^ (k - (st.depth + 1)) =
            2 * st.idx + if st.mid ≤ target.1 then 1 else 0 := by
        have hpos : 0 < 2 ^ (k - (st.depth + 1)) := Nat.two_pow_pos _
        have hpow : 2 ^ (k - st.depth) = 2 * 2 ^ (k - (st.depth + 1)) := by
          rw [show k - st.depth = (k - (st.depth + 1)) + 1 by omega, pow_succ']
        have hb := (isAnc_iff_bounds target st).mp hanc
        simp only [lo, hi, hpow] at hb
        have hmid_val : st.mid = (2 * st.idx + 1) * 2 ^ (k - (st.depth + 1)) := rfl
        by_cases hge : st.mid ≤ target.1
        · simp only [hge, ↓reduceIte]
          rw [hmid_val] at hge
          exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
        · simp only [hge, ↓reduceIte]
          rw [hmid_val] at hge
          exact Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)
      by_cases hmid : st.mid ≤ target.1
      · have hmt : trueAns target.1 st.mid = true := by simp [trueAns, hmid]
        simp only [hmt, ↓reduceIte]
        have hanc_ch : target.1 / 2 ^ (k - (st.depth + 1)) = 2 * st.idx + 1 := by
          simpa [hmid] using hdiv_step
        have hlca_ch := lcaDepth_child target st hlt 1 (by decide)
        dsimp only at hlca_ch
        simp only [hanc_ch, ↓reduceIte] at hlca_ch
        simp only [potential, hnotleaf, ↓reduceIte, hlca, hch0]
        split_ifs with hleaf
        · obtain ⟨hdk, _⟩ := hleaf; omega
        · rw [hlca_ch]; omega
      · have hmf : trueAns target.1 st.mid = false := by simp [trueAns, hmid]
        simp only [hmf, Bool.false_eq_true, ↓reduceIte]
        have hanc_ch : target.1 / 2 ^ (k - (st.depth + 1)) = 2 * st.idx := by
          simpa [hmid] using hdiv_step
        have hlca_ch := lcaDepth_child target st hlt 0 (by decide)
        dsimp only at hlca_ch
        simp only [add_zero, hanc_ch, ↓reduceIte] at hlca_ch
        simp only [potential, hnotleaf, ↓reduceIte, hlca, hch0]
        split_ifs with hleaf
        · obtain ⟨hdk, _⟩ := hleaf; omega
        · rw [hlca_ch]; omega
    · simp only [hlt, ↓reduceDIte]
      have hdk : st.depth = k := by have := st.hdepth; omega
      have hidx : st.idx = target.1 := by
        have := hanc; simp only [isAnc, hdk, Nat.sub_self, pow_zero, Nat.div_one] at this
        exact this.symm
      simp only [potential, hdk, hidx, and_self, ↓reduceIte]
      push_cast; ring
  · have hv : (trueAns target.1 st.lo && !trueAns target.1 st.hi) = false :=
      Bool.eq_false_iff.mpr (mt hverify.mp hanc)
    have hlca_lt : lcaDepth target st < st.depth := by
      have hle := (lcaDepth_mem target st).1
      have hne : lcaDepth target st ≠ st.depth := fun h =>
        hanc ((lcaDepth_eq_depth_iff target st).mp h)
      omega
    have hnotleaf : ¬(st.depth = k ∧ st.idx = target.1) := by
      rintro ⟨hdk, hidx⟩
      apply hanc
      simp [isAnc, hdk, hidx]
    simp only [step, hv, Bool.false_eq_true, ↓reduceIte]
    by_cases hch : 0 < st.chain
    · simp only [hch, ↓reduceDIte]
      have hlca_eq :
          lcaDepth target ⟨st.depth, st.idx, st.chain - 1, st.hdepth, st.hidx,
            fun h => by have := st.hchain h; omega⟩ = lcaDepth target st := rfl
      simp only [potential, hnotleaf, ↓reduceIte, hlca_eq]
      omega
    · have hdpos : 0 < st.depth := by omega
      simp only [hch, ↓reduceDIte, hdpos]
      have hlca_par := lcaDepth_parent target st hdpos
      dsimp only at hlca_par
      have hmin : min (lcaDepth target st) (st.depth - 1) = lcaDepth target st :=
        min_eq_left (by omega)
      rw [hmin] at hlca_par
      have hnotleaf_par : ¬(st.depth - 1 = k ∧ st.idx / 2 = target.1) := by
        rintro ⟨h, _⟩; have := st.hdepth; omega
      simp only [potential, hnotleaf, hnotleaf_par, ↓reduceIte, hlca_par]
      have hch0 : st.chain = 0 := by omega
      rw [hch0]
      omega

/-- On any step (regardless of oracle errors), the potential increases by at most `1`. -/
theorem potential_step_le_add_one {k : ℕ} (target : Fin (2 ^ k)) (st : FRPUState k)
    (ansLo ansHi ansMid : Bool) :
    potential target (st.step ansLo ansHi ansMid) ≤ potential target st + 1 := by
  simp only [step]
  split_ifs with hv hlt hmid hch hd
  · -- verified, depth < k, right child
    have hch0 : st.chain = 0 := st.hchain hlt
    have hnotleaf : ¬(st.depth = k ∧ st.idx = target.1) := fun h => by omega
    have hlca_ch := lcaDepth_child target st hlt 1 (by decide)
    dsimp only at hlca_ch
    simp only [potential, hnotleaf, ↓reduceIte, hch0]
    split_ifs with hleaf
    · have hlca_le := (lcaDepth_mem target st).1
      have hdle := st.hdepth
      omega
    · rw [hlca_ch]
      split_ifs <;> have := (lcaDepth_mem target st).1 <;> omega
  · -- verified, depth < k, left child
    have hch0 : st.chain = 0 := st.hchain hlt
    have hnotleaf : ¬(st.depth = k ∧ st.idx = target.1) := fun h => by omega
    have hlca_ch :
        lcaDepth target ⟨st.depth + 1, 2 * st.idx, 0, by omega,
          by rw [pow_succ']; have := st.hidx; omega, fun _ => rfl⟩ =
        if target.1 / 2 ^ (k - (st.depth + 1)) = 2 * st.idx then st.depth + 1
        else lcaDepth target st := by
      simpa using lcaDepth_child target st hlt 0 (by decide)
    simp only [potential, hnotleaf, ↓reduceIte, hch0]
    split_ifs with hleaf
    · have hlca_le := (lcaDepth_mem target st).1
      have hdle := st.hdepth
      omega
    · rw [hlca_ch]
      split_ifs <;> have := (lcaDepth_mem target st).1 <;> omega
  · -- verified, depth = k: chain increments
    have hlca_eq :
        lcaDepth target ⟨st.depth, st.idx, st.chain + 1, st.hdepth, st.hidx,
          fun h => absurd h hlt⟩ = lcaDepth target st := rfl
    simp only [potential, hlca_eq]
    split_ifs <;> omega
  · -- not verified, chain > 0: chain decrements
    have hlca_eq :
        lcaDepth target ⟨st.depth, st.idx, st.chain - 1, st.hdepth, st.hidx,
          fun h => by have := st.hchain h; omega⟩ = lcaDepth target st := rfl
    simp only [potential, hlca_eq]
    split_ifs <;> omega
  · -- not verified, chain = 0, depth > 0: parent
    have hch0 : st.chain = 0 := by omega
    have hlca_par := lcaDepth_parent target st hd
    dsimp only at hlca_par
    have hnotleaf_par : ¬(st.depth - 1 = k ∧ st.idx / 2 = target.1) := by
      rintro ⟨h, _⟩; have := st.hdepth; omega
    simp only [potential, hnotleaf_par, ↓reduceIte, hlca_par, hch0]
    split_ifs with hleaf
    · obtain ⟨hdk, hidx⟩ := hleaf
      have hanc : isAnc target st := by simp [isAnc, hdk, hidx]
      have hlca : lcaDepth target st = k := by
        rw [(lcaDepth_eq_depth_iff target st).mpr hanc, hdk]
      rw [hlca, hdk, min_eq_right (by omega)]
      omega
    · have hlca_le := (lcaDepth_mem target st).1
      have := min_le_left (lcaDepth target st) (st.depth - 1)
      have := min_le_right (lcaDepth target st) (st.depth - 1)
      rcases le_total (lcaDepth target st) (st.depth - 1) with h1 | h2
      · rw [min_eq_left h1]; omega
      · rw [min_eq_right h2]; omega
  · -- not verified, chain = 0, depth = 0: stays at root
    linarith

end FRPUState

/-! ### Sequential MGF / Martingale Error Bound (`2 ^ B`) -/

/-- State and accumulated bad-step count after running `t` steps of a sequential state machine. -/
def badCountRun {S : Type*} {α : ℕ → Type*} (trans : ∀ t, S → α t → S)
    (bad : ∀ t, S → α t → Bool) (s₀ : S) :
    (t : ℕ) → (∀ j : Fin t, α j.1) → S × ℕ
  | 0, _ => (s₀, 0)
  | t + 1, ω =>
    let res := badCountRun trans bad s₀ t (fun j => ω j.castSucc)
    let a := ω (Fin.last t)
    (trans t res.1 a, res.2 + if bad t res.1 a then 1 else 0)

/-- For a `T`-step state machine driven by independent step distributions `p t` where at every
step `t` and every state `s`, the bad-step event has probability at most `1 / 6`, the expected
value of `2 ^ badCount` is at most `(7 / 6) ^ T`. -/
theorem expect_two_pow_badCount_le {S : Type*} {α : ℕ → Type*} [∀ t, Fintype (α t)]
    (p : ∀ t, PMF (α t)) (trans : ∀ t, S → α t → S) (bad : ∀ t, S → α t → Bool)
    (hbad : ∀ t s, ((p t).toOuterMeasure {a | bad t s a = true}).toReal ≤ 1 / 6) :
    ∀ (T : ℕ) (s₀ : S),
      ∑ ω : (∀ j : Fin T, α j.1),
        (Cslib.Probability.PMF.pi (fun j : Fin T => p j.1) ω).toReal *
          (2 : ℝ) ^ (badCountRun trans bad s₀ T ω).2 ≤ (7 / 6 : ℝ) ^ T := by
  intro T
  induction T with
  | zero =>
    intro s₀
    simp only [badCountRun, pow_zero, mul_one]
    have huniq : Unique (∀ j : Fin 0, α j.1) := inferInstance
    rw [Fintype.sum_unique]
    simp [Cslib.Probability.PMF.pi]
  | succ T ih =>
    intro s₀
    let e : (∀ j : Fin (T + 1), α j.1) ≃ (∀ j : Fin T, α j.1) × α T :=
      { toFun := fun ω => (fun j => ω j.castSucc, ω (Fin.last T))
        invFun := fun q => Fin.snoc (α := fun j : Fin (T + 1) => α j.1) q.1 q.2
        left_inv := fun ω => by
          funext j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simp
          · simp
        right_inv := fun ⟨f, a⟩ => by
          apply Prod.ext
          · funext j; simp
          · simp }
    have hpi (ω : ∀ j : Fin (T + 1), α j.1) :
        (Cslib.Probability.PMF.pi (fun j : Fin (T + 1) => p j.1) ω).toReal =
          (Cslib.Probability.PMF.pi (fun j : Fin T => p j.1) (fun j => ω j.castSucc)).toReal *
            (p T (ω (Fin.last T))).toReal := by
      simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_castSucc, Fin.val_castSucc,
        Fin.val_last, ENNReal.toReal_mul]
    have hstep_sum (s : S) :
        ∑ a : α T, (p T a).toReal * (2 : ℝ) ^ (if bad T s a then 1 else 0) ≤ 7 / 6 := by
      have hterm (a : α T) :
          (p T a).toReal * (2 : ℝ) ^ (if bad T s a then 1 else 0) =
            (p T a).toReal + if bad T s a = true then (p T a).toReal else 0 := by
        by_cases h : bad T s a = true
        · simp [h, mul_two]
        · simp [h]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal]
      have hb := hbad T s
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal] at hb
      have hsum_bad : (∑ x : α T, if bad T s x = true then (p T x).toReal else 0) ≤ 1 / 6 := by
        refine le_trans (le_of_eq ?_) hb
        exact Finset.sum_congr rfl fun x _ => by
          by_cases hx : bad T s x = true <;> simp [hx]
      linarith
    have hsplit :
        ∑ ω : (∀ j : Fin (T + 1), α j.1),
          (Cslib.Probability.PMF.pi (fun j : Fin (T + 1) => p j.1) ω).toReal *
            (2 : ℝ) ^ (badCountRun trans bad s₀ (T + 1) ω).2 =
        ∑ ω₀ : (∀ j : Fin T, α j.1),
          (Cslib.Probability.PMF.pi (fun j : Fin T => p j.1) ω₀).toReal *
            (2 : ℝ) ^ (badCountRun trans bad s₀ T ω₀).2 *
            ∑ a : α T, (p T a).toReal *
              (2 : ℝ) ^ (if bad T (badCountRun trans bad s₀ T ω₀).1 a then 1 else 0) := by
      rw [Fintype.sum_equiv e _ (fun q : (∀ j : Fin T, α j.1) × α T =>
          (Cslib.Probability.PMF.pi (fun j : Fin T => p j.1) q.1).toReal *
            (2 : ℝ) ^ (badCountRun trans bad s₀ T q.1).2 *
            ((p T q.2).toReal *
              (2 : ℝ) ^ (if bad T (badCountRun trans bad s₀ T q.1).1 q.2 then 1 else 0))) ?_]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω₀ _ => ?_
        rw [Finset.mul_sum]
      · intro ω
        rw [hpi ω]
        have he1 : (e ω).1 = fun j : Fin T => ω j.castSucc := rfl
        have he2 : (e ω).2 = ω (Fin.last T) := rfl
        rw [he1, he2]
        simp only [badCountRun, pow_add]
        ring
    rw [hsplit, pow_succ]
    calc ∑ ω₀ : (∀ j : Fin T, α j.1),
            (Cslib.Probability.PMF.pi (fun j : Fin T => p j.1) ω₀).toReal *
              (2 : ℝ) ^ (badCountRun trans bad s₀ T ω₀).2 *
              ∑ a : α T, (p T a).toReal *
                (2 : ℝ) ^ (if bad T (badCountRun trans bad s₀ T ω₀).1 a then 1 else 0)
        ≤ ∑ ω₀ : (∀ j : Fin T, α j.1),
            (Cslib.Probability.PMF.pi (fun j : Fin T => p j.1) ω₀).toReal *
              (2 : ℝ) ^ (badCountRun trans bad s₀ T ω₀).2 * (7 / 6 : ℝ) := by
          refine Finset.sum_le_sum fun ω₀ _ => ?_
          exact mul_le_mul_of_nonneg_left (hstep_sum _) (by positivity)
      _ = (∑ ω₀ : (∀ j : Fin T, α j.1),
            (Cslib.Probability.PMF.pi (fun j : Fin T => p j.1) ω₀).toReal *
              (2 : ℝ) ^ (badCountRun trans bad s₀ T ω₀).2) * (7 / 6 : ℝ) := by
          rw [Finset.sum_mul]
      _ ≤ (7 / 6 : ℝ) ^ T * (7 / 6 : ℝ) := by
          gcongr
          exact ih s₀

/-- Helper function running `T` steps of the FRPU walk from `root k` given a step-answer extractor
`evalStep : (t : ℕ) → FRPUState k → α t → Bool × Bool × Bool`. -/
@[expose] def frpuRun {k : ℕ} {α : ℕ → Type*}
    (evalStep : ∀ t, FRPUState k → α t → Bool × Bool × Bool) :
    (T : ℕ) → (∀ j : Fin T, α j.1) → FRPUState k
  | 0, _ => FRPUState.root k
  | T + 1, ω =>
    let st := frpuRun evalStep T (fun j => ω j.castSucc)
    let ans := evalStep T st (ω (Fin.last T))
    st.step ans.1 ans.2.1 ans.2.2

/-- **Main sequential FRPU failure bound**: if at every step `t` and every state `st`, the
triple of comparison answers `evalStep t st a` disagrees with the true answers for `target`
with probability at most `1 / 6` under `p t`, then after `T = 3 * k + 12 * s + 30` steps,
`(frpuRun evalStep T ω).idx ≠ target.1` occurs with probability at most `(1 / 12) * (1 / 2) ^ s`. -/
theorem frpu_sequential_error_le {k s : ℕ} {α : ℕ → Type*} [∀ t, Finite (α t)]
    (p : ∀ t, PMF (α t)) (target : Fin (2 ^ k))
    (evalStep : ∀ t, FRPUState k → α t → Bool × Bool × Bool)
    (hstep : ∀ t (st : FRPUState k),
      ((p t).toOuterMeasure
        {a | evalStep t st a ≠
          (FRPUState.trueAns target.1 st.lo,
           FRPUState.trueAns target.1 st.hi,
           FRPUState.trueAns target.1 st.mid)}).toReal ≤ 1 / 6) :
    let T := 3 * k + 12 * s + 30
    ((Cslib.Probability.PMF.pi (fun j : Fin T => p j.1)).toOuterMeasure
      {ω | (frpuRun evalStep T ω).idx ≠ target.1}).toReal ≤
      (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ s := by
  classical
  let _ : ∀ t, Fintype (α t) := fun t => Fintype.ofFinite (α t)
  intro T
  let trans (t : ℕ) (st : FRPUState k) (a : α t) : FRPUState k :=
    let ans := evalStep t st a
    st.step ans.1 ans.2.1 ans.2.2
  let bad (t : ℕ) (st : FRPUState k) (a : α t) : Bool :=
    decide (evalStep t st a ≠
      (FRPUState.trueAns target.1 st.lo,
       FRPUState.trueAns target.1 st.hi,
       FRPUState.trueAns target.1 st.mid))
  have hbad_le : ∀ t st, ((p t).toOuterMeasure {a | bad t st a = true}).toReal ≤ 1 / 6 := by
    intro t st
    simpa [bad] using hstep t st
  have hrun_eq : ∀ (t : ℕ) (ω : ∀ j : Fin t, α j.1),
      (badCountRun trans bad (FRPUState.root k) t ω).1 = frpuRun evalStep t ω ∧
      FRPUState.potential target (frpuRun evalStep t ω) ≤
        (k : ℤ) + 2 * ((badCountRun trans bad (FRPUState.root k) t ω).2 : ℤ) - t := by
    intro t
    induction t with
    | zero =>
      intro ω
      simp [badCountRun, frpuRun, FRPUState.potential_root]
    | succ t ih =>
      intro ω
      obtain ⟨h1, h2⟩ := ih (fun j => ω j.castSucc)
      refine ⟨?_, ?_⟩
      · simp [badCountRun, frpuRun, trans, h1]
      · simp only [badCountRun, frpuRun, h1]
        set st := frpuRun evalStep t (fun j => ω j.castSucc)
        set a := ω (Fin.last t)
        by_cases hb : bad t st a = true
        · simp only [hb, ↓reduceIte]
          have hinc := FRPUState.potential_step_le_add_one target st (evalStep t st a).1
            (evalStep t st a).2.1 (evalStep t st a).2.2
          push_cast; omega
        · have hgood : evalStep t st a =
              (FRPUState.trueAns target.1 st.lo,
               FRPUState.trueAns target.1 st.hi,
               FRPUState.trueAns target.1 st.mid) := by
            simp only [bad, decide_eq_true_eq, not_not] at hb
            exact hb
          simp only [hb, Bool.false_eq_true, ↓reduceIte, add_zero, hgood]
          rw [FRPUState.potential_step_good]
          push_cast; omega
  let m : ℕ := k + 6 * s + 15
  have hsub : {ω : ∀ j : Fin T, α j.1 | (frpuRun evalStep T ω).idx ≠ target.1} ⊆
      {ω | m ≤ (badCountRun trans bad (FRPUState.root k) T ω).2} := by
    intro ω hne
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    have hpot := (hrun_eq T ω).2
    have hneg : FRPUState.potential target (frpuRun evalStep T ω) < 0 := by
      simp only [T, m] at hpot hlt ⊢
      omega
    exact hne (FRPUState.eq_target_of_potential_neg hneg).2
  have hmgf := expect_two_pow_badCount_le p trans bad hbad_le T (FRPUState.root k)
  have hmarkov :
      ((Cslib.Probability.PMF.pi (fun j : Fin T => p j.1)).toOuterMeasure
        {ω | m ≤ (badCountRun trans bad (FRPUState.root k) T ω).2}).toReal *
        (2 : ℝ) ^ m ≤ (7 / 6 : ℝ) ^ T := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine le_trans ?_ hmgf
    refine Finset.sum_le_sum fun ω _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs with hge
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hge) ENNReal.toReal_nonneg
    · rw [zero_mul]; positivity
  have hprob_le :
      ((Cslib.Probability.PMF.pi (fun j : Fin T => p j.1)).toOuterMeasure
        {ω | (frpuRun evalStep T ω).idx ≠ target.1}).toReal ≤
        (7 / 6 : ℝ) ^ T / (2 : ℝ) ^ m := by
    refine le_trans (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)) ?_
    exact (le_div_iff₀ (by positivity)).mpr hmarkov
  refine hprob_le.trans ?_
  have hrhs : (7 / 6 : ℝ) ^ T / (2 : ℝ) ^ m =
      (343 / 432 : ℝ) ^ (k + 4 * s + 10) * ((1 / 32 : ℝ) * (1 / 4 : ℝ) ^ s) := by
    set A := k + 4 * s + 10
    have hT : T = 3 * A := by simp only [T, A]; omega
    have hm : m = A + (2 * s + 5) := by simp only [m, A]; omega
    rw [hT, hm, pow_mul, pow_add (2 : ℝ) A (2 * s + 5), div_mul_eq_div_div, ← div_pow]
    have h343 : (7 / 6 : ℝ) ^ 3 / 2 = 343 / 432 := by norm_num
    rw [h343, div_eq_mul_inv]
    congr 1
    rw [pow_add, mul_inv, pow_mul, ← inv_pow, ← one_div]
    norm_num
    ring
  rw [hrhs]
  have hle1 : (343 / 432 : ℝ) ^ (k + 4 * s + 10) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hle4 : (1 / 4 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ s :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) s
  calc (343 / 432 : ℝ) ^ (k + 4 * s + 10) * ((1 / 32 : ℝ) * (1 / 4 : ℝ) ^ s)
      ≤ 1 * ((1 / 32 : ℝ) * (1 / 2 : ℝ) ^ s) := by gcongr
    _ ≤ (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ s := by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
        linarith

/-! ### Independent Noisy Comparison Model -/

/-- An adaptive comparison algorithm for searching an unknown key in `Fin n` making `Q` queries:
a decision tree of depth `≤ Q` whose internal nodes query thresholds `a : Fin n` ("is key > a?")
and whose leaves output a candidate key in `Fin n`. -/
abbrev NoisyCompAlgo (n : ℕ) : Type :=
  DecisionTree (Fin n) (Fin n)

/-- Execution distribution of a `DecisionTree (Fin n) (Fin n)` when each comparison query `a`
is answered independently by the noisy oracle `oracle a : PMF Bool`. -/
noncomputable def evalNoisyComp {n : ℕ} (oracle : Fin n → PMF Bool) :
    NoisyCompAlgo n → PMF (Fin n)
  | .leaf out => PMF.pure out
  | .node a tFalse tTrue =>
    (oracle a).bind fun b => if b then evalNoisyComp oracle tTrue else evalNoisyComp oracle tFalse

/-- Repeat a comparison query `r` times and branch on majority vote. -/
private def majorityQueryTree {n : ℕ} :
    (r : ℕ) → (a : Fin n) → (cnt : ℕ) → (thresh : ℕ) →
    DecisionTree (Fin n) (Fin n) → DecisionTree (Fin n) (Fin n) → DecisionTree (Fin n) (Fin n)
  | 0, _, cnt, thresh, tFalse, tTrue => if thresh ≤ cnt then tTrue else tFalse
  | r + 1, a, cnt, thresh, tFalse, tTrue =>
    .node a
      (majorityQueryTree r a cnt thresh tFalse tTrue)
      (majorityQueryTree r a (cnt + 1) thresh tFalse tTrue)

private lemma depth_majorityQueryTree {n : ℕ} (r : ℕ) (a : Fin n) (cnt thresh : ℕ)
    (tFalse tTrue : NoisyCompAlgo n) :
    (majorityQueryTree r a cnt thresh tFalse tTrue).depth ≤
      r + max tFalse.depth tTrue.depth := by
  induction r generalizing cnt with
  | zero =>
    simp only [majorityQueryTree, zero_add]
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  | succ r ih =>
    simp only [majorityQueryTree, DecisionTree.depth_node]
    have h1 := ih cnt
    have h2 := ih (cnt + 1)
    omega

/-- Probability that `majorityQueryTree r a cnt thresh` takes the `tTrue` branch equals the
binomial tail probability of `r` i.i.d. draws from `oracle a`. -/
private lemma evalNoisyComp_majorityQueryTree {n : ℕ} (oracle : Fin n → PMF Bool)
    (r : ℕ) (a : Fin n) (cnt thresh : ℕ) (tFalse tTrue : NoisyCompAlgo n) :
    evalNoisyComp oracle (majorityQueryTree r a cnt thresh tFalse tTrue) =
      ((Cslib.Probability.PMF.pi (fun _ : Fin r => oracle a)).map
        fun bs => decide (thresh ≤ cnt + #(univ.filter fun j : Fin r => bs j = true))).bind
          fun b => if b then evalNoisyComp oracle tTrue else evalNoisyComp oracle tFalse := by
  induction r generalizing cnt with
  | zero =>
    simp only [majorityQueryTree]
    have hmap_pure :
        (Cslib.Probability.PMF.pi (fun _ : Fin 0 => oracle a)).map
          (fun bs => decide (thresh ≤ cnt + #(univ.filter fun j : Fin 0 => bs j = true))) =
        PMF.pure (decide (thresh ≤ cnt)) := by
      ext y
      simp only [PMF.map_apply, PMF.pure_apply, tsum_fintype]
      have huniq : Unique (Fin 0 → Bool) := inferInstance
      rw [Fintype.sum_unique]
      simp [Cslib.Probability.PMF.pi]
    rw [hmap_pure, PMF.pure_bind]
    by_cases h : thresh ≤ cnt <;> simp [h]
  | succ r ih =>
    simp only [majorityQueryTree, evalNoisyComp]
    rw [ih cnt, ih (cnt + 1)]
    have hpi_split :
        ((Cslib.Probability.PMF.pi (fun _ : Fin (r + 1) => oracle a)).map
          fun bs => decide (thresh ≤ cnt + #(univ.filter fun j : Fin (r + 1) => bs j = true))) =
        (oracle a).bind fun b =>
          (Cslib.Probability.PMF.pi (fun _ : Fin r => oracle a)).map fun bs =>
            decide (thresh ≤ (cnt + if b then 1 else 0) +
              #(univ.filter fun j : Fin r => bs j = true)) := by
      ext y
      simp only [PMF.map_apply, PMF.bind_apply, tsum_fintype]
      let e : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
        { toFun := fun bs => (bs 0, fun j => bs j.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun bs => by funext j; refine Fin.cases rfl (fun _ => rfl) j
          right_inv := fun ⟨b, bs⟩ => by simp }
      rw [Fintype.sum_equiv e _ (fun p : Bool × (Fin r → Bool) =>
          if y = decide (thresh ≤ (cnt + if p.1 then 1 else 0) +
              #(univ.filter fun j : Fin r => p.2 j = true))
          then oracle a p.1 * Cslib.Probability.PMF.pi (fun _ : Fin r => oracle a) p.2 else 0) ?_]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun bs _ => ?_
        split_ifs <;> simp
      · intro bs
        have hcard : #(univ.filter fun j : Fin (r + 1) => bs j = true) =
            (if bs 0 then 1 else 0) + #(univ.filter fun j : Fin r => bs j.succ = true) := by
          rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
        have hpi : Cslib.Probability.PMF.pi (fun _ : Fin (r + 1) => oracle a) bs =
            oracle a (bs 0) *
              Cslib.Probability.PMF.pi (fun _ : Fin r => oracle a) (fun j => bs j.succ) := by
          simp [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ]
        simp only [e, Equiv.coe_fn_mk, hcard, hpi]
        have hadd : cnt + ((if bs 0 then 1 else 0) +
            #(univ.filter fun j : Fin r => bs j.succ = true)) =
            (cnt + if bs 0 then 1 else 0) + #(univ.filter fun j : Fin r => bs j.succ = true) := by
          omega
        rw [hadd]
    rw [hpi_split, PMF.bind_bind]
    refine congrArg (PMF.bind (oracle a)) (funext fun b => ?_)
    cases b <;> simp

/-- Majority-of-25 amplification of a `≥ 3 / 4`-accurate coin errs with probability `≤ 1 / 20`. -/
private lemma majority25_error_le {q : PMF Bool} {truth : Bool}
    (hq : (3 / 4 : ℝ) ≤ (q truth).toReal) :
    (((Cslib.Probability.PMF.pi (fun _ : Fin 25 => q)).map
      fun bs => decide (13 ≤ #(univ.filter fun j : Fin 25 => bs j = true))) (!truth)).toReal ≤
      1 / 20 := by
  have h1 : (q (!truth)).toReal ≤ 1 / 4 := by
    have hsum : (q true).toReal + (q false).toReal = 1 := by
      have := Cslib.Probability.PMF.sum_toReal q
      rwa [Fintype.sum_bool] at this
    cases truth <;> simp at hq ⊢ <;> linarith
  have hge :
      (((Cslib.Probability.PMF.pi (fun _ : Fin 25 => q)).map
        fun bs => decide (13 ≤ #(univ.filter fun j : Fin 25 => bs j = true))) (!truth)).toReal ≤
      ((Cslib.Probability.PMF.pi (fun _ : Fin 25 => q)).toOuterMeasure
        {bs | 13 ≤ #(univ.filter fun j : Fin 25 => bs j = !truth)}).toReal := by
    have heq :
        ((Cslib.Probability.PMF.pi (fun _ : Fin 25 => q)).map
          fun bs => decide (13 ≤ #(univ.filter fun j : Fin 25 => bs j = true))) (!truth) =
        (Cslib.Probability.PMF.pi (fun _ : Fin 25 => q)).toOuterMeasure
          {bs | decide (13 ≤ #(univ.filter fun j : Fin 25 => bs j = true)) = !truth} := by
      rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun bs => ?_
      simp only [Set.indicator, Set.mem_ofPred_eq]
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · rfl
    rw [heq]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun bs hbs => ?_)
    simp only [Set.mem_ofPred_eq] at hbs ⊢
    cases truth
    · simpa using hbs
    · simp only [Bool.not_true, decide_eq_false_iff_not, not_le] at hbs ⊢
      have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 25)))
        (fun j => bs j = true)
      simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at htot
      omega
  refine hge.trans ?_
  -- Exact MGF bound with factor `2`: `E[2^W] = (1 + p)^25 ≤ (5/4)^25`,
  -- `Pr[W ≥ 13] ≤ (5/4)^25 / 2^13 < 1 / 20`.
  have hmgf :
      ∑ bs : Fin 25 → Bool,
        (Cslib.Probability.PMF.pi (fun _ : Fin 25 => q) bs).toReal *
          (2 : ℝ) ^ #(univ.filter fun j : Fin 25 => bs j = !truth) ≤ (5 / 4 : ℝ) ^ 25 := by
    have hprod :
        ∑ bs : Fin 25 → Bool,
          (Cslib.Probability.PMF.pi (fun _ : Fin 25 => q) bs).toReal *
            (2 : ℝ) ^ #(univ.filter fun j : Fin 25 => bs j = !truth) =
        (∑ b : Bool, (q b).toReal * (if b = !truth then (2 : ℝ) else 1)) ^ 25 := by
      have hterm (bs : Fin 25 → Bool) :
          (Cslib.Probability.PMF.pi (fun _ : Fin 25 => q) bs).toReal *
            (2 : ℝ) ^ #(univ.filter fun j : Fin 25 => bs j = !truth) =
          ∏ j : Fin 25, ((q (bs j)).toReal * (if bs j = !truth then (2 : ℝ) else 1)) := by
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin 25) (b : Bool) =>
        (q b).toReal * (if b = !truth then (2 : ℝ) else 1)),
        Finset.prod_const, card_univ, Fintype.card_fin]
    rw [hprod]
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ 25
    rw [Fintype.sum_bool]
    have hsum : (q true).toReal + (q false).toReal = 1 := by
      have := Cslib.Probability.PMF.sum_toReal q
      rwa [Fintype.sum_bool] at this
    cases truth <;> simp at h1 ⊢ <;> linarith
  have hmarkov :
      ((Cslib.Probability.PMF.pi (fun _ : Fin 25 => q)).toOuterMeasure
        {bs | 13 ≤ #(univ.filter fun j : Fin 25 => bs j = !truth)}).toReal * (2 : ℝ) ^ 13 ≤
        (5 / 4 : ℝ) ^ 25 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_mul]
    refine le_trans ?_ hmgf
    refine Finset.sum_le_sum fun bs _ => ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs with hge13
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hge13) ENNReal.toReal_nonneg
    · rw [zero_mul]; positivity
  have hnum : (5 / 4 : ℝ) ^ 25 / (2 : ℝ) ^ 13 ≤ 1 / 20 := by norm_num
  have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 13)).mpr hmarkov
  linarith

/-- Left-to-right fold of a stationary FRPU step extractor starting from an arbitrary state `st`. -/
private def frpuFoldL {k : ℕ} {β : Type*}
    (stepAns : FRPUState k → β → Bool × Bool × Bool) :
    (t : ℕ) → FRPUState k → (Fin t → β) → FRPUState k
  | 0, st, _ => st
  | t + 1, st, f =>
    let ans := stepAns st (f 0)
    frpuFoldL stepAns t (st.step ans.1 ans.2.1 ans.2.2) (fun j => f j.succ)

private lemma frpuFoldL_snoc {k : ℕ} {β : Type*}
    (stepAns : FRPUState k → β → Bool × Bool × Bool) :
    ∀ (t : ℕ) (st : FRPUState k) (f : Fin (t + 1) → β),
      frpuFoldL stepAns (t + 1) st f =
        let s := frpuFoldL stepAns t st (fun j => f j.castSucc)
        let ans := stepAns s (f (Fin.last t))
        s.step ans.1 ans.2.1 ans.2.2
  | 0, _, _ => rfl
  | t + 1, st, f => by
    have hrec := frpuFoldL_snoc stepAns t
      (st.step (stepAns st (f 0)).1 (stepAns st (f 0)).2.1 (stepAns st (f 0)).2.2)
      (fun j => f j.succ)
    have h1 : (fun j : Fin t => f j.succ.castSucc) =
        (fun j : Fin t => (fun k : Fin (t + 1) => f k.castSucc) j.succ) :=
      funext fun j => congrArg f (Fin.castSucc_succ j).symm
    have h2 : f (Fin.last t).succ = f (Fin.last (t + 1)) := congrArg f (Fin.succ_last t)
    change frpuFoldL stepAns (t + 1)
      (st.step (stepAns st (f 0)).1 (stepAns st (f 0)).2.1 (stepAns st (f 0)).2.2)
      (fun j => f j.succ) = _
    rw [hrec]
    simp only [frpuFoldL, h2]
    rfl

private lemma frpuFoldL_eq_frpuRun {k : ℕ} {β : Type*}
    (stepAns : FRPUState k → β → Bool × Bool × Bool) :
    ∀ (t : ℕ) (f : Fin t → β),
      frpuFoldL stepAns t (FRPUState.root k) f = frpuRun (fun _ => stepAns) t f
  | 0, _ => rfl
  | t + 1, f => by
    rw [frpuFoldL_snoc]
    simp only [frpuRun, frpuFoldL_eq_frpuRun stepAns t]

/-- Build a decision tree for the `T`-step FRPU walk with majority-of-25 boosted queries. -/
private def frpuCompTree (n k : ℕ) (hn : 0 < n) : (T : ℕ) → FRPUState k → NoisyCompAlgo n
  | 0, st => .leaf ⟨min st.idx (n - 1), by omega⟩
  | T + 1, st =>
    let mkQuery (a : ℕ) (tF tT : NoisyCompAlgo n) : NoisyCompAlgo n :=
      if a = 0 then tT
      else if hlt : a < n then
        majorityQueryTree 25 ⟨a, hlt⟩ 0 13 tF tT
      else tF
    mkQuery st.lo
      (mkQuery st.hi
        (mkQuery st.mid
          (frpuCompTree n k hn T (st.step false false false))
          (frpuCompTree n k hn T (st.step false false true)))
        (mkQuery st.mid
          (frpuCompTree n k hn T (st.step false true false))
          (frpuCompTree n k hn T (st.step false true true))))
      (mkQuery st.hi
        (mkQuery st.mid
          (frpuCompTree n k hn T (st.step true false false))
          (frpuCompTree n k hn T (st.step true false true)))
        (mkQuery st.mid
          (frpuCompTree n k hn T (st.step true true false))
          (frpuCompTree n k hn T (st.step true true true))))

private lemma depth_frpuCompTree (n k : ℕ) (hn : 0 < n) (T : ℕ) (st : FRPUState k) :
    (frpuCompTree n k hn T st).depth ≤ 75 * T := by
  induction T generalizing st with
  | zero => simp [frpuCompTree]
  | succ T ih =>
    have hmk (a : ℕ) (tF tT : NoisyCompAlgo n) :
        (if a = 0 then tT
         else if hlt : a < n then
           majorityQueryTree 25 ⟨a, hlt⟩ 0 13 tF tT
         else tF).depth ≤ 25 + max tF.depth tT.depth := by
      split_ifs
      · exact le_trans (le_max_right tF.depth tT.depth) (Nat.le_add_left _ 25)
      · exact depth_majorityQueryTree 25 _ 0 13 tF tT
      · exact le_trans (le_max_left tF.depth tT.depth) (Nat.le_add_left _ 25)
    simp only [frpuCompTree]
    refine (hmk _ _ _).trans ?_
    have h1 := hmk st.hi
      (if st.mid = 0 then frpuCompTree n k hn T (st.step false false true)
       else if hlt : st.mid < n then
         majorityQueryTree 25 ⟨st.mid, hlt⟩ 0 13
           (frpuCompTree n k hn T (st.step false false false))
           (frpuCompTree n k hn T (st.step false false true))
       else frpuCompTree n k hn T (st.step false false false))
      (if st.mid = 0 then frpuCompTree n k hn T (st.step false true true)
       else if hlt : st.mid < n then
         majorityQueryTree 25 ⟨st.mid, hlt⟩ 0 13
           (frpuCompTree n k hn T (st.step false true false))
           (frpuCompTree n k hn T (st.step false true true))
       else frpuCompTree n k hn T (st.step false true false))
    have h2 := hmk st.hi
      (if st.mid = 0 then frpuCompTree n k hn T (st.step true false true)
       else if hlt : st.mid < n then
         majorityQueryTree 25 ⟨st.mid, hlt⟩ 0 13
           (frpuCompTree n k hn T (st.step true false false))
           (frpuCompTree n k hn T (st.step true false true))
       else frpuCompTree n k hn T (st.step true false false))
      (if st.mid = 0 then frpuCompTree n k hn T (st.step true true true)
       else if hlt : st.mid < n then
         majorityQueryTree 25 ⟨st.mid, hlt⟩ 0 13
           (frpuCompTree n k hn T (st.step true true false))
           (frpuCompTree n k hn T (st.step true true true))
       else frpuCompTree n k hn T (st.step true true false))
    have h3a := hmk st.mid (frpuCompTree n k hn T (st.step false false false))
      (frpuCompTree n k hn T (st.step false false true))
    have h3b := hmk st.mid (frpuCompTree n k hn T (st.step false true false))
      (frpuCompTree n k hn T (st.step false true true))
    have h3c := hmk st.mid (frpuCompTree n k hn T (st.step true false false))
      (frpuCompTree n k hn T (st.step true false true))
    have h3d := hmk st.mid (frpuCompTree n k hn T (st.step true true false))
      (frpuCompTree n k hn T (st.step true true true))
    have := ih (st.step false false false)
    have := ih (st.step false false true)
    have := ih (st.step false true false)
    have := ih (st.step false true true)
    have := ih (st.step true false false)
    have := ih (st.step true false true)
    have := ih (st.step true true false)
    have := ih (st.step true true true)
    omega

/-- **Noisy binary search**:
For every `n ≥ 1`, there exists an adaptive noisy comparison algorithm `A : NoisyCompAlgo n` of
depth at most `225 * Nat.clog 2 n + 2250` (hence `O(log n)` queries) such that for every unknown
key `target : Fin n` and every independent noisy comparison oracle answering "is key > a?"
correctly with probability at least `3 / 4`, `A` outputs `target` with probability at least
`11 / 12`. -/
theorem exists_noisy_binary_search {n : ℕ} (hn : 0 < n) :
    ∃ A : NoisyCompAlgo n, A.depth ≤ 225 * Nat.clog 2 n + 2250 ∧
      ∀ (target : Fin n) (oracle : Fin n → PMF Bool),
        (∀ a : Fin n, (3 / 4 : ℝ) ≤ (oracle a (decide (a.1 ≤ target.1))).toReal) →
        (11 / 12 : ℝ) ≤ ((evalNoisyComp oracle A) target).toReal := by
  let k := Nat.clog 2 n
  let T := 3 * k + 30
  have hn_le : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  refine ⟨frpuCompTree n k hn T (FRPUState.root k), ?_, ?_⟩
  · exact (depth_frpuCompTree n k hn T _).trans (by simp only [T, k]; omega)
  · intro target oracle horacle
    -- Define the step-level boosted-answer distribution for each threshold `a : ℕ`:
    let boosted (a : ℕ) : PMF Bool :=
      if a = 0 then PMF.pure true
      else if hlt : a < n then
        (Cslib.Probability.PMF.pi (fun _ : Fin 25 => oracle ⟨a, hlt⟩)).map
          fun bs => decide (13 ≤ #(univ.filter fun j : Fin 25 => bs j = true))
      else PMF.pure false
    -- Each boosted threshold query errs with probability `≤ 1 / 20`.
    have hboost_err (a : ℕ) :
        (boosted a (!FRPUState.trueAns target.1 a)).toReal ≤ 1 / 20 := by
      simp only [boosted, FRPUState.trueAns]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · simp only [ha0, ↓reduceIte]
        by_cases halt : a < n
        · simp only [halt, ↓reduceDIte]
          exact majority25_error_le (horacle ⟨a, halt⟩)
        · simp only [halt, ↓reduceDIte]
          have hnotle : ¬(a ≤ target.1) := by omega
          simp [hnotle]
    -- Each step samples a 3-slot independent tuple of boosted answers for all `a : Fin n`.
    let stepPMF : PMF (Fin 3 → Fin n → Bool) :=
      Cslib.Probability.PMF.pi fun _ : Fin 3 =>
        Cslib.Probability.PMF.pi fun a : Fin n => boosted a.1
    let evalAns (slot : Fin 3) (a : ℕ) (w : Fin 3 → Fin n → Bool) : Bool :=
      if a = 0 then true
      else if hlt : a < n then w slot ⟨a, hlt⟩
      else false
    let stepAns (st : FRPUState k) (w : Fin 3 → Fin n → Bool) : Bool × Bool × Bool :=
      (evalAns 0 st.lo w, evalAns 1 st.hi w, evalAns 2 st.mid w)
    have hdist : ∀ (t : ℕ) (st : FRPUState k),
        evalNoisyComp oracle (frpuCompTree n k hn t st) =
          (Cslib.Probability.PMF.pi (fun _ : Fin t => stepPMF)).map
            fun ω => ⟨min (frpuFoldL stepAns t st ω).idx (n - 1), by omega⟩ := by
      intro t
      induction t with
      | zero =>
        intro st
        ext y
        simp only [frpuCompTree, evalNoisyComp, PMF.map_apply, tsum_fintype, frpuFoldL]
        have huniq : Unique (Fin 0 → Fin 3 → Fin n → Bool) := inferInstance
        rw [Fintype.sum_unique]
        simp [Cslib.Probability.PMF.pi, PMF.pure_apply]
      | succ t ih =>
        intro st
        have hmk_eval (a : ℕ) (tF tT : NoisyCompAlgo n) :
            evalNoisyComp oracle
              (if a = 0 then tT
               else if hlt : a < n then
                 majorityQueryTree 25 ⟨a, hlt⟩ 0 13 tF tT
               else tF) =
            (boosted a).bind fun b =>
              if b then evalNoisyComp oracle tT else evalNoisyComp oracle tF := by
          simp only [boosted]
          split_ifs with h0 hlt
          · simp
          · simpa using evalNoisyComp_majorityQueryTree oracle 25 ⟨a, hlt⟩ 0 13 tF tT
          · simp
        have htriple :
            stepPMF.map (fun w => stepAns st w) =
            (boosted st.lo).bind fun b0 =>
              (boosted st.hi).bind fun b1 =>
                (boosted st.mid).map fun b2 => (b0, b1, b2) := by
          ext ⟨b0, b1, b2⟩
          simp only [PMF.map_apply, PMF.bind_apply, tsum_fintype, stepAns]
          have hfin3 : ∀ f : Fin 3 → Fin n → Bool,
              stepPMF f =
                (Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) (f 0)) *
                (Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) (f 1)) *
                (Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) (f 2)) := by
            intro f
            simp [stepPMF, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_three, mul_assoc]
          let e3 : (Fin 3 → Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) :=
            { toFun := fun f => (f 0, f 1, f 2)
              invFun := fun p j => match j with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
              left_inv := fun f => by funext j; fin_cases j <;> rfl
              right_inv := fun ⟨_, _, _⟩ => rfl }
          have hlhs :
              ∑ w : Fin 3 → Fin n → Bool,
                (if (b0, b1, b2) = (evalAns 0 st.lo w, evalAns 1 st.hi w, evalAns 2 st.mid w)
                 then stepPMF w else 0) =
              (∑ v0 : Fin n → Bool,
                if b0 = (if st.lo = 0 then true else if h : st.lo < n then v0 ⟨st.lo, h⟩ else false)
                then Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) v0 else 0) *
              (∑ v1 : Fin n → Bool,
                if b1 = (if st.hi = 0 then true else if h : st.hi < n then v1 ⟨st.hi, h⟩ else false)
                then Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) v1 else 0) *
              (∑ v2 : Fin n → Bool,
                if b2 =
                  (if st.mid = 0 then true else if h : st.mid < n then v2 ⟨st.mid, h⟩ else false)
                then Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) v2 else 0) := by
            rw [Fintype.sum_equiv e3 _ (fun p : (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool) =>
              (if b0 =
                  (if st.lo = 0 then true else if h : st.lo < n then p.1 ⟨st.lo, h⟩ else false)
                then Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) p.1 else 0) *
              (if b1 =
                  (if st.hi = 0 then true else if h : st.hi < n then p.2.1 ⟨st.hi, h⟩ else false)
                then Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) p.2.1 else 0) *
              (if b2 =
                  (if st.mid = 0 then true else if h : st.mid < n then p.2.2 ⟨st.mid, h⟩ else false)
                then Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) p.2.2 else 0)) ?_]
            · simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
            · intro w
              simp only [e3, Equiv.coe_fn_mk, hfin3, evalAns, Prod.mk.injEq]
              set a0 := if st.lo = 0 then true else if h : st.lo < n then w 0 ⟨st.lo, h⟩ else false
              set a1 := if st.hi = 0 then true else if h : st.hi < n then w 1 ⟨st.hi, h⟩ else false
              set a2 := if st.mid = 0 then true
                else if h : st.mid < n then w 2 ⟨st.mid, h⟩ else false
              by_cases h0 : b0 = a0 <;> by_cases h1 : b1 = a1 <;> by_cases h2 : b2 = a2 <;>
                simp only [h0, h1, h2, and_self, and_false, false_and, ↓reduceIte,
                  mul_zero, zero_mul]
          have hmarg (a : ℕ) (b : Bool) :
              (∑ v : Fin n → Bool,
                if b = (if a = 0 then true else if h : a < n then v ⟨a, h⟩ else false)
                then Cslib.Probability.PMF.pi (fun j : Fin n => boosted j.1) v else 0) =
                boosted a b := by
            by_cases ha0 : a = 0
            · subst ha0
              have hsum1 : ∑ v : Fin n → Bool,
                  Cslib.Probability.PMF.pi (fun j : Fin n => boosted j.1) v = 1 := by
                simpa only [tsum_fintype] using
                  (Cslib.Probability.PMF.pi (fun j : Fin n => boosted j.1)).tsum_coe
              cases b
              · simp [boosted, PMF.pure_apply]
              · simp only [boosted, PMF.pure_apply, ↓reduceIte, hsum1]
            · by_cases halt : a < n
              · have h2 := congrFun (congrArg DFunLike.coe
                  (Cslib.Probability.PMF.pi_map_eval (fun j : Fin n => boosted j.1) ⟨a, halt⟩)) b
                rw [← h2]
                simp only [PMF.map_apply, tsum_fintype, ha0, halt, ↓reduceIte, ↓reduceDIte]
                exact Finset.sum_congr rfl fun v _ => by split_ifs <;> rfl
              · have hsum1 : ∑ v : Fin n → Bool,
                    Cslib.Probability.PMF.pi (fun j : Fin n => boosted j.1) v = 1 := by
                  simpa only [tsum_fintype] using
                    (Cslib.Probability.PMF.pi (fun j : Fin n => boosted j.1)).tsum_coe
                cases b
                · simp only [boosted, ha0, halt, PMF.pure_apply, ↓reduceIte, ↓reduceDIte, hsum1]
                · simp [boosted, ha0, halt, PMF.pure_apply]
          refine (Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl).trans (hlhs.trans ?_)
          rw [hmarg st.lo b0, hmarg st.hi b1, hmarg st.mid b2]
          simp only [Prod.mk.injEq]
          rw [Finset.sum_eq_single b0, Finset.sum_eq_single b1, Finset.sum_eq_single b2]
          · simp [mul_assoc]
          · intro x _ hx; simp [Ne.symm hx]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · simp
        simp only [frpuCompTree, hmk_eval]
        have hcollapse :
            (boosted st.lo).bind (fun b0 =>
              (boosted st.hi).bind (fun b1 =>
                (boosted st.mid).bind (fun b2 =>
                  evalNoisyComp oracle (frpuCompTree n k hn t (st.step b0 b1 b2))))) =
            (stepPMF.map (fun w => stepAns st w)).bind (fun ans =>
              evalNoisyComp oracle (frpuCompTree n k hn t (st.step ans.1 ans.2.1 ans.2.2))) := by
          rw [htriple, PMF.bind_bind]
          congr 1; funext b0
          rw [PMF.bind_bind]
          congr 1; funext b1
          rw [PMF.bind_map]; rfl
        have hcase_eq :
            (boosted st.lo).bind (fun b =>
              if b then
                (boosted st.hi).bind (fun b1 =>
                  if b1 then
                    (boosted st.mid).bind (fun b2 =>
                      if b2 then
                        evalNoisyComp oracle (frpuCompTree n k hn t (st.step true true true))
                      else evalNoisyComp oracle (frpuCompTree n k hn t (st.step true true false)))
                  else
                    (boosted st.mid).bind (fun b2 =>
                      if b2 then
                        evalNoisyComp oracle (frpuCompTree n k hn t (st.step true false true))
                      else evalNoisyComp oracle (frpuCompTree n k hn t (st.step true false false))))
              else
                (boosted st.hi).bind (fun b1 =>
                  if b1 then
                    (boosted st.mid).bind (fun b2 =>
                      if b2 then
                        evalNoisyComp oracle (frpuCompTree n k hn t (st.step false true true))
                      else evalNoisyComp oracle (frpuCompTree n k hn t (st.step false true false)))
                  else
                    (boosted st.mid).bind (fun b2 =>
                      if b2 then
                        evalNoisyComp oracle (frpuCompTree n k hn t (st.step false false true))
                      else
                        evalNoisyComp oracle
                          (frpuCompTree n k hn t (st.step false false false))))) =
            (boosted st.lo).bind (fun b0 =>
              (boosted st.hi).bind (fun b1 =>
                (boosted st.mid).bind (fun b2 =>
                  evalNoisyComp oracle (frpuCompTree n k hn t (st.step b0 b1 b2))))) := by
          refine congrArg (PMF.bind (boosted st.lo)) (funext fun b0 => ?_)
          cases b0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            (refine congrArg (PMF.bind (boosted st.hi)) (funext fun b1 => ?_);
             cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
               (refine congrArg (PMF.bind (boosted st.mid)) (funext fun b2 => ?_);
                cases b2 <;> simp))
        rw [hcase_eq, hcollapse, PMF.bind_map]
        simp_rw [ih]
        ext y
        simp only [PMF.bind_apply, Function.comp_apply, PMF.map_apply, tsum_fintype]
        let e : (Fin (t + 1) → Fin 3 → Fin n → Bool) ≃
            (Fin 3 → Fin n → Bool) × (Fin t → Fin 3 → Fin n → Bool) :=
          { toFun := fun f => (f 0, fun j => f j.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun f => by funext j; refine Fin.cases rfl (fun _ => rfl) j
            right_inv := fun ⟨_, _⟩ => rfl }
        symm
        rw [Fintype.sum_equiv e _ (fun p =>
          stepPMF p.1 * (if y = ⟨min (frpuFoldL stepAns t
              (st.step (stepAns st p.1).1 (stepAns st p.1).2.1 (stepAns st p.1).2.2) p.2).idx
              (n - 1), by omega⟩
            then Cslib.Probability.PMF.pi (fun _ : Fin t => stepPMF) p.2 else 0)) ?_]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        · intro f
          have hpi : Cslib.Probability.PMF.pi (fun _ : Fin (t + 1) => stepPMF) f =
              stepPMF (f 0) *
                Cslib.Probability.PMF.pi (fun _ : Fin t => stepPMF) (fun j => f j.succ) := by
            simp [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ]
          simp only [e, Equiv.coe_fn_mk, hpi, frpuFoldL]
          split_ifs <;> simp
    -- Step-error bound for `stepPMF` (union bound over 3 coordinates: `3 * (1/20) ≤ 1/6`).
    have hstep_err : ∀ (_t : ℕ) (st : FRPUState k),
        (stepPMF.toOuterMeasure
          {w | stepAns st w ≠
            (FRPUState.trueAns target.1 st.lo,
             FRPUState.trueAns target.1 st.hi,
             FRPUState.trueAns target.1 st.mid)}).toReal ≤ 1 / 6 := by
      intro _t st
      have hsub :
          {w | stepAns st w ≠
            (FRPUState.trueAns target.1 st.lo,
             FRPUState.trueAns target.1 st.hi,
             FRPUState.trueAns target.1 st.mid)} ⊆
          {w | evalAns 0 st.lo w = !FRPUState.trueAns target.1 st.lo} ∪
          ({w | evalAns 1 st.hi w = !FRPUState.trueAns target.1 st.hi} ∪
           {w | evalAns 2 st.mid w = !FRPUState.trueAns target.1 st.mid}) := by
        intro w hw
        simp only [Set.mem_ofPred_eq, stepAns, ne_eq, Prod.mk.injEq, not_and_or] at hw
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        rcases hw with h0 | h1 | h2
        · exact Or.inl (Bool.eq_not_of_ne h0)
        · exact Or.inr (Or.inl (Bool.eq_not_of_ne h1))
        · exact Or.inr (Or.inr (Bool.eq_not_of_ne h2))
      have hmarg_err (slot : Fin 3) (a : ℕ) :
          (stepPMF.toOuterMeasure {w | evalAns slot a w = !FRPUState.trueAns target.1 a}).toReal ≤
            1 / 20 := by
        have heq : stepPMF.toOuterMeasure {w | evalAns slot a w = !FRPUState.trueAns target.1 a} =
            boosted a (!FRPUState.trueAns target.1 a) := by
          have hm : stepPMF.map (evalAns slot a) = boosted a := by
            have hstep1 : ∑ x : Fin 3 → Fin n → Bool, stepPMF x = 1 := by
              simpa only [tsum_fintype] using stepPMF.tsum_coe
            ext b
            simp only [evalAns, boosted]
            split_ifs with h0 hlt
            · simp only [PMF.map_apply, PMF.pure_apply, tsum_fintype, Finset.sum_ite_irrel,
                Finset.sum_const_zero, hstep1]
              split_ifs <;> rfl
            · have h1 : stepPMF.map (fun w : Fin 3 → Fin n → Bool => w slot) =
                  Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1) :=
                Cslib.Probability.PMF.pi_map_eval (fun _ : Fin 3 =>
                  Cslib.Probability.PMF.pi fun a : Fin n => boosted a.1) slot
              have h2 : (Cslib.Probability.PMF.pi (fun a : Fin n => boosted a.1)).map
                  (fun v : Fin n → Bool => v ⟨a, hlt⟩) = boosted a :=
                Cslib.Probability.PMF.pi_map_eval (fun a : Fin n => boosted a.1) ⟨a, hlt⟩
              have hcomp : stepPMF.map (fun w : Fin 3 → Fin n → Bool => w slot ⟨a, hlt⟩) =
                  (stepPMF.map (fun w => w slot)).map (fun v => v ⟨a, hlt⟩) := by
                rw [PMF.map_comp]; rfl
              rw [hcomp, h1, h2]
              simp only [boosted, h0, hlt, ↓reduceIte, ↓reduceDIte]
            · simp only [PMF.map_apply, PMF.pure_apply, tsum_fintype, Finset.sum_ite_irrel,
                Finset.sum_const_zero, hstep1]
              split_ifs <;> rfl
          rw [← hm, PMF.map_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun w => ?_
          simp only [Set.indicator, Set.mem_ofPred_eq]
          split_ifs with h1 h2 h3
          · rfl
          · exact absurd h1.symm h2
          · exact absurd h3.symm h1
          · rfl
        rw [heq]
        exact hboost_err a
      have hunion_toReal (A B : Set (Fin 3 → Fin n → Bool)) :
          (stepPMF.toOuterMeasure (A ∪ B)).toReal ≤
            (stepPMF.toOuterMeasure A).toReal + (stepPMF.toOuterMeasure B).toReal := by
        calc (stepPMF.toOuterMeasure (A ∪ B)).toReal
            ≤ (stepPMF.toOuterMeasure A + stepPMF.toOuterMeasure B).toReal :=
              ENNReal.toReal_mono
                (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
                  Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩)
                (MeasureTheory.measure_union_le A B)
          _ = (stepPMF.toOuterMeasure A).toReal + (stepPMF.toOuterMeasure B).toReal :=
              ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
                (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top stepPMF _)
        (MeasureTheory.measure_mono (μ := stepPMF.toOuterMeasure) hsub)
      have hu1 := hunion_toReal {w | evalAns 0 st.lo w = !FRPUState.trueAns target.1 st.lo}
        ({w | evalAns 1 st.hi w = !FRPUState.trueAns target.1 st.hi} ∪
         {w | evalAns 2 st.mid w = !FRPUState.trueAns target.1 st.mid})
      have hu2 := hunion_toReal {w | evalAns 1 st.hi w = !FRPUState.trueAns target.1 st.hi}
        {w | evalAns 2 st.mid w = !FRPUState.trueAns target.1 st.mid}
      linarith [hmarg_err 0 st.lo, hmarg_err 1 st.hi, hmarg_err 2 st.mid, hmono, hu1, hu2]
    -- Apply `frpu_sequential_error_le` at `s = 0`.
    have hseq := frpu_sequential_error_le (k := k) (s := 0) (fun _ => stepPMF)
      ⟨target.1, lt_of_lt_of_le target.2 hn_le⟩ (fun _ => stepAns) hstep_err
    dsimp only at hseq
    rw [pow_zero, mul_one] at hseq
    rw [hdist T (FRPUState.root k)]
    have hgood_prob :
        ((Cslib.Probability.PMF.pi (fun _ : Fin T => stepPMF)).toOuterMeasure
          {ω | (frpuRun (fun _ => stepAns) T ω).idx = target.1}).toReal ≥ 11 / 12 := by
      have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (Cslib.Probability.PMF.pi (fun _ : Fin T => stepPMF))
        {ω | (frpuRun (fun _ => stepAns) T ω).idx = target.1}
      have hceq :
          ({ω : Fin T → Fin 3 → Fin n → Bool | (frpuRun (fun _ => stepAns) T ω).idx = target.1})ᶜ =
          {ω | (frpuRun (fun _ => stepAns) T ω).idx ≠ target.1} := by ext; simp
      rw [hceq] at hcompl
      linarith [hseq]
    have hge :
        ((Cslib.Probability.PMF.pi (fun _ : Fin T => stepPMF)).toOuterMeasure
          {ω | (frpuRun (fun _ => stepAns) T ω).idx = target.1}).toReal ≤
        (((Cslib.Probability.PMF.pi (fun _ : Fin T => stepPMF)).map
          fun ω => ⟨min (frpuFoldL stepAns T (FRPUState.root k) ω).idx (n - 1), by omega⟩)
            target).toReal := by
      have hmap :
          ((Cslib.Probability.PMF.pi (fun _ : Fin T => stepPMF)).map
            fun ω => ⟨min (frpuFoldL stepAns T (FRPUState.root k) ω).idx (n - 1), by omega⟩)
              target =
          (Cslib.Probability.PMF.pi (fun _ : Fin T => stepPMF)).toOuterMeasure
            {ω | (⟨min (frpuFoldL stepAns T (FRPUState.root k) ω).idx (n - 1), by omega⟩ : Fin n) =
              target} := by
        rw [PMF.map_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun ω => ?_
        simp only [Set.indicator, Set.mem_ofPred_eq]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd h1.symm h2
        · exact absurd h3.symm h1
        · rfl
      rw [hmap]
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono fun ω hω => ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      ext
      dsimp only
      rw [frpuFoldL_eq_frpuRun stepAns T ω, hω, Nat.min_eq_left (by omega : target.1 ≤ n - 1)]
    linarith

end CslibFrontier.Computability.QueryComplexity
