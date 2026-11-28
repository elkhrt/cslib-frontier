module
public import CslibFrontier.Algorithms.Lean.BinPacking.Basic
public import CslibFrontier.Computability.Complexity.Parameterized.Hardness
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise

/-!
# Unary Bin Packing Definitions and Combinatorial Gadgets

Public problem definitions (`UnaryBinPackingInstance`, `encUnaryBinPacking`, `UnaryBinPacking`,
`ExactUnaryBinPacking`) together with a base-`5` dual-rail encoding, half-edge indexing, and item
descriptor specification supporting `W[1]`-hardness of Unary Bin Packing parameterized by the
number of bins.
-/

public section

open Cslib Cslib.Complexity Cslib.Algorithms.Lean.BinPacking
open Turing Turing.MultiTapeTM ComputableInPolyTime
open scoped List

namespace CslibFrontier.Complexity

/-- An instance `(items, bins, capacity)` of **Unary Bin Packing**, with item sizes, bin count, and
bin capacity all encoded in unary. -/
@[ext]
structure UnaryBinPackingInstance where
  /-- Item sizes `s₁, …, sₙ`. -/
  items : List ℕ
  /-- Target number `k` of bins. -/
  bins : ℕ
  /-- Capacity `B` of each bin. -/
  capacity : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Unary encoding of `UnaryBinPackingInstance`: framed list of unary item sizes, unary bin count,
and unary capacity. -/
enc_structure encUnaryBinPacking : UnaryBinPackingInstance where
  items : (encList encUnary),
  bins : encUnary,
  capacity : encUnary

attribute [fun_prop] encUnaryBinPacking_items_polyTime
  encUnaryBinPacking_bins_polyTime encUnaryBinPacking_capacity_polyTime
  encUnaryBinPacking_mk_polyTime

/-- **Unary Bin Packing**: instances `x` whose items can be partitioned into `x.bins` bins each of
sum at most `x.capacity`. -/
def UnaryBinPacking : Set UnaryBinPackingInstance :=
  {x | ∃ B : List (List ℕ), B.length = x.bins ∧ IsPacking x.capacity x.items B}

/-- Membership characterization for `UnaryBinPacking`. -/
theorem mem_UnaryBinPacking_iff {x : UnaryBinPackingInstance} :
    x ∈ UnaryBinPacking ↔
      ∃ B : List (List ℕ), B.length = x.bins ∧ IsPacking x.capacity x.items B :=
  Iff.rfl

/-- **Exact Unary Bin Packing**: instances of `UnaryBinPacking` with `1 ≤ bins`, `1 ≤ capacity`,
strictly positive item sizes, and tight total volume `items.sum = bins * capacity`. -/
def ExactUnaryBinPacking : Set UnaryBinPackingInstance :=
  {x | x ∈ UnaryBinPacking ∧ 1 ≤ x.bins ∧ 1 ≤ x.capacity ∧
    (∀ s ∈ x.items, 1 ≤ s) ∧ x.items.sum = x.bins * x.capacity}

/-- Membership characterization for `ExactUnaryBinPacking`. -/
theorem mem_ExactUnaryBinPacking_iff {x : UnaryBinPackingInstance} :
    x ∈ ExactUnaryBinPacking ↔
      x ∈ UnaryBinPacking ∧ 1 ≤ x.bins ∧ 1 ≤ x.capacity ∧
        (∀ s ∈ x.items, 1 ≤ s) ∧ x.items.sum = x.bins * x.capacity :=
  Iff.rfl

/-- In a tight bin packing (`items.sum = bins * capacity`), every bin has load *exactly*
`capacity`. -/
theorem eq_capacity_of_isPacking_of_sum_eq {C : ℕ} {l : List ℕ} {bins : List (List ℕ)}
    (hpack : IsPacking C l bins) (hsum : l.sum = bins.length * C) :
    ∀ b ∈ bins, b.sum = C := by
  intro b hb
  by_contra hne
  have hlt : b.sum < C := lt_of_le_of_ne (hpack.sum_le b hb) hne
  have htot := hpack.sum_eq
  rw [hsum] at htot
  have hstrict : (bins.map List.sum).sum < bins.length * C := by
    have hle_all : ∀ x ∈ bins, x.sum ≤ C := hpack.sum_le
    clear hpack htot hsum hne
    induction bins with
    | nil => simp at hb
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      rcases List.mem_cons.mp hb with rfl | hmem
      · have htl : (tl.map List.sum).sum ≤ tl.length * C := by
          simpa [Nat.mul_comm] using List.sum_le_length_nsmul (tl.map List.sum) C
            (by simpa using fun x hx => hle_all x (List.mem_cons_of_mem _ hx))
        omega
      · have hhd : hd.sum ≤ C := hle_all hd List.mem_cons_self
        have htl := ih hmem (fun x hx => hle_all x (List.mem_cons_of_mem _ hx))
        omega
  omega

namespace UnaryBP

/-! ### Lifting `IsPacking` along `List.map` -/

private theorem exists_map_of_perm_map {α β : Type} (w : α → β) :
    ∀ {l₁ l₂ : List β}, l₁ ~ l₂ → ∀ (descs : List α), l₂ = descs.map w →
      ∃ d : List α, d.map w = l₁ ∧ d ~ descs := by
  intro l₁ l₂ hp
  induction hp with
  | nil =>
    intro descs h; cases descs with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons _ _ => simp at h
  | cons x _ ih =>
    intro descs h
    cases descs with
    | nil => simp at h
    | cons a ds =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, hmap⟩ := h
      obtain ⟨d', hd'_map, hd'_perm⟩ := ih ds hmap
      exact ⟨a :: d', by simp [hd'_map], hd'_perm.cons a⟩
  | swap x y l =>
    intro descs h
    rcases descs with _ | ⟨a, _ | ⟨b, ds⟩⟩
    · simp only [List.map_nil, reduceCtorEq] at h
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_false] at h
    · simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨b :: a :: ds, by simp, .swap a b ds⟩
  | trans _ _ ih₁ ih₂ =>
    intro descs h
    obtain ⟨d₂, hd₂_map, hd₂_perm⟩ := ih₂ descs h
    obtain ⟨d₁, hd₁_map, hd₁_perm⟩ := ih₁ d₂ hd₂_map.symm
    exact ⟨d₁, hd₁_map, hd₁_perm.trans hd₂_perm⟩

private theorem split_by_shapes {α β : Type} (w : α → β) :
    ∀ (bins : List (List β)) (d : List α), d.map w = bins.flatten →
      ∃ dbins : List (List α),
        dbins.length = bins.length ∧ dbins.map (List.map w) = bins ∧ dbins.flatten = d := by
  intro bins
  induction bins with
  | nil =>
    intro d h; cases d with
    | nil => exact ⟨[], rfl, rfl, rfl⟩
    | cons _ _ => simp at h
  | cons b bs ih =>
    intro d h
    simp only [List.flatten_cons] at h
    let d₁ := d.take b.length
    let d₂ := d.drop b.length
    have hd₁ : d₁.map w = b := by
      dsimp only [d₁]; rw [List.map_take, h, List.take_left]
    have hd₂ : d₂.map w = bs.flatten := by
      dsimp only [d₂]; rw [List.map_drop, h, List.drop_left]
    obtain ⟨dbs, hlen, hmap, hflat⟩ := ih d₂ hd₂
    refine ⟨d₁ :: dbs, by simp [hlen], by simp [hd₁, hmap], ?_⟩
    simp only [List.flatten_cons, hflat]
    exact List.take_append_drop b.length d

/-- Lift a bin packing of `descs.map w` to a descriptor-level partition `dbins` whose flattened
list is a permutation of `descs`. -/
theorem exists_descBins_of_perm {α β : Type} (w : α → β) {bins : List (List β)}
    {descs : List α} (hp : bins.flatten ~ descs.map w) :
    ∃ dbins : List (List α),
      dbins.length = bins.length ∧ dbins.map (List.map w) = bins ∧ dbins.flatten ~ descs := by
  obtain ⟨d, hd_map, hd_perm⟩ := exists_map_of_perm_map w hp descs rfl
  obtain ⟨dbins, hlen, hmap, hflat⟩ := split_by_shapes w bins d hd_map
  exact ⟨dbins, hlen, hmap, hflat ▸ hd_perm⟩

/-! ### Base-5 Carry-Free Bit Encodings and Mixed-Radix Injectivity -/

/-- `Nat.bits.getD` matches `Nat.testBit`. -/
theorem nat_bits_getD (n i : ℕ) : n.bits.getD i false = n.testBit i := by
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, Nat.testBit_bit_succ]
      exact ih i

/-- Bound `2 ^ n.size ≤ 2 * n + 1`. -/
theorem two_pow_size_le (n : ℕ) : 2 ^ n.size ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · have hs : 1 ≤ n.size := Nat.size_pos.mpr hn
    have hle : 2 ^ (n.size - 1) ≤ n := Nat.le_of_not_lt fun h => by
      have := Nat.size_le.mpr h; omega
    have heq : 2 ^ n.size = 2 * 2 ^ (n.size - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, Nat.pow_succ, Nat.mul_comm]
    omega

/-- Base-`5` encoding of the low `W` bits of `x`. -/
@[expose] def enc5 (W x : ℕ) : ℕ :=
  ((List.range W).map fun b => (if x.testBit b then 1 else 0) * 5 ^ b).sum

/-- Complement base-`5` encoding of the low `W` bits of `x`. -/
@[expose] def enc5Compl (W x : ℕ) : ℕ :=
  ((List.range W).map fun b => (if x.testBit b then 0 else 1) * 5 ^ b).sum

/-- All-ones base-`5` word of width `W`: `∑_{b < W} 5 ^ b`. -/
@[expose] def ones5 (W : ℕ) : ℕ :=
  ((List.range W).map fun b => 5 ^ b).sum

/-- Geometric sum identity `4 * ones5 W + 1 = 5 ^ W`. -/
theorem four_mul_ones5_add_one (W : ℕ) : 4 * ones5 W + 1 = 5 ^ W := by
  induction W with
  | zero => simp [ones5]
  | succ W ih =>
    simp only [ones5, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Nat.pow_succ]
    unfold ones5 at ih
    omega

/-- Strict upper bound `ones5 W < 5 ^ W`. -/
theorem ones5_lt_five_pow (W : ℕ) : ones5 W < 5 ^ W := by
  have := four_mul_ones5_add_one W
  omega

/-- Complementary encodings sum to `ones5 W`. -/
theorem enc5_add_enc5Compl (W x : ℕ) : enc5 W x + enc5Compl W x = ones5 W := by
  induction W with
  | zero => simp [enc5, enc5Compl, ones5]
  | succ W ih =>
    simp only [enc5, enc5Compl, ones5, List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    unfold enc5 enc5Compl ones5 at ih
    cases x.testBit W <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, one_mul, zero_mul] <;> omega

/-- Strict upper bound `enc5 W x < 5 ^ W`. -/
theorem enc5_lt_five_pow (W x : ℕ) : enc5 W x < 5 ^ W := by
  have := enc5_add_enc5Compl W x
  have := ones5_lt_five_pow W
  omega

/-- Strict upper bound `enc5Compl W x < 5 ^ W`. -/
theorem enc5Compl_lt_five_pow (W x : ℕ) : enc5Compl W x < 5 ^ W := by
  have := enc5_add_enc5Compl W x
  have := ones5_lt_five_pow W
  omega

/-- Any `W`-digit base-`R` integer is strictly less than `R ^ W`. -/
theorem baseR_sum_lt {R : ℕ} (hR : 1 ≤ R) :
    ∀ (W : ℕ) (h : ℕ → ℕ), (∀ b < W, h b < R) →
      ((List.range W).map fun b => h b * R ^ b).sum < R ^ W := by
  intro W
  induction W with
  | zero => intro _ _; simp
  | succ m ihm =>
    intro h hh
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Nat.pow_succ]
    have hm1 := ihm h fun b hb => hh b (Nat.lt_succ_of_lt hb)
    have hm2 : h m ≤ R - 1 := Nat.le_sub_one_of_lt (hh m (Nat.lt_succ_self m))
    have hm3 := Nat.mul_le_mul_right (R ^ m) hm2
    have hpos : 1 ≤ R ^ m := Nat.one_le_pow m R hR
    nlinarith [Nat.sub_add_cancel hR]

/-- Base-`R` digit uniqueness when every digit is strictly less than `R`. -/
theorem baseR_unique {R : ℕ} (hR : 1 ≤ R) :
    ∀ (W : ℕ) {f g : ℕ → ℕ},
      (∀ b < W, f b < R) → (∀ b < W, g b < R) →
      ((List.range W).map fun b => f b * R ^ b).sum =
        ((List.range W).map fun b => g b * R ^ b).sum →
      ∀ b < W, f b = g b := by
  intro W
  induction W with
  | zero => intro _ _ _ _ _ _ hb; omega
  | succ W ih =>
    intro f g hf hg heq
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton] at heq
    have hlt_f := baseR_sum_lt hR W f fun b hb => hf b (Nat.lt_succ_of_lt hb)
    have hlt_g := baseR_sum_lt hR W g fun b hb => hg b (Nat.lt_succ_of_lt hb)
    have htop : f W = g W := by
      by_contra hne
      rcases lt_trichotomy (f W) (g W) with hlt | h | hgt
      · have h1 : (f W + 1) * R ^ W ≤ g W * R ^ W := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · exact hne h
      · have h1 : (g W + 1) * R ^ W ≤ f W * R ^ W := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hlow : ((List.range W).map fun b => f b * R ^ b).sum =
        ((List.range W).map fun b => g b * R ^ b).sum := by
      rw [htop] at heq; omega
    intro b hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        (fun i hi => hg i (Nat.lt_succ_of_lt hi)) hlow b hlt
    · exact htop

/-- Linearity of base-`R` digit sums. -/
theorem baseR_sum_add (R W : ℕ) (f g : ℕ → ℕ) :
    ((List.range W).map fun b => (f b + g b) * R ^ b).sum =
      ((List.range W).map fun b => f b * R ^ b).sum +
        ((List.range W).map fun b => g b * R ^ b).sum := by
  induction W with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
    rw [Nat.add_mul]; omega

/-- Single-digit base-`R` evaluation. -/
theorem baseR_single (R W idx val : ℕ) (hidx : idx < W) :
    ((List.range W).map fun t => (if t = idx then val else 0) * R ^ t).sum =
      val * R ^ idx := by
  induction W with
  | zero => omega
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | rfl
    · rw [ih hlt, ite_eq_right (Nat.ne_of_gt hlt), Nat.zero_mul, Nat.add_zero]
    · have hz : ((List.range idx).map fun t => (if t = idx then val else 0) * R ^ t).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
          simp [Nat.ne_of_lt (List.mem_range.mp ht)]
      rw [hz]; simp

/-- Dual-rail synchronization lemma in base `5`: if `δ b ∈ {0, 1}` for each `b < W`,
`enc5 W x + ∑ δ_b 5^b = ones5 W`, and `enc5Compl W y + ∑ (1 - δ_b) 5^b = ones5 W` for
`x, y < 2 ^ W`, then `x = y`. -/
theorem eq_of_enc5_dual_sync {W x y : ℕ} {δ : ℕ → ℕ}
    (hx : x < 2 ^ W) (hy : y < 2 ^ W) (hδ : ∀ b < W, δ b ≤ 1)
    (h1 : enc5 W x + ((List.range W).map fun b => δ b * 5 ^ b).sum = ones5 W)
    (h2 : enc5Compl W y + ((List.range W).map fun b => (1 - δ b) * 5 ^ b).sum = ones5 W) :
    x = y := by
  unfold enc5 ones5 at h1
  rw [← baseR_sum_add] at h1
  have h1' : ((List.range W).map fun b => ((if x.testBit b then 1 else 0) + δ b) * 5 ^ b).sum =
      ((List.range W).map fun b => 1 * 5 ^ b).sum := by simpa using h1
  have hbit1 := baseR_unique (R := 5) (by decide) W
    (fun b hb => by have := hδ b hb; split_ifs <;> omega) (fun _ _ => by decide) h1'
  unfold enc5Compl ones5 at h2
  rw [← baseR_sum_add] at h2
  have h2' :
      ((List.range W).map fun b => ((if y.testBit b then 0 else 1) + (1 - δ b)) * 5 ^ b).sum =
      ((List.range W).map fun b => 1 * 5 ^ b).sum := by simpa using h2
  have hbit2 := baseR_unique (R := 5) (by decide) W
    (fun b hb => by have := hδ b hb; split_ifs <;> omega) (fun _ _ => by decide) h2'
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < W
  · have e1 := hbit1 b hb
    have e2 := hbit2 b hb
    have hd := hδ b hb
    cases hx_b : x.testBit b <;> cases hy_b : y.testBit b <;> simp_all
  · have hge : W ≤ b := Nat.le_of_not_lt hb
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hge)),
      Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) hge))]

/-- Mixed-radix packing of three data slots `(a, b, e)` with radices `(BA, BB)`. -/
@[expose] def packData (BA BB a b e : ℕ) : ℕ :=
  a + BA * (b + BB * e)

/-- Strict upper bound on `packData`. -/
theorem packData_lt {BA BB BE a b e : ℕ} (ha : a < BA) (hb : b < BB) (he : e < BE) :
    packData BA BB a b e < BA * BB * BE := by
  unfold packData
  have h1 : b + BB * e < BB * BE := by
    have : BB * (e + 1) ≤ BB * BE := Nat.mul_le_mul_left BB he
    nlinarith
  have h2 : BA * (b + BB * e + 1) ≤ BA * (BB * BE) := Nat.mul_le_mul_left BA h1
  nlinarith

/-- Injectivity of `packData` on bounded slots. -/
theorem packData_inj {BA BB a₁ b₁ e₁ a₂ b₂ e₂ : ℕ}
    (ha₁ : a₁ < BA) (hb₁ : b₁ < BB) (ha₂ : a₂ < BA) (hb₂ : b₂ < BB)
    (heq : packData BA BB a₁ b₁ e₁ = packData BA BB a₂ b₂ e₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ e₁ = e₂ := by
  have hBA : 0 < BA := by omega
  have hBB : 0 < BB := by omega
  unfold packData at heq
  have hmodA : (a₁ + BA * (b₁ + BB * e₁)) % BA = (a₂ + BA * (b₂ + BB * e₂)) % BA :=
    congrArg (· % BA) heq
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmodA
  subst hmodA
  have hmid : b₁ + BB * e₁ = b₂ + BB * e₂ :=
    Nat.eq_of_mul_eq_mul_left hBA (Nat.add_left_cancel heq)
  have hmodB : (b₁ + BB * e₁) % BB = (b₂ + BB * e₂) % BB := congrArg (· % BB) hmid
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hb₁, Nat.mod_eq_of_lt hb₂] at hmodB
  subst hmodB
  exact ⟨rfl, rfl, Nat.eq_of_mul_eq_mul_left hBB (Nat.add_left_cancel hmid)⟩

/-- Linearity of `packData` over list sums. -/
theorem sum_map_packData {α : Type} (BA BB : ℕ) (l : List α) (fa fb fe : α → ℕ) :
    (l.map fun x => packData BA BB (fa x) (fb x) (fe x)).sum =
      packData BA BB (l.map fa).sum (l.map fb).sum (l.map fe).sum := by
  induction l with
  | nil => simp [packData]
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    unfold packData
    ring

/-! ### Key Parameterized Arithmetic Bounds -/

/-- Parameterized FPT bound `(x + 1) ^ M ≤ M ^ M * 2 ^ x`. -/
theorem add_one_pow_le_pow_mul_two_pow (x M : ℕ) (hM : 1 ≤ M) :
    (x + 1) ^ M ≤ M ^ M * 2 ^ x := by
  let u := x / M
  have hmu : u * M ≤ x := Nat.div_mul_le_self x M
  have hlt : x < M * (u + 1) := Nat.lt_mul_div_succ x hM
  have hu2 : u + 1 ≤ 2 ^ u := Nat.succ_le_of_lt u.lt_two_pow_self
  have hx_le : x + 1 ≤ M * 2 ^ u := (Nat.succ_le_of_lt hlt).trans (Nat.mul_le_mul_left M hu2)
  calc (x + 1) ^ M
      ≤ (M * 2 ^ u) ^ M := Nat.pow_le_pow_left hx_le M
    _ = M ^ M * (2 ^ u) ^ M := Nat.mul_pow M (2 ^ u) M
    _ = M ^ M * 2 ^ (u * M) := by rw [← Nat.pow_mul]
    _ ≤ M ^ M * 2 ^ x := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmu)

/-- Polynomial bound `5 ^ n.size ≤ 8 * (n + 1) ^ 3`. -/
theorem five_pow_size_le (n : ℕ) : 5 ^ n.size ≤ 8 * (n + 1) ^ 3 := by
  have h2 : 2 ^ n.size ≤ 2 * (n + 1) := by have := two_pow_size_le n; omega
  calc 5 ^ n.size
      ≤ 8 ^ n.size := Nat.pow_le_pow_left (by decide) _
    _ = (2 ^ n.size) ^ 3 := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ (2 * (n + 1)) ^ 3 := Nat.pow_le_pow_left h2 3
    _ = 8 * (n + 1) ^ 3 := by ring

/-! ### Combinatorial Indexing of Half-Edges, Undirected Pairs, and Chain Links -/

/-- `r`-th neighbor of `i` in `{0, …, k - 1} \ {i}`. -/
@[expose] def nbrAt (i r : ℕ) : ℕ :=
  if r < i then r else r + 1

/-- Rank of neighbor `j ≠ i` among `{0, …, k - 1} \ {i}`. -/
@[expose] def nbrRank (i j : ℕ) : ℕ :=
  if j < i then j else j - 1

/-- Left inverse `nbrAt i (nbrRank i j) = j` for `i ≠ j`. -/
theorem nbrAt_nbrRank {i j : ℕ} (hne : i ≠ j) : nbrAt i (nbrRank i j) = j := by
  unfold nbrAt nbrRank; split_ifs <;> omega

/-- Right inverse `nbrRank i (nbrAt i r) = r`. -/
theorem nbrRank_nbrAt (i r : ℕ) : nbrRank i (nbrAt i r) = r := by
  unfold nbrAt nbrRank; split_ifs <;> omega

/-- Upper bound `nbrAt i r < k` when `r < k - 1`. -/
theorem nbrAt_lt {k i r : ℕ} (hr : r < k - 1) : nbrAt i r < k := by
  unfold nbrAt; split_ifs <;> omega

/-- `nbrAt i r ≠ i`. -/
theorem nbrAt_ne (i r : ℕ) : nbrAt i r ≠ i := by
  unfold nbrAt; split_ifs <;> omega

/-- Upper bound `nbrRank i j < k - 1` for `i, j < k` with `i ≠ j`. -/
theorem nbrRank_lt {k i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    nbrRank i j < k - 1 := by
  unfold nbrRank; split_ifs <;> omega

/-- Directed half-edge index `d ∈ {0, …, k * (k - 1) - 1}` for ordered pair `(i, j)`. -/
@[expose] def dirIdx (k i j : ℕ) : ℕ :=
  i * (k - 1) + nbrRank i j

/-- Upper bound `dirIdx k i j < k * (k - 1)`. -/
theorem dirIdx_lt {k i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    dirIdx k i j < k * (k - 1) := by
  have hr := nbrRank_lt hi hj hne
  unfold dirIdx
  calc i * (k - 1) + nbrRank i j
      < i * (k - 1) + (k - 1) := by omega
    _ = (i + 1) * (k - 1) := by ring
    _ ≤ k * (k - 1) := Nat.mul_le_mul_right _ hi

/-- Quotient projection `dirIdx k i j / (k - 1) = i`. -/
theorem dirIdx_div {k i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    dirIdx k i j / (k - 1) = i := by
  have hr := nbrRank_lt hi hj hne
  have hk1 : 0 < k - 1 := by omega
  unfold dirIdx
  rw [Nat.mul_comm i (k - 1), Nat.mul_add_div hk1, Nat.div_eq_of_lt hr, Nat.add_zero]

/-- Remainder projection `dirIdx k i j % (k - 1) = nbrRank i j`. -/
theorem dirIdx_mod {k i j : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j) :
    dirIdx k i j % (k - 1) = nbrRank i j := by
  have hr := nbrRank_lt hi hj hne
  unfold dirIdx
  rw [Nat.mul_comm i (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Canonical list of unordered pairs `(i, j)` with `0 ≤ i < j < k`. -/
@[expose] def undirPairsList (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun i =>
    ((List.range k).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Membership characterization for `undirPairsList k`. -/
theorem mem_undirPairsList_iff {k i j : ℕ} :
    (i, j) ∈ undirPairsList k ↔ i < j ∧ j < k := by
  simp only [undirPairsList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨a, _, b, ⟨hb, hab⟩, h1, h2⟩
    subst h1; subst h2; exact ⟨hab, hb⟩
  · rintro ⟨hij, hjk⟩
    exact ⟨i, hij.trans hjk, j, ⟨hjk, hij⟩, rfl, rfl⟩

/-- `undirPairsList k` has no duplicates. -/
theorem nodup_undirPairsList (k : ℕ) : (undirPairsList k).Nodup := by
  unfold undirPairsList
  refine List.nodup_flatMap.mpr ⟨fun i _ => ?_, ?_⟩
  · exact ((List.nodup_range).filter _).map fun a b h => by injection h
  · refine List.nodup_range.pairwise_of_forall_ne fun i _ j _ hne => ?_
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hp₁ hp₂
    simp only [List.mem_map, List.mem_filter, List.mem_range] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, heq⟩ := hp₂
    injection heq with h1 _
    exact hne h1.symm

/-- Coarse upper bound `(undirPairsList k).length ≤ k * k`. -/
theorem undirPairsList_length_le (k : ℕ) : (undirPairsList k).length ≤ k * k := by
  unfold undirPairsList
  have h1 : ∀ i,
      (((List.range k).filter fun j => decide (i < j)).map fun j => (i, j)).length ≤ k := by
    intro i; simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have haux : ∀ (l : List ℕ),
      (l.flatMap fun i =>
        ((List.range k).filter fun j => decide (i < j)).map fun j => (i, j)).length
        ≤ l.length * k := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hx := h1 x; omega
  simpa using haux (List.range k)

/-- Exact double-counting identity `2 * (undirPairsList k).length = k * (k - 1)`. -/
theorem two_mul_undirPairsList_length (k : ℕ) :
    2 * (undirPairsList k).length = k * (k - 1) := by
  classical
  let Slt := (Finset.range k ×ˢ Finset.range k).filter fun p => p.1 < p.2
  let Sgt := (Finset.range k ×ˢ Finset.range k).filter fun p => p.2 < p.1
  have hcard_undir : (undirPairsList k).length = Slt.card := by
    rw [← List.toFinset_card_of_nodup (nodup_undirPairsList k)]
    congr 1; ext ⟨i, j⟩
    simp only [Slt, List.mem_toFinset, mem_undirPairsList_iff, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range]
    omega
  have hcard_dir : k * (k - 1) =
      ((Finset.range k ×ˢ Finset.range k).filter fun p => p.1 ≠ p.2).card := by
    have hpart : (Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 ≠ p.2) =
        (Finset.range k).biUnion fun i => ((Finset.range k).erase i).map
          ⟨fun j => (i, j), fun _ _ h => by injection h⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hi, hj⟩, hne⟩; exact ⟨i, hi, j, ⟨hne.symm, hj⟩, rfl⟩
      · rintro ⟨a, ha, b, ⟨hne, hb⟩, h⟩
        injection h with h1 h2; subst h1; subst h2; exact ⟨⟨ha, hb⟩, hne.symm⟩
    rw [hpart, Finset.card_biUnion]
    · have hconst : ∀ i ∈ Finset.range k,
          (((Finset.range k).erase i).map
            ⟨fun j => (i, j), fun _ _ h => by injection h⟩).card = k - 1 := by
        intro i hi; rw [Finset.card_map, Finset.card_erase_of_mem hi, Finset.card_range]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, smul_eq_mul]
    · intro x _ y _ hxy; refine Finset.disjoint_left.mpr fun p hpx hpy => hxy ?_
      simp only [Finset.mem_map] at hpx hpy
      obtain ⟨_, _, rfl⟩ := hpx; obtain ⟨_, _, heq⟩ := hpy
      injection heq with h _; exact h.symm
  have hunion : ((Finset.range k ×ˢ Finset.range k).filter fun p => p.1 ≠ p.2) = Slt ∪ Sgt := by
    ext ⟨i, j⟩; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨h, hne⟩ => (lt_or_gt_of_ne hne).elim (fun h1 => .inl ⟨h, h1⟩)
      (fun h2 => .inr ⟨h, h2⟩), fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h1, Nat.ne_of_lt h2⟩)
      (fun ⟨h1, h2⟩ => ⟨h1, Nat.ne_of_gt h2⟩)⟩
  have hdisj : Disjoint Slt Sgt := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 => by
    simp only [Slt, Sgt, Finset.mem_filter] at h1 h2; omega
  have hswap : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro ⟨i, j⟩ h; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; injection h with h1 h2; subst h1 h2; rfl
    · intro ⟨i, j⟩ h; refine ⟨(j, i), ?_, rfl⟩
      simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  rw [hcard_undir, hcard_dir, hunion, Finset.card_union_of_disjoint hdisj, hswap]; omega

/-- Slot-A contribution of a half-edge at rank `r` (out of `d`) with endpoint `u`. -/
@[expose] def slotAVal (L r d u : ℕ) : ℕ :=
  if r % 2 = 0 then (if r + 1 < d then enc5 L u else 0) else enc5Compl L u

/-- Slot-B contribution of a half-edge at rank `r` (out of `d`) with endpoint `u`. -/
@[expose] def slotBVal (L r d u : ℕ) : ℕ :=
  if r % 2 = 1 then (if r + 1 < d then enc5 L u else 0) else (if 0 < r then enc5Compl L u else 0)

/-- Target load of Slot A for rank `r` (out of `d`). -/
@[expose] def slotATarget (L r d : ℕ) : ℕ :=
  if r % 2 = 0 then (if r + 1 < d then ones5 L else 0) else ones5 L

/-- Target load of Slot B for rank `r` (out of `d`). -/
@[expose] def slotBTarget (L r d : ℕ) : ℕ :=
  if r % 2 = 1 then (if r + 1 < d then ones5 L else 0) else (if 0 < r then ones5 L else 0)

/-- Upper bound `slotAVal L r d u < 5 ^ L`. -/
theorem slotAVal_lt (L r d u : ℕ) : slotAVal L r d u < 5 ^ L := by
  unfold slotAVal; split_ifs
  · exact enc5_lt_five_pow L u
  · exact Nat.one_le_pow L 5 (by decide)
  · exact enc5Compl_lt_five_pow L u

/-- Upper bound `slotBVal L r d u < 5 ^ L`. -/
theorem slotBVal_lt (L r d u : ℕ) : slotBVal L r d u < 5 ^ L := by
  unfold slotBVal; split_ifs
  · exact enc5_lt_five_pow L u
  · exact Nat.one_le_pow L 5 (by decide)
  · exact enc5Compl_lt_five_pow L u
  · exact Nat.one_le_pow L 5 (by decide)

/-- Upper bound `slotATarget L r d < 5 ^ L`. -/
theorem slotATarget_lt (L r d : ℕ) : slotATarget L r d < 5 ^ L := by
  unfold slotATarget; split_ifs
  · exact ones5_lt_five_pow L
  · exact Nat.one_le_pow L 5 (by decide)
  · exact ones5_lt_five_pow L

/-- Upper bound `slotBTarget L r d < 5 ^ L`. -/
theorem slotBTarget_lt (L r d : ℕ) : slotBTarget L r d < 5 ^ L := by
  unfold slotBTarget; split_ifs
  · exact ones5_lt_five_pow L
  · exact Nat.one_le_pow L 5 (by decide)
  · exact ones5_lt_five_pow L
  · exact Nat.one_le_pow L 5 (by decide)

/-! ### Canonical Trivial Instances, Descriptors, and Pure Construction -/

/-- Canonical tight yes-instance `⟨[1], 1, 1⟩`. -/
@[expose] def yesBP : UnaryBinPackingInstance := ⟨[1], 1, 1⟩

/-- Canonical tight no-instance `⟨[3, 1], 2, 2⟩`. -/
@[expose] def noBP : UnaryBinPackingInstance := ⟨[3, 1], 2, 2⟩

/-- `yesBP ∈ ExactUnaryBinPacking`. -/
theorem yesBP_mem : yesBP ∈ ExactUnaryBinPacking := by
  refine ⟨⟨[[1]], rfl, ⟨by simp [yesBP], ?_⟩⟩, by decide, by decide, ?_, by decide⟩
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb; decide
  · intro s hs; simp only [yesBP, List.mem_singleton] at hs; subst hs; decide

/-- `noBP ∉ UnaryBinPacking`. -/
theorem noBP_notMem_unary : noBP ∉ UnaryBinPacking := by
  rintro ⟨B, _, hpack⟩
  have hle := hpack.le_of_mem (a := 3) (by simp [noBP])
  simp [noBP] at hle

/-- `noBP ∉ ExactUnaryBinPacking`. -/
theorem noBP_notMem : noBP ∉ ExactUnaryBinPacking :=
  fun h => noBP_notMem_unary h.1

/-- Canonical list of undirected edges `(u, v)` (`0 ≤ u < v < n`) in `G.distinctVertices`. -/
@[expose] def canonicalEdgePairs (G : Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let n := V.length
  ((List.range n).flatMap fun u => (List.range n).map fun v => (u, v)).filter fun p =>
    decide (p.1 < p.2) && G.adjBool (V.getD p.1 0) (V.getD p.2 0)

/-- Membership characterization of `canonicalEdgePairs G`. -/
theorem mem_canonicalEdgePairs_iff {G : Graph} {u v : ℕ} :
    (u, v) ∈ canonicalEdgePairs G ↔
      u < v ∧ v < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) := by
  simp only [canonicalEdgePairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a, _, b, hb, h1, h2⟩, huv, hadj⟩
    subst h1; subst h2; exact ⟨huv, hb, hadj⟩
  · rintro ⟨huv, hv, hadj⟩
    exact ⟨⟨u, huv.trans hv, v, hv, rfl, rfl⟩, huv, hadj⟩

/-- Upper bound `(canonicalEdgePairs G).length ≤ n ^ 2`. -/
theorem canonicalEdgePairs_length_le (G : Graph) :
    (canonicalEdgePairs G).length ≤ G.distinctVertices.length * G.distinctVertices.length := by
  unfold canonicalEdgePairs
  refine (List.length_filter_le _ _).trans ?_
  have haux : ∀ (n : ℕ) (l : List ℕ),
      (l.flatMap fun u => (List.range n).map fun v => (u, v)).length = l.length * n := by
    intro n l; induction l with
    | nil => simp
    | cons _ xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul]; omega
  have h := haux G.distinctVertices.length (List.range G.distinctVertices.length)
  rw [List.length_range] at h
  exact h.le

/-- Number of synchronization items required in an active half-edge bin of rank `r`. -/
@[expose] def activeSyncCount (k L Le r : ℕ) : ℕ :=
  Le + (if 0 < r then L else 0) + (if r + 1 < k - 1 then L else 0)

/-- Base-`Rtag` routing tag sum for active half-edge bin `d`. -/
@[expose] def targetTagVal (k L Le Rtag d : ℕ) : ℕ :=
  let D := k * (k - 1)
  let P := (undirPairsList k).length
  let i := d / (k - 1)
  let r := d % (k - 1)
  let j := nbrAt i r
  let p := (undirPairsList k).idxOf (min i j, max i j)
  Rtag ^ d + Le * Rtag ^ (D + p) +
    (if 0 < r then L * Rtag ^ (D + P + (i * (k - 2) + (r - 1))) else 0) +
    (if r + 1 < k - 1 then L * Rtag ^ (D + P + (i * (k - 2) + r)) else 0)

/-- Structured item descriptors for `buildCoreBP`. -/
inductive ItemDesc where
  /-- Bin-identifying filler for active half-edge bin `d`. -/
  | actFiller (d : ℕ)
  /-- Bin-identifying filler for the garbage bin. -/
  | gbFiller
  /-- Candidate edge choice `e` for half-edge `d`. -/
  | edgeItem (d e : ℕ)
  /-- Edge-index synchronization item for undirected pair `p`, bit `b`, polarity `pol`. -/
  | edgeSync (p b : ℕ) (pol : Bool)
  /-- Vertex-chain synchronization item for chain link `c`, bit `b`, polarity `pol`. -/
  | linkSync (c b : ℕ) (pol : Bool)
  deriving DecidableEq, Repr

/-- Whether an `ItemDesc` is a bin-identifying filler. -/
@[expose] def ItemDesc.isFiller : ItemDesc → Bool
  | .actFiller _ => true
  | .gbFiller => true
  | _ => false

/-- Whether an `ItemDesc` is an edge choice item. -/
@[expose] def ItemDesc.isEdgeItem : ItemDesc → Bool
  | .edgeItem _ _ => true
  | _ => false

/-- Whether an `ItemDesc` is an edge- or link-synchronization item. -/
@[expose] def ItemDesc.isSync : ItemDesc → Bool
  | .edgeSync _ _ _ => true
  | .linkSync _ _ _ => true
  | _ => false

/-- Canonical enumeration of all non-filler descriptors. -/
@[expose] def allNonFillerDescs (D m P Le C L : ℕ) : List ItemDesc :=
  ((List.range D).flatMap fun d => (List.range m).map fun e => ItemDesc.edgeItem d e) ++
  ((List.range P).flatMap fun p =>
    (List.range Le).flatMap fun b => [.edgeSync p b true, .edgeSync p b false]) ++
  ((List.range C).flatMap fun c =>
    (List.range L).flatMap fun b => [.linkSync c b true, .linkSync c b false])

/-- Canonical enumeration of all descriptors (fillers + non-fillers). -/
@[expose] def allDescsList (D m P Le C L : ℕ) : List ItemDesc :=
  ((List.range D).map ItemDesc.actFiller) ++ [.gbFiller] ++ allNonFillerDescs D m P Le C L

/-- Membership characterization for `allNonFillerDescs`. -/
theorem mem_allNonFillerDescs_iff {D m P Le C L : ℕ} {x : ItemDesc} :
    x ∈ allNonFillerDescs D m P Le C L ↔
      (∃ d < D, ∃ e < m, x = .edgeItem d e) ∨
      (∃ p < P, ∃ b < Le, ∃ pol : Bool, x = .edgeSync p b pol) ∨
      (∃ c < C, ∃ b < L, ∃ pol : Bool, x = .linkSync c b pol) := by
  simp only [allNonFillerDescs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨d, hd, e, he, rfl⟩ | ⟨p, hp, b, hb, rfl | rfl⟩) | ⟨c, hc, b, hb, rfl | rfl⟩)
    · exact .inl ⟨d, hd, e, he, rfl⟩
    · exact .inr (.inl ⟨p, hp, b, hb, true, rfl⟩)
    · exact .inr (.inl ⟨p, hp, b, hb, false, rfl⟩)
    · exact .inr (.inr ⟨c, hc, b, hb, true, rfl⟩)
    · exact .inr (.inr ⟨c, hc, b, hb, false, rfl⟩)
  · rintro (⟨d, hd, e, he, rfl⟩ | ⟨p, hp, b, hb, pol, rfl⟩ | ⟨c, hc, b, hb, pol, rfl⟩)
    · exact .inl (.inl ⟨d, hd, e, he, rfl⟩)
    · cases pol <;> [exact .inl (.inr ⟨p, hp, b, hb, .inr rfl⟩);
        exact .inl (.inr ⟨p, hp, b, hb, .inl rfl⟩)]
    · cases pol <;> [exact .inr ⟨c, hc, b, hb, .inr rfl⟩;
        exact .inr ⟨c, hc, b, hb, .inl rfl⟩]

/-- Membership characterization for `allDescsList`. -/
theorem mem_allDescsList_iff {D m P Le C L : ℕ} {x : ItemDesc} :
    x ∈ allDescsList D m P Le C L ↔
      (∃ d < D, x = .actFiller d) ∨ x = .gbFiller ∨ x ∈ allNonFillerDescs D m P Le C L := by
  simp only [allDescsList, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  constructor
  · rintro ((⟨d, hd, rfl⟩ | rfl) | hnf)
    · exact .inl ⟨d, hd, rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr hnf)
  · rintro (⟨d, hd, rfl⟩ | rfl | hnf)
    · exact .inl (.inl ⟨d, hd, rfl⟩)
    · exact .inl (.inr rfl)
    · exact .inr hnf

/-- `allDescsList` has no duplicate descriptors. -/
theorem nodup_allDescsList (D m P Le C L : ℕ) :
    (allDescsList D m P Le C L).Nodup := by
  have h1 : ((List.range D).map ItemDesc.actFiller).Nodup :=
    List.nodup_range.map fun _ _ h => by injection h
  have h2 : ([ItemDesc.gbFiller]).Nodup := List.nodup_singleton _
  have h3 : ((List.range D).flatMap fun d =>
      (List.range m).map fun e => ItemDesc.edgeItem d e).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => List.nodup_range.map fun _ _ h => by injection h, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun d₁ _ d₂ _ hne => ?_
    change List.Disjoint _ _; rw [List.disjoint_left]
    intro x hx₁ hx₂; simp only [List.mem_map] at hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, h⟩ := hx₂; injection h with h'; exact hne h'.symm
  have hpair_nodup : ∀ (mk : ℕ → ℕ → Bool → ItemDesc),
      (∀ a₁ b₁ p₁ a₂ b₂ p₂, mk a₁ b₁ p₁ = mk a₂ b₂ p₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ p₁ = p₂) →
      ∀ A B, ((List.range A).flatMap fun a =>
        (List.range B).flatMap fun b => [mk a b true, mk a b false]).Nodup := by
    intro mk hinj A B
    refine List.nodup_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
    · refine List.nodup_flatMap.mpr ⟨fun b _ => ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_self, and_true]
        intro h; exact Bool.noConfusion (hinj _ _ _ _ _ _ h).2.2
      · refine List.nodup_range.pairwise_of_forall_ne fun b₁ _ b₂ _ hne => ?_
        change List.Disjoint _ _; rw [List.disjoint_left]
        intro x hx₁ hx₂; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
          exact hne (hinj _ _ _ _ _ _ h).2.1
    · refine List.nodup_range.pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
      change List.Disjoint _ _; rw [List.disjoint_left]
      intro x hx₁ hx₂
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      obtain ⟨_, _, rfl | rfl⟩ := hx₁ <;> obtain ⟨_, _, h | h⟩ := hx₂ <;>
        exact hne (hinj _ _ _ _ _ _ h).1
  have h4 := hpair_nodup ItemDesc.edgeSync
    (fun _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩) P Le
  have h5 := hpair_nodup ItemDesc.linkSync
    (fun _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩) C L
  unfold allDescsList allNonFillerDescs
  refine List.Nodup.append (List.Nodup.append h1 h2 ?_)
    (List.Nodup.append (List.Nodup.append h3 h4 ?_) h5 ?_) ?_
  · rw [List.disjoint_left]; intro x hx hy; simp only [List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx; simp at hy
  · rw [List.disjoint_left]; intro x hx hy
    simp only [List.mem_flatMap, List.mem_map] at hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hy
    obtain ⟨_, _, _, _, rfl⟩ := hx; obtain ⟨_, _, _, _, h | h⟩ := hy <;> cases h
  · rw [List.disjoint_left]; intro x hx hy
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    obtain ⟨_, _, _, _, h | h⟩ := hy <;> subst h <;>
      rcases hx with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h | h⟩ <;> cases h
  · rw [List.disjoint_left]; intro x hx hy
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx
    have hnf := mem_allNonFillerDescs_iff.mp hy
    rcases hx with ⟨_, _, rfl⟩ | rfl <;> rcases hnf with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ |
      ⟨_, _, _, _, _, h⟩ <;> cases h

/-- Pure specification of the nontrivial (`3 ≤ k ≤ n`, `k * (k - 1) / 2 ≤ m`) reduction instance. -/
@[expose] def buildCoreBP (k n : ℕ) (pairs : List (ℕ × ℕ)) : UnaryBinPackingInstance :=
  let m := pairs.length
  let L := n.size
  let Le := m.size
  let D := k * (k - 1)
  let P := (undirPairsList k).length
  let C := k * (k - 2)
  let Mtag := D + P + C
  let Rtag := 2 * L + Le + 4
  let BA := Rtag * 5 ^ L
  let BB := Rtag * 5 ^ L
  let BE := Rtag * 5 ^ Le
  let Mdata := BA * BB * BE
  let Mlow := Rtag ^ Mtag * Mdata
  let Nsync := P * (2 * Le) + C * (2 * L)
  let Wsync := (Nsync + 2) * Mlow
  let Wedge := (D + 2) * (Nsync + 2) * Wsync
  let nonFillerWeight : ItemDesc → ℕ
    | .edgeItem d e =>
        let i := d / (k - 1)
        let r := d % (k - 1)
        let j := nbrAt i r
        let uv := pairs.getD e (0, 0)
        let u := if i < j then uv.1 else uv.2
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
  ⟨(allDescsList D m P Le C L).map weight, D + 1, B⟩

/-- Full reduction from `CliqueInstance` to `UnaryBinPackingInstance`. -/
@[expose] def cliqueToExactBP (x : CliqueInstance) : UnaryBinPackingInstance :=
  let n := x.graph.distinctVertices.length
  let pairs := canonicalEdgePairs x.graph
  let m := pairs.length
  if x.m = 0 then yesBP
  else if x.m = 1 then (if 1 ≤ n then yesBP else noBP)
  else if x.m = 2 then (if 1 ≤ m then yesBP else noBP)
  else if decide (n < x.m) || decide (m < x.m * (x.m - 1) / 2) then noBP
  else buildCoreBP x.m n pairs

end UnaryBP

end CslibFrontier.Complexity
