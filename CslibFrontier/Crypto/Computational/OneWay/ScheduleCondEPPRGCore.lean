module

public import CslibFrontier.Crypto.Computational.OneWay.CondEPPRG
public import CslibFrontier.Crypto.Computational.GeneratorReindex
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Probability.Entropy.BitString
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordReduction
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# Core Construction and Entropy Preservation for Schedule-Indexed CondEP-PRGs

This module provides the deterministic conditional entropy-preserving generator construction,
seed-packing embeddings, linear-hash prefix helpers (including `wordHash_ofFn_prefix`),
leftover-hash statistical distance bounds, and conditional Shannon entropy preservation used to
prove schedule-indexed pseudorandomness in `ScheduleCondEPPRG.lean`.
-/

public section

namespace CslibFrontier.Crypto.ScheduleCondEPPRG

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.BitString Filter
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Shared arithmetic and helper bounds -/

theorem uniformOfFintype_bitString_toReal (k : ℕ) (x : BitString k) :
    (PMF.uniformOfFintype (BitString k) x).toReal = ((2 : ℝ) ^ k)⁻¹ := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

theorem uniformOfFintype_bool_toReal (b : Bool) :
    (PMF.uniformOfFintype Bool b).toReal = 1 / 2 := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, one_div]

theorem sum_uniformOfFinset_le_mul_uniformOfFintype {n : ℕ}
    (S : Finset (BitString n)) (hS : S.Nonempty) (hdense : 2 ^ n ≤ (n + 1) * S.card)
    (G : BitString n → ℝ) (hG : ∀ x, 0 ≤ G x) :
    ∑ x : BitString n, (PMF.uniformOfFinset S hS x).toReal * G x ≤
      (n + 1 : ℝ) * ∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal * G x := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (hG x)
    rw [PMF.uniformOfFinset_apply, uniformOfFintype_bitString_toReal]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_eq_one_div, inv_eq_one_div, mul_one_div,
        div_le_div_iff₀ (Nat.cast_pos.mpr hS.card_pos) (by positivity)]
      have : (2 : ℝ) ^ n ≤ (n + 1 : ℝ) * S.card := by exact_mod_cast hdense
      linarith
    · rw [ENNReal.toReal_zero]; positivity

/-- Restriction of a bit-list map `g` to fixed-length bitstrings of length `k`. -/
abbrev finiteFn (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (k : ℕ) :
    BitString k → BitString (imgLen k) :=
  fun x => ofList (imgLen k) (g (List.ofFn x))

theorem finiteFn_ofFn {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length) {k : ℕ} (x : BitString k) :
    List.ofFn (finiteFn g imgLen k x) = g (List.ofFn x) :=
  ofFn_ofList (by simp only [himgLen, List.length_ofFn])

theorem two_pow_mul_log_le_pow (A : ℕ) {k : ℕ} (hk : 0 < k) :
    2 ^ (A * Nat.log 2 k) ≤ k ^ A := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hk.ne') A

theorem pow_le_two_pow_two_mul_log (B : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    k ^ B ≤ 2 ^ (2 * B * Nat.log 2 k) := by
  have hlog : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le Nat.one_lt_two hk
  have hk_le : k ≤ 2 ^ (2 * Nat.log 2 k) :=
    (Nat.lt_pow_succ_log_self Nat.one_lt_two k).le.trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  calc
    k ^ B ≤ (2 ^ (2 * Nat.log 2 k)) ^ B := Nat.pow_le_pow_left hk_le B
    _ = 2 ^ (2 * B * Nat.log 2 k) := by rw [← pow_mul]; ring_nf

theorem log_le_two_mul_log_of_le_pow {E k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ k ^ E) :
    Nat.log 2 n ≤ 2 * E * Nat.log 2 k := by
  have hle : n ≤ 2 ^ (2 * E * Nat.log 2 k) := hn.trans (pow_le_two_pow_two_mul_log E hk)
  exact (Nat.log_mono_right hle).trans_eq (Nat.log_pow Nat.one_lt_two _)

/-! ### Generator parameters and deterministic construction -/

/-- Bit-width used to encode a regularity bucket index `r ≤ k` in binary. -/
@[expose] def regWidth (k : ℕ) : ℕ := Nat.log 2 k + 1

theorem lt_two_pow_regWidth {k r : ℕ} (hr : r ≤ k) : r < 2 ^ regWidth k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp only [regWidth, Nat.log_zero_right, zero_add, pow_one]; omega
  · exact lt_of_le_of_lt hr (Nat.lt_pow_succ_log_self Nat.one_lt_two k)

/-- Upper bound on the extra hash rows allocated for the second linear hash. -/
@[expose] def mMax (d γ_core k : ℕ) : ℕ :=
  2 * (d * Nat.log 2 k) + γ_core * Nat.log 2 k + Nat.log 2 k + 1

/-- Total number of rows allocated for the second linear hash matrix. -/
@[expose] def h2Rows (d γ_core k : ℕ) : ℕ := k + mMax d γ_core k

/-- Core seed length required before appending the pass-through padding bits. -/
@[expose] def coreSeedLen (imgLen : ℕ → ℕ) (d γ_core k : ℕ) : ℕ :=
  regWidth k + k + k * imgLen k + h2Rows d γ_core k * k

/-- Number of extra output bits extracted beyond the leftover-hash prefix at seed length `n`. -/
@[expose] def mActual (d γ k n : ℕ) : ℕ :=
  2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 + γ * Nat.log 2 n

/-- Number of leftover-hash bits extracted from the preimage `x` for bucket index `r`. -/
@[expose] def l2Val (d k r : ℕ) : ℕ := min (r - d * Nat.log 2 k) (k - 2 * (d * Nat.log 2 k))

/-- Number of leftover-hash bits extracted from the image `g x` for bucket index `r`. -/
@[expose] def l1Val (d k r : ℕ) : ℕ := (k - 2 * (d * Nat.log 2 k)) - l2Val d k r

/-- Length of the near-uniform prefix output before the `mActual` excess bits. -/
@[expose] def lhlPrefixLen (d k n : ℕ) : ℕ := n - (2 * (d * Nat.log 2 k) + Nat.log 2 k + 1)

theorem l1Val_add_l2Val (d k r : ℕ) :
    l1Val d k r + l2Val d k r = k - 2 * (d * Nat.log 2 k) := by unfold l1Val l2Val; omega

theorem l1Val_le (d k r : ℕ) : l1Val d k r ≤ k := by unfold l1Val; omega

theorem l2Val_le (d k r : ℕ) : l2Val d k r ≤ k := by unfold l2Val; omega

theorem l2Val_eq_of_gap {d k r : ℕ} (hgap : r + d * Nat.log 2 k ≤ k) :
    l2Val d k r = r - d * Nat.log 2 k := by unfold l2Val; omega

theorem l1Val_add_le_of_gap {d k r : ℕ} (hgap : r + d * Nat.log 2 k ≤ k) :
    l1Val d k r + d * Nat.log 2 k ≤ k - r := by
  have hsum := l1Val_add_l2Val d k r; have hl2 := l2Val_eq_of_gap hgap; omega

theorem mActual_le_mMax {d γ γ_core k n : ℕ}
    (hlog : γ * Nat.log 2 n ≤ γ_core * Nat.log 2 k) :
    mActual d γ k n ≤ mMax d γ_core k := by unfold mActual mMax; omega

theorem lhlPrefixLen_add_mActual {d γ k n : ℕ}
    (hle : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 ≤ n) :
    lhlPrefixLen d k n + mActual d γ k n = n + γ * Nat.log 2 n := by
  unfold lhlPrefixLen mActual; omega

theorem coreSeedLen_ge_succ (imgLen : ℕ → ℕ) (d γ_core k : ℕ) :
    k + 1 ≤ coreSeedLen imgLen d γ_core k := by unfold coreSeedLen regWidth; omega

theorem l2Val_le_h2Rows (d γ_core k r : ℕ) :
    l2Val d k r ≤ h2Rows d γ_core k :=
  (l2Val_le d k r).trans (Nat.le_add_right k _)

theorem lhlPrefixLen_split (imgLen : ℕ → ℕ) (d γ_core : ℕ) {k n : ℕ} (r : ℕ)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (hk : 2 * (d * Nat.log 2 k) ≤ k) :
    (n - coreSeedLen imgLen d γ_core k) + k * imgLen k + l1Val d k r +
      h2Rows d γ_core k * k + l2Val d k r = lhlPrefixLen d k n := by
  have hl12 := l1Val_add_l2Val d k r
  have hcs : coreSeedLen imgLen d γ_core k =
      (Nat.log 2 k + 1) + k + k * imgLen k + h2Rows d γ_core k * k := rfl
  unfold lhlPrefixLen
  omega

@[local fun_prop]
theorem computableInPolyTime_regWidth {α : Type} {encode : α ↪ List Bool}
    {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => regWidth (k a)) encode encUnary := by unfold regWidth; fun_prop

@[local fun_prop]
theorem computableInPolyTime_mMax {α : Type} {encode : α ↪ List Bool}
    (d γ_core : ℕ) {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => mMax d γ_core (k a)) encode encUnary := by unfold mMax; fun_prop

@[local fun_prop]
theorem computableInPolyTime_h2Rows {α : Type} {encode : α ↪ List Bool}
    (d γ_core : ℕ) {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => h2Rows d γ_core (k a)) encode encUnary := by
  unfold h2Rows; fun_prop

@[local fun_prop]
theorem computableInPolyTime_coreSeedLen {α : Type} {encode : α ↪ List Bool}
    {imgLen : ℕ → ℕ} (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (d γ_core : ℕ) {k : α → ℕ} (hk : ComputableInPolyTime k encode encUnary) :
    ComputableInPolyTime (fun a => coreSeedLen imgLen d γ_core (k a)) encode encUnary := by
  unfold coreSeedLen; fun_prop

@[local fun_prop]
theorem computableInPolyTime_mActual {α : Type} {encode : α ↪ List Bool}
    (d γ : ℕ) {k n : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) (hn : ComputableInPolyTime n encode encUnary) :
    ComputableInPolyTime (fun a => mActual d γ (k a) (n a)) encode encUnary := by
  unfold mActual; fun_prop

@[local fun_prop]
theorem computableInPolyTime_l2Val {α : Type} {encode : α ↪ List Bool}
    (d : ℕ) {k r : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) (hr : ComputableInPolyTime r encode encUnary) :
    ComputableInPolyTime (fun a => l2Val d (k a) (r a)) encode encUnary := by unfold l2Val; fun_prop

@[local fun_prop]
theorem computableInPolyTime_l1Val {α : Type} {encode : α ↪ List Bool}
    (d : ℕ) {k r : α → ℕ}
    (hk : ComputableInPolyTime k encode encUnary) (hr : ComputableInPolyTime r encode encUnary) :
    ComputableInPolyTime (fun a => l1Val d (k a) (r a)) encode encUnary := by unfold l1Val; fun_prop

/-- Unpadded output of the conditional entropy-preserving generator on seed `z`. -/
@[expose] def rawGen (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let n := z.length
  let k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  let w := regWidth k
  let r := boundedBinaryValue k (z.take w)
  let l1 := l1Val d k r
  let l2 := l2Val d k r
  let x := (z.drop w).take k
  let h1 := (z.drop (w + k)).take (k * imgLen k)
  let h2 := (z.drop (w + k + k * imgLen k)).take (h2Rows d γ_core k * k)
  let pad := z.drop (coreSeedLen imgLen d γ_core k)
  pad ++ h1 ++ LinearHash.wordHash l1 h1 (g x) ++
    h2 ++ LinearHash.wordHash (l2 + mActual d γ k n) h2 x

/-- Full deterministic conditional entropy-preserving generator normalized to output length
`z.length + γ * Nat.log 2 z.length`. -/
@[expose] def fullGen (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) : List Bool :=
  let targetLen := z.length + γ * Nat.log 2 z.length
  (rawGen g imgLen d γ_core γ z ++ List.replicate targetLen false).take targetLen

@[simp]
theorem length_fullGen (g : List Bool → List Bool) (imgLen : ℕ → ℕ) (d γ_core γ : ℕ)
    (z : List Bool) :
    (fullGen g imgLen d γ_core γ z).length = z.length + γ * Nat.log 2 z.length := by
  simp only [fullGen, List.length_take, List.length_append, List.length_replicate,
    min_eq_left (Nat.le_add_left _ _)]

theorem fullGen_eq_rawGen {g : List Bool → List Bool} {imgLen : ℕ → ℕ} {d γ_core γ : ℕ}
    {z : List Bool}
    (hfits : coreSeedLen imgLen d γ_core
      (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) z.length) ≤ z.length)
    (hk : 2 * (d * Nat.log 2
      (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) z.length)) ≤
        GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) z.length) :
    fullGen g imgLen d γ_core γ z = rawGen g imgLen d γ_core γ z := by
  refine List.take_left' ?_
  have := l1Val_add_l2Val d
    (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) z.length)
    (boundedBinaryValue (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) z.length)
      (z.take (regWidth (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) z.length))))
  simp only [rawGen, coreSeedLen, regWidth, mActual, List.length_append, List.length_drop,
    List.length_take, LinearHash.length_wordHash] at hfits this ⊢
  omega

theorem computableInPolyTime_rawGen {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (d γ_core γ : ℕ) :
    ComputableInPolyTime (rawGen g imgLen d γ_core γ) encBits encBits := by
  have hk : ComputableInPolyTime
      (fun z : List Bool => GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) z.length)
      encBits encUnary :=
    GeneratorReindex.isPolyTime_parameter
      (computableInPolyTime_coreSeedLen himgLen d γ_core (.id' (encIn := encUnary)))
      .length_bits
  have hw := computableInPolyTime_regWidth hk
  have hid := ComputableInPolyTime.id' (encIn := encBits)
  have hr := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hk
    (.bitsTakeWithInput hid hw)
  have hx := ComputableInPolyTime.bitsTakeWithInput (.bitsDropWithInput hid hw) hk
  have hh1Size := ComputableInPolyTime.unary_mul' hk (himgLen.comp hk)
  have hh1 := ComputableInPolyTime.bitsTakeWithInput
    (.bitsDropWithInput hid (.unary_add' hw hk)) hh1Size
  have hh2 := ComputableInPolyTime.bitsTakeWithInput
    (.bitsDropWithInput hid (.unary_add' (.unary_add' hw hk) hh1Size))
    (.unary_mul' (computableInPolyTime_h2Rows d γ_core hk) hk)
  have hpad := ComputableInPolyTime.bitsDropWithInput hid
    (computableInPolyTime_coreSeedLen himgLen d γ_core hk)
  have hd1 := LinearHash.computableInPolyTime_wordHash
    (computableInPolyTime_l1Val d hk hr) hh1 (hg.comp hx)
  have hd2 := LinearHash.computableInPolyTime_wordHash
    (.unary_add' (computableInPolyTime_l2Val d hk hr)
      (computableInPolyTime_mActual d γ hk .length_bits)) hh2 hx
  exact .bitsAppend (.bitsAppend (.bitsAppend (.bitsAppend hpad hh1) hd1) hh2) hd2

theorem computableInPolyTime_fullGen {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (hg : ComputableInPolyTime g encBits encBits)
    (himgLen : ComputableInPolyTime imgLen encUnary encUnary)
    (d γ_core γ : ℕ) :
    ComputableInPolyTime (fullGen g imgLen d γ_core γ) encBits encBits :=
  let hn := ComputableInPolyTime.length_bits
  let htarget := ComputableInPolyTime.unary_add' hn
    (.unary_mul' (.const γ) (ComputableInPolyTime.unary_log_two.comp hn))
  .bitsTakeWithInput (.bitsAppend (computableInPolyTime_rawGen hg himgLen d γ_core γ)
    ((ComputableInPolyTime.bitsReplicate false).comp htarget)) htarget

/-! ### Seed packing and conditioning events -/

private theorem uniformOfFinset_map {α β : Type*} [Finite α]
    (s : Finset α) (hs : s.Nonempty) (e : α ↪ β) :
    PMF.uniformOfFinset (s.map e) (Finset.map_nonempty.mpr hs) =
      (PMF.uniformOfFinset s hs).map e := by
  classical
  let := Fintype.ofFinite α
  ext b
  rw [PMF.uniformOfFinset_apply, Finset.card_map]
  by_cases hb : b ∈ s.map e
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
    rw [ite_eq_left (Finset.mem_map_of_mem e ha), map_apply_of_injective _ e.injective,
      PMF.uniformOfFinset_apply, ite_eq_left ha]
  · rw [ite_eq_right hb, PMF.map_apply, tsum_fintype]
    exact (Finset.sum_eq_zero fun a _ => by
      by_cases ha : a ∈ s
      · exact ite_eq_right fun h : b = e a => hb (h ▸ Finset.mem_map_of_mem e ha)
      · simp only [PMF.uniformOfFinset_apply, ha, ↓reduceIte, ite_self]).symm

private theorem uniformOfFinset_product_univ {α β : Type*} [Fintype β] [Nonempty β]
    (s : Finset α) (hs : s.Nonempty) :
    PMF.uniformOfFinset (s ×ˢ (Finset.univ : Finset β)) (hs.product Finset.univ_nonempty) =
      (PMF.uniformOfFinset s hs).bind fun a =>
        (PMF.uniformOfFintype β).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  rw [bind_map_prodMk_apply]
  by_cases ha : a ∈ s
  · simp only [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, Finset.mem_product,
      Finset.mem_univ, and_true, ha, ↓reduceIte, Finset.card_product, Finset.card_univ,
      Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hs.card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _))]
  · simp only [PMF.uniformOfFinset_apply, Finset.mem_product, ha, false_and, ↓reduceIte,
      zero_mul]

/-- Auxiliary seed components `(h1, h2, pad)` accompanying the preimage `x`. -/
abbrev RestTuple (imgLen : ℕ → ℕ) (d γ_core k n : ℕ) : Type :=
  BitString (k * imgLen k) × BitString (h2Rows d γ_core k * k) ×
    BitString (n - coreSeedLen imgLen d γ_core k)

/-- Structured seed tuple `(x, h1, h2, pad)` for fixed bucket index `r`. -/
abbrev SeedTuple (imgLen : ℕ → ℕ) (d γ_core k n : ℕ) : Type :=
  BitString k × RestTuple imgLen d γ_core k n

/-- Concatenates the bucket index `r` and seed tuple `t` into a flat bit list of length `n`. -/
@[expose] def packSeedWords {imgLen : ℕ → ℕ} {d γ_core k n : ℕ} (r : ℕ)
    (t : SeedTuple imgLen d γ_core k n) : List Bool :=
  binaryWord (regWidth k) r ++ List.ofFn t.1 ++ List.ofFn t.2.1 ++
    List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2

theorem length_packSeedWords {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ}
    (hr : r ≤ k) (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (t : SeedTuple imgLen d γ_core k n) :
    (packSeedWords r t).length = n := by
  have hrw : (binaryWord (regWidth k) r).length = regWidth k :=
    length_binaryWord (lt_two_pow_regWidth hr)
  have hcs : coreSeedLen imgLen d γ_core k =
      regWidth k + k + k * imgLen k + h2Rows d γ_core k * k := rfl
  simp only [packSeedWords, List.length_append, List.length_ofFn, hrw]
  omega

theorem packSeedWords_injective {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ} :
    Function.Injective (packSeedWords (imgLen := imgLen) (d := d) (γ_core := γ_core)
      (k := k) (n := n) r) := by
  rintro ⟨x, h1, h2, pad⟩ ⟨x', h1', h2', pad'⟩ h
  dsimp only [packSeedWords] at h
  have h4 := List.append_inj h (by simp only [List.length_append, List.length_ofFn])
  have h3 := List.append_inj h4.1 (by simp only [List.length_append, List.length_ofFn])
  have h2_eq := List.append_inj h3.1 (by simp only [List.length_append, List.length_ofFn])
  have h1_eq := List.append_inj h2_eq.1 rfl
  simp only [List.ofFn_inj] at h1_eq h2_eq h3 h4
  exact Prod.ext h1_eq.2 (Prod.ext h2_eq.2 (Prod.ext h3.2 h4.2))

/-- Injective embedding of structured seed tuples into `BitString n` at bucket index `r`. -/
@[expose] def packSeedEmb {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ}
    (hr : r ≤ k) (hfits : coreSeedLen imgLen d γ_core k ≤ n) :
    SeedTuple imgLen d γ_core k n ↪ BitString n :=
  ⟨fun t => ofList n (packSeedWords r t), fun t t' h => by
    have h1 := congrArg List.ofFn h
    rw [ofFn_ofList (length_packSeedWords hr hfits t),
      ofFn_ofList (length_packSeedWords hr hfits t')] at h1
    exact packSeedWords_injective h1⟩

@[simp]
theorem ofFn_packSeedEmb {imgLen : ℕ → ℕ} {d γ_core k n r : ℕ}
    (hr : r ≤ k) (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (t : SeedTuple imgLen d γ_core k n) :
    List.ofFn (packSeedEmb hr hfits t) = packSeedWords r t :=
  (congrArg List.ofFn (congrFun (Function.Embedding.coeFn_mk _ _) t)).trans
    (ofFn_ofList (length_packSeedWords hr hfits t))

theorem fullGen_packSeedWords (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ n r : ℕ)
    (hr : r ≤ GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)
    (hfits : coreSeedLen imgLen d γ_core
      (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n) ≤ n)
    (hk_2d : 2 * (d * Nat.log 2
      (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)) ≤
        GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)
    (t : SeedTuple imgLen d γ_core
      (GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n) n) :
    let k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
    fullGen g imgLen d γ_core γ (packSeedWords r t) =
      List.ofFn t.2.2.2 ++ List.ofFn t.2.1 ++
        LinearHash.wordHash (l1Val d k r) (List.ofFn t.2.1) (g (List.ofFn t.1)) ++
        List.ofFn t.2.2.1 ++
        LinearHash.wordHash (l2Val d k r + mActual d γ k n)
          (List.ofFn t.2.2.1) (List.ofFn t.1) := by
  intro k
  have hu0 : (binaryWord (regWidth k) r).length = regWidth k :=
    length_binaryWord (lt_two_pow_regWidth hr)
  have hlen : (packSeedWords r t).length = n := length_packSeedWords hr hfits t
  have hpack : packSeedWords r t = binaryWord (regWidth k) r ++
      (List.ofFn t.1 ++ (List.ofFn t.2.1 ++ (List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2))) := by
    simp only [packSeedWords, k, List.append_assoc]
  have hdrop0 : (packSeedWords r t).drop (regWidth k) =
      List.ofFn t.1 ++ (List.ofFn t.2.1 ++ (List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2)) := by
    rw [hpack, List.drop_left' hu0]
  have hdrop1 : (packSeedWords r t).drop (regWidth k + k) =
      List.ofFn t.2.1 ++ (List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2) := by
    rw [← List.drop_drop, hdrop0, List.drop_left' List.length_ofFn]
  have hdrop2 : (packSeedWords r t).drop (regWidth k + k + k * imgLen k) =
      List.ofFn t.2.2.1 ++ List.ofFn t.2.2.2 := by
    rw [← List.drop_drop, hdrop1, List.drop_left' List.length_ofFn]
  have hdrop3 : (packSeedWords r t).drop (coreSeedLen imgLen d γ_core k) = List.ofFn t.2.2.2 := by
    change (packSeedWords r t).drop (regWidth k + k + k * imgLen k + h2Rows d γ_core k * k) = _
    rw [← List.drop_drop, hdrop2, List.drop_left' List.length_ofFn]
  rw [fullGen_eq_rawGen (by rwa [hlen]) (by rwa [hlen])]
  unfold rawGen
  dsimp only
  rw [hlen, show (packSeedWords r t).take (regWidth k) = binaryWord (regWidth k) r by
      rw [hpack, List.take_left' hu0],
    boundedBinaryValue_eq, binaryValue_binaryWord, Nat.min_eq_right hr,
    hdrop0, hdrop1, hdrop2, hdrop3,
    List.take_left' (List.length_ofFn (f := t.1)),
    List.take_left' (List.length_ofFn (f := t.2.1)),
    List.take_left' (List.length_ofFn (f := t.2.2.1))]

/-- Conditioning set of length-`n` seeds with preimage in `S k` and bucket index `r k`. -/
@[expose] noncomputable def condSeedSet (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (BitString k)) (r : ∀ k, Fin (k + 1)) (n : ℕ) :
    Finset (BitString n) := by
  classical
  let k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  exact if hfits : coreSeedLen imgLen d γ_core k ≤ n then
    (S k ×ˢ (Finset.univ : Finset (RestTuple imgLen d γ_core k n))).map
      (packSeedEmb (Nat.le_of_lt_succ (r k).isLt) hfits)
  else Finset.univ

theorem condSeedSet_nonempty (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) (n : ℕ) :
    (condSeedSet imgLen d γ_core S r n).Nonempty := by
  unfold condSeedSet
  dsimp only
  split_ifs
  · exact Finset.map_nonempty.mpr ((hS _).product Finset.univ_nonempty)
  · exact Finset.univ_nonempty

theorem uniformOfFinset_condSeedSet_map_ofFn (imgLen : ℕ → ℕ) (d γ_core : ℕ)
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) {n k : ℕ}
    (hk : k = GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    {S' : Finset (BitString k)} (hS' : S'.Nonempty) (hS_eq : S k = S') :
    (PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
      (condSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn =
      (PMF.uniformOfFinset S' hS').bind fun x =>
        (PMF.uniformOfFintype (BitString (k * imgLen k))).bind fun h1 =>
          (PMF.uniformOfFintype (BitString (h2Rows d γ_core k * k))).bind fun h2 =>
            (PMF.uniformOfFintype (BitString (n - coreSeedLen imgLen d γ_core k))).map fun pad =>
              packSeedWords (r k).val (x, h1, h2, pad) := by
  classical
  subst hS_eq hk
  let k0 := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  have hpmf : PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
      (condSeedSet_nonempty imgLen d γ_core S hS r n) =
      (PMF.uniformOfFinset (S k0 ×ˢ (Finset.univ : Finset (RestTuple imgLen d γ_core k0 n)))
        ((hS k0).product Finset.univ_nonempty)).map
          (packSeedEmb (Nat.le_of_lt_succ (r k0).isLt) hfits) := by
    rw [← uniformOfFinset_map]
    congr 1
    unfold condSeedSet
    exact dite_eq_left hfits
  rw [hpmf, PMF.map_comp, uniformOfFinset_product_univ (hs := hS k0)]
  simp only [pmf_norm, RestTuple, ← PMF.uniformOfFintype_prod, ofFn_packSeedEmb]
  rfl

/-! ### Leftover hash statistical distance and conditional entropy preservation -/

private theorem isTwoUniversal_block_prefix {n m count : ℕ} (h : m ≤ count) :
    IsTwoUniversal (PMF.uniformOfFintype (BitString (count * n)))
      (fun matrix => LinearHash.hash (block matrix ∘ Fin.castLE h)) := by
  refine IsUniversalHash.precompose_seed _ (blocksEquiv (m := count) (k := n))
    (hash := fun rows => LinearHash.hash (rows ∘ Fin.castLE h)) ?_
  rw [uniformOfFintype_map_equiv]
  exact LinearHash.isTwoUniversal_prefix h

private theorem dist_seededHash_regularityBucket_fiber_le {k m2 c2 : ℕ} {Image : Type*}
    [DecidableEq Image] (f : BitString k → Image) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty) (hm2 : m2 ≤ c2) :
    let side := PMF.uniformOfFinset (regularityBucket f r) hS
    let source (x₀ : BitString k) :=
      have : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
      (PMF.uniformOfFintype {x : BitString k // f x = f x₀}).map Subtype.val
    let seed2 := PMF.uniformOfFintype (BitString (c2 * k))
    let hash2 (h2 : BitString (c2 * k)) (x : BitString k) : BitString m2 :=
      LinearHash.hash (block h2 ∘ Fin.castLE hm2) x
    dist (side.bind fun x₀ => (seededHash seed2 (source x₀) hash2).map (x₀, ·))
      (side.bind fun x₀ =>
        (seed2.bind fun h2 => (PMF.uniformOfFintype (BitString m2)).map (h2, ·)).map (x₀, ·)) ≤
      if m2 = 0 then 0 else Real.sqrt ((2 : ℝ) ^ m2 / (2 : ℝ) ^ r.val) / 2 := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  intro side source seed2 hash2
  split_ifs with hm2_zero
  · subst m2
    have : Subsingleton (BitString 0) := ⟨fun _ _ => funext fun i => i.elim0⟩
    simp only [seededHash_eq_uniform_of_subsingleton, dist_self, le_rfl]
  · refine ((isTwoUniversal_block_prefix hm2).leftover_hash_conditional side source).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num))
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x₀ _ => ?_).trans_eq
      (by rw [← Finset.sum_mul, PMF.sum_toReal side, one_mul])) (by positivity)
    by_cases hx₀ : x₀ ∈ regularityBucket f r
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [collisionProbability_map_of_injective _ _ Subtype.val_injective,
        collisionProbability_uniform, ← Nat.card_eq_fintype_card, inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (card_fiber_of_mem_regularityBucket f r hx₀).1)
    · simp [side, PMF.uniformOfFinset_apply, hx₀]

theorem wordHash_take {a count : ℕ} (h : a ≤ count) (seed input : List Bool) :
    (LinearHash.wordHash count seed input).take a = LinearHash.wordHash a seed input := by
  simp only [LinearHash.wordHash, listRows, ← List.map_take, List.take_range,
    Nat.min_eq_left h]

theorem wordHash_ofFn_prefix {k m count : ℕ} (hm : m ≤ count)
    (matrix : BitString (count * k)) (x : BitString k) :
    LinearHash.wordHash m (List.ofFn matrix) (List.ofFn x) =
      List.ofFn (LinearHash.hash (block matrix ∘ Fin.castLE hm) x) := by
  rw [LinearHash.wordHash_eq_ofFn, block_ofList_prefix hm, ofList_ofFn]

/-- Joint distribution of both seeded linear hashes evaluated on a regularity bucket of `f`. -/
@[expose] noncomputable def coreLHLDist {k imgLen_k m1 m2 c2 : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty) (hm1 : m1 ≤ k) (hm2 : m2 ≤ c2) :
    PMF ((BitString (k * imgLen_k) × BitString m1) × (BitString (c2 * k) × BitString m2)) := do
  let x ← PMF.uniformOfFinset (regularityBucket f r) hS
  let h1 ← PMF.uniformOfFintype (BitString (k * imgLen_k))
  (PMF.uniformOfFintype (BitString (c2 * k))).map fun h2 =>
    ((h1, LinearHash.hash (block h1 ∘ Fin.castLE hm1) (f x)),
      (h2, LinearHash.hash (block h2 ∘ Fin.castLE hm2) x))

/-- Ideal uniform distribution on the codomain of `coreLHLDist`. -/
@[expose] noncomputable def unifCoreDist (k imgLen_k m1 m2 c2 : ℕ) :
    PMF ((BitString (k * imgLen_k) × BitString m1) × (BitString (c2 * k) × BitString m2)) := do
  let p1 ← do
    let h1 ← PMF.uniformOfFintype (BitString (k * imgLen_k))
    (PMF.uniformOfFintype (BitString m1)).map (h1, ·)
  let h2 ← PMF.uniformOfFintype (BitString (c2 * k))
  (PMF.uniformOfFintype (BitString m2)).map fun d2 => (p1, (h2, d2))

theorem dist_coreLHLDist_unifCoreDist_le {k imgLen_k m1 m2 c2 : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket f r).card)
    (hm1 : m1 ≤ k) (hm2 : m2 ≤ c2) :
    dist (coreLHLDist f r hS hm1 hm2) (unifCoreDist k imgLen_k m1 m2 c2) ≤
      (if m2 = 0 then 0 else Real.sqrt ((2 : ℝ) ^ m2 / (2 : ℝ) ^ r.val) / 2) +
        Real.sqrt ((2 : ℝ) ^ m1 * ((2 * (k + 1 : ℝ) * (2 : ℝ) ^ r.val) / (2 : ℝ) ^ k)) / 2 := by
  have (x₀ : BitString k) : Nonempty {x : BitString k // f x = f x₀} := ⟨⟨x₀, rfl⟩⟩
  let side := PMF.uniformOfFinset (regularityBucket f r) hS
  let seed1 := PMF.uniformOfFintype (BitString (k * imgLen_k))
  let seed2 := PMF.uniformOfFintype (BitString (c2 * k))
  let unif2 := seed2.bind fun h2 => (PMF.uniformOfFintype (BitString m2)).map (h2, ·)
  let stepF (xhd2 : BitString k × (BitString (c2 * k) × BitString m2)) :=
    seed1.map fun h1 => ((h1, LinearHash.hash (block h1 ∘ Fin.castLE hm1) (f xhd2.1)), xhd2.2)
  let midCore := (side.bind fun x₀ => unif2.map (x₀, ·)).bind stepF
  refine (dist_triangle _ midCore _).trans (add_le_add ?_ ?_)
  · have hcore_eq : coreLHLDist f r hS hm1 hm2 =
        (side.bind fun x₀ => (seededHash seed2
          ((PMF.uniformOfFintype {x : BitString k // f x = f x₀}).map Subtype.val)
          (fun h2 x => LinearHash.hash (block h2 ∘ Fin.castLE hm2) x)).map (x₀, ·)).bind
          stepF := by
      conv_lhs => unfold coreLHLDist
      rw [← bind_regularityBucket_fiber_eq f r hS]
      simp only [pmf_norm, side, seededHash, stepF]
      congr 1
      funext x₀
      pmf_swap with h2 x h1
      simp only [x.property]
    rw [hcore_eq]
    exact (PMF.dist_bind_le _ _ stepF).trans (dist_seededHash_regularityBucket_fiber_le f r hS hm2)
  · have hmid : midCore =
        (seededHash seed1 (side.map f)
          (fun h1 y => LinearHash.hash (block h1 ∘ Fin.castLE hm1) y)).bind fun p1 =>
            unif2.map (p1, ·) := by
      simp only [pmf_norm, midCore, stepF, seededHash]
      pmf_swap
    have hunif : unifCoreDist k imgLen_k m1 m2 c2 =
        (seed1.bind fun h1 => (PMF.uniformOfFintype (BitString m1)).map (h1, ·)).bind fun p1 =>
          unif2.map (p1, ·) := by
      simp only [unifCoreDist, seed1, seed2, unif2, pmf_norm]
    rw [hmid, hunif]
    refine (PMF.dist_bind_le _ _ _).trans ?_
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] using (isTwoUniversal_block_prefix hm1).leftover_hash_of_mass_le
        (side.map f) (mass_map_regularityBucket_le f r hS hdense)

theorem sqrt_l2Val_fiber_le {d k r : ℕ} {D c : ℝ} (hc : 0 ≤ c)
    (hgap : r + d * Nat.log 2 k ≤ k) (hD : (2 : ℝ) ^ r ≤ D) :
    (if l2Val d k r = 0 then 0 else c * Real.sqrt ((2 : ℝ) ^ (l2Val d k r) / D)) ≤
      c * Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) := by
  split_ifs with hm2
  · positivity
  · have hl2 := l2Val_eq_of_gap hgap
    have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (l2Val d k r) * (2 : ℝ) ^ (d * Nat.log 2 k) := by
      rw [← pow_add]; congr 1; omega
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hc
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hD).trans_eq
      (by rw [hpow, div_mul_eq_div_div, div_self (by positivity)])

theorem dist_coreLHLDist_unifCoreDist_le_of_gap {k imgLen_k d γ_core : ℕ}
    (f : BitString k → BitString imgLen_k) (r : Fin (k + 1))
    (hS : (regularityBucket f r).Nonempty)
    (hdense : 2 ^ k ≤ (k + 1) * (regularityBucket f r).card)
    (hgap : r.val + d * Nat.log 2 k ≤ k) :
    dist (coreLHLDist f r hS (l1Val_le d k r.val) (l2Val_le_h2Rows d γ_core k r.val))
      (unifCoreDist k imgLen_k (l1Val d k r.val) (l2Val d k r.val) (h2Rows d γ_core k)) ≤
      Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) := by
  have hbase := dist_coreLHLDist_unifCoreDist_le f r hS hdense (l1Val_le d k r.val)
    (l2Val_le_h2Rows d γ_core k r.val)
  have hterm1 :
      (if l2Val d k r.val = 0 then 0
        else Real.sqrt ((2 : ℝ) ^ (l2Val d k r.val) / (2 : ℝ) ^ r.val) / 2) ≤
        Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) / 2 := by
    have h := sqrt_l2Val_fiber_le (c := 1 / 2) (by norm_num) hgap (le_rfl (a := (2 : ℝ) ^ r.val))
    have hmono : Real.sqrt (1 / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
        Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
    split_ifs at h ⊢ <;> linarith
  have hterm2 :
      Real.sqrt ((2 : ℝ) ^ (l1Val d k r.val) *
        ((2 * (k + 1 : ℝ) * (2 : ℝ) ^ r.val) / (2 : ℝ) ^ k)) / 2 ≤
        Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) / 2 := by
    have hl1_le : l1Val d k r.val + r.val + d * Nat.log 2 k ≤ k := by
      have := l1Val_add_le_of_gap hgap; omega
    have hpow : (2 : ℝ) ^ (l1Val d k r.val) * (2 : ℝ) ^ r.val * (2 : ℝ) ^ (d * Nat.log 2 k) ≤
        (2 : ℝ) ^ k := by
      simpa only [pow_add] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl1_le
    refine div_le_div_of_nonneg_right (Real.sqrt_le_sqrt ?_) (by norm_num)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) ≤ 2 * (k + 1 : ℝ) by positivity]
  linarith [hbase, hterm1, hterm2]

private theorem bind_uniformOfFintype_append (a b : ℕ) :
    ((uniformList a).bind fun u =>
      (PMF.uniformOfFintype (BitString b)).map fun v => u ++ List.ofFn v) =
      uniformList (a + b) := by
  rw [uniformList_add]
  simp only [uniformList, PMF.bind_map, PMF.map_comp, Function.comp_def]

private theorem uniformOfFintype_five_append (n0 n1 n2 n3 n4 : ℕ) :
    ((PMF.uniformOfFintype (BitString n0)).bind fun u0 =>
      (PMF.uniformOfFintype (BitString n1)).bind fun u1 =>
        (PMF.uniformOfFintype (BitString n2)).bind fun u2 =>
          (PMF.uniformOfFintype (BitString n3)).bind fun u3 =>
            (PMF.uniformOfFintype (BitString n4)).map fun u4 =>
              List.ofFn u0 ++ List.ofFn u1 ++ List.ofFn u2 ++ List.ofFn u3 ++ List.ofFn u4) =
      uniformList (n0 + n1 + n2 + n3 + n4) := by
  have h0 : (PMF.uniformOfFintype (BitString n0)).map List.ofFn = uniformList n0 := rfl
  rw [← bind_uniformOfFintype_append, ← bind_uniformOfFintype_append,
    ← bind_uniformOfFintype_append, ← bind_uniformOfFintype_append, ← h0]
  simp only [pmf_norm]

theorem unifCoreDist_bind_pad_append (k imgLen_k m1 m2 c2 padLen : ℕ) :
    ((unifCoreDist k imgLen_k m1 m2 c2).bind fun c =>
      (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
        List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
          List.ofFn c.2.1 ++ List.ofFn c.2.2) =
      uniformList (padLen + k * imgLen_k + m1 + c2 * k + m2) := by
  rw [← uniformOfFintype_five_append]
  simp only [pmf_norm, unifCoreDist]
  pmf_swap

theorem entropy_fullGen_condSeedSet_ge (g : List Bool → List Bool) (imgLen : ℕ → ℕ)
    (d γ_core γ : ℕ) (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty)
    (r : ∀ k, Fin (k + 1)) {n k : ℕ}
    (hk : k = GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)
    (hfits : coreSeedLen imgLen d γ_core k ≤ n)
    (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hg_len : ∀ x : BitString k, (g (List.ofFn x)).length = imgLen k)
    (hS_eq : S k = regularityBucket
      (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdist : dist
      (coreLHLDist (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k)
        (hS_eq ▸ hS k) (l1Val_le d k (r k).val) (l2Val_le_h2Rows d γ_core k (r k).val))
      (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
        (h2Rows d γ_core k)) ≤ 1 / (lhlPrefixLen d k n : ℝ) ^ 2) :
    ((lhlPrefixLen d k n : ℝ) - 2) ≤
      PMF.entropy ((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
        (condSeedSet_nonempty imgLen d γ_core S hS r n)).map fun x =>
          ofList (n + γ * Nat.log 2 n) (fullGen g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk
  set k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  let f (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
  have hS_reg : (regularityBucket f (r k)).Nonempty := hS_eq ▸ hS k
  let m_lhl := lhlPrefixLen d k n
  let padLen := n - coreSeedLen imgLen d γ_core k
  let m1 := l1Val d k (r k).val
  let m2 := l2Val d k (r k).val
  let c2 := h2Rows d γ_core k
  let D_lhl := ((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
    (condSeedSet_nonempty imgLen d γ_core S hS r n)).map List.ofFn).map fun z =>
      ofList m_lhl ((fullGen g imgLen d γ_core γ z).take m_lhl)
  let packLHL
      (c : (BitString (k * imgLen k) × BitString m1) × (BitString (c2 * k) × BitString m2)) :=
    (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
      ofList m_lhl (List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
        List.ofFn c.2.1 ++ List.ofFn c.2.2)
  have hlen := lhlPrefixLen_split imgLen d γ_core (r k).val hfits hk_2d
  have hreal_lhl : D_lhl = (coreLHLDist f (r k) hS_reg (l1Val_le d k (r k).val)
      (l2Val_le_h2Rows d γ_core k (r k).val)).bind packLHL := by
    dsimp only [D_lhl, coreLHLDist, packLHL]
    rw [uniformOfFinset_condSeedSet_map_ofFn imgLen d γ_core S hS r rfl hfits hS_reg hS_eq]
    simp only [pmf_norm]
    congr 1; funext x; congr 1; funext h1; congr 1; funext h2; congr 1; funext pad; congr 1
    rw [fullGen_packSeedWords g imgLen d γ_core γ n (r k).val
      (Nat.le_of_lt_succ (r k).isLt) hfits hk_2d (x, h1, h2, pad)]
    set u := List.ofFn pad ++ List.ofFn h1 ++
      LinearHash.wordHash m1 (List.ofFn h1) (g (List.ofFn x)) ++ List.ofFn h2
    have hu : m_lhl = u.length + m2 := by
      simp only [u, List.length_append, List.length_ofFn, LinearHash.length_wordHash]
      exact hlen.symm
    rw [hu, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, wordHash_take (Nat.le_add_right m2 _),
      wordHash_ofFn_prefix (l2Val_le_h2Rows d γ_core k (r k).val)]
    dsimp only [u]
    rw [show g (List.ofFn x) = List.ofFn (f x) from (ofFn_ofList (hg_len x)).symm,
      wordHash_ofFn_prefix (l1Val_le d k (r k).val)]
    rfl
  have hunif_lhl : (unifCoreDist k (imgLen k) m1 m2 c2).bind packLHL =
      PMF.uniformOfFintype (BitString m_lhl) := by
    have h : (unifCoreDist k (imgLen k) m1 m2 c2).bind packLHL =
        ((unifCoreDist k (imgLen k) m1 m2 c2).bind fun c =>
          (PMF.uniformOfFintype (BitString padLen)).map fun pad =>
            List.ofFn pad ++ List.ofFn c.1.1 ++ List.ofFn c.1.2 ++
              List.ofFn c.2.1 ++ List.ofFn c.2.2).map (ofList m_lhl) := by
      simp only [packLHL, pmf_norm]
    rw [h, unifCoreDist_bind_pad_append, hlen, Cslib.BitString.uniformList_ofList]
  refine (entropy_ge_of_dist_uniform_le D_lhl (by
    rw [hreal_lhl, ← hunif_lhl]
    exact (PMF.dist_bind_le _ _ packLHL).trans hdist)).trans ?_
  have hmap : D_lhl = ((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
      (condSeedSet_nonempty imgLen d γ_core S hS r n)).map fun x =>
        ofList (n + γ * Nat.log 2 n) (fullGen g imgLen d γ_core γ (List.ofFn x))).map
          fun y => ofList m_lhl (List.ofFn y) := by
    simp only [D_lhl, PMF.map_comp, Function.comp_def]
    congr 1; funext x
    rw [ofFn_ofList (by simp only [length_fullGen, List.length_ofFn]), BitString.ofList_take]
  rw [hmap]
  exact PMF.entropy_map_le _ _

theorem eventually_coreSeedLen_succ_le_pow {imgLen : ℕ → ℕ} {c_i d_i : ℕ}
    (himg : ∀ k, imgLen k ≤ c_i * (k + 1) ^ d_i) (d γ_core : ℕ) :
    ∀ᶠ k : ℕ in atTop, coreSeedLen imgLen d γ_core (k + 1) ≤ k ^ (d_i + 4) := by
  filter_upwards [eventually_ge_atTop (max 8 (c_i * 2 ^ d_i + 2 * d + γ_core + 4))] with k hk
  have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
  have hkM : c_i * 2 ^ d_i + 2 * d + γ_core + 4 ≤ k := le_trans (le_max_right _ _) hk
  have hlog : Nat.log 2 (k + 1) ≤ k + 1 := Nat.log_le_self 2 (k + 1)
  have himg_k1 : imgLen (k + 1) ≤ k ^ (d_i + 1) := calc
    imgLen (k + 1) ≤ c_i * (k + 2) ^ d_i := himg (k + 1)
    _ ≤ c_i * (2 * k) ^ d_i := by gcongr; omega
    _ = c_i * 2 ^ d_i * k ^ d_i := by rw [mul_pow]; ring
    _ ≤ k * k ^ d_i := by gcongr; omega
    _ = k ^ (d_i + 1) := (pow_succ' k d_i).symm
  have hh2 : h2Rows d γ_core (k + 1) ≤ 2 * k ^ 2 := by
    have hd := Nat.mul_le_mul_left d hlog
    have hγ := Nat.mul_le_mul_left γ_core hlog
    have hlin : h2Rows d γ_core (k + 1) ≤ (2 * d + γ_core + 3) * (k + 1) := by
      rw [show (2 * d + γ_core + 3) * (k + 1) =
        2 * (d * (k + 1)) + γ_core * (k + 1) + 3 * (k + 1) by ring]
      unfold h2Rows mMax
      omega
    calc h2Rows d γ_core (k + 1) ≤ (2 * d + γ_core + 3) * (k + 1) := hlin
      _ ≤ k * (2 * k) := by gcongr <;> omega
      _ = 2 * k ^ 2 := by ring
  have hpow2 : k ^ (d_i + 2) ≤ k ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow3 : k ^ 3 ≤ k ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : 8 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk8
  have hpow_sq : k ^ 2 ≤ k ^ (d_i + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  calc coreSeedLen imgLen d γ_core (k + 1)
      ≤ 2 * k ^ (d_i + 3) + (2 * k) * k ^ (d_i + 1) + (2 * k ^ 2) * (2 * k) := by
        unfold coreSeedLen regWidth
        gcongr <;> omega
    _ = 2 * k ^ (d_i + 3) + 2 * k ^ (d_i + 2) + 4 * k ^ 3 := by
        rw [show 2 * k * k ^ (d_i + 1) = 2 * k ^ (d_i + 2) by rw [pow_succ']; ring]; ring
    _ ≤ k * k ^ (d_i + 3) := (by omega : _ ≤ 8 * k ^ (d_i + 3)).trans (Nat.mul_le_mul_right _ hk8)
    _ = k ^ (d_i + 4) := (pow_succ' k (d_i + 3)).symm

theorem sqrt_lhl_err_le {E δ k n : ℕ} (hk : 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E) :
    let d := 2 * (E * (2 * δ + 4) + 4)
    Real.sqrt (2 * (k + 1 : ℝ) / (2 : ℝ) ^ (d * Nat.log 2 k)) ≤
      1 / (4 * (n : ℝ) ^ (δ + 2)) := by
  intro d
  have hk_sq : 8 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right k hk
  have hnat : 2 * (k + 1) * (16 * n ^ (2 * δ + 4)) ≤ 2 ^ (d * Nat.log 2 k) := calc
    2 * (k + 1) * (16 * n ^ (2 * δ + 4))
      ≤ k ^ 2 * (k ^ 2 * (k ^ E) ^ (2 * δ + 4)) := by gcongr <;> omega
    _ = k ^ (E * (2 * δ + 4) + 4) := by rw [← pow_mul]; simp only [pow_add]; ring
    _ ≤ 2 ^ (d * Nat.log 2 k) := by
        simpa only [d, mul_assoc] using pow_le_two_pow_two_mul_log _ (by omega : 2 ≤ k)
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    show (4 * (n : ℝ) ^ (δ + 2)) ^ 2 = 16 * (n : ℝ) ^ (2 * δ + 4) by ring]
  exact_mod_cast hnat

theorem gl_err_le {E δ k n m : ℕ} (hk : 8 ≤ k) (hn_pos : 1 ≤ n) (hn : n ≤ k ^ E)
    (hm : m ≤ n ^ 2) :
    let deg := E * (δ + 2) + 2
    (m : ℝ) / (2 * (GoldreichLevin.precision deg k : ℝ)) ≤ 1 / (4 * (n : ℝ) ^ δ) := by
  intro deg
  have hnat : 4 * n ^ δ * m ≤ 2 * GoldreichLevin.precision deg k := calc
    4 * n ^ δ * m ≤ 4 * n ^ δ * n ^ 2 := by gcongr
    _ = 4 * n ^ (δ + 2) := by rw [pow_add]; ring
    _ ≤ k ^ 2 * (k ^ E) ^ (δ + 2) := by
        gcongr; exact (by omega : 4 ≤ k).trans (Nat.le_self_pow two_ne_zero k)
    _ = k ^ deg := by rw [← pow_mul]; dsimp [deg]; rw [pow_add]; ring
    _ ≤ 2 * (k + 1) ^ deg :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.le_mul_of_pos_left _ two_pos)
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have := GoldreichLevin.precision_pos deg k
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact_mod_cast hnat

theorem coreSeedLen_parameter_bounds {imgLen : ℕ → ℕ} {d γ_core E n k : ℕ}
    (hk : k = GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)
    (hn0 : coreSeedLen imgLen d γ_core 0 ≤ n)
    (hcs_pow : coreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E) :
    coreSeedLen imgLen d γ_core k ≤ n ∧
      n < coreSeedLen imgLen d γ_core (k + 1) ∧
      n ≤ k ^ E ∧
      k < n ∧
      1 ≤ n := by
  subst hk
  have hfits := GeneratorReindex.parameter_fits hn0
  have hlt_next :=
    GeneratorReindex.lt_length_succ_parameter (coreSeedLen_ge_succ imgLen d γ_core) n
  have hk_lt_n : GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n < n :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((coreSeedLen_ge_succ imgLen d γ_core _).trans hfits)
  exact ⟨hfits, hlt_next, hlt_next.le.trans hcs_pow, hk_lt_n, by omega⟩

theorem fullGen_condSeedSet_entropy_ge
    {g : List Bool → List Bool} {imgLen : ℕ → ℕ}
    (himgLen : ∀ x, (g x).length = imgLen x.length)
    (E δ γ d γ_core : ℕ) (hd : d = 2 * (E * (2 * δ + 4) + 4))
    (S : ∀ k, Finset (BitString k)) (hS : ∀ k, (S k).Nonempty) (r : ∀ k, Fin (k + 1))
    (hS_eq : ∀ k,
      S k = regularityBucket (fun x : BitString k => ofList (imgLen k) (g (List.ofFn x))) (r k))
    (hdense : ∀ k, 2 ^ k ≤ (k + 1) * (S k).card)
    {n k : ℕ} (hk_eq : k = GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n)
    (hn0 : coreSeedLen imgLen d γ_core 0 ≤ n) (hlog_n1 : 1 ≤ Nat.log 2 n)
    (hk8 : 8 ≤ k) (hk_2d : 2 * (d * Nat.log 2 k) ≤ k)
    (hgap : (r k).val + d * Nat.log 2 k ≤ k)
    (hcs_pow : coreSeedLen imgLen d γ_core (k + 1) ≤ k ^ E) :
    (n : ℝ) - ((2 * d + 4 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) ≤
      PMF.entropy ((PMF.uniformOfFinset (condSeedSet imgLen d γ_core S r n)
        (condSeedSet_nonempty imgLen d γ_core S hS r n)).map fun x =>
          BitString.ofList (n + γ * Nat.log 2 n)
            (fullGen g imgLen d γ_core γ (List.ofFn x))) := by
  subst hk_eq
  set k := GeneratorReindex.parameter (coreSeedLen imgLen d γ_core) n
  let f_k (x : BitString k) : BitString (imgLen k) := ofList (imgLen k) (g (List.ofFn x))
  have hS_reg : (regularityBucket f_k (r k)).Nonempty := hS_eq k ▸ hS k
  obtain ⟨hfits, -, hn_le_pow, hk_lt_n, hn_pos⟩ :=
    coreSeedLen_parameter_bounds (k := k) rfl hn0 hcs_pow
  have hcs_def : coreSeedLen imgLen d γ_core k =
      (Nat.log 2 k + 1) + k + k * imgLen k + h2Rows d γ_core k * k := rfl
  have hh2_pos : 1 ≤ h2Rows d γ_core k * k :=
    Nat.mul_pos (by unfold h2Rows mMax; omega) (by omega)
  have hlhl_pos : 1 ≤ lhlPrefixLen d k n := by unfold lhlPrefixLen; omega
  have hlhl_le_n : lhlPrefixLen d k n ≤ n := by unfold lhlPrefixLen; omega
  have hdist_core :
      dist (coreLHLDist f_k (r k) hS_reg (l1Val_le d k (r k).val)
          (l2Val_le_h2Rows d γ_core k (r k).val))
        (unifCoreDist k (imgLen k) (l1Val d k (r k).val) (l2Val d k (r k).val)
          (h2Rows d γ_core k)) ≤ 1 / (lhlPrefixLen d k n : ℝ) ^ 2 :=
    (dist_coreLHLDist_unifCoreDist_le_of_gap f_k (r k) hS_reg (hS_eq k ▸ hdense k) hgap).trans <|
      (hd ▸ sqrt_lhl_err_le (δ := δ) hk8 hn_pos hn_le_pow).trans <|
        one_div_le_one_div_of_le (by positivity) <| by
          exact_mod_cast ((Nat.pow_le_pow_left hlhl_le_n 2).trans
            (Nat.pow_le_pow_right hn_pos (Nat.le_add_left 2 δ))).trans (by omega :
              n ^ (δ + 2) ≤ 4 * n ^ (δ + 2))
  have hent := entropy_fullGen_condSeedSet_ge g imgLen d γ_core γ S hS r rfl hfits hk_2d
    (fun x => by simp only [himgLen, List.length_ofFn]) (hS_eq k) hdist_core
  have hlog_kn_r : (Nat.log 2 k : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast Nat.log_mono_right hk_lt_n.le
  refine le_trans ?_ hent
  unfold lhlPrefixLen
  rw [Nat.cast_sub (by omega : 2 * (d * Nat.log 2 k) + Nat.log 2 k + 1 ≤ n)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hlog_kn_r (Nat.cast_nonneg (α := ℝ) d),
    (by exact_mod_cast hlog_n1 : (1 : ℝ) ≤ Nat.log 2 n)]

end CslibFrontier.Crypto.ScheduleCondEPPRG
