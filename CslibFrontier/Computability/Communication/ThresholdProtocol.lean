module

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.DepthTwo
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Computability.Communication.BoxNorm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public-coin communication complexity of linear threshold and majority-of-threshold circuits

Nisan's randomized communication upper bound shows that every real-weight linear threshold function
on `n` inputs has public-coin communication complexity `O(log n + log (1 / ε))` with error at most
`ε`, and every fan-in-`s` majority of real-weight threshold gates (`MAJ_s ∘ THR`) has public-coin
communication complexity `O(log n + log s)` with bias `Ω(1 / s)` under every bipartition of its
inputs.

The proof compresses Alice's and Bob's partial sums into integer ranks in `Fin (2 ^ (n₁ + 1))`,
reducing every real-weight threshold function to integer comparison (`GT`) without integer weight
bounds. Integer comparison on `k`-bit strings is then solved in `36 * (⌈log₂(k + 1)⌉ + m) + 1`
bits with error at most `2 ^ (-m)` by a noisy binary search random walk on the prefix tree using
5-bit inner-product equality checks and an exponential-moment potential analysis. Finally, Nisan's
majority sampling lemma lifts single-gate protocols with error `1 / (4 (s + 1))` to a protocol for
the majority of `s` gates with error at most `1 / 2 - 1 / (4 (s + 1))`.

## Main results

* `CslibFrontier.Computability.Communication.gt_publicCoin_ecomplexity_le`: `O(log k + m)`
  public-coin protocol for integer comparison on `k`-bit naturals with error `2 ^ (-m)`.
* `CslibFrontier.Computability.Communication.ltf_publicCoin_ecomplexity_le`: `O(log n₁ + m)`
  public-coin protocol for arbitrary real-weight linear threshold functions.
-/

public section

namespace CslibFrontier.Computability.Communication

open Finset Cslib Cslib.BitString Cslib.Communication Cslib.Circuits.Boolean Cslib.Probability
open scoped BigOperators

/-! ### Prefix inner-product equality test -/

section PrefixEquality

/-- Parity over `ZMod 2` of the inner product of `x` and `u` restricted to indices `< m`. -/
private def prefixDot {K : ℕ} (m : ℕ) (x u : BitString K) : ZMod 2 :=
  ∑ j : Fin K, if j.val < m ∧ x j = true ∧ u j = true then (1 : ZMod 2) else 0

/-- A 5-bit inner-product prefix equality test: Alice sends 5 inner-product bits and Bob replies
with 1 bit indicating whether all 5 match. -/
private def prefixEqProtocol {K : ℕ} (m : ℕ) (us : Fin 5 → BitString K) :
    Protocol (BitString K) (BitString K) Bool :=
  Protocol.aliceSend 5 (fun x (i : Fin 5) => decide (prefixDot m x (us i) = 1)) fun a =>
    Protocol.bob (fun y => decide (a = fun i => decide (prefixDot m y (us i) = 1)))
      (.output false) (.output true)

private theorem run_prefixEqProtocol {K : ℕ} (m : ℕ) (us : Fin 5 → BitString K)
    (x y : BitString K) :
    (prefixEqProtocol m us).run x y =
      decide (∀ i : Fin 5, prefixDot m x (us i) = prefixDot m y (us i)) := by
  simp only [prefixEqProtocol, Protocol.run_aliceSend, Protocol.run_bob, Protocol.run_output]
  have hiff : ((fun i : Fin 5 => decide (prefixDot m x (us i) = 1)) =
      fun i : Fin 5 => decide (prefixDot m y (us i) = 1)) ↔
      ∀ i : Fin 5, prefixDot m x (us i) = prefixDot m y (us i) := by
    have hz : ∀ a b : ZMod 2, (decide (a = 1) = decide (b = 1)) → a = b := by decide
    constructor
    · intro h i
      exact hz _ _ (congrFun h i)
    · intro h
      funext i
      rw [h i]
  by_cases hp : ∀ i : Fin 5, prefixDot m x (us i) = prefixDot m y (us i)
  · rw [decide_eq_true (hiff.mpr hp), decide_eq_true hp]
    rfl
  · rw [decide_eq_false (mt hiff.mp hp), decide_eq_false hp]
    rfl

private theorem depth_prefixEqProtocol {K : ℕ} (m : ℕ) (us : Fin 5 → BitString K) :
    (prefixEqProtocol m us).depth ≤ 6 := by
  unfold prefixEqProtocol
  exact Protocol.depth_aliceSend_le (d := 1) fun _ => by simp

private theorem prefixDot_update {K : ℕ} (m : ℕ) (x u : BitString K) (j₀ : Fin K)
    (hj₀ : j₀.val < m) :
    prefixDot m x (Function.update u j₀ (!u j₀)) =
      prefixDot m x u + if x j₀ = true then (1 : ZMod 2) else 0 := by
  unfold prefixDot
  have hsplit (v : BitString K) :
      (∑ j : Fin K, if j.val < m ∧ x j = true ∧ v j = true then (1 : ZMod 2) else 0) =
        (if j₀.val < m ∧ x j₀ = true ∧ v j₀ = true then (1 : ZMod 2) else 0) +
          ∑ j ∈ Finset.univ.erase j₀,
            if j.val < m ∧ x j = true ∧ v j = true then (1 : ZMod 2) else 0 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
  rw [hsplit, hsplit]
  have herase :
      (∑ j ∈ Finset.univ.erase j₀,
        if j.val < m ∧ x j = true ∧ Function.update u j₀ (!u j₀) j = true
        then (1 : ZMod 2) else 0) =
      ∑ j ∈ Finset.univ.erase j₀,
        if j.val < m ∧ x j = true ∧ u j = true then (1 : ZMod 2) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [herase, Function.update_self]
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  cases hx : x j₀ <;> cases hu : u j₀ <;>
    simp only [hj₀, Bool.not_false, Bool.not_true, Bool.false_eq_true, and_self, and_true,
      and_false, ↓reduceIte, zero_add, add_zero]
  · exact add_comm _ _
  · rw [add_comm (1 : ZMod 2), add_assoc, h2, add_zero]

private theorem card_prefixDot_eq_of_prefix_ne {K : ℕ} (m : ℕ) {x y : BitString K}
    (hne : ∃ j : Fin K, j.val < m ∧ x j ≠ y j) :
    2 * #(Finset.univ.filter fun u : BitString K => prefixDot m x u = prefixDot m y u) =
      2 ^ K := by
  obtain ⟨j₀, hj₀, hxy⟩ := hne
  let flip : BitString K → BitString K := fun u => Function.update u j₀ (!u j₀)
  have hflip_inv : Function.Involutive flip := fun u => by
    funext j
    by_cases h : j = j₀
    · subst h; simp [flip]
    · simp [flip, h]
  have hz₁ : ∀ a b : ZMod 2, (a = b + 1 ↔ ¬a = b) := by decide
  have hz₂ : ∀ a b : ZMod 2, (a + 1 = b ↔ ¬a = b) := by decide
  have htoggle (u : BitString K) :
      (prefixDot m x (flip u) = prefixDot m y (flip u)) ↔
        ¬(prefixDot m x u = prefixDot m y u) := by
    rw [prefixDot_update m x u j₀ hj₀, prefixDot_update m y u j₀ hj₀]
    cases hx : x j₀ <;> cases hy : y j₀
    · exact absurd (hx.trans hy.symm) hxy
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hz₁ _ _
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hz₂ _ _
    · exact absurd (hx.trans hy.symm) hxy
  have hbij :
      #(Finset.univ.filter fun u : BitString K => prefixDot m x u = prefixDot m y u) =
        #(Finset.univ.filter fun u : BitString K => prefixDot m x u ≠ prefixDot m y u) := by
    refine Finset.card_bij (fun u _ => flip u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (htoggle u).not.mpr (not_not.mpr hu)
    · intro u₁ _ u₂ _ h
      exact hflip_inv.injective h
    · intro u hu
      refine ⟨flip u, ?_, hflip_inv u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (htoggle u).mpr hu
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString K)))
    (fun u => prefixDot m x u = prefixDot m y u)
  rw [Finset.card_univ, BitString.card, ← hbij] at hsum
  omega

private theorem prob_prefixEq_false_positive {K : ℕ} (m : ℕ) {x y : BitString K}
    (hne : ∃ j : Fin K, j.val < m ∧ x j ≠ y j) :
    ((PMF.uniformOfFintype (Fin 5 → BitString K)).toOuterMeasure
      {us | (prefixEqProtocol m us).run x y = true}).toReal = 1 / 32 := by
  classical
  have hset : {us : Fin 5 → BitString K | (prefixEqProtocol m us).run x y = true} =
      {us | ∀ i : Fin 5, prefixDot m x (us i) = prefixDot m y (us i)} := by
    ext us
    simp [run_prefixEqProtocol]
  rw [hset, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let S : Finset (BitString K) :=
    Finset.univ.filter fun u => prefixDot m x u = prefixDot m y u
  have hcard : #(Finset.univ.filter fun us : Fin 5 → BitString K =>
      ∀ i : Fin 5, prefixDot m x (us i) = prefixDot m y (us i)) = (#S) ^ 5 := by
    have heq : (Finset.univ.filter fun us : Fin 5 → BitString K =>
        ∀ i : Fin 5, prefixDot m x (us i) = prefixDot m y (us i)) =
        Fintype.piFinset fun _ : Fin 5 => S := by
      ext us
      simp [S, Fintype.mem_piFinset]
    rw [heq, Fintype.card_piFinset]
    simp
  have hfilter : #{us : Fin 5 → BitString K |
      us ∈ {us | ∀ i : Fin 5, prefixDot m x (us i) = prefixDot m y (us i)}} = (#S) ^ 5 := by
    simpa only [Set.mem_ofPred_eq] using hcard
  rw [hfilter, Fintype.card_fun, Fintype.card_fin, BitString.card]
  have hS : (2 * #S : ℕ) = 2 ^ K := card_prefixDot_eq_of_prefix_ne m hne
  have hSR : (2 : ℝ) * (#S : ℝ) = (2 : ℝ) ^ K := by exact_mod_cast hS
  have hpos : (2 : ℝ) ^ K ≠ 0 := by positivity
  have hSR' : (#S : ℝ) = (2 : ℝ) ^ K / 2 := by linarith
  push_cast
  rw [hSR']
  field_simp
  ring

private theorem prefixEq_true_of_prefix_eq {K : ℕ} (m : ℕ) {x y : BitString K}
    (heq : ∀ j : Fin K, j.val < m → x j = y j) (us : Fin 5 → BitString K) :
    (prefixEqProtocol m us).run x y = true := by
  rw [run_prefixEqProtocol, decide_eq_true_iff]
  intro i
  unfold prefixDot
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < m
  · rw [heq j hj]
  · simp [hj]

end PrefixEquality

/-! ### Noisy binary search on the prefix tree for integer comparison -/

section NoisyBinarySearch

/-- State of the noisy binary search walk: a root-to-node path `path` of length `≤ d` and a
confirmation-tail depth `tail` (nonzero only at leaves `path.length = d`). -/
private structure WalkState where
  path : List Bool
  tail : ℕ
deriving DecidableEq

/-- MSB-first binary value of a Boolean list. -/
private def bitsToNat : List Bool → ℕ :=
  List.foldl (fun acc b => 2 * acc + b.toNat) 0

private theorem bitsToNat_nil : bitsToNat [] = 0 := rfl

private theorem bitsToNat_append_singleton (l : List Bool) (b : Bool) :
    bitsToNat (l ++ [b]) = 2 * bitsToNat l + b.toNat := by
  simp [bitsToNat, List.foldl_append]

private theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [bitsToNat]
  | append_singleton l b ih =>
    rw [bitsToNat_append_singleton, List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp <;> omega

/-- MSB-first `d`-bit expansion of `n`. -/
private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, n => natToBits d (n / 2) ++ [decide (n % 2 = 1)]

private theorem length_natToBits (d n : ℕ) : (natToBits d n).length = d := by
  induction d generalizing n with
  | zero => rfl
  | succ d ih => simp [natToBits, ih]

private theorem bitsToNat_natToBits {d n : ℕ} (hn : n < 2 ^ d) :
    bitsToNat (natToBits d n) = n := by
  induction d generalizing n with
  | zero => simp at hn; simp [natToBits, bitsToNat, hn]
  | succ d ih =>
    rw [natToBits, bitsToNat_append_singleton, ih (by rw [pow_succ] at hn; omega)]
    cases h : n % 2 == 1
    · have : n % 2 = 0 := by simp at h; omega
      simp [this]; omega
    · have : n % 2 = 1 := by simp at h; omega
      simp [this]; omega

private theorem bitsToNat_eq_iff_of_length {l₁ l₂ : List Bool} (hlen : l₁.length = l₂.length) :
    bitsToNat l₁ = bitsToNat l₂ ↔ l₁ = l₂ := by
  refine ⟨fun h => ?_, fun h => congrArg bitsToNat h⟩
  induction l₁ using List.reverseRecOn generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton l₁ b₁ ih =>
    cases l₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l₂ b₂ =>
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      rw [bitsToNat_append_singleton, bitsToNat_append_singleton] at h
      have hb : b₁.toNat = b₂.toNat := by cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega
      have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      have hl : bitsToNat l₁ = bitsToNat l₂ := by omega
      rw [ih hlen hl, hb']

/-- Length of the longest common prefix of two Boolean lists. -/
private def lcpLen : List Bool → List Bool → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then lcpLen as bs + 1 else 0

private theorem lcpLen_le_left (l₁ l₂ : List Bool) : lcpLen l₁ l₂ ≤ l₁.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [lcpLen]
    | cons b bs =>
      unfold lcpLen
      split_ifs
      · simp [Nat.succ_le_succ (ih bs)]
      · simp

private theorem lcpLen_le_right (l₁ l₂ : List Bool) : lcpLen l₁ l₂ ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [lcpLen]
    | cons b bs =>
      unfold lcpLen
      split_ifs
      · simp [Nat.succ_le_succ (ih bs)]
      · simp

private theorem lcpLen_eq_left_iff {l₁ l₂ : List Bool} :
    lcpLen l₁ l₂ = l₁.length ↔ l₁ <+: l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [lcpLen]
    | cons b bs =>
      unfold lcpLen
      by_cases hab : a = b
      · subst hab; simp [ih]
      · simp [hab]

private theorem lcpLen_append_singleton_of_not_prefix {l₁ l₂ : List Bool} (b : Bool)
    (h : ¬l₁ <+: l₂) : lcpLen (l₁ ++ [b]) l₂ = lcpLen l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact absurd (List.nil_prefix) h
  | cons a as ih =>
    cases l₂ with
    | nil => simp [lcpLen]
    | cons c cs =>
      simp only [List.cons_append, lcpLen]
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte]
        have h' : ¬as <+: cs := fun hp => h (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
        rw [ih h']
      · simp [hac]

private theorem lcpLen_dropLast_of_not_prefix {l₁ l₂ : List Bool} (h : ¬l₁ <+: l₂) :
    lcpLen l₁.dropLast l₂ = lcpLen l₁ l₂ := by
  cases l₁ using List.reverseRecOn with
  | nil => exact absurd List.nil_prefix h
  | append_singleton p b =>
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    simp only [List.dropLast_singleton, List.append_nil]
    by_cases hp : p <+: l₂
    · obtain ⟨t, ht⟩ := hp
      cases t with
      | nil =>
        rw [List.append_nil] at ht
        subst ht
        have hlen_p : ∀ q : List Bool, lcpLen (q ++ [b]) q = q.length := by
          intro q
          induction q with
          | nil => simp [lcpLen]
          | cons a as ih => simp [lcpLen, ih]
        rw [hlen_p p, lcpLen_eq_left_iff.mpr List.prefix_rfl]
      | cons c cs =>
        have hbc : b ≠ c := fun h' => h ⟨cs, by subst h'; simpa [List.append_assoc] using ht⟩
        rw [← ht]
        have h1 : ∀ (q : List Bool), lcpLen (q ++ [b]) (q ++ c :: cs) = q.length := by
          intro q
          induction q with
          | nil => simp [lcpLen, hbc]
          | cons a as ih => simp [lcpLen, ih]
        rw [h1, lcpLen_eq_left_iff.mpr ⟨c :: cs, rfl⟩]
    · exact (lcpLen_append_singleton_of_not_prefix b hp).symm

private theorem lcpLen_dropLast_of_prefix {l₁ l₂ : List Bool} (h : l₁ <+: l₂) (_hne : l₁ ≠ []) :
    lcpLen l₁.dropLast l₂ = l₁.length - 1 := by
  have hsub : l₁.dropLast <+: l₂ := (List.dropLast_prefix l₁).trans h
  rw [lcpLen_eq_left_iff.mpr hsub, List.length_dropLast]

private theorem lcpLen_append_singleton_of_prefix {l₁ l₂ : List Bool} (b : Bool)
    (h : l₁ <+: l₂) (hlt : l₁.length < l₂.length) :
    lcpLen (l₁ ++ [b]) l₂ =
      if b = l₂[l₁.length] then l₁.length + 1 else l₁.length := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | nil => rw [List.append_nil] at ht; subst ht; omega
  | cons c cs =>
    have hget : l₂[l₁.length] = c := by simp [← ht]
    rw [hget, ← ht]
    clear ht hget hlt
    induction l₁ with
    | nil =>
      by_cases hbc : b = c <;> simp [lcpLen, hbc]
    | cons a as ih =>
      simp only [List.cons_append, lcpLen, ↓reduceIte, List.length_cons]
      rw [ih]
      split_ifs <;> omega

/-- Interval lower endpoint represented by `path` at tree depth `d`. -/
private def nodeLo (d : ℕ) (path : List Bool) : ℕ :=
  bitsToNat path * 2 ^ (d - path.length)

/-- Interval upper endpoint represented by `path` at tree depth `d`. -/
private def nodeHi (d : ℕ) (path : List Bool) : ℕ :=
  (bitsToNat path + 1) * 2 ^ (d - path.length)

/-- Interval midpoint represented by `path` at tree depth `d` (when `path.length < d`). -/
private def nodeMid (d : ℕ) (path : List Bool) : ℕ :=
  (2 * bitsToNat path + 1) * 2 ^ (d - path.length - 1)

private theorem prefix_natToBits_iff {d L : ℕ} (hL : L < 2 ^ d) {path : List Bool}
    (hlen : path.length ≤ d) :
    path <+: natToBits d L ↔ nodeLo d path ≤ L ∧ L < nodeHi d path := by
  have htake : ∀ (m k L : ℕ), k ≤ m →
      (natToBits m L).take k = natToBits k (L / 2 ^ (m - k)) := by
    intro m
    induction m with
    | zero =>
      intro k L hk
      obtain rfl : k = 0 := by omega
      simp [natToBits]
    | succ m ih =>
      intro k L hk
      by_cases hkm : k = m + 1
      · subst hkm
        simp [length_natToBits]
      · have hk' : k ≤ m := by omega
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [natToBits, List.take_append_of_le_length (by rw [length_natToBits]; exact hk'),
          ih k (L / 2) hk', hsub, pow_succ', Nat.div_div_eq_div_mul]
  have hpref : path <+: natToBits d L ↔ path = (natToBits d L).take path.length := by
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht, List.take_left]
    · intro h
      rw [h]
      exact List.take_prefix _ _
  rw [hpref, htake d path.length L hlen]
  have hdivlt : L / 2 ^ (d - path.length) < 2 ^ path.length := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_cancel' hlen]
    exact hL
  rw [← bitsToNat_eq_iff_of_length (by rw [length_natToBits]), bitsToNat_natToBits hdivlt]
  have hpos : 0 < 2 ^ (d - path.length) := Nat.two_pow_pos _
  simp only [nodeLo, nodeHi]
  constructor
  · intro h
    have hmod := Nat.div_add_mod L (2 ^ (d - path.length))
    have hlt := Nat.mod_lt L hpos
    rw [← h, mul_comm] at hmod
    constructor
    · omega
    · rw [add_mul, one_mul]; omega
  · intro ⟨hlo, hhi⟩
    symm
    exact Nat.div_eq_of_lt_le hlo (by nlinarith)

private theorem nodeMid_eq {d : ℕ} {path : List Bool} (_hlt : path.length < d) :
    nodeMid d path = nodeLo d (path ++ [true]) ∧
      nodeHi d (path ++ [false]) = nodeMid d path := by
  have hsub : d - (path ++ [true]).length = d - path.length - 1 := by simp; omega
  have hsub' : d - (path ++ [false]).length = d - path.length - 1 := by simp; omega
  constructor <;>
    simp only [nodeMid, nodeLo, nodeHi, bitsToNat_append_singleton, Bool.toNat_true,
      Bool.toNat_false, add_zero, hsub, hsub']

/-- Potential function `Φ` of a walk state relative to target leaf `L < 2 ^ d`. -/
private def walkPhi (d L : ℕ) (st : WalkState) : ℤ :=
  let lp := natToBits d L
  let c := lcpLen st.path lp
  if st.path = lp then (st.tail : ℤ)
  else -(((d - c) + (st.path.length - c) + st.tail : ℕ) : ℤ)

/-- Coins for one step of the noisy binary search walk: 3 independent 5-bit equality checks. -/
private abbrev StepCoin (K : ℕ) := Fin 3 → Fin 5 → BitString K

/-- State transition of one step given the 3 equality test outcomes `(eqLo, eqHi, eqMid)`. -/
private def nextWalkState (d : ℕ) (st : WalkState) (eqLo eqHi eqMid : Bool) : WalkState :=
  if st.path.length < d then
    if eqLo && !eqHi then
      ⟨st.path ++ [eqMid], 0⟩
    else
      ⟨st.path.dropLast, 0⟩
  else
    if eqLo && !eqHi then
      ⟨st.path, st.tail + 1⟩
    else if 0 < st.tail then
      ⟨st.path, st.tail - 1⟩
    else
      ⟨st.path.dropLast, 0⟩

/-- Indices `(m₀, m₁, m₂)` queried by one walk step at state `st`. -/
private def stepQueries (d : ℕ) (st : WalkState) : ℕ × ℕ × ℕ :=
  if st.path.length < d then
    (nodeLo d st.path, nodeHi d st.path, nodeMid d st.path)
  else
    (bitsToNat st.path, bitsToNat st.path + 1, 0)

/-- Deterministic protocol executing one step of the walk with fixed coins `c`. -/
private def walkStepProtocol (d : ℕ) (st : WalkState) (c : StepCoin (2 ^ d)) :
    Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) WalkState :=
  let q := stepQueries d st
  (prefixEqProtocol q.1 (c 0)).bind fun eqLo =>
    (prefixEqProtocol q.2.1 (c 1)).bind fun eqHi =>
      (prefixEqProtocol q.2.2 (c 2)).bind fun eqMid =>
        .output (nextWalkState d st eqLo eqHi eqMid)

private theorem depth_walkStepProtocol (d : ℕ) (st : WalkState) (c : StepCoin (2 ^ d)) :
    (walkStepProtocol d st c).depth ≤ 18 := by
  unfold walkStepProtocol
  refine (Protocol.depth_bind_le (d := 12) fun _ => ?_).trans
    (Nat.add_le_add_right (depth_prefixEqProtocol _ _) 12)
  refine (Protocol.depth_bind_le (d := 6) fun _ => ?_).trans
    (Nat.add_le_add_right (depth_prefixEqProtocol _ _) 6)
  refine (Protocol.depth_bind_le (d := 0) fun _ => by simp).trans ?_
  simpa using depth_prefixEqProtocol _ _

/-- Deterministic state update induced by `walkStepProtocol`. -/
private def walkStep (d : ℕ) (x y : BitString (2 ^ d)) (st : WalkState)
    (c : StepCoin (2 ^ d)) : WalkState :=
  (walkStepProtocol d st c).run x y

/-- State validity invariant: `path.length ≤ d` and `path.length < d → tail = 0`. -/
private def WalkState.Valid (d : ℕ) (st : WalkState) : Prop :=
  st.path.length ≤ d ∧ (st.path.length < d → st.tail = 0)

private theorem valid_nextWalkState {d : ℕ} {st : WalkState} (hv : st.Valid d)
    (eqLo eqHi eqMid : Bool) : (nextWalkState d st eqLo eqHi eqMid).Valid d := by
  unfold WalkState.Valid at hv ⊢
  unfold nextWalkState
  split_ifs <;> simp_all <;> omega

private theorem walkPhi_nextWalkState_ge_sub_one {d L : ℕ} (hL : L < 2 ^ d)
    {st : WalkState} (hv : st.Valid d) (eqLo eqHi eqMid : Bool) :
    walkPhi d L st - 1 ≤ walkPhi d L (nextWalkState d st eqLo eqHi eqMid) := by
  have hlp : (natToBits d L).length = d := length_natToBits d L
  obtain ⟨hlen, htail⟩ := hv
  unfold nextWalkState
  split_ifs with hlt hgood hgood2 hpos
  · -- internal node -> child `st.path ++ [eqMid]`
    have ht0 : st.tail = 0 := htail hlt
    have hne : st.path ≠ natToBits d L := fun h => by rw [h, hlp] at hlt; omega
    have hcl : lcpLen st.path (natToBits d L) ≤ st.path.length := lcpLen_le_left _ _
    have hcr : lcpLen st.path (natToBits d L) ≤ d := (lcpLen_le_right _ _).trans_eq hlp
    unfold walkPhi
    dsimp only
    simp only [hne, ↓reduceIte, ht0]
    by_cases hp : st.path <+: natToBits d L
    · have hc := lcpLen_eq_left_iff.mpr hp
      have hc' := lcpLen_append_singleton_of_prefix eqMid hp (by rw [hlp]; exact hlt)
      by_cases heq : st.path ++ [eqMid] = natToBits d L
      · simp only [heq, ↓reduceIte]; omega
      · simp only [heq, ↓reduceIte, hc, hc', List.length_append, List.length_singleton]
        split_ifs <;> omega
    · have hc' := lcpLen_append_singleton_of_not_prefix eqMid hp
      have hne' : st.path ++ [eqMid] ≠ natToBits d L := fun h =>
        hp (by rw [← h]; exact List.prefix_append _ _)
      simp only [hne', ↓reduceIte, hc', List.length_append, List.length_singleton]
      omega
  · -- internal node -> parent `st.path.dropLast`
    have ht0 : st.tail = 0 := htail hlt
    have hne : st.path ≠ natToBits d L := fun h => by rw [h, hlp] at hlt; omega
    have hne' : st.path.dropLast ≠ natToBits d L := fun h => by
      have : st.path.dropLast.length = d := by rw [h, hlp]
      rw [List.length_dropLast] at this; omega
    have hcl : lcpLen st.path (natToBits d L) ≤ st.path.length := lcpLen_le_left _ _
    have hcr : lcpLen st.path (natToBits d L) ≤ d := (lcpLen_le_right _ _).trans_eq hlp
    unfold walkPhi
    dsimp only
    simp only [hne, hne', ↓reduceIte, ht0]
    by_cases hnil : st.path = []
    · simp [hnil]
    · by_cases hp : st.path <+: natToBits d L
      · rw [lcpLen_eq_left_iff.mpr hp, lcpLen_dropLast_of_prefix hp hnil, List.length_dropLast]
        omega
      · rw [lcpLen_dropLast_of_not_prefix hp, List.length_dropLast]
        have : lcpLen st.path (natToBits d L) < st.path.length :=
          lt_of_le_of_ne hcl (mt lcpLen_eq_left_iff.mp hp)
        omega
  · -- leaf -> increment tail
    unfold walkPhi
    dsimp only
    by_cases heq : st.path = natToBits d L
    · simp only [heq, ↓reduceIte]; omega
    · simp only [heq, ↓reduceIte]; omega
  · -- leaf with tail > 0 -> decrement tail
    unfold walkPhi
    dsimp only
    by_cases heq : st.path = natToBits d L
    · simp only [heq, ↓reduceIte]; omega
    · simp only [heq, ↓reduceIte]; omega
  · -- leaf with tail = 0 -> parent `st.path.dropLast`
    have ht0 : st.tail = 0 := by omega
    have hlen_eq : st.path.length = d := by omega
    have hcl : lcpLen st.path (natToBits d L) ≤ st.path.length := lcpLen_le_left _ _
    unfold walkPhi
    dsimp only
    by_cases hnil : st.path = []
    · have hd0 : d = 0 := by rw [hnil] at hlen_eq; simpa using hlen_eq.symm
      subst hd0
      simp [hnil, ht0, natToBits]
    · have hne' : st.path.dropLast ≠ natToBits d L := fun h => by
        have := congrArg List.length h
        rw [List.length_dropLast, hlp] at this
        have : 0 < st.path.length := List.length_pos_iff.mpr hnil
        omega
      simp only [hne', ↓reduceIte]
      by_cases heq : st.path = natToBits d L
      · simp only [heq, ↓reduceIte, ht0]
        rw [lcpLen_dropLast_of_prefix List.prefix_rfl (by rw [← heq]; exact hnil),
          List.length_dropLast, hlp]
        have : 0 < d := by rw [← hlen_eq]; exact List.length_pos_iff.mpr hnil
        omega
      · simp only [heq, ↓reduceIte, ht0]
        have hnp : ¬st.path <+: natToBits d L := fun hp => by
          obtain ⟨t, ht⟩ := hp
          have htlen := congrArg List.length ht
          rw [List.length_append, hlen_eq, hlp] at htlen
          have ht0' : t = [] := List.eq_nil_of_length_eq_zero (by omega)
          exact heq (by simpa [ht0'] using ht)
        rw [lcpLen_dropLast_of_not_prefix hnp, List.length_dropLast]
        have : lcpLen st.path (natToBits d L) < st.path.length :=
          lt_of_le_of_ne hcl (mt lcpLen_eq_left_iff.mp hnp)
        omega

/-- Exact potential increase by `+1` when the three equality tests return true answers relative to
first differing index `L < 2 ^ d`. -/
private theorem walkPhi_nextWalkState_eq_add_one {d L : ℕ} (hL : L < 2 ^ d)
    {st : WalkState} (hv : st.Valid d) :
    let q := stepQueries d st
    walkPhi d L (nextWalkState d st (decide (q.1 ≤ L)) (decide (q.2.1 ≤ L))
      (decide (q.2.2 ≤ L))) = walkPhi d L st + 1 := by
  have hlp : (natToBits d L).length = d := length_natToBits d L
  obtain ⟨hlen, htail⟩ := hv
  dsimp only [stepQueries, nextWalkState]
  by_cases hlt : st.path.length < d
  · simp only [hlt, ↓reduceIte]
    have ht0 : st.tail = 0 := htail hlt
    have hne : st.path ≠ natToBits d L := fun h => by rw [h, hlp] at hlt; omega
    have hcl : lcpLen st.path (natToBits d L) ≤ st.path.length := lcpLen_le_left _ _
    have hpref_iff := prefix_natToBits_iff hL hlen
    by_cases hgood : nodeLo d st.path ≤ L ∧ L < nodeHi d st.path
    · have hcond : (decide (nodeLo d st.path ≤ L) && !decide (nodeHi d st.path ≤ L)) = true := by
        simp [hgood.1, not_le.mpr hgood.2]
      simp only [hcond, ↓reduceIte]
      have hp : st.path <+: natToBits d L := hpref_iff.mpr hgood
      have hc := lcpLen_eq_left_iff.mpr hp
      set b := decide (nodeMid d st.path ≤ L)
      have hb_match : b = (natToBits d L)[st.path.length]'(by rw [hlp]; exact hlt) := by
        have hlen' : (st.path ++ [b]).length ≤ d := by simp; omega
        have hp' : st.path ++ [b] <+: natToBits d L := by
          rw [prefix_natToBits_iff hL hlen']
          obtain ⟨hmidLo, hmidHi⟩ := nodeMid_eq hlt
          by_cases hm : nodeMid d st.path ≤ L
          · have hb1 : b = true := decide_eq_true hm
            rw [hb1]
            have hhi_eq : nodeHi d (st.path ++ [true]) = nodeHi d st.path := by
              have hsub : d - (st.path ++ [true]).length = d - st.path.length - 1 := by simp; omega
              have hpow : 2 ^ (d - st.path.length) = 2 ^ (d - st.path.length - 1) * 2 := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              simp only [nodeHi, bitsToNat_append_singleton, Bool.toNat_true, hsub]
              rw [hpow]
              ring
            exact ⟨hmidLo ▸ hm, hhi_eq ▸ hgood.2⟩
          · have hb0 : b = false := decide_eq_false hm
            rw [hb0]
            have hlo_eq : nodeLo d (st.path ++ [false]) = nodeLo d st.path := by
              have hsub : d - (st.path ++ [false]).length = d - st.path.length - 1 := by
                simp; omega
              have hpow : 2 ^ (d - st.path.length) = 2 ^ (d - st.path.length - 1) * 2 := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega)]
              simp only [nodeLo, bitsToNat_append_singleton, Bool.toNat_false, add_zero, hsub]
              rw [hpow]
              ring
            exact ⟨hlo_eq ▸ hgood.1, hmidHi.symm ▸ lt_of_not_ge hm⟩
        obtain ⟨t, ht⟩ := hp'
        have hlen_app : st.path.length < (st.path ++ [b] ++ t).length := by
          rw [ht, hlp]; exact hlt
        have hidx : (st.path ++ [b] ++ t)[st.path.length]'hlen_app = b := by
          rw [List.getElem_append_left (by simp : st.path.length < (st.path ++ [b]).length)]
          simp
        simpa [ht] using hidx.symm
      have hc' : lcpLen (st.path ++ [b]) (natToBits d L) = st.path.length + 1 := by
        rw [lcpLen_append_singleton_of_prefix b hp (by rw [hlp]; exact hlt)]
        simp [hb_match]
      unfold walkPhi
      dsimp only
      simp only [hne, ↓reduceIte, ht0]
      by_cases heq : st.path ++ [b] = natToBits d L
      · simp only [heq, ↓reduceIte]
        have : st.path.length + 1 = d := by
          have := congrArg List.length heq
          simpa [hlp] using this
        rw [hc]
        omega
      · simp only [heq, ↓reduceIte, hc, hc', List.length_append, List.length_singleton]
        omega
    · have hcond : (decide (nodeLo d st.path ≤ L) && !decide (nodeHi d st.path ≤ L)) = false := by
        by_cases h1 : nodeLo d st.path ≤ L <;> by_cases h2 : nodeHi d st.path ≤ L <;> simp_all
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hnp : ¬st.path <+: natToBits d L := mt hpref_iff.mp hgood
      have hne' : st.path.dropLast ≠ natToBits d L := fun h => by
        have := congrArg List.length h
        rw [List.length_dropLast, hlp] at this; omega
      have hcl_lt : lcpLen st.path (natToBits d L) < st.path.length :=
        lt_of_le_of_ne hcl (mt lcpLen_eq_left_iff.mp hnp)
      unfold walkPhi
      dsimp only
      simp only [hne, hne', ↓reduceIte, ht0, lcpLen_dropLast_of_not_prefix hnp,
        List.length_dropLast]
      omega
  · -- leaf `st.path.length = d`
    simp only [hlt, ↓reduceIte]
    have hlen_eq : st.path.length = d := by omega
    have hmatch : (bitsToNat st.path ≤ L ∧ L < bitsToNat st.path + 1) ↔
        st.path = natToBits d L := by
      have h1 : (bitsToNat st.path ≤ L ∧ L < bitsToNat st.path + 1) ↔ bitsToNat st.path = L := by
        omega
      rw [h1]
      conv_lhs => rw [← bitsToNat_natToBits hL]
      exact bitsToNat_eq_iff_of_length (by rw [hlp, hlen_eq])
    by_cases heq : st.path = natToBits d L
    · have hcond : (decide (bitsToNat st.path ≤ L) && !decide (bitsToNat st.path + 1 ≤ L)) =
          true := by
        have h := hmatch.mpr heq
        simp [h.1, not_le.mpr h.2]
      simp only [hcond, ↓reduceIte]
      unfold walkPhi
      dsimp only
      simp only [heq, ↓reduceIte]
      omega
    · have hcond : (decide (bitsToNat st.path ≤ L) && !decide (bitsToNat st.path + 1 ≤ L)) =
          false := by
        have h := mt hmatch.mp heq
        by_cases h1 : bitsToNat st.path ≤ L <;> by_cases h2 : bitsToNat st.path + 1 ≤ L <;>
          simp_all
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      by_cases hpos : 0 < st.tail
      · simp only [hpos, ↓reduceIte]
        unfold walkPhi
        dsimp only
        simp only [heq, ↓reduceIte]
        omega
      · simp only [hpos, ↓reduceIte]
        have ht0 : st.tail = 0 := by omega
        have hnp : ¬st.path <+: natToBits d L := fun hp => by
          obtain ⟨t, ht⟩ := hp
          have htlen := congrArg List.length ht
          rw [List.length_append, hlen_eq, hlp] at htlen
          exact heq (by simpa [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)] using ht)
        have hcl_lt : lcpLen st.path (natToBits d L) < st.path.length :=
          lt_of_le_of_ne (lcpLen_le_left _ _) (mt lcpLen_eq_left_iff.mp hnp)
        have hne' : st.path.dropLast ≠ natToBits d L := fun h => by
          have := congrArg List.length h
          rw [List.length_dropLast, hlp] at this
          omega
        unfold walkPhi
        dsimp only
        simp only [heq, hne', ↓reduceIte, ht0, lcpLen_dropLast_of_not_prefix hnp,
          List.length_dropLast]
        omega

/-- True prefix equality indicator for strings whose first differing index is `L`. -/
private def stepBad (d L : ℕ) (x y : BitString (2 ^ d)) (st : WalkState)
    (c : StepCoin (2 ^ d)) : Bool :=
  let q := stepQueries d st
  decide ((prefixEqProtocol q.1 (c 0)).run x y ≠ decide (q.1 ≤ L) ∨
    (prefixEqProtocol q.2.1 (c 1)).run x y ≠ decide (q.2.1 ≤ L) ∨
    (prefixEqProtocol q.2.2 (c 2)).run x y ≠ decide (q.2.2 ≤ L))

/-- Probability that a single step errs when `L < 2 ^ d` is the first index where `x` and `y`
differ. -/
private theorem prob_stepBad_le {d L : ℕ} (hL : L < 2 ^ d) {x y : BitString (2 ^ d)}
    (hpref : ∀ j : Fin (2 ^ d), j.val < L → x j = y j)
    (hdiff : x ⟨L, hL⟩ ≠ y ⟨L, hL⟩) (st : WalkState) :
    ((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
      {c | stepBad d L x y st c = true}).toReal ≤ 3 / 32 := by
  classical
  set q := stepQueries d st
  have hsingle (m : ℕ) (idx : Fin 3) :
      ((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
        {c | (prefixEqProtocol m (c idx)).run x y ≠ decide (m ≤ L)}).toReal ≤ 1 / 32 := by
    by_cases hm : m ≤ L
    · have hempty : {c : StepCoin (2 ^ d) |
          (prefixEqProtocol m (c idx)).run x y ≠ decide (m ≤ L)} = ∅ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not,
          decide_eq_true hm]
        exact prefixEq_true_of_prefix_eq m (fun j hj => hpref j (lt_of_lt_of_le hj hm)) (c idx)
      rw [hempty]
      simp
    · have hne : ∃ j : Fin (2 ^ d), j.val < m ∧ x j ≠ y j :=
        ⟨⟨L, hL⟩, lt_of_not_ge hm, hdiff⟩
      have hset : {c : StepCoin (2 ^ d) |
          (prefixEqProtocol m (c idx)).run x y ≠ decide (m ≤ L)} =
          (fun c : StepCoin (2 ^ d) => c idx) ⁻¹'
            {us | (prefixEqProtocol m us).run x y = true} := by
        ext c
        simp [hm]
      rw [hset]
      have hmap : (PMF.uniformOfFintype (StepCoin (2 ^ d))).map (fun c => c idx) =
          PMF.uniformOfFintype (Fin 5 → BitString (2 ^ d)) := by
        ext u
        simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        let α := Fin 5 → BitString (2 ^ d)
        let e : {c : Fin 3 → α // c idx = u} ≃ ({j : Fin 3 // j ≠ idx} → α) :=
          { toFun := fun c j => c.1 j.1
            invFun := fun f => ⟨fun j => if h : j = idx then u else f ⟨j, h⟩, by simp⟩
            left_inv := fun ⟨c, hc⟩ => by ext j; by_cases h : j = idx <;> simp [h, hc]
            right_inv := fun f => by ext ⟨j, hj⟩; simp [hj] }
        have hcard : #(Finset.univ.filter fun c : Fin 3 → α => u = c idx) =
            Fintype.card ({j : Fin 3 // j ≠ idx} → α) := by
          rw [← Fintype.card_congr e, Fintype.card_subtype]
          congr 1; ext c; simp [eq_comm]
        have hne0 : (Fintype.card α : ENNReal) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hneT : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hcard_tot : (Fintype.card (Fin 3 → α) : ENNReal) =
            (Fintype.card α : ENNReal) * (Fintype.card ({j : Fin 3 // j ≠ idx} → α) : ENNReal) := by
          have h3 : Fintype.card {j : Fin 3 // j ≠ idx} = 2 := by
            fin_cases idx <;> decide
          simp only [Fintype.card_fun, Fintype.card_fin, h3]
          push_cast
          ring
        change (#(Finset.univ.filter fun c : Fin 3 → α => u = c idx) : ENNReal) *
            (Fintype.card (Fin 3 → α) : ENNReal)⁻¹ = (Fintype.card α : ENNReal)⁻¹
        rw [hcard, hcard_tot, ENNReal.mul_inv (Or.inl hne0) (Or.inl hneT), ← mul_assoc,
          mul_comm _ (Fintype.card α : ENNReal)⁻¹, mul_assoc,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one]
      have hmeas : (PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
          ((fun c : StepCoin (2 ^ d) => c idx) ⁻¹'
            {us | (prefixEqProtocol m us).run x y = true}) =
          (PMF.uniformOfFintype (Fin 5 → BitString (2 ^ d))).toOuterMeasure
            {us | (prefixEqProtocol m us).run x y = true} := by
        rw [← hmap, PMF.toOuterMeasure_map_apply]
      rw [hmeas, prob_prefixEq_false_positive m hne]
  have hsub : {c : StepCoin (2 ^ d) | stepBad d L x y st c = true} ⊆
      {c | (prefixEqProtocol q.1 (c 0)).run x y ≠ decide (q.1 ≤ L)} ∪
      ({c | (prefixEqProtocol q.2.1 (c 1)).run x y ≠ decide (q.2.1 ≤ L)} ∪
       {c | (prefixEqProtocol q.2.2 (c 2)).run x y ≠ decide (q.2.2 ≤ L)}) := by
    intro c hc
    simp only [stepBad, decide_eq_true_eq, Set.mem_ofPred_eq, Set.mem_union] at hc ⊢
    tauto
  have h1 := MeasureTheory.measure_mono (μ :=
    (PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure) hsub
  have h2 := MeasureTheory.measure_union_le
    (μ := (PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure)
    {c | (prefixEqProtocol q.1 (c 0)).run x y ≠ decide (q.1 ≤ L)}
    ({c | (prefixEqProtocol q.2.1 (c 1)).run x y ≠ decide (q.2.1 ≤ L)} ∪
     {c | (prefixEqProtocol q.2.2 (c 2)).run x y ≠ decide (q.2.2 ≤ L)})
  have h3 := MeasureTheory.measure_union_le
    (μ := (PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure)
    {c | (prefixEqProtocol q.2.1 (c 1)).run x y ≠ decide (q.2.1 ≤ L)}
    {c | (prefixEqProtocol q.2.2 (c 2)).run x y ≠ decide (q.2.2 ≤ L)}
  have hle : (PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
      {c | stepBad d L x y st c = true} ≤
      (PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
        {c | (prefixEqProtocol q.1 (c 0)).run x y ≠ decide (q.1 ≤ L)} +
      ((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
        {c | (prefixEqProtocol q.2.1 (c 1)).run x y ≠ decide (q.2.1 ≤ L)} +
       (PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
        {c | (prefixEqProtocol q.2.2 (c 2)).run x y ≠ decide (q.2.2 ≤ L)}) :=
    h1.trans (h2.trans (add_le_add le_rfl h3))
  have htr : ((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
      {c | stepBad d L x y st c = true}).toReal ≤
      ((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
        {c | (prefixEqProtocol q.1 (c 0)).run x y ≠ decide (q.1 ≤ L)}).toReal +
      (((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
        {c | (prefixEqProtocol q.2.1 (c 1)).run x y ≠ decide (q.2.1 ≤ L)}).toReal +
       ((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
        {c | (prefixEqProtocol q.2.2 (c 2)).run x y ≠ decide (q.2.2 ≤ L)}).toReal) := by
    have ht1 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
        ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩⟩) hle
    rwa [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top _ _,
          Cslib.Probability.PMF.toOuterMeasure_ne_top _ _⟩),
      ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)] at ht1
  linarith [hsingle q.1 0, hsingle q.2.1 1, hsingle q.2.2 2]

/-- Multi-step walk protocol running `S` noisy binary search steps from `st`. -/
private def walkRunProtocol (d : ℕ) :
    (S : ℕ) → WalkState → (Fin S → StepCoin (2 ^ d)) →
      Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) WalkState
  | 0, st, _ => .output st
  | S + 1, st, coins =>
    (walkStepProtocol d st (coins 0)).bind fun st' =>
      walkRunProtocol d S st' (Fin.tail coins)

private theorem depth_walkRunProtocol (d S : ℕ) (st : WalkState)
    (coins : Fin S → StepCoin (2 ^ d)) :
    (walkRunProtocol d S st coins).depth ≤ 18 * S := by
  induction S generalizing st with
  | zero => simp [walkRunProtocol]
  | succ S ih =>
    unfold walkRunProtocol
    refine (Protocol.depth_bind_le (d := 18 * S) fun st' => ih st' (Fin.tail coins)).trans ?_
    have h1 := depth_walkStepProtocol d st (coins 0)
    omega

/-- Number of bad steps encountered during an `S`-step walk starting at `st`. -/
private def badCount (d L : ℕ) (x y : BitString (2 ^ d)) :
    (S : ℕ) → WalkState → (Fin S → StepCoin (2 ^ d)) → ℕ
  | 0, _, _ => 0
  | S + 1, st, coins =>
    (if stepBad d L x y st (coins 0) = true then 1 else 0) +
      badCount d L x y S (walkStep d x y st (coins 0)) (Fin.tail coins)

private theorem walkPhi_walkRun_ge {d L : ℕ} (hL : L < 2 ^ d)
    (x y : BitString (2 ^ d)) (S : ℕ) (st : WalkState) (hv : st.Valid d)
    (coins : Fin S → StepCoin (2 ^ d)) :
    walkPhi d L st + (S : ℤ) - 2 * (badCount d L x y S st coins : ℤ) ≤
      walkPhi d L ((walkRunProtocol d S st coins).run x y) := by
  induction S generalizing st with
  | zero => simp [walkRunProtocol, badCount]
  | succ S ih =>
    rw [walkRunProtocol, Protocol.run_bind, badCount]
    set st' := walkStep d x y st (coins 0)
    have hrun_eq : (walkStepProtocol d st (coins 0)).run x y = st' := rfl
    rw [hrun_eq]
    have hv' : st'.Valid d := by
      simp only [st', walkStep, walkStepProtocol, Protocol.run_bind, Protocol.run_output]
      exact valid_nextWalkState hv _ _ _
    have hih := ih st' hv' (Fin.tail coins)
    have hstep : walkPhi d L st + 1 -
        2 * (if stepBad d L x y st (coins 0) = true then (1 : ℤ) else 0) ≤
        walkPhi d L st' := by
      by_cases hb : stepBad d L x y st (coins 0) = true
      · simp only [hb, ↓reduceIte, mul_one]
        have hst' : st' = nextWalkState d st
            ((prefixEqProtocol (stepQueries d st).1 (coins 0 0)).run x y)
            ((prefixEqProtocol (stepQueries d st).2.1 (coins 0 1)).run x y)
            ((prefixEqProtocol (stepQueries d st).2.2 (coins 0 2)).run x y) := by
          simp only [st', walkStep, walkStepProtocol, Protocol.run_bind, Protocol.run_output]
        have h := walkPhi_nextWalkState_ge_sub_one hL hv
          ((prefixEqProtocol (stepQueries d st).1 (coins 0 0)).run x y)
          ((prefixEqProtocol (stepQueries d st).2.1 (coins 0 1)).run x y)
          ((prefixEqProtocol (stepQueries d st).2.2 (coins 0 2)).run x y)
        rw [hst']
        linarith
      · have hgood :
            (prefixEqProtocol (stepQueries d st).1 (coins 0 0)).run x y =
              decide ((stepQueries d st).1 ≤ L) ∧
            (prefixEqProtocol (stepQueries d st).2.1 (coins 0 1)).run x y =
              decide ((stepQueries d st).2.1 ≤ L) ∧
            (prefixEqProtocol (stepQueries d st).2.2 (coins 0 2)).run x y =
              decide ((stepQueries d st).2.2 ≤ L) := by
          simp only [stepBad, decide_eq_true_eq, not_or, not_ne_iff] at hb
          exact hb
        have hst' : st' = nextWalkState d st (decide ((stepQueries d st).1 ≤ L))
            (decide ((stepQueries d st).2.1 ≤ L)) (decide ((stepQueries d st).2.2 ≤ L)) := by
          simp only [st', walkStep, walkStepProtocol, Protocol.run_bind, Protocol.run_output,
            hgood.1, hgood.2.1, hgood.2.2]
        rw [hst', walkPhi_nextWalkState_eq_add_one hL hv]
        simp [hb]
    have hcast :
        (((if stepBad d L x y st (coins 0) = true then 1 else 0) +
          badCount d L x y S st' (Fin.tail coins) : ℕ) : ℤ) =
        (if stepBad d L x y st (coins 0) = true then (1 : ℤ) else 0) +
          (badCount d L x y S st' (Fin.tail coins) : ℤ) := by
      split_ifs <;> simp
    rw [hcast]
    push_cast
    linarith

private theorem expect_four_pow_badCount_le {d L : ℕ} (hL : L < 2 ^ d)
    {x y : BitString (2 ^ d)}
    (hpref : ∀ j : Fin (2 ^ d), j.val < L → x j = y j)
    (hdiff : x ⟨L, hL⟩ ≠ y ⟨L, hL⟩) (S : ℕ) (st : WalkState) :
    𝔼 coins : Fin S → StepCoin (2 ^ d), (4 : ℝ) ^ (badCount d L x y S st coins) ≤
      (41 / 32 : ℝ) ^ S := by
  induction S generalizing st with
  | zero =>
    simp [badCount]
  | succ S ih =>
    let e : StepCoin (2 ^ d) × (Fin S → StepCoin (2 ^ d)) ≃
        (Fin (S + 1) → StepCoin (2 ^ d)) :=
      Fin.consEquiv (fun _ : Fin (S + 1) => StepCoin (2 ^ d))
    rw [← Fintype.expect_equiv e (fun p => (4 : ℝ) ^ (badCount d L x y (S + 1) st (e p)))
      (fun coins => (4 : ℝ) ^ (badCount d L x y (S + 1) st coins)) (fun _ => rfl)]
    have hprod :
        𝔼 p : StepCoin (2 ^ d) × (Fin S → StepCoin (2 ^ d)),
          (4 : ℝ) ^ (badCount d L x y (S + 1) st (e p)) =
        𝔼 c : StepCoin (2 ^ d), 𝔼 tail : Fin S → StepCoin (2 ^ d),
          (4 : ℝ) ^ (badCount d L x y (S + 1) st (e (c, tail))) := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
        Nat.cast_mul, Finset.sum_div, div_div, mul_comm]
    rw [hprod]
    have hstep (c : StepCoin (2 ^ d)) :
        𝔼 tail : Fin S → StepCoin (2 ^ d),
          (4 : ℝ) ^ (badCount d L x y (S + 1) st (e (c, tail))) ≤
        (if stepBad d L x y st c = true then (4 : ℝ) else 1) * (41 / 32 : ℝ) ^ S := by
      have hrewrite (tail : Fin S → StepCoin (2 ^ d)) :
          (4 : ℝ) ^ (badCount d L x y (S + 1) st (e (c, tail))) =
          (if stepBad d L x y st c = true then (4 : ℝ) else 1) *
            (4 : ℝ) ^ (badCount d L x y S (walkStep d x y st c) tail) := by
        simp only [badCount, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, pow_add]
        split_ifs <;> simp
      simp_rw [hrewrite, ← Finset.mul_expect]
      refine mul_le_mul_of_nonneg_left (ih (walkStep d x y st c)) ?_
      split_ifs <;> norm_num
    refine (Finset.expect_le_expect fun c _ => hstep c).trans ?_
    rw [← Finset.expect_mul, pow_succ']
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hpt (c : StepCoin (2 ^ d)) :
        (if stepBad d L x y st c = true then (4 : ℝ) else 1) =
          1 + 3 * (if stepBad d L x y st c = true then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
    have hprob : 𝔼 c : StepCoin (2 ^ d), (if stepBad d L x y st c = true then (1 : ℝ) else 0) =
        ((PMF.uniformOfFintype (StepCoin (2 ^ d))).toOuterMeasure
          {c | stepBad d L x y st c = true}).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
        Fintype.expect_eq_sum_div_card]
      simp [Finset.sum_boole]
    rw [hprob]
    linarith [prob_stepBad_le hL hpref hdiff st]

/-- Deterministic protocol solving first-differing-bit lookup (`x L`) on distinct `(2 ^ d)`-bit
strings using `S` steps of the noisy binary search walk and coins `coins`. -/
private def firstDiffProtocol (d S : ℕ) (coins : Fin S → StepCoin (2 ^ d)) :
    Protocol (BitString (2 ^ d)) (BitString (2 ^ d)) Bool :=
  (walkRunProtocol d S ⟨[], 0⟩ coins).bind fun st =>
    if h : bitsToNat st.path < 2 ^ d then
      Protocol.alice (fun x => x ⟨bitsToNat st.path, h⟩) (.output false) (.output true)
    else
      .output false

private theorem depth_firstDiffProtocol (d S : ℕ) (coins : Fin S → StepCoin (2 ^ d)) :
    (firstDiffProtocol d S coins).depth ≤ 18 * S + 1 := by
  unfold firstDiffProtocol
  refine (Protocol.depth_bind_le (d := 1) fun st => ?_).trans
    (Nat.add_le_add_right (depth_walkRunProtocol d S ⟨[], 0⟩ coins) 1)
  split_ifs <;> simp

private theorem error_firstDiffProtocol_le {d m L : ℕ} (hL : L < 2 ^ d)
    {x y : BitString (2 ^ d)}
    (hpref : ∀ j : Fin (2 ^ d), j.val < L → x j = y j)
    (hdiff : x ⟨L, hL⟩ ≠ y ⟨L, hL⟩) :
    let S := 2 * d + 2 * m
    let π : PublicCoin (BitString (2 ^ d)) (BitString (2 ^ d)) Bool :=
      (PMF.uniformOfFintype (Fin S → StepCoin (2 ^ d))).map (firstDiffProtocol d S)
    π.errorProb (fun x _ b => x ⟨L, hL⟩ = b) x y ≤ (1 / 2 : ℝ) ^ m := by
  classical
  intro S π
  have hinit : (⟨[], 0⟩ : WalkState).Valid d := ⟨Nat.zero_le d, fun _ => rfl⟩
  have hphi_init : walkPhi d L ⟨[], 0⟩ = -(d : ℤ) := by
    unfold walkPhi
    by_cases hd0 : d = 0
    · subst hd0; simp [natToBits]
    · have hne : ([] : List Bool) ≠ natToBits d L := fun h => by
        have := congrArg List.length h
        rw [length_natToBits] at this
        simp at this
        exact hd0 this.symm
      simp only [hne, ↓reduceIte]
      simp [lcpLen]
  have hok (coins : Fin S → StepCoin (2 ^ d))
      (hpos : 0 < walkPhi d L ((walkRunProtocol d S ⟨[], 0⟩ coins).run x y)) :
      (firstDiffProtocol d S coins).run x y = x ⟨L, hL⟩ := by
    set st := (walkRunProtocol d S ⟨[], 0⟩ coins).run x y
    have hpath : st.path = natToBits d L := by
      by_contra hne
      have hle : walkPhi d L st ≤ 0 := by
        unfold walkPhi
        simp only [hne, ↓reduceIte]
        omega
      omega
    have hval : bitsToNat st.path = L := by rw [hpath, bitsToNat_natToBits hL]
    unfold firstDiffProtocol
    rw [Protocol.run_bind]
    rw [dite_eq_left (hval ▸ hL)]
    simp only [Protocol.run_alice, Protocol.run_output]
    have hfin : (⟨bitsToNat st.path, hval ▸ hL⟩ : Fin (2 ^ d)) = ⟨L, hL⟩ := Fin.ext hval
    rw [hfin]
    cases x ⟨L, hL⟩ <;> rfl
  have herr_sub :
      {coins : Fin S → StepCoin (2 ^ d) | (firstDiffProtocol d S coins).run x y ≠ x ⟨L, hL⟩} ⊆
      {coins | (2 : ℝ) ^ (d + 2 * m) ≤ (4 : ℝ) ^ (badCount d L x y S ⟨[], 0⟩ coins)} := by
    intro coins hc
    simp only [Set.mem_ofPred_eq] at hc ⊢
    have hle0 : walkPhi d L ((walkRunProtocol d S ⟨[], 0⟩ coins).run x y) ≤ 0 :=
      le_of_not_gt fun hpos => hc (hok coins hpos)
    have hge := walkPhi_walkRun_ge hL x y S ⟨[], 0⟩ hinit coins
    rw [hphi_init] at hge
    have hbad : d + 2 * m ≤ 2 * badCount d L x y S ⟨[], 0⟩ coins := by
      have : S = 2 * d + 2 * m := rfl
      omega
    calc (2 : ℝ) ^ (d + 2 * m) ≤ (2 : ℝ) ^ (2 * badCount d L x y S ⟨[], 0⟩ coins) :=
          pow_le_pow_right₀ (by norm_num) hbad
      _ = ((2 : ℝ) ^ 2) ^ (badCount d L x y S ⟨[], 0⟩ coins) := pow_mul _ _ _
      _ = (4 : ℝ) ^ (badCount d L x y S ⟨[], 0⟩ coins) := by norm_num
  have hpi_err : π.errorProb (fun x _ b => x ⟨L, hL⟩ = b) x y =
      ((PMF.uniformOfFintype (Fin S → StepCoin (2 ^ d))).toOuterMeasure
        {coins | (firstDiffProtocol d S coins).run x y ≠ x ⟨L, hL⟩}).toReal := by
    simp only [PublicCoin.errorProb, PMF.errorProb, π, PMF.toOuterMeasure_map_apply]
    congr 2
    ext coins
    simp [eq_comm]
  rw [hpi_err]
  have hmarkov :
      ((PMF.uniformOfFintype (Fin S → StepCoin (2 ^ d))).toOuterMeasure
        {coins | (firstDiffProtocol d S coins).run x y ≠ x ⟨L, hL⟩}).toReal *
        (2 : ℝ) ^ (d + 2 * m) ≤
      𝔼 coins : Fin S → StepCoin (2 ^ d),
        (4 : ℝ) ^ (badCount d L x y S ⟨[], 0⟩ coins) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have h1 :
        (#{coins : Fin S → StepCoin (2 ^ d) |
          coins ∈ {coins | (firstDiffProtocol d S coins).run x y ≠ x ⟨L, hL⟩}} : ℝ) /
          (Fintype.card (Fin S → StepCoin (2 ^ d)) : ℝ) * (2 : ℝ) ^ (d + 2 * m) =
        𝔼 coins : Fin S → StepCoin (2 ^ d),
          if (firstDiffProtocol d S coins).run x y ≠ x ⟨L, hL⟩ then (2 : ℝ) ^ (d + 2 * m)
          else 0 := by
      rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        div_mul_eq_mul_div]
      congr 2
    rw [h1]
    refine Finset.expect_le_expect fun coins _ => ?_
    split_ifs with hc
    · exact herr_sub hc
    · positivity
  have hexp := expect_four_pow_badCount_le hL hpref hdiff S ⟨[], 0⟩
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 2 * m) := by positivity
  have hdiv : ((PMF.uniformOfFintype (Fin S → StepCoin (2 ^ d))).toOuterMeasure
      {coins | (firstDiffProtocol d S coins).run x y ≠ x ⟨L, hL⟩}).toReal ≤
      (41 / 32 : ℝ) ^ S / (2 : ℝ) ^ (d + 2 * m) :=
    (le_div_iff₀ h2pos).mpr (hmarkov.trans hexp)
  refine hdiv.trans ?_
  have hratio : (41 / 32 : ℝ) ^ S / (2 : ℝ) ^ (d + 2 * m) =
      (2 : ℝ) ^ d * ((41 / 64 : ℝ) ^ 2) ^ (d + m) := by
    have hS : S = 2 * (d + m) := by omega
    rw [hS, pow_mul]
    have hden : (2 : ℝ) ^ (d + 2 * m) = (2 : ℝ) ^ d * ((2 : ℝ) ^ 2) ^ m := by
      rw [pow_add, pow_mul]
    have h2 : (2 : ℝ) ^ d * ((41 / 64 : ℝ) ^ 2) ^ (d + m) =
        (2 : ℝ) ^ d * ((41 / 32 : ℝ) ^ 2 / 4) ^ (d + m) := by
      congr 2; ring
    rw [h2, div_pow ((41 / 32 : ℝ) ^ 2) 4 (d + m), pow_add (4 : ℝ) d m, mul_div_assoc', hden]
    have h4d : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
      rw [← mul_pow]; norm_num
    have h4m : ((2 : ℝ) ^ 2) ^ m = (4 : ℝ) ^ m := by norm_num
    rw [h4d, h4m]
    field_simp
  rw [hratio]
  have h41 : (41 / 64 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
  calc (2 : ℝ) ^ d * ((41 / 64 : ℝ) ^ 2) ^ (d + m)
      ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d + m) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h41 _) (by positivity)
    _ = (1 / 2 : ℝ) ^ m := by
        rw [pow_add, ← mul_assoc, ← mul_pow]
        norm_num

/-- Embed a `k`-bit integer together with a sentinel bit `sent` into `BitString (2 ^ d)`
(for `k + 1 ≤ 2 ^ d`), MSB-first. -/
private def padWithSentinel (k d : ℕ) (sent : Bool) (n : Fin (2 ^ k)) : BitString (2 ^ d) :=
  fun i =>
    if i.val < k then (natToBits k n.val).getD i.val false
    else if i.val = k then sent
    else false

private theorem firstDiff_padWithSentinel {k d : ℕ} (hd : k + 1 ≤ 2 ^ d) (x y : Fin (2 ^ k)) :
    ∃ (L : ℕ) (hL : L < 2 ^ d),
      (∀ j : Fin (2 ^ d), j.val < L →
        padWithSentinel k d true x j = padWithSentinel k d false y j) ∧
      padWithSentinel k d true x ⟨L, hL⟩ ≠ padWithSentinel k d false y ⟨L, hL⟩ ∧
      padWithSentinel k d true x ⟨L, hL⟩ = decide (y ≤ x) := by
  let bx := natToBits k x.val
  let by_ := natToBits k y.val
  have hbx : bx.length = k := length_natToBits k x.val
  have hby : by_.length = k := length_natToBits k y.val
  let L := lcpLen bx by_
  have hLk : L ≤ k := hbx ▸ lcpLen_le_left bx by_
  have hL : L < 2 ^ d := by omega
  have hget_lt : ∀ {i : ℕ} (hi : i < L), bx.getD i false = by_.getD i false := by
    have haux : ∀ (l₁ l₂ : List Bool) (i : ℕ), i < lcpLen l₁ l₂ →
        l₁.getD i false = l₂.getD i false := by
      intro l₁ l₂
      induction l₁ generalizing l₂ with
      | nil => intro i hi; simp [lcpLen] at hi
      | cons a as ih =>
        intro i hi
        cases l₂ with
        | nil => simp [lcpLen] at hi
        | cons b bs =>
          unfold lcpLen at hi
          split_ifs at hi with hab
          · subst hab
            cases i with
            | zero => rfl
            | succ i => simpa using ih bs i (by omega)
          · omega
    intro i hi
    exact haux bx by_ i hi
  refine ⟨L, hL, ?_, ?_, ?_⟩
  · intro j hj
    have hjk : j.val < k := lt_of_lt_of_le hj hLk
    simp only [padWithSentinel, hjk, ↓reduceIte]
    exact hget_lt hj
  · by_cases hLk_eq : L = k
    · simp only [padWithSentinel, hLk_eq, lt_self_iff_false, ↓reduceIte]
      decide
    · have hLlt : L < k := lt_of_le_of_ne hLk hLk_eq
      simp only [padWithSentinel, hLlt, ↓reduceIte]
      have hne_aux : ∀ (l₁ l₂ : List Bool), lcpLen l₁ l₂ < l₁.length → lcpLen l₁ l₂ < l₂.length →
          l₁.getD (lcpLen l₁ l₂) false ≠ l₂.getD (lcpLen l₁ l₂) false := by
        intro l₁ l₂
        induction l₁ generalizing l₂ with
        | nil => intro h; simp at h
        | cons a as ih =>
          cases l₂ with
          | nil => intro _ h; simp at h
          | cons b bs =>
            intro h1 h2
            unfold lcpLen at h1 h2 ⊢
            split_ifs at h1 h2 ⊢ with hab
            · subst hab
              simpa using ih bs (by simpa using h1) (by simpa using h2)
            · simpa using hab
      exact hne_aux bx by_ (hbx.symm ▸ hLlt) (hby.symm ▸ hLlt)
  · by_cases hLk_eq : L = k
    · have hxy_bits : bx = by_ := by
        have hpref : bx <+: by_ := lcpLen_eq_left_iff.mp (by rw [hbx]; exact hLk_eq)
        obtain ⟨t, ht⟩ := hpref
        have htlen := congrArg List.length ht
        rw [List.length_append, hbx, hby] at htlen
        simpa [List.eq_nil_of_length_eq_zero (by omega : t.length = 0)] using ht
      have hxy : x = y := Fin.ext <| by
        have := congrArg bitsToNat hxy_bits
        rwa [bitsToNat_natToBits x.isLt, bitsToNat_natToBits y.isLt] at this
      simp [padWithSentinel, hLk_eq, hxy]
    · have hLlt : L < k := lt_of_le_of_ne hLk hLk_eq
      simp only [padWithSentinel, hLlt, ↓reduceIte]
      have hcmp : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length → lcpLen l₁ l₂ < l₁.length →
          l₁.getD (lcpLen l₁ l₂) false = decide (bitsToNat l₂ ≤ bitsToNat l₁) := by
        intro l₁ l₂ hlen hlt
        induction l₁ generalizing l₂ with
        | nil => simp at hlt
        | cons a as ih =>
          cases l₂ with
          | nil => simp at hlen
          | cons b bs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hval (c : Bool) (cs : List Bool) :
                bitsToNat (c :: cs) = c.toNat * 2 ^ cs.length + bitsToNat cs := by
              clear ih hlen hlt
              induction cs using List.reverseRecOn with
              | nil => simp [bitsToNat]
              | append_singleton cs d ihc =>
                rw [← List.cons_append, bitsToNat_append_singleton, bitsToNat_append_singleton,
                  ihc, List.length_append, List.length_singleton, pow_succ]
                ring
            rw [hval a as, hval b bs, hlen]
            unfold lcpLen at hlt ⊢
            split_ifs at hlt ⊢ with hab
            · subst hab
              have hle_iff : a.toNat * 2 ^ bs.length + bitsToNat bs ≤
                  a.toNat * 2 ^ bs.length + bitsToNat as ↔ bitsToNat bs ≤ bitsToNat as := by
                omega
              rw [decide_eq_decide.mpr hle_iff]
              simpa using ih bs hlen (by simpa using hlt)
            · have has := bitsToNat_lt as
              have hbs := bitsToNat_lt bs
              rw [hlen] at has
              cases a <;> cases b
              · exact absurd rfl hab
              · simp only [List.getD_cons_zero, Bool.toNat_false, zero_mul, zero_add,
                  Bool.toNat_true, one_mul, Bool.false_eq, decide_eq_false_iff_not, not_le]
                omega
              · simp only [List.getD_cons_zero, Bool.toNat_true, one_mul, Bool.toNat_false,
                  zero_mul, zero_add, Bool.true_eq, decide_eq_true_eq]
                omega
              · exact absurd rfl hab
      have hres := hcmp bx by_ (hbx.trans hby.symm) (hbx.symm ▸ hLlt)
      rwa [bitsToNat_natToBits x.isLt, bitsToNat_natToBits y.isLt] at hres

/-- **Public-coin communication upper bound for Greater-Than (`GT`)**: comparing two `k`-bit
naturals with error at most `2 ^ (-m)` costs at most `36 * (⌈log₂(k + 1)⌉ + m) + 1` bits. -/
theorem gt_publicCoin_ecomplexity_le (k m : ℕ) :
    PublicCoin.ecomplexityFun ((1 / 2 : ℝ) ^ m) (fun x y : Fin (2 ^ k) => decide (y ≤ x)) ≤
      36 * (Nat.clog 2 (k + 1) + m) + 1 := by
  let d := Nat.clog 2 (k + 1)
  have hd : k + 1 ≤ 2 ^ d := Nat.le_pow_clog one_lt_two (k + 1)
  let S := 2 * d + 2 * m
  let π0 : PublicCoin (BitString (2 ^ d)) (BitString (2 ^ d)) Bool :=
    (PMF.uniformOfFintype (Fin S → StepCoin (2 ^ d))).map (firstDiffProtocol d S)
  let π : PublicCoin (Fin (2 ^ k)) (Fin (2 ^ k)) Bool :=
    π0.map (Protocol.comap (padWithSentinel k d true) (padWithSentinel k d false))
  refine (PublicCoin.ecomplexity_le_depth (μ := π) ?_).trans ?_
  · intro x _ y _
    obtain ⟨L, hL, hpref, hdiff, hval⟩ := firstDiff_padWithSentinel hd x y
    have herr : π.errorProb (fun x y b => decide (y ≤ x) = b) x y =
        π0.errorProb (fun u v b => u ⟨L, hL⟩ = b)
          (padWithSentinel k d true x) (padWithSentinel k d false y) := by
      simp only [PublicCoin.errorProb, PMF.errorProb, π, PMF.toOuterMeasure_map_apply]
      congr 2
      ext p
      simp [Protocol.run_comap, hval]
    rw [herr]
    exact error_firstDiffProtocol_le hL hpref hdiff
  · rw [PublicCoin.depth_le_iff]
    intro p hp
    simp only [π, π0, PMF.mem_support_map_iff] at hp
    obtain ⟨p0, ⟨coins, _, rfl⟩, rfl⟩ := hp
    rw [Protocol.depth_comap]
    have h1 := depth_firstDiffProtocol d S coins
    exact_mod_cast (h1.trans (by omega))

end NoisyBinarySearch

/-! ### Public-coin protocol for real-weight linear threshold functions -/

section NisanTheorem

/-- Real-weight linear threshold functions: every real-weight linear threshold function on
`ι₁ ⊕ ι₂` has public-coin communication complexity at most `36 * (⌈log₂(|ι₁| + 2)⌉ + m) + 1` with
error at most `2 ^ (-m)`. -/
theorem ltf_publicCoin_ecomplexity_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) (θ : ℝ) (m : ℕ) :
    PublicCoin.ecomplexityFun ((1 / 2 : ℝ) ^ m)
      (fun (x : ι₁ → Bool) (y : ι₂ → Bool) =>
        decide (θ ≤ (∑ i, a i * (x i).toNat) + ∑ j, b j * (y j).toNat)) ≤
      36 * (Nat.clog 2 (Fintype.card ι₁ + 2) + m) + 1 := by
  classical
  let sumA : (ι₁ → Bool) → ℝ := fun x => ∑ i, a i * (x i).toNat
  let sumB : (ι₂ → Bool) → ℝ := fun y => θ - ∑ j, b j * (y j).toNat
  let S : Finset ℝ := Finset.univ.image sumA
  have hScard : #S ≤ 2 ^ Fintype.card ι₁ := by
    calc #S ≤ #(Finset.univ : Finset (ι₁ → Bool)) := Finset.card_image_le
      _ = 2 ^ Fintype.card ι₁ := by simp
  have hpow : 2 ^ Fintype.card ι₁ < 2 ^ (Fintype.card ι₁ + 1) :=
    Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _)
  let rA : (ι₁ → Bool) → Fin (2 ^ (Fintype.card ι₁ + 1)) := fun x =>
    ⟨#(S.filter fun v => v < sumA x),
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans hScard) hpow⟩
  let rB : (ι₂ → Bool) → Fin (2 ^ (Fintype.card ι₁ + 1)) := fun y =>
    ⟨#(S.filter fun v => v < sumB y),
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans hScard) hpow⟩
  have hcmp (x : ι₁ → Bool) (y : ι₂ → Bool) :
      decide (θ ≤ (∑ i, a i * (x i).toNat) + ∑ j, b j * (y j).toNat) =
        decide (rB y ≤ rA x) := by
    refine decide_eq_decide.mpr ?_
    have h1 : (θ ≤ (∑ i, a i * (x i).toNat) + ∑ j, b j * (y j).toNat) ↔ sumB y ≤ sumA x := by
      dsimp only [sumA, sumB]; constructor <;> intro h <;> linarith
    rw [h1]
    constructor
    · intro hle
      exact Finset.card_le_card fun v hv => by
        simp only [Finset.mem_filter] at hv ⊢
        exact ⟨hv.1, lt_of_lt_of_le hv.2 hle⟩
    · intro hle
      by_contra hlt
      push Not at hlt
      have hss : S.filter (fun v => v < sumA x) ⊂ S.filter (fun v => v < sumB y) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, hv.2.trans hlt⟩
        · have hmem : sumA x ∈ S.filter (fun v => v < sumB y) :=
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem sumA (Finset.mem_univ x), hlt⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact lt_irrefl _ hmem.2
      have hlt_card : (rA x).val < (rB y).val := Finset.card_lt_card hss
      exact not_lt_of_ge hle hlt_card
  have hfun : (fun (x : ι₁ → Bool) (y : ι₂ → Bool) =>
      decide (θ ≤ (∑ i, a i * (x i).toNat) + ∑ j, b j * (y j).toNat)) =
      fun x y => decide (rB y ≤ rA x) := funext fun x => funext fun y => hcmp x y
  rw [hfun]
  exact (PublicCoin.ecomplexityFun_comap_le (fun u v : Fin (2 ^ (Fintype.card ι₁ + 1)) =>
    decide (v ≤ u)) rA rB).trans (gt_publicCoin_ecomplexity_le (Fintype.card ι₁ + 1) m)

end NisanTheorem

end CslibFrontier.Computability.Communication
