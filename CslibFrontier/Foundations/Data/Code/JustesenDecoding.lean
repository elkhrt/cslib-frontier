module

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldGauss
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime

import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Data.Code.BerlekampWelch
import CslibFrontier.Foundations.Data.Code.Justesen
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Polynomial-Time Binary Error-Correcting Codes

Defines `EfficientBinaryECC` and constructs an explicit
polynomial-time encodable and decodable constant-rate binary error-correcting code
`justesenECC : EfficientBinaryECC` on standard Lean axioms (`rateConst = 32`,
`errFrac = 1 / 2 ^ 40`):

* For small messages (`n ≤ 32 * 2 ^ 30`): 31-fold repetition plus `n` trailing `true` bits,
  decoded by blockwise majority vote.
* For large messages (`n > 32 * 2 ^ 30`): concatenated Justesen code over `Cslib.BinaryField b`
  (outer Reed–Solomon of dimension `K = 2 ^ (b - 2)` over all `N = 2 ^ b - 1` nonzero points,
  inner Wozencraft codes `a ↦ (a, u * a)`), padded with trailing `true` bits to length `32 * n`,
  decoded in polynomial time by brute-force inner Wozencraft decoding followed by Berlekamp–Welch
  Reed–Solomon decoding via `bfGaussSolve` and `bfPolyDivMonic`.
-/

public section

namespace CslibFrontier

open Cslib Cslib.BitString Cslib.BinaryField Cslib.Code Polynomial Finset
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### 1. Hamming distance on bit lists and `EfficientBinaryECC` (efficient binary codes) -/

/-- Hamming distance between two bit lists, charging length mismatch beyond the common prefix. -/
@[expose] def hammingDistList (u v : List Bool) : ℕ :=
  (u.zipWith (fun a b => a != b) v).count true + (u.length - v.length) + (v.length - u.length)

theorem hammingDistList_eq_of_length_eq {u v : List Bool} (h : u.length = v.length) :
    hammingDistList u v = (u.zipWith (fun a b => a != b) v).count true := by
  simp only [hammingDistList, h, Nat.sub_self, Nat.add_zero]

theorem hammingDistList_self (u : List Bool) : hammingDistList u u = 0 := by
  rw [hammingDistList_eq_of_length_eq rfl]
  induction u with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.zipWith_cons_cons, bne_self_eq_false, List.count_cons, ih]
    rfl

theorem hammingDistList_comm (u v : List Bool) : hammingDistList u v = hammingDistList v u := by
  have hzip : (u.zipWith (fun a b => a != b) v) = (v.zipWith (fun a b => a != b) u) := by
    induction u generalizing v with
    | nil => cases v <;> rfl
    | cons a as ih =>
      cases v with
      | nil => rfl
      | cons b bs =>
        simp only [List.zipWith_cons_cons, ih bs]
        cases a <;> cases b <;> rfl
  simp only [hammingDistList, hzip]
  omega

theorem hammingDistList_append {u₁ u₂ v₁ v₂ : List Bool}
    (h₁ : u₁.length = v₁.length) (h₂ : u₂.length = v₂.length) :
    hammingDistList (u₁ ++ u₂) (v₁ ++ v₂) = hammingDistList u₁ v₁ + hammingDistList u₂ v₂ := by
  rw [hammingDistList_eq_of_length_eq (by simp [h₁, h₂]), hammingDistList_eq_of_length_eq h₁,
    hammingDistList_eq_of_length_eq h₂, List.zipWith_append h₁, List.count_append]

theorem hammingDistList_triangle {u v w : List Bool}
    (huv : u.length = v.length) (hvw : v.length = w.length) :
    hammingDistList u w ≤ hammingDistList u v + hammingDistList v w := by
  rw [hammingDistList_eq_of_length_eq (huv.trans hvw), hammingDistList_eq_of_length_eq huv,
    hammingDistList_eq_of_length_eq hvw]
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => cases w with | nil => simp | cons => simp at hvw
    | cons => simp at huv
  | cons a as ih =>
    cases v with
    | nil => simp at huv
    | cons b bs =>
      cases w with
      | nil => simp at hvw
      | cons c cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at huv hvw
        simp only [List.zipWith_cons_cons, List.count_cons]
        have hrec := ih huv hvw
        cases a <;> cases b <;> cases c <;> simp <;> omega

theorem hammingDistList_eq_hammingDist {n : ℕ} {u v : List Bool}
    (hu : u.length = n) (hv : v.length = n) :
    hammingDistList u v =
      hammingDist (fun i : Fin n => u[i.val]'(hu ▸ i.isLt))
        (fun i : Fin n => v[i.val]'(hv ▸ i.isLt)) := by
  rw [hammingDistList_eq_of_length_eq (hu.trans hv.symm)]
  subst hu
  have h1 : (u.zipWith (fun a b => a != b) v).count true =
      ((List.range u.length).filter fun i => u.getD i false != v.getD i false).length := by
    have hzip : u.zipWith (fun a b => a != b) v =
        (List.range u.length).map fun i => u.getD i false != v.getD i false := by
      apply List.ext_getElem (by simp [hv])
      intro i hi1 hi2
      simp only [List.length_zipWith, hv, min_self] at hi1
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ (hv.symm ▸ hi1)]
    rw [hzip, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
  rw [h1, hammingDist]
  have hcard : #{i : Fin u.length | u[i.val] ≠ v[i.val]'(hv.symm ▸ i.isLt)} =
      ((List.finRange u.length).filter fun i => decide (u[i.val] ≠
        v[i.val]'(hv.symm ▸ i.isLt))).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange u.length).filter _)]
    congr 1
    ext i
    simp
  rw [hcard]
  have hmap : ((List.range u.length).filter fun i => u.getD i false != v.getD i false) =
      ((List.finRange u.length).filter fun i =>
        decide (u[i.val] ≠ v[i.val]'(hv.symm ▸ i.isLt))).map Fin.val := by
    have hrange : List.range u.length = (List.finRange u.length).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [hrange, List.filter_map]
    congr 1
    apply List.filter_congr
    intro i _
    have hvi : i.val < v.length := by rw [hv]; exact i.isLt
    simp only [Function.comp_apply, List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ hvi]
    cases u[i.val] <;> cases v[i.val]'hvi <;> rfl
  rw [hmap, List.length_map]

/-- **Efficient binary error-correcting code:** an efficient binary error-correcting
code with constant rate `1 / rateConst`, positive error-tolerance fraction `errFrac > 0`, and
polynomial-time encoding and decoding algorithms. We also record `exists_true_enc` (every non-empty
message encodes to a non-zero codeword) so certificate concepts over non-empty languages never
collapse to the identically-zero function. -/
structure EfficientBinaryECC where
  /-- Inverse rate constant: codewords have length `rateConst * x.length`. -/
  rateConst : ℕ
  rateConst_pos : 0 < rateConst
  /-- Relative error-tolerance fraction `errFrac > 0` for unique decoding. -/
  errFrac : ℚ
  errFrac_pos : 0 < errFrac
  /-- Binary encoding algorithm mapping messages to codewords. -/
  enc : List Bool → List Bool
  /-- Binary unique-decoding algorithm recovering messages from corrupted codewords. -/
  dec : List Bool → List Bool
  enc_length : ∀ x : List Bool, (enc x).length = rateConst * x.length
  enc_poly : ComputableInPolyTime enc encBits encBits
  dec_poly : ComputableInPolyTime dec encBits encBits
  dec_correct : ∀ (x y : List Bool),
    y.length = rateConst * x.length →
    (hammingDistList (enc x) y : ℚ) ≤ errFrac * (rateConst * x.length : ℚ) →
    dec y = x
  exists_true_enc : ∀ x : List Bool, 0 < x.length → true ∈ enc x

/-! ### 2. Small-message repetition code (`n ≤ 32 * 2 ^ 30`) -/

/-- Threshold separating the small-message repetition code from the asymptotic Justesen code. -/
@[expose] def eccSmallBound : ℕ := 32 * 2 ^ 30

/-- Small-regime encoder: repeat each bit `31` times, followed by `x.length` `true` bits. -/
@[expose] def repEnc (x : List Bool) : List Bool :=
  (List.range (31 * x.length)).map (fun i => x.getD (i / 31) false) ++ List.replicate x.length true

/-- Small-regime decoder: majority vote on each `31`-bit repetition block. -/
@[expose] def repDec (y : List Bool) : List Bool :=
  (List.range (y.length / 32)).map fun i => decide (16 ≤ ((y.drop (31 * i)).take 31).count true)

theorem length_repEnc (x : List Bool) : (repEnc x).length = 32 * x.length := by
  simp only [repEnc, List.length_append, List.length_map, List.length_range, List.length_replicate]
  omega

theorem exists_true_repEnc {x : List Bool} (hx : 0 < x.length) : true ∈ repEnc x := by
  simp only [repEnc, List.mem_append, List.mem_replicate]
  right
  exact ⟨by omega, trivial⟩

theorem repDec_repEnc_correct {x y : List Bool} (hy : y.length = 32 * x.length)
    (herr : hammingDistList (repEnc x) y ≤ 1) : repDec y = x := by
  have hlen : (repDec y).length = x.length := by
    simp only [repDec, List.length_map, List.length_range, hy]
    omega
  apply List.ext_getElem hlen
  intro i hi1 hi2
  simp only [repDec, List.getElem_map, List.getElem_range]
  set blk := (y.drop (31 * i)).take 31
  have hblk_len : blk.length = 31 := by
    simp only [blk, List.length_take, List.length_drop, hy]; omega
  set ref := List.replicate 31 (x[i]'hi2)
  have href_len : ref.length = 31 := List.length_replicate ..
  have hblk_dist : hammingDistList ref blk ≤ hammingDistList (repEnc x) y := by
    rw [hammingDistList_eq_hammingDist href_len hblk_len,
      hammingDistList_eq_hammingDist (length_repEnc x) hy]
    refine Finset.card_le_card_of_injOn (fun j : Fin 31 => ⟨31 * i + j.val, by omega⟩)
      (fun j hj => ?_) (fun j₁ _ j₂ _ heq => Fin.ext (by
        have := congrArg Fin.val heq; dsimp only at this; omega))
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have h1 : ref[j.val]'(by rw [href_len]; exact j.isLt) = x[i]'hi2 := by
      simp only [ref, List.getElem_replicate]
    have h2 : (repEnc x)[31 * i + j.val]'(by rw [length_repEnc]; omega) = x[i]'hi2 := by
      have hlt : 31 * i + j.val < 31 * x.length := by omega
      simp only [repEnc]
      rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_range]
      have hdiv : (31 * i + j.val) / 31 = i := by omega
      rw [hdiv, List.getD_eq_getElem _ _ hi2]
    have h3 : blk[j.val]'(by rw [hblk_len]; exact j.isLt) = y[31 * i + j.val]'(by omega) := by
      simp only [blk, List.getElem_take, List.getElem_drop]
    rw [h2, ← h3, ← h1]
    exact hj
  have hdist1 : hammingDistList ref blk ≤ 1 := hblk_dist.trans herr
  -- Relate `blk.count true` to `hammingDistList ref blk`
  have hcount : ∀ (b : Bool) (l : List Bool), l.length = 31 →
      hammingDistList (List.replicate 31 b) l = if b then 31 - l.count true else l.count true := by
    intro b l hl
    rw [hammingDistList_eq_of_length_eq (by simp [hl])]
    suffices ∀ (k : ℕ) (l : List Bool), l.length = k →
        ((List.replicate k b).zipWith (fun a c => a != c) l).count true =
          if b then k - l.count true else l.count true from this 31 l hl
    intro k
    induction k with
    | zero =>
      intro l hl
      cases l with
      | nil => simp
      | cons => simp at hl
    | succ k ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons c cs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        rw [List.replicate_succ, List.zipWith_cons_cons, List.count_cons, ih cs hl]
        have hcle : cs.count true ≤ k := hl ▸ List.count_le_length
        cases b <;> cases c <;>
          simp only [bne_self_eq_false, Bool.false_bne, Bool.true_bne, Bool.not_false,
            ↓reduceIte, Bool.false_eq_true, List.count_cons, beq_self_eq_true,
            show (false == true) = false from rfl] <;> omega
  have hcnt := hcount (x[i]'hi2) blk hblk_len
  dsimp only [ref] at hdist1
  cases hx : x[i]'hi2 <;> simp only [hx, ↓reduceIte, Bool.false_eq_true] at hcnt hdist1
  · rw [decide_eq_false_iff_not]; omega
  · rw [decide_eq_true_iff]; omega

/-! ### 3. Parameter selection and capped powers of two -/

/-- Compute `min cap (2 ^ e)` in unary via `e` bounded doublings. -/
@[expose] def cappedTwoPow (cap e : ℕ) : ℕ :=
  (fun x => min cap (2 * x))^[e] (min cap 1)

theorem cappedTwoPow_eq_min (cap e : ℕ) : cappedTwoPow cap e = min cap (2 ^ e) := by
  unfold cappedTwoPow
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    by_cases h : 2 ^ e ≤ cap
    · rw [Nat.min_eq_right h]
    · have h1 : cap ≤ 2 ^ e := by omega
      have h2 : cap ≤ 2 * cap := by omega
      have h3 : cap ≤ 2 * 2 ^ e := by omega
      rw [Nat.min_eq_left h1, Nat.min_eq_left h2, Nat.min_eq_left h3]

theorem cappedTwoPow_eq {cap e : ℕ} (h : 2 ^ e ≤ cap) : cappedTwoPow cap e = 2 ^ e := by
  rw [cappedTwoPow_eq_min, Nat.min_eq_right h]

/-- Binary field degree `b ≥ 32` for large messages (`n > eccSmallBound`): the least `b ≥ 32`
with `n ≤ 2 ^ (b - 2) * b`. Computed via a unary scan up to `Nat.log 2 n + 5`. -/
@[expose] def codeDeg (n : ℕ) : ℕ :=
  let hi := Nat.log 2 n + 5
  (List.range hi).foldl (fun best b =>
    if best < hi then best
    else if 32 ≤ b && n ≤ cappedTwoPow (8 * n + 8) (b - 2) * b then b
    else best) hi

private theorem codeDeg_spec {n : ℕ} (hn : eccSmallBound < n) :
    let b := codeDeg n
    33 ≤ b ∧ n ≤ 2 ^ (b - 2) * b ∧ 2 ^ (b - 3) * (b - 1) < n ∧
      2 ^ (b + 1) < n ∧ 4 * n ≤ (2 ^ b - 1) * (2 * b) ∧
      (2 ^ b - 1) * (2 * b) < 32 * n := by
  set hi := Nat.log 2 n + 5
  have hcap : ∀ b < hi, cappedTwoPow (8 * n + 8) (b - 2) = 2 ^ (b - 2) := by
    intro b hb
    apply cappedTwoPow_eq
    have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by unfold eccSmallBound at hn; omega)
    have hle : b - 2 ≤ Nat.log 2 n + 3 := by omega
    calc 2 ^ (b - 2) ≤ 2 ^ (Nat.log 2 n + 3) := Nat.pow_le_pow_right (by decide) hle
      _ = 8 * 2 ^ Nat.log 2 n := by rw [pow_add]; ring
      _ ≤ 8 * n + 8 := by omega
  have hlog35 : 35 ≤ Nat.log 2 n := by
    refine Nat.le_log_of_pow_le (by decide) ?_
    have : 2 ^ 35 = eccSmallBound := by unfold eccSmallBound; norm_num
    omega
  have hex : ∃ b < hi, 32 ≤ b ∧ n ≤ 2 ^ (b - 2) * b := by
    refine ⟨Nat.log 2 n + 2, by omega, by omega, ?_⟩
    have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have hsub : Nat.log 2 n + 2 - 2 = Nat.log 2 n := by omega
    rw [hsub]
    calc n ≤ 2 ^ (Nat.log 2 n + 1) := le_of_lt hlt
      _ = 2 ^ Nat.log 2 n * 2 := pow_succ 2 (Nat.log 2 n)
      _ ≤ 2 ^ Nat.log 2 n * (Nat.log 2 n + 2) := Nat.mul_le_mul_left _ (by omega)
  -- Characterize the `foldl` scan
  have hscan : ∀ m ≤ hi,
      let res := (List.range m).foldl (fun best b =>
        if best < hi then best
        else if 32 ≤ b && n ≤ cappedTwoPow (8 * n + 8) (b - 2) * b then b
        else best) hi
      (res = hi ∧ ∀ b < m, ¬ (32 ≤ b ∧ n ≤ 2 ^ (b - 2) * b)) ∨
      (res < m ∧ 32 ≤ res ∧ n ≤ 2 ^ (res - 2) * res ∧
        ∀ b < res, ¬ (32 ≤ b ∧ n ≤ 2 ^ (b - 2) * b)) := by
    intro m
    induction m with
    | zero => intro _; left; exact ⟨rfl, fun _ hb => by omega⟩
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rcases ih (by omega) with ⟨hres, hnone⟩ | ⟨hlt, h32, hge, hmin⟩
      · simp only [hres, lt_self_iff_false, ↓reduceIte, hcap m (by omega)]
        by_cases hc : 32 ≤ m ∧ n ≤ 2 ^ (m - 2) * m
        · have hb : (decide (32 ≤ m) && decide (n ≤ 2 ^ (m - 2) * m)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
          simp only [hb, ↓reduceIte]
          exact Or.inr ⟨Nat.lt_succ_self m, hc.1, hc.2, hnone⟩
        · have hb : (decide (32 ≤ m) && decide (n ≤ 2 ^ (m - 2) * m)) = false := by
            rw [Bool.and_eq_false_iff]
            by_cases h1 : 32 ≤ m
            · right; exact decide_eq_false fun h2 => hc ⟨h1, h2⟩
            · left; exact decide_eq_false h1
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          left
          refine ⟨trivial, fun b hb' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt' | rfl
          · exact hnone b hlt'
          · exact hc
      · have hlt_hi : _ < hi := lt_of_lt_of_le hlt (by omega)
        simp only [hlt_hi, ↓reduceIte]
        exact Or.inr ⟨Nat.lt_succ_of_lt hlt, h32, hge, hmin⟩
  have hfinal := hscan hi le_rfl
  change let b := codeDeg n; _
  set b := codeDeg n
  have ⟨hb_lt, hb32, hb_ge, hb_min⟩ :
      b < hi ∧ 32 ≤ b ∧ n ≤ 2 ^ (b - 2) * b ∧ ∀ b' < b, ¬ (32 ≤ b' ∧ n ≤ 2 ^ (b' - 2) * b') := by
    rcases hfinal with ⟨_, hnone⟩ | hok
    · obtain ⟨b0, hb0_lt, hb0_32, hb0_ge⟩ := hex
      exact (hnone b0 hb0_lt ⟨hb0_32, hb0_ge⟩).elim
    · exact hok
  have hb33 : 33 ≤ b := by
    by_contra hlt
    have hbeq : b = 32 := by omega
    rw [hbeq] at hb_ge
    unfold eccSmallBound at hn
    norm_num at hb_ge
    omega
  have hprev : 2 ^ (b - 3) * (b - 1) < n := by
    have hnot := hb_min (b - 1) (by omega)
    have hsub : b - 1 - 2 = b - 3 := by omega
    rw [hsub] at hnot
    have h32' : 32 ≤ b - 1 := by omega
    by_contra hle
    exact hnot ⟨h32', by omega⟩
  have hpow_lt : 2 ^ (b + 1) < n := by
    have h1 : 2 ^ (b + 1) = 2 ^ (b - 3) * 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add]; congr 1; omega
    have h2 : 16 ≤ b - 1 := by omega
    calc 2 ^ (b + 1) = 2 ^ (b - 3) * 16 := h1
      _ ≤ 2 ^ (b - 3) * (b - 1) := Nat.mul_le_mul_left _ h2
      _ < n := hprev
  have hlower : 4 * n ≤ (2 ^ b - 1) * (2 * b) := by
    have hpow2 : 2 ^ (b - 1) ≤ 2 ^ b - 1 := by
      have : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ']; congr 1; omega
      have hpos : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
      omega
    have hpow4 : 4 * 2 ^ (b - 2) = 2 ^ (b - 1) * 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, ← pow_succ]
      congr 1; omega
    calc 4 * n ≤ 4 * (2 ^ (b - 2) * b) := Nat.mul_le_mul_left 4 hb_ge
      _ = 2 ^ (b - 1) * (2 * b) := by rw [← Nat.mul_assoc, hpow4]; ring
      _ ≤ (2 ^ b - 1) * (2 * b) := Nat.mul_le_mul_right _ hpow2
  have hupper : (2 ^ b - 1) * (2 * b) < 32 * n := by
    have hpow8 : 2 ^ b = 8 * 2 ^ (b - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have h1 : 2 ^ b - 1 < 2 ^ b := Nat.sub_lt (Nat.two_pow_pos b) (by decide)
    have h2 : b ≤ 2 * (b - 1) := by omega
    calc (2 ^ b - 1) * (2 * b) < 2 ^ b * (2 * b) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = 16 * (2 ^ (b - 3) * b) := by rw [hpow8]; ring
      _ ≤ 16 * (2 ^ (b - 3) * (2 * (b - 1))) :=
          Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left _ h2)
      _ = 32 * (2 ^ (b - 3) * (b - 1)) := by ring
      _ < 32 * n := Nat.mul_lt_mul_of_pos_left hprev (by decide)
  exact ⟨hb33, hb_ge, hprev, hpow_lt, hlower, hupper⟩

/-! ### 4. Large-message Justesen encoder and Berlekamp–Welch decoder -/

/-- Large-regime Justesen encoder (`n > eccSmallBound`), padded with trailing `true` bits to
exact length `32 * n`. -/
@[expose] def justesenEncLarge (x : List Bool) : List Bool :=
  let n := x.length
  let b := codeDeg n
  let q := cappedTwoPow n b
  let q2 := cappedTwoPow n (b + 1)
  let K := cappedTwoPow n (b - 2)
  let N := q - 1
  let tab := powerMulTable (leastIrreducibleCode q2 b).bits
  let coeffs := (List.range K).map fun j =>
    (List.range b).map fun t => x.getD (j * b + t) false
  let body := ((List.range N).map fun i =>
    let uBits := lowBits b (i + 1)
    let eval := bfPolyEval b tab coeffs uBits
    eval ++ fieldMul tab uBits eval).flatten
  body ++ List.replicate (32 * n - body.length) true

/-- Brute-force inner Wozencraft decoder for block `blk` at point `uBits`: returns the `b`-bit
field element minimizing Hamming distance of `(a, u * a)` to `blk`. -/
@[expose] def wozencraftDecode (b q : ℕ) (tab : List (List (List Bool)))
    (uBits blk : List Bool) : List Bool :=
  ((List.range q).foldl (fun (st : List Bool × ℕ) a =>
    let cand := lowBits b a
    let d := hammingDistList (cand ++ fieldMul tab uBits cand) blk
    if d < st.2 then (cand, d) else st) (List.replicate b false, 2 * b + 1)).1

/-- List of powers `[1, u, u^2, …, u^m]` in `BinaryField b`. -/
@[expose] def bfPowers (b m : ℕ) (tab : List (List (List Bool))) (uBits : List Bool) :
    List (List Bool) :=
  ((fun (st : List (List Bool) × List Bool) =>
    let next := fieldMul tab st.2 uBits
    (st.1 ++ [next], next))^[m] ([lowBits b 1], lowBits b 1)).1

/-- Large-regime Justesen decoder: brute-force inner Wozencraft decoding followed by Berlekamp–Welch
decoding via `bfGaussSolve` and `bfPolyDivMonic`. -/
@[expose] def justesenDecLarge (y : List Bool) : List Bool :=
  let n := y.length / 32
  let b := codeDeg n
  let q := cappedTwoPow n b
  let q2 := cappedTwoPow n (b + 1)
  let K := cappedTwoPow n (b - 2)
  let e := 3 * cappedTwoPow n (b - 3) - 1
  let N := q - 1
  let C := 2 * e + K
  let tab := powerMulTable (leastIrreducibleCode q2 b).bits
  let innerWords := (List.range N).map fun i =>
    let uBits := lowBits b (i + 1)
    let blk := (y.drop (i * (2 * b))).take (2 * b)
    wozencraftDecode b q tab uBits blk
  let mat := (List.range N).map fun i =>
    let uBits := lowBits b (i + 1)
    let wi := innerWords.getD i (List.replicate b false)
    let pows := bfPowers b (e + K) tab uBits
    (List.range (C + 1)).map fun j =>
      if j < e + K then pows.getD j (List.replicate b false)
      else if j < C then fieldMul tab wi (pows.getD (j - (e + K)) (List.replicate b false))
      else fieldMul tab wi (pows.getD e (List.replicate b false))
  let sol := bfGaussSolve b q C tab mat
  let qCoeffs := sol.take (e + K)
  let eCoeffs := sol.drop (e + K)
  let msgCoeffs := bfPolyDivMonic b e K tab qCoeffs eCoeffs
  msgCoeffs.flatten.take n

theorem length_justesenEncLarge {x : List Bool} (hx : eccSmallBound < x.length) :
    (justesenEncLarge x).length = 32 * x.length := by
  obtain ⟨hb33, -, -, hpow_lt, -, hupper⟩ := codeDeg_spec hx
  set n := x.length
  set b := codeDeg n
  have hb0 : b ≠ 0 := by omega
  have hq : cappedTwoPow n b = 2 ^ b := cappedTwoPow_eq (by
    have : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ b)
    omega)
  have hq2 : cappedTwoPow n (b + 1) = 2 ^ (b + 1) := cappedTwoPow_eq (le_of_lt hpow_lt)
  have htab : (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits).length = b :=
    (isMulTable_fieldTable hb0).1
  unfold justesenEncLarge
  dsimp only
  rw [hq, hq2, List.length_append, List.length_replicate]
  set body := ((List.range (2 ^ b - 1)).map fun i =>
    let uBits := lowBits b (i + 1)
    let eval := bfPolyEval b (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits)
      ((List.range (cappedTwoPow n (b - 2))).map fun j =>
        (List.range b).map fun t => x.getD (j * b + t) false) uBits
    eval ++ fieldMul (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits) uBits eval).flatten
  have hbody_len : body.length = (2 ^ b - 1) * (2 * b) := by
    rw [List.length_flatten, List.map_map]
    have hconst : ∀ i ∈ List.range (2 ^ b - 1),
        ((fun i =>
          let uBits := lowBits b (i + 1)
          let eval := bfPolyEval b (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits)
            ((List.range (cappedTwoPow n (b - 2))).map fun j =>
              (List.range b).map fun t => x.getD (j * b + t) false) uBits
          eval ++ fieldMul (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits) uBits
            eval) i).length = 2 * b := by
      intro i _
      dsimp only
      rw [List.length_append, length_bfPolyEval, length_fieldMul, htab]
      omega
    have hsum : ((List.range (2 ^ b - 1)).map (fun i =>
        (let uBits := lowBits b (i + 1)
         let eval := bfPolyEval b (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits)
           ((List.range (cappedTwoPow n (b - 2))).map fun j =>
             (List.range b).map fun t => x.getD (j * b + t) false) uBits
         eval ++ fieldMul (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits) uBits
           eval).length)).sum = (2 ^ b - 1) * (2 * b) := by
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, List.length_range,
        smul_eq_mul]
    simpa only [Function.comp_def] using hsum
  omega

theorem exists_true_justesenEncLarge {x : List Bool} (hx : eccSmallBound < x.length) :
    true ∈ justesenEncLarge x := by
  obtain ⟨hb33, -, -, hpow_lt, -, hupper⟩ := codeDeg_spec hx
  set n := x.length
  set b := codeDeg n
  have hb0 : b ≠ 0 := by omega
  have hq : cappedTwoPow n b = 2 ^ b := cappedTwoPow_eq (by
    have : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ b)
    omega)
  have hq2 : cappedTwoPow n (b + 1) = 2 ^ (b + 1) := cappedTwoPow_eq (le_of_lt hpow_lt)
  have htab : (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits).length = b :=
    (isMulTable_fieldTable hb0).1
  unfold justesenEncLarge
  dsimp only
  rw [hq, hq2, List.mem_append, List.mem_replicate]
  right
  refine ⟨?_, rfl⟩
  set body := ((List.range (2 ^ b - 1)).map fun i =>
    let uBits := lowBits b (i + 1)
    let eval := bfPolyEval b (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits)
      ((List.range (cappedTwoPow n (b - 2))).map fun j =>
        (List.range b).map fun t => x.getD (j * b + t) false) uBits
    eval ++ fieldMul (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits) uBits eval).flatten
  have hbody_len : body.length = (2 ^ b - 1) * (2 * b) := by
    rw [List.length_flatten, List.map_map]
    have hconst : ∀ i ∈ List.range (2 ^ b - 1),
        ((fun i =>
          let uBits := lowBits b (i + 1)
          let eval := bfPolyEval b (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits)
            ((List.range (cappedTwoPow n (b - 2))).map fun j =>
              (List.range b).map fun t => x.getD (j * b + t) false) uBits
          eval ++ fieldMul (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits) uBits
            eval) i).length = 2 * b := by
      intro i _
      dsimp only
      rw [List.length_append, length_bfPolyEval, length_fieldMul, htab]
      omega
    have hsum : ((List.range (2 ^ b - 1)).map (fun i =>
        (let uBits := lowBits b (i + 1)
         let eval := bfPolyEval b (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits)
           ((List.range (cappedTwoPow n (b - 2))).map fun j =>
             (List.range b).map fun t => x.getD (j * b + t) false) uBits
         eval ++ fieldMul (powerMulTable (leastIrreducibleCode (2 ^ (b + 1)) b).bits) uBits
           eval).length)).sum = (2 ^ b - 1) * (2 * b) := by
      rw [List.map_congr_left hconst, List.map_const', List.sum_replicate, List.length_range,
        smul_eq_mul]
    simpa only [Function.comp_def] using hsum
  omega

/-- Binomial Hamming-ball bound for all `b ≥ 16`: `V(2b, ⌊b / 16⌋) ≤ 2 ^ (b - 2)`. -/
private theorem hammingBall_le_two_pow_sub_two {b : ℕ} (hb : 16 ≤ b) :
    ∑ j ∈ range (b / 16 + 1), (2 * b).choose j ≤ 2 ^ (b - 2) := by
  set r := b / 16
  set V := ∑ j ∈ range (r + 1), (2 * b).choose j
  have h1 := sum_range_choose_mul_four_pow_le (2 * b) r
  -- Raise `4 * V * 4^(2b) ≤ 4 * 4^r * 5^(2b)` to the 8th power:
  -- `(4 * 4^r * 5^(2b))^8 = 2^16 * 2^(16r) * (25^8)^b ≤ 2^16 * (2 * 25^8)^b ≤ 2^(40 b)`!
  have hconst : 2 * 25 ^ 8 ≤ 2 ^ 39 := by norm_num
  have h8 : (4 * (4 ^ r * 5 ^ (2 * b))) ^ 8 ≤ (2 ^ (5 * b)) ^ 8 := by
    have h16r : 16 * r ≤ b := by dsimp only [r]; omega
    calc (4 * (4 ^ r * 5 ^ (2 * b))) ^ 8
        = 2 ^ 16 * 2 ^ (16 * r) * (25 ^ 8) ^ b := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, show (25 : ℕ) = 5 ^ 2 by decide]
            simp only [mul_pow, ← pow_mul]
            ring
      _ ≤ 2 ^ 16 * 2 ^ b * (25 ^ 8) ^ b :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h16r))
      _ = 2 ^ 16 * (2 * 25 ^ 8) ^ b := by rw [mul_pow, Nat.mul_assoc]
      _ ≤ 2 ^ 16 * (2 ^ 39) ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hconst b)
      _ = 2 ^ (16 + 39 * b) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ (40 * b) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (5 * b)) ^ 8 := by rw [← pow_mul]; congr 1; ring
  have hlin : 4 * (4 ^ r * 5 ^ (2 * b)) ≤ 2 ^ (5 * b) := by
    by_contra hlt
    have hgt : 2 ^ (5 * b) < 4 * (4 ^ r * 5 ^ (2 * b)) := by omega
    have hpow := Nat.pow_lt_pow_left hgt (by decide : 8 ≠ 0)
    omega
  have hEq : 4 * 4 ^ (2 * b) * 2 ^ (b - 2) = 2 ^ (5 * b) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add]
    congr 1; omega
  have hmul : 4 * 4 ^ (2 * b) * V ≤ 4 * 4 ^ (2 * b) * 2 ^ (b - 2) := by
    calc 4 * 4 ^ (2 * b) * V = 4 * (V * 4 ^ (2 * b)) := by ring
      _ ≤ 4 * (4 ^ r * 5 ^ (2 * b)) := Nat.mul_le_mul_left 4 h1
      _ ≤ 2 ^ (5 * b) := hlin
      _ = 4 * 4 ^ (2 * b) * 2 ^ (b - 2) := hEq.symm
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private theorem bfPowers_spec {b m : ℕ} (hb : b ≠ 0) (uBits : List Bool) :
    let pows := bfPowers b m (fieldTable b) uBits
    pows.length = m + 1 ∧
      ∀ j ≤ m, (pows.getD j (List.replicate b false)).length = b ∧
        fieldOfBits (BinaryField.basis hb) (pows.getD j (List.replicate b false)) =
          fieldOfBits (BinaryField.basis hb) uBits ^ j := by
  have htab : IsMulTable (BinaryField.basis hb) (fieldTable b) := isMulTable_fieldTable hb
  unfold bfPowers
  suffices ∀ k,
      let st := (fun (st : List (List Bool) × List Bool) =>
        let next := fieldMul (fieldTable b) st.2 uBits
        (st.1 ++ [next], next))^[k] ([lowBits b 1], lowBits b 1)
      st.1.length = k + 1 ∧ st.2.length = b ∧
      fieldOfBits (BinaryField.basis hb) st.2 = fieldOfBits (BinaryField.basis hb) uBits ^ k ∧
      ∀ j ≤ k, (st.1.getD j (List.replicate b false)).length = b ∧
        fieldOfBits (BinaryField.basis hb) (st.1.getD j (List.replicate b false)) =
          fieldOfBits (BinaryField.basis hb) uBits ^ j from by
    obtain ⟨h1, -, -, h4⟩ := this m
    exact ⟨h1, h4⟩
  intro k
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine ⟨rfl, length_lowBits b 1, by rw [pow_zero, fieldOfBits_lowBits_one hb], fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact ⟨length_lowBits b 1, by simp only [List.getD_cons_zero, pow_zero,
      fieldOfBits_lowBits_one hb]⟩
  | succ k ih =>
    obtain ⟨hlen, -, hval, hall⟩ := ih
    rw [Function.iterate_succ_apply']
    dsimp only
    refine ⟨by simp [hlen], by rw [length_fieldMul, htab.1],
      by rw [fieldOfBits_fieldMul htab, hval, pow_succ], fun j hj => ?_⟩
    rcases Nat.le_succ_iff_eq_or_le.mp hj with rfl | hjle
    · rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by rw [hlen])]
      simp only [hlen, Nat.sub_self, List.getElem_cons_zero, length_fieldMul, htab.1,
        fieldOfBits_fieldMul htab, hval, pow_succ, and_self]
    · have hlt : j < ((fun (st : List (List Bool) × List Bool) =>
          let next := fieldMul (fieldTable b) st.2 uBits
          (st.1 ++ [next], next))^[k] ([lowBits b 1], lowBits b 1)).1.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_left hlt,
        ← List.getD_eq_getElem _ (List.replicate b false) hlt]
      exact hall j hjle

/-- Correctness of `wozencraftDecode`: when `aTrue` is the unique strict minimizer over all
`a < 2 ^ b`, `wozencraftDecode` returns `lowBits b aTrue`. -/
private theorem wozencraftDecode_eq_of_strict_min {b : ℕ} (hb : b ≠ 0)
    (uBits blk : List Bool) {aTrue : ℕ} (haTrue : aTrue < 2 ^ b)
    (hmin : ∀ a < 2 ^ b, a ≠ aTrue →
      hammingDistList (lowBits b aTrue ++ fieldMul (fieldTable b) uBits (lowBits b aTrue)) blk <
        hammingDistList (lowBits b a ++ fieldMul (fieldTable b) uBits (lowBits b a)) blk)
    (hblk : blk.length = 2 * b) :
    wozencraftDecode b (2 ^ b) (fieldTable b) uBits blk = lowBits b aTrue := by
  have htab : (fieldTable b).length = b := (isMulTable_fieldTable hb).1
  set tab := fieldTable b
  set dTrue := hammingDistList (lowBits b aTrue ++ fieldMul tab uBits (lowBits b aTrue)) blk
  have hdTrue_lt : dTrue < 2 * b + 1 := by
    have hlen : (lowBits b aTrue ++ fieldMul tab uBits (lowBits b aTrue)).length = 2 * b := by
      rw [List.length_append, length_lowBits, length_fieldMul, htab]; omega
    dsimp only [dTrue]
    rw [hammingDistList_eq_of_length_eq (hlen.trans hblk.symm)]
    have hle := List.count_le_length (a := true)
      (l := (lowBits b aTrue ++ fieldMul tab uBits (lowBits b aTrue)).zipWith
        (fun a c => a != c) blk)
    simp only [List.length_zipWith, hlen, hblk, min_self] at hle
    omega
  unfold wozencraftDecode
  have hfold : ∀ m ≤ 2 ^ b,
      let st := (List.range m).foldl (fun (st : List Bool × ℕ) a =>
        let cand := lowBits b a
        let d := hammingDistList (cand ++ fieldMul tab uBits cand) blk
        if d < st.2 then (cand, d) else st) (List.replicate b false, 2 * b + 1)
      if aTrue < m then st = (lowBits b aTrue, dTrue) else dTrue < st.2 := by
    intro m
    induction m with
    | zero => intro _; simp [hdTrue_lt]
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hih := ih (by omega)
      by_cases hlt : aTrue < m
      · rw [ite_eq_left hlt] at hih
        rw [hih, ite_eq_left (Nat.lt_succ_of_lt hlt)]
        have hgt := hmin m (by omega) (by omega)
        simp only [show ¬ hammingDistList (lowBits b m ++ fieldMul tab uBits (lowBits b m)) blk <
          dTrue by omega, ↓reduceIte]
      · rw [ite_eq_right hlt] at hih
        by_cases heq : m = aTrue
        · subst heq
          rw [ite_eq_left (Nat.lt_succ_self m)]
          dsimp only
          rw [ite_eq_left hih]
        · have hnot : ¬ aTrue < m + 1 := by omega
          rw [ite_eq_right hnot]
          have hgt := hmin m (by omega) heq
          dsimp only
          split_ifs <;> omega
  have hres := hfold (2 ^ b) le_rfl
  rw [ite_eq_left haTrue] at hres
  exact congrArg Prod.fst hres

/-- Outer Reed–Solomon error bound for `justesenDecLarge`: inner Wozencraft decoding recovers all
but at most `3 * 2 ^ (b - 3) - 1` outer symbols. -/
private theorem justesenOuterErr_le {x y : List Bool} (hx : eccSmallBound < x.length)
    (hy : y.length = 32 * x.length)
    (herr : (hammingDistList (justesenEncLarge x) y : ℚ) ≤ (1 / 2 ^ 40 : ℚ) * (32 * x.length : ℚ)) :
    let n := x.length
    let b := codeDeg n
    have hb0 : b ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 33) (codeDeg_spec hx).1)
    let K := 2 ^ (b - 2)
    let N := 2 ^ b - 1
    let e := 3 * 2 ^ (b - 3) - 1
    let tab := fieldTable b
    let coeffs := (List.range K).map fun j =>
      (List.range b).map fun t => x.getD (j * b + t) false
    let msgPoly : (BinaryField b)[X] := bfPolyOfWords hb0 coeffs
    let α : Fin N → BinaryField b := fun i =>
      fieldOfBits (BinaryField.basis hb0) (lowBits b (i.val + 1))
    let yBlock (i : ℕ) : List Bool := (y.drop (i * (2 * b))).take (2 * b)
    let innerWords :=
      (List.range N).map fun i => wozencraftDecode b (2 ^ b) tab (lowBits b (i + 1)) (yBlock i)
    let wRec : Fin N → BinaryField b := fun i =>
      fieldOfBits (BinaryField.basis hb0) (innerWords.getD i.val (List.replicate b false))
    hammingDist (fun i : Fin N => msgPoly.eval (α i)) wRec ≤ e := by
  obtain ⟨hb33, hb_ge, -, hpow_lt, hlower, hupper⟩ := codeDeg_spec hx
  set n := x.length
  set b := codeDeg n
  have hb0 : b ≠ 0 := by omega
  have htab : IsMulTable (BinaryField.basis hb0) (fieldTable b) := isMulTable_fieldTable hb0
  have hq : cappedTwoPow n b = 2 ^ b := cappedTwoPow_eq (by
    have : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ b); omega)
  have hq2 : cappedTwoPow n (b + 1) = 2 ^ (b + 1) := cappedTwoPow_eq (le_of_lt hpow_lt)
  have hK : cappedTwoPow n (b - 2) = 2 ^ (b - 2) := cappedTwoPow_eq (by
    have : 2 ^ (b - 2) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  set K := 2 ^ (b - 2)
  set N := 2 ^ b - 1
  set e := 3 * 2 ^ (b - 3) - 1
  set tab := fieldTable b
  let coeffs := (List.range K).map fun j =>
    (List.range b).map fun t => x.getD (j * b + t) false
  let msgPoly : (BinaryField b)[X] := bfPolyOfWords hb0 coeffs
  let α : Fin N → BinaryField b := fun i =>
    fieldOfBits (BinaryField.basis hb0) (lowBits b (i.val + 1))
  have hα_inj : Function.Injective α := by
    intro i j hij
    dsimp only [α] at hij
    have h1 := equivFin_fieldOfBits_lowBits hb0 (by omega : i.val + 1 < 2 ^ b)
    have h2 := equivFin_fieldOfBits_lowBits hb0 (by omega : j.val + 1 < 2 ^ b)
    rw [hij] at h1
    have := congrArg Fin.val (h1.symm.trans h2)
    dsimp only at this
    exact Fin.ext (by omega)
  let encBlock (i : ℕ) : List Bool :=
    let uBits := lowBits b (i + 1)
    let eval := bfPolyEval b tab coeffs uBits
    eval ++ fieldMul tab uBits eval
  have hencBlock_len (i : ℕ) : (encBlock i).length = 2 * b := by
    simp only [encBlock, List.length_append, length_bfPolyEval, length_fieldMul, htab.1]; omega
  let body := ((List.range N).map encBlock).flatten
  have hbody_len : body.length = N * (2 * b) := by
    rw [List.length_flatten, List.map_map]
    have hconst : ∀ i ∈ List.range N, (encBlock i).length = 2 * b := fun i _ => hencBlock_len i
    simp only [Function.comp_def, List.map_congr_left hconst, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul]
  have henc_eq : justesenEncLarge x = body ++ List.replicate (32 * n - body.length) true := by
    unfold justesenEncLarge
    dsimp only
    rw [hq, hq2, hK]
    rfl
  let yBlock (i : ℕ) : List Bool := (y.drop (i * (2 * b))).take (2 * b)
  have hyBlock_len {i : ℕ} (hi : i < N) : (yBlock i).length = 2 * b := by
    simp only [yBlock, List.length_take, List.length_drop, hy]
    have h1 : i * (2 * b) + 2 * b ≤ N * (2 * b) := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hi
    have h2 : N * (2 * b) ≤ 32 * n := le_of_lt hupper
    omega
  have hsum_err : ∑ i : Fin N, hammingDistList (encBlock i.val) (yBlock i.val) ≤
      hammingDistList (justesenEncLarge x) y := by
    have hbody_sub : ∀ m ≤ N,
        ∑ i ∈ range m, hammingDistList (encBlock i) (yBlock i) =
          hammingDistList (((List.range m).map encBlock).flatten) (y.take (m * (2 * b))) := by
      intro m
      induction m with
      | zero => intro _; simp [hammingDistList]
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega), List.range_succ, List.map_append, List.map_cons,
          List.map_nil, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        have htake_split : y.take ((m + 1) * (2 * b)) = y.take (m * (2 * b)) ++ yBlock m := by
          rw [Nat.succ_mul, ← List.take_append_drop (m * (2 * b)) (y.take (m * (2 * b) + 2 * b)),
            List.take_take, Nat.min_eq_left (Nat.le_add_right ..), List.drop_take]
          simp only [Nat.add_sub_cancel_left]
          rfl
        have hlen1 : (((List.range m).map encBlock).flatten).length = m * (2 * b) := by
          rw [List.length_flatten, List.map_map]
          have hc : ∀ i ∈ List.range m, (encBlock i).length = 2 * b := fun i _ => hencBlock_len i
          simp only [Function.comp_def, List.map_congr_left hc, List.map_const',
            List.sum_replicate, List.length_range, smul_eq_mul]
        have hlen2 : (y.take (m * (2 * b))).length = m * (2 * b) := by
          rw [List.length_take, hy]
          have : m * (2 * b) ≤ N * (2 * b) := Nat.mul_le_mul_right _ (by omega)
          have h2 : N * (2 * b) ≤ 32 * n := le_of_lt hupper
          omega
        rw [htake_split, hammingDistList_append (hlen1.trans hlen2.symm)
          ((hencBlock_len m).trans (hyBlock_len (by omega)).symm)]
    have hfull := hbody_sub N le_rfl
    rw [Fin.sum_univ_eq_sum_range (fun i => hammingDistList (encBlock i) (yBlock i)), hfull]
    conv_rhs => rw [henc_eq, ← List.take_append_drop (N * (2 * b)) y]
    have hy1 : (y.take (N * (2 * b))).length = body.length := by
      rw [List.length_take, hy, hbody_len]
      have h2 : N * (2 * b) ≤ 32 * n := le_of_lt hupper
      omega
    have hy2 : (y.drop (N * (2 * b))).length =
      (List.replicate (32 * n - body.length) true).length := by
      rw [List.length_drop, List.length_replicate, hy, hbody_len]
    rw [hammingDistList_append hy1.symm hy2.symm]
    exact Nat.le_add_right _ _
  let innerWords :=
    (List.range N).map fun i => wozencraftDecode b (2 ^ b) tab (lowBits b (i + 1)) (yBlock i)
  let wRec : Fin N → BinaryField b := fun i =>
    fieldOfBits (BinaryField.basis hb0) (innerWords.getD i.val (List.replicate b false))
  dsimp only
  suffices hammingDist (fun i : Fin N => msgPoly.eval (α i)) wRec ≤ e from this
  · set φ := BinaryField.equivBits hb0
    set r := b / 16
    -- Identify `bad` positions (inner Wozencraft code has a nonzero codeword of weight ≤ r)
    let isBad (i : Fin N) : Prop :=
      ∃ a : BinaryField b, a ≠ 0 ∧ hammingNorm (wozencraft φ (α i) a) ≤ r
    classical
    have hbad_card : #{i : Fin N | isBad i} ≤ 2 ^ (b - 2) := by
      let f : Fin N → Fin 2 × Fin b → Bool := fun i =>
        if h : isBad i then wozencraft φ (α i) h.choose else fun _ => false
      have hinj : Set.InjOn f ↑({i : Fin N | isBad i} : Finset (Fin N)) := by
        intro i hi j hj heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        simp only [f, dite_eq_left hi, dite_eq_left hj] at heq
        have hα := (wozencraft_inj φ hi.choose_spec.1 heq).1
        exact hα_inj hα
      have hsub : ({i : Fin N | isBad i} : Finset (Fin N)).image f ⊆
          ({w : Fin 2 × Fin b → Bool | hammingNorm w ≤ r} : Finset (Fin 2 × Fin b → Bool)) := by
        intro w hw
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simp only [f, dite_eq_left hi]
        exact hi.choose_spec.2
      calc #{i : Fin N | isBad i}
          = #(({i : Fin N | isBad i} : Finset (Fin N)).image f) :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ #{w : Fin 2 × Fin b → Bool | hammingNorm w ≤ r} := Finset.card_le_card hsub
        _ = ∑ j ∈ range (r + 1), (2 * b).choose j := by
              simp only [← BitString.weight_eq_hammingNorm, BitString.card_filter_weight_le,
                Fintype.card_prod, Fintype.card_fin]
        _ ≤ 2 ^ (b - 2) := hammingBall_le_two_pow_sub_two (by omega)
    -- Every good position with `2 * err_i ≤ r` is decoded EXACTLY
    have hgood_ok : ∀ i : Fin N, ¬ isBad i →
        2 * hammingDistList (encBlock i.val) (yBlock i.val) ≤ r →
        wRec i = msgPoly.eval (α i) := by
      intro i hgood hsmall
      set c_i := msgPoly.eval (α i)
      set aTrue := (BinaryField.equivFin hb0 c_i).val
      have haTrue : aTrue < 2 ^ b := (BinaryField.equivFin hb0 c_i).isLt
      have hlow_c : fieldOfBits (BinaryField.basis hb0) (lowBits b aTrue) = c_i := by
        apply (BinaryField.equivFin hb0).injective
        rw [equivFin_fieldOfBits_lowBits hb0 haTrue]
      have henc_eq_aTrue : encBlock i.val =
          lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b aTrue) := by
        have heval_eq : bfPolyEval b tab coeffs (lowBits b (i.val + 1)) = lowBits b aTrue := by
          apply fieldOfBits_inj_of_length hb0 (length_bfPolyEval ..) (length_lowBits b aTrue)
          rw [fieldOfBits_bfPolyEval hb0, hlow_c]
        simp only [encBlock, heval_eq]
      have hstrict : ∀ a < 2 ^ b, a ≠ aTrue →
          hammingDistList (lowBits b aTrue ++ fieldMul tab (lowBits b (i.val +
            1)) (lowBits b aTrue))
            (yBlock i.val) <
          hammingDistList (lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a))
            (yBlock i.val) := by
        intro a ha hne
        set x_a := fieldOfBits (BinaryField.basis hb0) (lowBits b a)
        have hdiff_ne : x_a - c_i ≠ 0 := by
          intro h0
          have hx_eq : x_a = c_i := sub_eq_zero.mp h0
          have h1 := equivFin_fieldOfBits_lowBits hb0 ha
          rw [show fieldOfBits (BinaryField.basis hb0) (lowBits b a) = x_a from rfl, hx_eq] at h1
          exact hne (congrArg Fin.val h1).symm
        have hwt : r < hammingNorm (wozencraft φ (α i) (x_a - c_i)) := by
          by_contra hle
          exact hgood ⟨x_a - c_i, hdiff_ne, by omega⟩
        -- Relate `hammingNorm (wozencraft φ (α i) (x_a - c_i))` to `hammingDistList` of blocks
        have hblk_dist : hammingDistList
            (lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a))
            (lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b aTrue)) =
            hammingNorm (wozencraft φ (α i) (x_a - c_i)) := by
          rw [wozencraft_sub, ← neg_add_eq_sub, ← hammingDist_eq_hammingNorm]
          have hL1 : (lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a)).length =
              2 * b := by rw [List.length_append, length_lowBits, length_fieldMul, htab.1]; omega
          have hL2 : (lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1))
              (lowBits b aTrue)).length = 2 * b := by
            rw [List.length_append, length_lowBits, length_fieldMul, htab.1]; omega
          rw [hammingDistList_eq_hammingDist hL1 hL2, hammingDist, hammingDist]
          -- Explicit bijection `Fin (2 * b) ≃ Fin 2 × Fin b`
          let eIdx : Fin (2 * b) ≃ Fin 2 × Fin b :=
            { toFun := fun k =>
                if h : k.val < b then (0, ⟨k.val, h⟩) else (1, ⟨k.val - b, by omega⟩)
              invFun := fun p =>
                if p.1 = 0 then ⟨p.2.val, by have := p.2.isLt; omega⟩
                else ⟨b + p.2.val, by have := p.2.isLt; omega⟩
              left_inv := fun k => by
                apply Fin.ext
                dsimp only
                by_cases hkb : k.val < b
                · simp only [dite_eq_left hkb, ite_true]
                · have hne1 : ¬ ((1 : Fin 2) = 0) := by decide
                  simp only [dite_eq_right hkb, hne1, ite_false]
                  omega
              right_inv := fun ⟨h, j⟩ => by
                fin_cases h <;> simp [j.isLt] }
          refine Finset.card_bij (fun k _ => eIdx k) (fun k hk => ?_)
            (fun k₁ _ k₂ _ heq => eIdx.injective heq) (fun p hp => ⟨eIdx.symm p, ?_,
              eIdx.apply_symm_apply p⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            dsimp only [eIdx, Equiv.coe_fn_mk, wozencraft]
            by_cases hkb : k.val < b
            · simp only [dite_eq_left hkb, ite_true]
              have hA : (lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a))[
                  k.val]'(by rw [hL1]; exact k.isLt) = φ x_a ⟨k.val, hkb⟩ := by
                rw [List.getElem_append_left (by simp [hkb]),
                  ← List.getD_eq_getElem _ false (by simp [hkb])]
                exact (equivBits_fieldOfBits hb0 (lowBits b a) ⟨k.val, hkb⟩).symm
              have hB : (lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1))
                  (lowBits b aTrue))[k.val]'(by rw [hL2]; exact k.isLt) = φ c_i ⟨k.val, hkb⟩ := by
                rw [List.getElem_append_left (by simp [hkb]),
                  ← List.getD_eq_getElem _ false (by simp [hkb]), ← hlow_c]
                exact (equivBits_fieldOfBits hb0 (lowBits b aTrue) ⟨k.val, hkb⟩).symm
              rw [← hA, ← hB]; exact hk.symm
            · have hne1 : ¬ ((1 : Fin 2) = 0) := by decide
              simp only [dite_eq_right hkb, hne1, ite_false]
              have hklt : k.val < 2 * b := k.isLt
              have hA : (lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a))[
                  k.val]'(by rw [hL1]; exact k.isLt) = φ (α i * x_a) ⟨k.val - b, by omega⟩ := by
                rw [List.getElem_append_right (by simp; omega)]
                simp only [length_lowBits]
                rw [← List.getD_eq_getElem _ false (by rw [length_fieldMul, htab.1]; omega)]
                rw [← fieldOfBits_fieldMul htab]
                exact (equivBits_fieldOfBits hb0 _ ⟨k.val - b, by omega⟩).symm
              have hB : (lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1))
                  (lowBits b aTrue))[k.val]'(by rw [hL2]; exact k.isLt) =
                  φ (α i * c_i) ⟨k.val - b, by omega⟩ := by
                rw [List.getElem_append_right (by simp; omega)]
                simp only [length_lowBits]
                rw [← List.getD_eq_getElem _ false (by rw [length_fieldMul, htab.1]; omega)]
                rw [← hlow_c, ← fieldOfBits_fieldMul htab]
                exact (equivBits_fieldOfBits hb0 _ ⟨k.val - b, by omega⟩).symm
              rw [← hA, ← hB]; exact hk.symm
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rcases p with ⟨half, j⟩
            fin_cases half
            · have h0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
              simp only [eIdx, Equiv.coe_fn_symm_mk, wozencraft, h0, ite_true] at hp ⊢
              have hA : (lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a))[
                  j.val]'(by rw [hL1]; omega) = φ x_a j := by
                rw [List.getElem_append_left (by simp [j.isLt]),
                  ← List.getD_eq_getElem _ false (by simp [j.isLt])]
                exact (equivBits_fieldOfBits hb0 (lowBits b a) j).symm
              have hB : (lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1))
                  (lowBits b aTrue))[j.val]'(by rw [hL2]; omega) = φ c_i j := by
                rw [List.getElem_append_left (by simp [j.isLt]),
                  ← List.getD_eq_getElem _ false (by simp [j.isLt]), ← hlow_c]
                exact (equivBits_fieldOfBits hb0 (lowBits b aTrue) j).symm
              rw [hA, hB]; exact hp.symm
            · have hne1 : ¬ ((⟨1, by decide⟩ : Fin 2) = 0) := by decide
              simp only [eIdx, Equiv.coe_fn_symm_mk, wozencraft, hne1, ite_false] at hp ⊢
              have hA : (lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a))[
                  b + j.val]'(by rw [hL1]; omega) = φ (α i * x_a) j := by
                rw [List.getElem_append_right (by simp)]
                simp only [length_lowBits, Nat.add_sub_cancel_left]
                rw [← List.getD_eq_getElem _ false (by rw [length_fieldMul, htab.1]; exact j.isLt)]
                rw [← fieldOfBits_fieldMul htab]
                exact (equivBits_fieldOfBits hb0 _ j).symm
              have hB : (lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1))
                  (lowBits b aTrue))[b + j.val]'(by rw [hL2]; omega) = φ (α i * c_i) j := by
                rw [List.getElem_append_right (by simp)]
                simp only [length_lowBits, Nat.add_sub_cancel_left]
                rw [← List.getD_eq_getElem _ false (by rw [length_fieldMul, htab.1]; exact j.isLt)]
                rw [← hlow_c, ← fieldOfBits_fieldMul htab]
                exact (equivBits_fieldOfBits hb0 _ j).symm
              rw [hA, hB]; exact hp.symm
        have htri := hammingDistList_triangle
          (u := lowBits b a ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b a))
          (v := yBlock i.val)
          (w := lowBits b aTrue ++ fieldMul tab (lowBits b (i.val + 1)) (lowBits b aTrue))
          (by rw [List.length_append, length_lowBits, length_fieldMul, htab.1,
            hyBlock_len i.isLt]; omega)
          (by rw [List.length_append, length_lowBits, length_fieldMul, htab.1,
            hyBlock_len i.isLt]; omega)
        rw [hblk_dist, hammingDistList_comm (yBlock i.val), ← henc_eq_aTrue] at htri
        rw [← henc_eq_aTrue]
        omega
      have hdec := wozencraftDecode_eq_of_strict_min hb0 (lowBits b (i.val + 1)) (yBlock i.val)
        haTrue hstrict (hyBlock_len i.isLt)
      dsimp only [wRec]
      rw [List.getD_eq_getElem _ _ (by simp [innerWords, i.isLt])]
      simp only [innerWords, List.getElem_map, List.getElem_range]
      rw [hdec, hlow_c]
    -- Bound the number of good positions that fail (`2 * err_i ≥ r + 1`)
    have hgood_fail_card : #{i : Fin N | ¬ isBad i ∧
      msgPoly.eval (α i) ≠ wRec i} ≤ 2 ^ (b - 3) - 1 := by
      set S := ({i : Fin N | ¬ isBad i ∧ msgPoly.eval (α i) ≠ wRec i} : Finset (Fin N))
      have h1 : S.card * (r + 1) ≤ 2 * hammingDistList (justesenEncLarge x) y := by
        calc S.card * (r + 1)
            = ∑ _i ∈ S, (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ S, (2 * hammingDistList (encBlock i.val) (yBlock i.val)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              by_contra hle
              exact hi.2 (hgood_ok i hi.1 (by omega)).symm
          _ = 2 * ∑ i ∈ S, hammingDistList (encBlock i.val) (yBlock i.val) :=
              (Finset.mul_sum ..).symm
          _ ≤ 2 * ∑ i : Fin N, hammingDistList (encBlock i.val) (yBlock i.val) :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
          _ ≤ 2 * hammingDistList (justesenEncLarge x) y := Nat.mul_le_mul_left 2 hsum_err
      have hnat_err : hammingDistList (justesenEncLarge x) y * 2 ^ 40 ≤ 32 * n := by
        have hq' : ((hammingDistList (justesenEncLarge x) y * 2 ^ 40 : ℕ) : ℚ) ≤
            ((32 * n : ℕ) : ℚ) := by
          push_cast
          have hpos : (0 : ℚ) < (2 : ℚ) ^ 40 := by positivity
          have hmul := mul_le_mul_of_nonneg_right herr hpos.le
          have hcancel : (1 / (2 : ℚ) ^ 40) * (32 * (n : ℚ)) * (2 : ℚ) ^ 40 = 32 * (n : ℚ) := by
            field_simp
          linarith
        exact_mod_cast hq'
      have h16r : b ≤ 16 * (r + 1) := by dsimp only [r]; omega
      have hbound : S.card * b * 2 ^ 40 ≤ 256 * 2 ^ b * b := by
        have h32n : 32 * n ≤ 8 * 2 ^ b * b := by
          have hpow4 : 4 * 2 ^ (b - 2) = 2 ^ b := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
          calc 32 * n ≤ 32 * (2 ^ (b - 2) * b) := Nat.mul_le_mul_left 32 hb_ge
            _ = 8 * (4 * 2 ^ (b - 2)) * b := by ring
            _ = 8 * 2 ^ b * b := by rw [hpow4]
        calc S.card * b * 2 ^ 40
            ≤ S.card * (16 * (r + 1)) * 2 ^ 40 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16r)
          _ = 16 * (S.card * (r + 1)) * 2 ^ 40 := by ring
          _ ≤ 16 * (2 * hammingDistList (justesenEncLarge x) y) * 2 ^ 40 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 h1)
          _ = 32 * (hammingDistList (justesenEncLarge x) y * 2 ^ 40) := by ring
          _ ≤ 32 * (32 * n) := Nat.mul_le_mul_left 32 hnat_err
          _ ≤ 32 * (8 * 2 ^ b * b) := Nat.mul_le_mul_left 32 h32n
          _ = 256 * 2 ^ b * b := by ring
      have hcancel : S.card * 2 ^ 40 ≤ 256 * 2 ^ b := by
        have hmul : b * (S.card * 2 ^ 40) ≤ b * (256 * 2 ^ b) := by
          calc b * (S.card * 2 ^ 40) = S.card * b * 2 ^ 40 := by ring
            _ ≤ 256 * 2 ^ b * b := hbound
            _ = b * (256 * 2 ^ b) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      have h2b : 2 ^ b = 8 * 2 ^ (b - 3) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
      have hpos3 : 1 ≤ 2 ^ (b - 3) := Nat.one_le_two_pow
      rw [h2b] at hcancel
      have : S.card * 2 ^ 40 < 2 ^ (b - 3) * 2 ^ 40 := by
        have : 256 * (8 * 2 ^ (b - 3)) < 2 ^ (b - 3) * 2 ^ 40 := by
          have : 256 * 8 < 2 ^ 40 := by norm_num
          calc 256 * (8 * 2 ^ (b - 3)) = 2 ^ (b - 3) * (256 * 8) := by ring
            _ < 2 ^ (b - 3) * 2 ^ 40 := Nat.mul_lt_mul_of_pos_left this (by positivity)
        omega
      have hlt : S.card < 2 ^ (b - 3) := lt_of_mul_lt_mul_right this (Nat.zero_le _)
      omega
    -- Total outer errors ≤ bad + failed_good ≤ e
    have hsplit : ({i : Fin N | msgPoly.eval (α i) ≠ wRec i} : Finset (Fin N)) ⊆
        (({i : Fin N | isBad i} : Finset (Fin N)) ∪
          ({i : Fin N | ¬ isBad i ∧ msgPoly.eval (α i) ≠ wRec i} : Finset (Fin N))) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_cases hb' : isBad i
      · exact Or.inl hb'
      · exact Or.inr ⟨hb', hi⟩
    have hle_sum : hammingDist (fun i : Fin N => msgPoly.eval (α i)) wRec ≤
        #{i : Fin N | isBad i} + #{i : Fin N | ¬ isBad i ∧ msgPoly.eval (α i) ≠ wRec i} :=
      (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have hK2 : 2 ^ (b - 2) = 2 * 2 ^ (b - 3) := by
      rw [← pow_succ']; congr 1; omega
    have hpos3 : 1 ≤ 2 ^ (b - 3) := Nat.one_le_two_pow
    dsimp only [e]; omega

/-- **Correctness of `justesenDecLarge`**: recovers `x` whenever `y` differs from
`justesenEncLarge x` in at most `(1 / 2 ^ 40) * (32 * x.length)` positions. -/
theorem justesenDecLarge_correct {x y : List Bool} (hx : eccSmallBound < x.length)
    (hy : y.length = 32 * x.length)
    (herr : (hammingDistList (justesenEncLarge x) y : ℚ) ≤ (1 / 2 ^ 40 : ℚ) * (32 * x.length : ℚ)) :
    justesenDecLarge y = x := by
  obtain ⟨hb33, hb_ge, -, hpow_lt, -, -⟩ := codeDeg_spec hx
  set n := x.length
  set b := codeDeg n
  have hb0 : b ≠ 0 := by omega
  have htab : IsMulTable (BinaryField.basis hb0) (fieldTable b) := isMulTable_fieldTable hb0
  have hq : cappedTwoPow n b = 2 ^ b := cappedTwoPow_eq (by
    have : 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ b); omega)
  have hq2 : cappedTwoPow n (b + 1) = 2 ^ (b + 1) := cappedTwoPow_eq (le_of_lt hpow_lt)
  have hK : cappedTwoPow n (b - 2) = 2 ^ (b - 2) := cappedTwoPow_eq (by
    have : 2 ^ (b - 2) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  have hB3 : cappedTwoPow n (b - 3) = 2 ^ (b - 3) := cappedTwoPow_eq (by
    have : 2 ^ (b - 3) ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  set K := 2 ^ (b - 2)
  set N := 2 ^ b - 1
  set e := 3 * 2 ^ (b - 3) - 1
  set C := 2 * e + K
  set tab := fieldTable b
  have hCN : C + 1 = N := by
    have h1 : 2 ^ b = 8 * 2 ^ (b - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]; congr 1; omega
    have h2 : K = 2 * 2 ^ (b - 3) := by
      dsimp only [K]; rw [← pow_succ']; congr 1; omega
    have hpos : 1 ≤ 2 ^ (b - 3) := Nat.one_le_two_pow
    dsimp only [C, e, N]; omega
  let coeffs := (List.range K).map fun j =>
    (List.range b).map fun t => x.getD (j * b + t) false
  let msgPoly : (BinaryField b)[X] := bfPolyOfWords hb0 coeffs
  have hdegMsg : msgPoly.degree < (K : ℕ) := by
    have hclen : coeffs.length = K := by simp [coeffs]
    simpa only [hclen] using degree_bfPolyOfWords_lt hb0 coeffs
  let α : Fin N → BinaryField b := fun i =>
    fieldOfBits (BinaryField.basis hb0) (lowBits b (i.val + 1))
  have hα_inj : Function.Injective α := by
    intro i j hij
    dsimp only [α] at hij
    have h1 := equivFin_fieldOfBits_lowBits hb0 (by omega : i.val + 1 < 2 ^ b)
    have h2 := equivFin_fieldOfBits_lowBits hb0 (by omega : j.val + 1 < 2 ^ b)
    rw [hij] at h1
    have := congrArg Fin.val (h1.symm.trans h2)
    dsimp only at this
    exact Fin.ext (by omega)
  let yBlock (i : ℕ) : List Bool := (y.drop (i * (2 * b))).take (2 * b)
  let innerWords :=
    (List.range N).map fun i => wozencraftDecode b (2 ^ b) tab (lowBits b (i + 1)) (yBlock i)
  let wRec : Fin N → BinaryField b := fun i =>
    fieldOfBits (BinaryField.basis hb0) (innerWords.getD i.val (List.replicate b false))
  have houter_err : hammingDist (fun i : Fin N => msgPoly.eval (α i)) wRec ≤ e :=
    justesenOuterErr_le hx hy herr
  -- Berlekamp–Welch linear system has a solution, so `bfGaussSolve` finds a valid `(E, Q)`
  let mat := (List.range N).map fun i =>
    let uBits := lowBits b (i + 1)
    let wi := innerWords.getD i (List.replicate b false)
    let pows := bfPowers b (e + K) tab uBits
    (List.range (C + 1)).map fun j =>
      if j < e + K then pows.getD j (List.replicate b false)
      else if j < C then fieldMul tab wi (pows.getD (j - (e + K)) (List.replicate b false))
      else fieldMul tab wi (pows.getD e (List.replicate b false))
  have hmat_shape : IsMatShape b N C mat := by
    refine ⟨by simp [mat], fun row hrow => ?_⟩
    simp only [mat, List.mem_map, List.mem_range] at hrow
    obtain ⟨i, _, rfl⟩ := hrow
    refine ⟨by simp, fun w hw => ?_⟩
    simp only [List.mem_map, List.mem_range] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    split_ifs with h1 h2
    · exact ((bfPowers_spec hb0 (lowBits b (i + 1))).2 j (by omega)).1
    · rw [length_fieldMul, htab.1]
    · rw [length_fieldMul, htab.1]
  have hmat_val : ∀ (i : Fin N) (j : ℕ) (hj : j < C + 1),
      fieldOfBits (BinaryField.basis hb0) ((mat.getD i.val []).getD j []) =
        if j < e + K then α i ^ j
        else if j < C then wRec i * α i ^ (j - (e + K))
        else wRec i * α i ^ e := by
    intro i j hj
    have hrow : mat.getD i.val [] =
        (List.range (C + 1)).map fun k =>
          let uBits := lowBits b (i.val + 1)
          let wi := innerWords.getD i.val (List.replicate b false)
          let pows := bfPowers b (e + K) tab uBits
          if k < e + K then pows.getD k (List.replicate b false)
          else if k < C then fieldMul tab wi (pows.getD (k - (e + K)) (List.replicate b false))
          else fieldMul tab wi (pows.getD e (List.replicate b false)) := by
      rw [List.getD_eq_getElem _ _ (by simp [mat, i.isLt])]
      simp [mat]
    rw [hrow, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    split_ifs with h1 h2
    · exact ((bfPowers_spec hb0 (lowBits b (i.val + 1))).2 j (by omega)).2
    · rw [fieldOfBits_fieldMul htab,
        ((bfPowers_spec hb0 (lowBits b (i.val + 1))).2 (j - (e + K)) (by omega)).2]
    · rw [fieldOfBits_fieldMul htab,
        ((bfPowers_spec hb0 (lowBits b (i.val + 1))).2 e (by omega)).2]
  -- Existence of a Berlekamp–Welch solution yields existence of a matrix solution
  obtain ⟨E0, Q0, hBW0⟩ := BerlekampWelch.exists_isSolution (α := α) (w := wRec) hdegMsg houter_err
  have hex_sol : ∃ v₀ : Fin C → BinaryField b, IsMatSol hb0 C mat v₀ := by
    refine ⟨fun c => if c.val < e + K then Q0.coeff c.val else E0.coeff (c.val - (e + K)),
      fun r hr => ?_⟩
    simp only [mat, List.length_map, List.length_range] at hr
    let i : Fin N := ⟨r, hr⟩
    rw [hmat_val i C (Nat.lt_succ_self C), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hsplit_sum :
        (∑ c : Fin C, fieldOfBits (BinaryField.basis hb0) ((mat.getD r []).getD c.val []) *
          (if c.val < e + K then Q0.coeff c.val else E0.coeff (c.val - (e + K)))) =
        (∑ j ∈ range (e + K), Q0.coeff j * α i ^ j) +
          wRec i * ∑ t ∈ range e, E0.coeff t * α i ^ t := by
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        fieldOfBits (BinaryField.basis hb0) ((mat.getD r []).getD j []) *
          (if j < e + K then Q0.coeff j else E0.coeff (j - (e + K))))]
      rw [show C = (e + K) + e by dsimp only [C]; omega, Finset.sum_range_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < e + K := Finset.mem_range.mp hj
        rw [hmat_val i j (by omega), ite_eq_left hlt, ite_eq_left hlt, mul_comm]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < e := Finset.mem_range.mp ht
        rw [hmat_val i (e + K + t) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), Nat.add_sub_cancel_left]
        ring
    rw [hsplit_sum]
    have hQ0_eval : Q0.eval (α i) = ∑ j ∈ range (e + K), Q0.coeff j * α i ^ j := by
      have hdegQ0 : Q0.natDegree < e + K := by
        rcases eq_or_ne Q0 0 with rfl | hne
        · rw [natDegree_zero]; dsimp only [K]; positivity
        · have := hBW0.degree_lt
          rw [Polynomial.degree_eq_natDegree hne] at this
          exact_mod_cast this
      rw [Polynomial.eval_eq_sum_range' hdegQ0]
    have hE0_eval : E0.eval (α i) = (∑ t ∈ range e, E0.coeff t * α i ^ t) + α i ^ e := by
      rw [Polynomial.eval_eq_sum_range, hBW0.natDegree_eq, Finset.sum_range_succ,
        ← hBW0.natDegree_eq, Polynomial.coeff_natDegree, hBW0.monic.leadingCoeff, one_mul]
    have hev := hBW0.eval_eq i
    rw [hQ0_eval, hE0_eval, mul_add] at hev
    rw [hev]
    calc wRec i * (∑ t ∈ range e, E0.coeff t * α i ^ t) + wRec i * α i ^ e +
          wRec i * (∑ t ∈ range e, E0.coeff t * α i ^ t)
        = (wRec i * (∑ t ∈ range e, E0.coeff t * α i ^ t) +
            wRec i * (∑ t ∈ range e, E0.coeff t * α i ^ t)) + wRec i * α i ^ e := by ring
      _ = 0 + wRec i * α i ^ e := by rw [bf_add_self]
      _ = wRec i * α i ^ e := zero_add _
  -- Run `bfGaussSolve` and extract `(E, Q)`
  obtain ⟨hsol_len, hsol_sat⟩ := bfGaussSolve_correct hb0 hmat_shape hex_sol
  set sol := bfGaussSolve b (2 ^ b) C tab mat
  set qCoeffs := sol.take (e + K)
  set eCoeffs := sol.drop (e + K)
  have hqLen : qCoeffs.length = e + K := by simp [qCoeffs, hsol_len, C]; omega
  have heLen : eCoeffs.length = e := by simp [eCoeffs, hsol_len, C]; omega
  set Q := bfPolyOfWords hb0 qCoeffs
  set E := monicOfLow hb0 e eCoeffs
  have hBW : BerlekampWelch.IsSolution α wRec e K E Q := by
    refine ⟨monic_monicOfLow hb0 heLen, natDegree_monicOfLow hb0 heLen,
      hqLen ▸ degree_bfPolyOfWords_lt hb0 qCoeffs, fun i => ?_⟩
    have hrow := hsol_sat i.val (by simp [mat, i.isLt])
    rw [hmat_val i C (Nat.lt_succ_self C), ite_eq_right (by omega), ite_eq_right (by omega)] at hrow
    have hQeval : Q.eval (α i) =
        ∑ j ∈ range (e + K), fieldOfBits (BinaryField.basis hb0) (sol.getD j []) * α i ^ j := by
      have hdeg : Q.natDegree < e + K := by
        rcases eq_or_ne Q 0 with h0 | hne
        · rw [h0, natDegree_zero]; dsimp only [K]; positivity
        · have := hqLen ▸ degree_bfPolyOfWords_lt hb0 qCoeffs
          rw [Polynomial.degree_eq_natDegree hne] at this
          exact_mod_cast this
      rw [Polynomial.eval_eq_sum_range' hdeg]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j < e + K := Finset.mem_range.mp hj
      rw [coeff_bfPolyOfWords, dite_eq_left (hqLen.symm ▸ hlt)]
      simp only [qCoeffs, List.getElem_take, List.getD_eq_getElem _ _ (by omega : j < sol.length)]
    have hEeval : E.eval (α i) = α i ^ e +
        ∑ t ∈ range e, fieldOfBits (BinaryField.basis hb0) (sol.getD (e + K + t) []) * α i ^ t := by
      simp only [E, monicOfLow, eval_add, eval_pow, eval_X]
      refine congrArg (α i ^ e + ·) ?_
      have hdeg : (bfPolyOfWords hb0 eCoeffs).natDegree < e := by
        rcases eq_or_ne (bfPolyOfWords hb0 eCoeffs) 0 with h0 | hne
        · rw [h0, natDegree_zero]
          have : 1 ≤ 2 ^ (b - 3) := Nat.one_le_two_pow
          dsimp only [e]; omega
        · have := heLen ▸ degree_bfPolyOfWords_lt hb0 eCoeffs
          rw [Polynomial.degree_eq_natDegree hne] at this
          exact_mod_cast this
      rw [Polynomial.eval_eq_sum_range' hdeg]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : t < e := Finset.mem_range.mp ht
      rw [coeff_bfPolyOfWords, dite_eq_left (heLen.symm ▸ hlt)]
      simp only [eCoeffs, List.getElem_drop,
        List.getD_eq_getElem _ _ (by omega : e + K + t < sol.length)]
    have hsplit : (∑ c : Fin C, fieldOfBits (BinaryField.basis hb0)
          ((mat.getD i.val []).getD c.val []) *
          fieldOfBits (BinaryField.basis hb0) (sol.getD c.val [])) =
        (∑ j ∈ range (e + K), fieldOfBits (BinaryField.basis hb0) (sol.getD j []) * α i ^ j) +
        wRec i * ∑ t ∈ range e,
          fieldOfBits (BinaryField.basis hb0) (sol.getD (e + K + t) []) * α i ^ t := by
      rw [Fin.sum_univ_eq_sum_range (fun j =>
        fieldOfBits (BinaryField.basis hb0) ((mat.getD i.val []).getD j []) *
          fieldOfBits (BinaryField.basis hb0) (sol.getD j []))]
      rw [show C = (e + K) + e by dsimp only [C]; omega, Finset.sum_range_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < e + K := Finset.mem_range.mp hj
        rw [hmat_val i j (by omega), ite_eq_left hlt, mul_comm]
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hlt : t < e := Finset.mem_range.mp ht
        rw [hmat_val i (e + K + t) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
          Nat.add_sub_cancel_left]
        ring
    rw [hsplit] at hrow
    rw [hQeval, hEeval, mul_add]
    have hadd : (∑ j ∈ range (e +
      K), fieldOfBits (BinaryField.basis hb0) (sol.getD j []) * α i ^ j) +
        wRec i * ∑ t ∈ range e,
          fieldOfBits (BinaryField.basis hb0) (sol.getD (e + K + t) []) * α i ^ t +
        wRec i * ∑ t ∈ range e,
          fieldOfBits (BinaryField.basis hb0) (sol.getD (e + K + t) []) * α i ^ t =
        wRec i * α i ^ e + wRec i * ∑ t ∈ range e,
          fieldOfBits (BinaryField.basis hb0) (sol.getD (e + K + t) []) * α i ^ t :=
      congrArg (· + _) hrow
    rw [add_assoc, bf_add_self, add_zero] at hadd
    exact hadd
  -- `BerlekampWelch.IsSolution.divByMonic_eq` gives `Q /ₘ E = msgPoly`!
  have hdiv_eq : Q /ₘ E = msgPoly :=
    hBW.divByMonic_eq hα_inj (by rw [Fintype.card_fin]; omega) hdegMsg houter_err
  -- Match `justesenDecLarge y` with `bfPolyDivMonic`
  unfold justesenDecLarge
  dsimp only
  have hny : y.length / 32 = n := by rw [hy]; omega
  rw [hny, hq, hq2, hK, hB3]
  set msgCoeffs := bfPolyDivMonic b e K tab qCoeffs eCoeffs
  have hpoly_eq : bfPolyOfWords hb0 msgCoeffs = msgPoly :=
    (bfPolyOfWords_bfPolyDivMonic hb0 hqLen heLen).trans hdiv_eq
  -- Every coefficient word in `msgCoeffs` has length `b`
  have hsol_word_len : ∀ w ∈ sol, w.length = b := by
    intro w hw
    simp only [sol, bfGaussSolve, List.mem_map, List.mem_range] at hw
    obtain ⟨c, _, rfl⟩ := hw
    set res := (List.range C).foldl (bfGaussStep b (2 ^ b) C tab) ([], mat)
    have hres_shape : IsMatShape b N C res.2 := by
      suffices ∀ m, IsMatShape b N C
          ((List.range m).foldl (bfGaussStep b (2 ^ b) C tab) ([], mat)).2 from this C
      intro m
      induction m with
      | zero => exact hmat_shape
      | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact bfGaussStep_shape htab.1 ih
    suffices ∀ (l : List ℕ) (acc : List Bool), acc.length = b →
        (l.foldl (fun acc i =>
          if res.1.getD i C == c then (res.2.getD i []).getD C (List.replicate b false)
          else acc) acc).length = b from
      this (List.range res.1.length) (List.replicate b false) (List.length_replicate ..)
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons idx idxs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · by_cases hi : idx < res.2.length
        · have hr := hres_shape.2 (res.2.getD idx [])
            (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
          rw [List.getD_eq_getElem _ _ (by omega : C < (res.2.getD idx []).length)]
          exact hr.2 _ (List.getElem_mem _)
        · rw [List.getD_eq_default res.2 [] (by omega), List.getD_nil, List.length_replicate]
      · exact hacc
  have hmsg_word_len : ∀ w ∈ msgCoeffs, w.length = b := by
    -- Every entry of `qCoeffs` has length `b`, and `bfPolyDivStep` preserves word length `b`.
    have hq_wlen : ∀ w ∈ qCoeffs, w.length = b :=
      fun w hw => hsol_word_len w (List.mem_of_mem_take hw)
    suffices ∀ (l : List ℕ) (st : List (List Bool) × List (List Bool)),
        (∀ w ∈ st.1, w.length = b) → (∀ w ∈ st.2, w.length = b) →
        ∀ w ∈ (l.foldl (bfPolyDivStep b e tab eCoeffs) st).1, w.length = b from
      this (List.range K).reverse ([], qCoeffs) (fun _ h => by simp at h) hq_wlen
    intro l
    induction l with
    | nil => intro st h1 _ w hw; exact h1 w hw
    | cons j js ih =>
      intro st h1 h2
      simp only [List.foldl_cons]
      apply ih
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · by_cases hlt : e + j < st.2.length
          · rw [List.getD_eq_getElem _ _ hlt]; exact h2 _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (by omega), List.length_replicate]
        · exact h1 w hmem
      · intro w hw
        simp only [bfPolyDivStep, List.mem_map, List.mem_range] at hw
        obtain ⟨idx, hidx, rfl⟩ := hw
        split_ifs
        · exact List.length_replicate ..
        · exact length_listXor b _
        · rw [List.getD_eq_getElem _ _ hidx]; exact h2 _ (List.getElem_mem hidx)
  have hmsg_eq : msgCoeffs = coeffs := by
    apply List.ext_getElem (by rw [length_bfPolyDivMonic]; simp [coeffs])
    intro j hj1 hj2
    have hcoeff := congrArg (fun p => p.coeff j) hpoly_eq
    rw [coeff_bfPolyOfWords, coeff_bfPolyOfWords, dite_eq_left hj1, dite_eq_left hj2] at hcoeff
    apply fieldOfBits_inj_of_length hb0 (hmsg_word_len _ (List.getElem_mem hj1))
    · simp only [coeffs, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    · exact hcoeff
  change msgCoeffs.flatten.take n = x
  rw [hmsg_eq]
  -- Finally, `(coeffs.flatten).take n = x` since `K * b ≥ n`
  have hflat_len : coeffs.flatten.length = K * b := by
    rw [List.length_flatten, List.map_map]
    have hc : ∀ j ∈ List.range K, ((List.range b).map fun t => x.getD (j * b + t) false).length =
      b :=
      fun _ _ => by simp
    simp only [Function.comp_def, List.map_congr_left hc, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul]
  apply List.ext_getElem (by rw [List.length_take, hflat_len]; omega)
  intro idx h1 h2
  rw [List.getElem_take]
  -- Decompose `idx = (idx / b) * b + (idx % b)`
  have hflat_eq : coeffs.flatten = (List.range (K * b)).map fun k => x.getD k false := by
    suffices ∀ m,
        (((List.range m).map fun j => (List.range b).map fun t => x.getD (j * b +
          t) false).flatten) =
          (List.range (m * b)).map fun k => x.getD k false from this K
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, ih, Nat.succ_mul]
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.length_append, List.length_map, List.length_range] at hk1
      by_cases hlt : k < m * b
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_range,
          List.getElem_map, List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        congr 1; omega
  simp only [hflat_eq, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]

/-! ### 5. Combined encoder and decoder definitions -/

/-- Constructive binary ECC encoder: `repEnc` for `n ≤ eccSmallBound`, `justesenEncLarge` above. -/
@[expose] def justesenEnc (x : List Bool) : List Bool :=
  if x.length ≤ eccSmallBound then repEnc x else justesenEncLarge x

/-- Constructive binary ECC decoder: `repDec` for `y.length / 32 ≤ eccSmallBound`,
`justesenDecLarge` above. -/
@[expose] def justesenDec (y : List Bool) : List Bool :=
  if y.length / 32 ≤ eccSmallBound then repDec y else justesenDecLarge y

end CslibFrontier
