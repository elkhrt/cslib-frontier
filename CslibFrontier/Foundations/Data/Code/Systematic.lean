/-
Copyright (c) 2026 CslibFrontier contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Computability.Complexity.Classes.UP
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Code.Hadamard
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Systematic Binary Code of Constant Relative Distance

Constructs an explicit polynomial-time computable, polynomial-time invertible, length-regular
systematic binary error-correcting code `systematicCode : List Bool → List Bool` of relative
Hamming distance at least `1 / 8`, via Reed–Solomon evaluation over `ZMod p` (with prime
`2 * n < p ≤ 4 * n` guaranteed by Bertrand's postulate) concatenated with the binary Walsh–Hadamard
code. Also establishes closure of `P` and `UP` under images of `systematicCode`.

## Main definitions

* `CslibFrontier.Code.hammingCount`, `CslibFrontier.Code.relHammingDist`: absolute and relative
  Hamming distance on bitstrings.
* `CslibFrontier.Code.systematicPrime`: smallest prime `p` with `2 * n < p ≤ 4 * n`.
* `CslibFrontier.Code.systematicCodeLen`: output bit-length of `systematicCode` on length-`n`
  inputs.
* `CslibFrontier.Code.systematicCode`: systematic binary code with relative distance `≥ 1 / 8`.
* `CslibFrontier.Code.systematicDecode`: exact polynomial-time inverse of `systematicCode`.

## Main results

* `CslibFrontier.Code.take_systematicCode`: systematic prefix property.
* `CslibFrontier.Code.length_systematicCode`, `CslibFrontier.Code.strictMono_systematicCodeLen`:
  length regularity and strict monotonicity.
* `CslibFrontier.Code.relHammingDist_systematicCode_ge`: relative distance `≥ 1 / 8`.
* `CslibFrontier.Code.isPolyTime_systematicCode`, `CslibFrontier.Code.isPolyTime_systematicDecode`:
  polynomial-time computability.
* `CslibFrontier.Code.mem_P_image_systematicCode`, `CslibFrontier.Code.mem_UP_image_systematicCode`:
  closure of `P` and `UP` under `systematicCode`.
-/

public section

namespace CslibFrontier.Code

/-- Number of positions where two bitstrings differ. -/
def hammingCount (w w' : List Bool) : ℕ :=
  (w.zipWith (· != ·) w').count true

/-- `hammingCount` distributes over appending equal-length prefixes. -/
theorem hammingCount_append {u₁ u₂ v₁ v₂ : List Bool} (hu : u₁.length = u₂.length) :
    hammingCount (u₁ ++ v₁) (u₂ ++ v₂) = hammingCount u₁ u₂ + hammingCount v₁ v₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simp [hammingCount]
    | cons _ _ => simp at hu
  | cons a l ih =>
    cases u₂ with
    | nil => simp at hu
    | cons b l' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu
      simp only [hammingCount, List.cons_append, List.zipWith_cons_cons, List.count_cons]
      have h := ih hu
      simp only [hammingCount] at h
      omega

/-- `hammingCount` as the cardinality of disagreeing indices in `Fin w.length`. -/
theorem hammingCount_eq_card_filter {w w' : List Bool} (h : w.length = w'.length) :
    hammingCount w w' =
      (Finset.univ.filter fun i : Fin w.length => w[i.val] ≠ w'[i.val]'(by omega)).card := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => simp [hammingCount]
    | cons _ _ => simp at h
  | cons a l ih =>
    cases w' with
    | nil => simp at h
    | cons b l' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [hammingCount, List.zipWith_cons_cons, List.count_cons]
      change hammingCount l l' + (if ((a != b) == true) = true then 1 else 0) = _
      rw [ih h]
      have hsplit :
          (Finset.univ.filter fun i : Fin (a :: l).length =>
              (a :: l)[i.val] ≠ (b :: l')[i.val]'(by omega)).card =
            (if a ≠ b then 1 else 0) +
              (Finset.univ.filter fun i : Fin l.length =>
                l[i.val] ≠ l'[i.val]'(by omega)).card := by
        classical
        simp only [Finset.card_filter]
        exact Fin.sum_univ_succ _
      rw [hsplit]
      cases a <;> cases b <;> simp <;> omega

/-- Relative Hamming distance between two bitstrings (`1` when lengths differ, `0` when both are
empty). -/
noncomputable def relHammingDist (w w' : List Bool) : ℝ :=
  if w.length = w'.length then
    if w.length = 0 then 0 else (hammingCount w w' : ℝ) / (w.length : ℝ)
  else 1

/-- Relative Hamming distance formula on nonempty equal-length bitstrings. -/
theorem relHammingDist_of_eq_length {w w' : List Bool} (hlen : w.length = w'.length)
    (h0 : w.length ≠ 0) :
    relHammingDist w w' = (hammingCount w w' : ℝ) / (w.length : ℝ) := by
  unfold relHammingDist
  split_ifs
  rfl

open Cslib Cslib.Complexity Cslib.BitString Finset
open Turing Turing.MultiTapeTM ComputableInPolyTime

private theorem polyTime_congr {A B : Type} {encA : A ↪ List Bool} {encB : B ↪ List Bool}
    {f g : A → B} (hf : ComputableInPolyTime f encA encB) (hfg : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  rwa [show f = g from funext hfg] at hf

/-! ### Prime selection via Bertrand's postulate -/

/-- Executable trial-division primality test on unary inputs. -/
private def isPrimeBool (m : ℕ) : Bool :=
  !decide (m < 2) && ((List.range m).all fun d => decide (d < 2) || !(m % d == 0))

private theorem isPrimeBool_eq_true_iff (m : ℕ) : isPrimeBool m = true ↔ Nat.Prime m := by
  simp only [isPrimeBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    beq_eq_false_iff_ne]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun d hd2 hdm hdvd => ?_⟩
    rcases hall d hdm with hlt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hm, hdiv⟩
    refine ⟨hm, fun d hdm => ?_⟩
    by_cases hd2 : d < 2
    · exact Or.inl hd2
    · exact Or.inr fun hmod => hdiv d (by omega) hdm (Nat.dvd_of_mod_eq_zero hmod)

/-- Smallest prime `p` with `2 * n < p ≤ 4 * n` (returns `2` when `n = 0`). -/
def systematicPrime (n : ℕ) : ℕ :=
  ((List.range (4 * n + 1)).find? fun p => decide (2 * n < p) && isPrimeBool p).getD 2

/-- For `n ≥ 1`, `systematicPrime n` is prime and satisfies `2 * n < systematicPrime n ≤ 4 * n`. -/
theorem systematicPrime_spec {n : ℕ} (hn : 1 ≤ n) :
    Nat.Prime (systematicPrime n) ∧ 2 * n < systematicPrime n ∧ systematicPrime n ≤ 4 * n := by
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * n) (by omega)
  have hex : ∃ p ∈ List.range (4 * n + 1), (decide (2 * n < p) && isPrimeBool p) = true :=
    ⟨q, List.mem_range.mpr (by omega), by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimeBool_eq_true_iff]
      exact ⟨hq_gt, hq_prime⟩⟩
  cases hfind : (List.range (4 * n + 1)).find? (fun p => decide (2 * n < p) && isPrimeBool p) with
  | none =>
    obtain ⟨p, hp_mem, hp_ok⟩ := hex
    exact absurd (List.find?_eq_none.mp hfind p hp_mem) (by simp [hp_ok])
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hok := List.find?_some hfind
    simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      isPrimeBool_eq_true_iff] at hmem hok
    simpa only [systematicPrime, hfind, Option.getD_some] using ⟨hok.2, hok.1, by omega⟩

/-- `systematicPrime` is monotone on `ℕ`. -/
theorem monotone_systematicPrime : Monotone systematicPrime := by
  intro n₁ n₂ hle
  by_cases h1 : n₁ = 0
  · subst h1
    by_cases h2 : n₂ = 0
    · subst h2; exact le_rfl
    · have hspec := systematicPrime_spec (show 1 ≤ n₂ by omega)
      have h0 : systematicPrime 0 = 2 := by simp only [systematicPrime]; decide
      rw [h0]; exact hspec.1.two_le
  · have hspec₁ := systematicPrime_spec (show 1 ≤ n₁ by omega)
    have hspec₂ := systematicPrime_spec (show 1 ≤ n₂ by omega)
    by_contra! hlt
    have hgt1 : 2 * n₁ < systematicPrime n₂ := by omega
    have hle1 : systematicPrime n₂ ≤ 4 * n₁ := by omega
    cases hfind : (List.range (4 * n₁ + 1)).find?
        (fun p => decide (2 * n₁ < p) && isPrimeBool p) with
    | none =>
      have := List.find?_eq_none.mp hfind (systematicPrime n₂) (List.mem_range.mpr (by omega))
      simp [hgt1, (isPrimeBool_eq_true_iff _).mpr hspec₂.1] at this
    | some p =>
      have hp_eq : systematicPrime n₁ = p := by simp [systematicPrime, hfind]
      obtain ⟨_, i, hi_lt, hi_eq, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hp_val : p = i := by simpa [List.getElem_range] using hi_eq.symm
      have hfalse := hprev (systematicPrime n₂) (by omega)
      simp [List.getElem_range, hgt1, (isPrimeBool_eq_true_iff _).mpr hspec₂.1] at hfalse

/-! ### Bitwise inner product and Walsh–Hadamard blocks -/

/-- One step of the iterative binary inner product loop on `((u, v), acc)`. -/
private def bitInnerProdStep (s : (ℕ × ℕ) × Bool) : (ℕ × ℕ) × Bool :=
  ((s.1.1 / 2, s.1.2 / 2), s.2 ^^ ((s.1.1 % 2 == 1) && (s.1.2 % 2 == 1)))

/-- Binary inner product of the lowest `k` bits of `u` and `v`. -/
private def bitInnerProd (k u v : ℕ) : Bool :=
  (bitInnerProdStep^[k] ((u, v), false)).2

private theorem bitInnerProdStep_iterate_snd (k u v : ℕ) (init : Bool) :
    (bitInnerProdStep^[k] ((u, v), init)).2 = (init ^^ bitInnerProd k u v) := by
  induction k generalizing u v init with
  | zero => simp [bitInnerProd]
  | succ k ih =>
    simp only [bitInnerProd, Function.iterate_succ_apply, bitInnerProdStep]
    rw [ih (u / 2) (v / 2), ih (u / 2) (v / 2)]
    simp

private theorem bitInnerProd_succ (k u v : ℕ) :
    bitInnerProd (k + 1) u v =
      (((u % 2 == 1) && (v % 2 == 1)) ^^ bitInnerProd k (u / 2) (v / 2)) := by
  unfold bitInnerProd
  rw [Function.iterate_succ_apply, bitInnerProdStep, Bool.false_xor]
  exact bitInnerProdStep_iterate_snd k (u / 2) (v / 2) ((u % 2 == 1) && (v % 2 == 1))

private def bitsOfNat (k m : ℕ) : Fin k → Bool := fun j => m.testBit j.val

private def natOfBits : ∀ k, (Fin k → Bool) → Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, f =>
    ⟨(f 0).toNat + 2 * (natOfBits k (f ∘ Fin.succ)).val, by
      have h := (natOfBits k (f ∘ Fin.succ)).isLt
      have hb : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
      rw [pow_succ']
      omega⟩

private theorem bitsOfNat_equiv_left (k : ℕ) (m : Fin (2 ^ k)) :
    natOfBits k (bitsOfNat k m.val) = m := by
  induction k with
  | zero =>
    apply Fin.ext
    have hlt := m.isLt
    simp only [natOfBits, pow_zero] at hlt ⊢
    omega
  | succ k ih =>
    apply Fin.ext
    have hlt : m.val < 2 * 2 ^ k := by simpa [pow_succ'] using m.isLt
    have hm : m.val / 2 < 2 ^ k := by omega
    have hcomp : bitsOfNat (k + 1) m.val ∘ Fin.succ = bitsOfNat k (m.val / 2) := by
      funext j
      simp [bitsOfNat, Nat.testBit_div_two]
    simp only [natOfBits, hcomp, ih ⟨m.val / 2, hm⟩]
    have h0 : (bitsOfNat (k + 1) m.val 0).toNat = m.val % 2 := by
      simp only [bitsOfNat, Fin.val_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m.val with h | h <;> simp [h]
    rw [h0]; omega

private theorem bitsOfNat_equiv_right (k : ℕ) (f : Fin k → Bool) :
    bitsOfNat k (natOfBits k f).val = f := by
  induction k with
  | zero => funext j; exact Fin.elim0 j
  | succ k ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [bitsOfNat, Fin.val_zero, Nat.testBit_zero, natOfBits]
      cases f 0 <;> simp [Nat.add_mul_mod_self_left]
    · simp only [bitsOfNat, Fin.val_succ, natOfBits, Nat.testBit_succ]
      have hdiv : ((f 0).toNat + 2 * (natOfBits k (f ∘ Fin.succ)).val) / 2 =
          (natOfBits k (f ∘ Fin.succ)).val := by
        have hb : (f 0).toNat ≤ 1 := by cases f 0 <;> decide
        omega
      rw [hdiv]
      exact congrFun (ih (f ∘ Fin.succ)) i

private def bitsEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) where
  toFun m := bitsOfNat k m.val
  invFun := natOfBits k
  left_inv := bitsOfNat_equiv_left k
  right_inv := bitsOfNat_equiv_right k

private theorem bitInnerProd_eq_hadamardCode (k u v : ℕ) :
    bitInnerProd k u v = hadamardCode (bitsOfNat k v) (bitsOfNat k u) := by
  induction k generalizing u v with
  | zero =>
    simp [bitInnerProd, hadamardCode, dotProduct, Bool.zero_eq_false]
  | succ k ih =>
    rw [bitInnerProd_succ, ih (u / 2) (v / 2), hadamardCode_apply, hadamardCode_apply,
      dotProduct, dotProduct, Fin.sum_univ_succ]
    change (((u % 2 == 1) && (v % 2 == 1)) ^^ _) =
      ((bitsOfNat (k + 1) v 0 && bitsOfNat (k + 1) u 0) ^^ _)
    congr 1
    · simp only [bitsOfNat, Fin.val_zero, Nat.testBit_zero]
      rw [Bool.and_comm]; rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [bitsOfNat, Nat.testBit_div_two]

/-- Length-`2 ^ k` binary Walsh–Hadamard codeword of `v < 2 ^ k`. -/
private def hadamardBlock (k v : ℕ) : List Bool :=
  (List.range (2 ^ k)).map fun u => bitInnerProd k u v

private theorem length_hadamardBlock (k v : ℕ) : (hadamardBlock k v).length = 2 ^ k := by
  simp [hadamardBlock]

private theorem two_mul_hammingCount_hadamardBlock {k v₁ v₂ : ℕ}
    (hv₁ : v₁ < 2 ^ k) (hv₂ : v₂ < 2 ^ k) (hne : v₁ ≠ v₂) :
    2 * hammingCount (hadamardBlock k v₁) (hadamardBlock k v₂) = 2 ^ k := by
  have hbits_ne : bitsOfNat k v₁ ≠ bitsOfNat k v₂ := fun heq => by
    have hinj := (bitsEquiv k).injective (a₁ := ⟨v₁, hv₁⟩) (a₂ := ⟨v₂, hv₂⟩) heq
    exact hne (congrArg Fin.val hinj)
  have hhd := two_mul_hammingDist_hadamardCode hbits_ne
  rw [Fintype.card_fin] at hhd
  have hcard : hammingCount (hadamardBlock k v₁) (hadamardBlock k v₂) =
      hammingDist (hadamardCode (bitsOfNat k v₁)) (hadamardCode (bitsOfNat k v₂)) := by
    rw [hammingCount_eq_card_filter (by simp [length_hadamardBlock])]
    unfold hammingDist
    refine Finset.card_bij
      (fun i _ => bitsEquiv k ⟨i.val, by simpa [length_hadamardBlock] using i.isLt⟩) ?_ ?_ ?_
    · intro i hi
      have hne_i := (Finset.mem_filter.mp hi).2
      simp only [hadamardBlock, List.getElem_map, List.getElem_range,
        bitInnerProd_eq_hadamardCode] at hne_i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩
    · intro i₁ _ i₂ _ h
      have hfin : (⟨i₁.val, by simpa [length_hadamardBlock] using i₁.isLt⟩ : Fin (2 ^ k)) =
          ⟨i₂.val, by simpa [length_hadamardBlock] using i₂.isLt⟩ := (bitsEquiv k).injective h
      exact Fin.ext (congrArg (fun x : Fin (2 ^ k) => x.val) hfin)
    · intro f hf
      let m := (bitsEquiv k).symm f
      refine ⟨⟨m.val, by simp [length_hadamardBlock, m.isLt]⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hne_f := (Finset.mem_filter.mp hf).2
        have hbf : bitsOfNat k m.val = f := (bitsEquiv k).apply_symm_apply f
        simpa only [hadamardBlock, List.getElem_map, List.getElem_range,
          bitInnerProd_eq_hadamardCode, hbf] using hne_f
      · exact (bitsEquiv k).apply_symm_apply f
  rw [hcard, hhd]

/-! ### Polynomial evaluation over `ZMod p` via Horner iteration -/

/-- Pure list-recursive Horner evaluation of a bit-coefficient polynomial modulo `p`. -/
private def evalPolyList (p a : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: xs => (b.toNat + a * evalPolyList p a xs) % p

/-- One Horner iteration step on `(((p, a), x), (i, acc))`. -/
private def evalPolyStep (s : ((ℕ × ℕ) × List Bool) × (ℕ × ℕ)) :
    ((ℕ × ℕ) × List Bool) × (ℕ × ℕ) :=
  let p := s.1.1.1
  let a := s.1.1.2
  let x := s.1.2
  let i := s.2.1
  let acc := s.2.2
  let b := x.getD (x.length - 1 - i) false
  (s.1, (i + 1, if p == 0 then 0 else (b.toNat + a * acc) % p))

/-- Executable Horner evaluation of `∑ x_j a^j mod p`. -/
private def evalBitPolyMod (p : ℕ) (x : List Bool) (a : ℕ) : ℕ :=
  (evalPolyStep^[x.length] (((p, a), x), (0, 0))).2.2

private theorem evalPolyStep_iterate_spec (p a : ℕ) (hp : 1 ≤ p) (x : List Bool) (j : ℕ)
    (hj : j ≤ x.length) :
    evalPolyStep^[j] (((p, a), x), (0, 0)) =
      (((p, a), x), (j, evalPolyList p a (x.drop (x.length - j)))) := by
  induction j with
  | zero => simp [evalPolyList]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    have hp0 : (p == 0) = false := beq_false_of_ne (by omega)
    have hidx : x.length - 1 - j < x.length := by omega
    have hdrop : x.drop (x.length - (j + 1)) = x[x.length - 1 - j] :: x.drop (x.length - j) := by
      have h1 : x.length - (j + 1) = x.length - 1 - j := by omega
      have h2 : x.length - 1 - j + 1 = x.length - j := by omega
      rw [h1, List.drop_eq_getElem_cons hidx, h2]
    have hgetD : x.getD (x.length - 1 - j) false = x[x.length - 1 - j] := by
      simp [List.getD_eq_getElem?_getD, hidx]
    simp only [evalPolyStep, hp0, Bool.false_eq_true, ↓reduceIte, hdrop, evalPolyList, hgetD]

private theorem evalBitPolyMod_eq_evalPolyList {p : ℕ} (hp : 1 ≤ p) (x : List Bool) (a : ℕ) :
    evalBitPolyMod p x a = evalPolyList p a x := by
  unfold evalBitPolyMod
  rw [evalPolyStep_iterate_spec p a hp x x.length le_rfl]
  simp

private theorem evalPolyList_lt {p : ℕ} (hp : 1 ≤ p) (a : ℕ) (x : List Bool) :
    evalPolyList p a x < p := by
  cases x with
  | nil => simp [evalPolyList]; omega
  | cons b xs => exact Nat.mod_lt _ (by omega)

/-- The polynomial `∑ x_i X^i ∈ (ZMod p)[X]`. -/
private noncomputable def bitPoly (p : ℕ) : List Bool → Polynomial (ZMod p)
  | [] => 0
  | b :: xs => Polynomial.C (b.toNat : ZMod p) + Polynomial.X * bitPoly p xs

private theorem cast_evalPolyList_eq_eval (p : ℕ) (x : List Bool) (a : ℕ) :
    ((evalPolyList p a x : ℕ) : ZMod p) = (bitPoly p x).eval (a : ZMod p) := by
  induction x with
  | nil => simp [evalPolyList, bitPoly]
  | cons b xs ih =>
    simp only [evalPolyList, bitPoly, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ih]

private theorem coeff_bitPoly (p : ℕ) (x : List Bool) (i : ℕ) :
    (bitPoly p x).coeff i = if h : i < x.length then ((x[i]).toNat : ZMod p) else 0 := by
  induction x generalizing i with
  | nil => simp [bitPoly]
  | cons b xs ih =>
    cases i with
    | zero => simp [bitPoly]
    | succ i => simp [bitPoly, ih i]

private theorem natDegree_bitPoly_sub_lt {p : ℕ} {x y : List Bool}
    (hlen : x.length = y.length) (hn : 1 ≤ x.length) :
    (bitPoly p x - bitPoly p y).natDegree < x.length := by
  by_cases h0 : bitPoly p x - bitPoly p y = 0
  · rw [h0, Polynomial.natDegree_zero]; omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [Polynomial.coeff_sub, coeff_bitPoly, coeff_bitPoly]
    have h1 : ¬ m < x.length := by omega
    have h2 : ¬ m < y.length := by omega
    simp [h1, h2]

private theorem bitPoly_ne_of_ne {p : ℕ} (hp : Nat.Prime p) {x y : List Bool}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    bitPoly p x ≠ bitPoly p y := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro heq
  apply hne
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff i) heq
  rw [coeff_bitPoly, coeff_bitPoly, dite_eq_left hi₁, dite_eq_left hi₂] at hc
  cases hx : x[i] <;> cases hy : y[i]
  · rfl
  · simp [hx, hy] at hc
  · simp [hx, hy] at hc
  · rfl

private theorem two_mul_card_disagree_eval {p : ℕ} (hp : Nat.Prime p) {x y : List Bool}
    (hlen : x.length = y.length) (hne : x ≠ y) (h2n : 2 * x.length < p) :
    p ≤ 2 * #{a : Fin p | evalBitPolyMod p x a.val ≠ evalBitPolyMod p y a.val} := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hn : 1 ≤ x.length := by
    by_contra h0
    have hx0 : x.length = 0 := by omega
    exact hne ((List.eq_nil_of_length_eq_zero hx0).trans
      (List.eq_nil_of_length_eq_zero (hlen.symm.trans hx0)).symm)
  set f : Polynomial (ZMod p) := bitPoly p x - bitPoly p y
  have hf_ne : f ≠ 0 := sub_ne_zero.mpr (bitPoly_ne_of_ne hp hlen hne)
  have hdeg : f.natDegree < x.length := natDegree_bitPoly_sub_lt hlen hn
  let EqSet : Finset (ZMod p) := Finset.univ.filter fun z : ZMod p => f.eval z = 0
  have hroots : EqSet.card ≤ f.natDegree := by
    calc EqSet.card ≤ f.roots.toFinset.card := Finset.card_le_card fun z hz => by
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
            exact (Finset.mem_filter.mp hz).2
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  have hcomp : #{a : Fin p | evalBitPolyMod p x a.val = evalBitPolyMod p y a.val} ≤ EqSet.card := by
    refine Finset.card_le_card_of_injOn (fun a : Fin p => (a.val : ZMod p)) ?_ ?_
    · intro a ha
      have heq := (Finset.mem_filter.mp ha).2
      rw [evalBitPolyMod_eq_evalPolyList hp.one_le, evalBitPolyMod_eq_evalPolyList hp.one_le] at heq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [f, Polynomial.eval_sub, ← cast_evalPolyList_eq_eval, heq, sub_self]
    · intro a₁ _ a₂ _ heq
      apply Fin.ext
      have h1 := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt a₁.isLt, ZMod.val_natCast_of_lt a₂.isLt] at h1
  have hsum : #{a : Fin p | evalBitPolyMod p x a.val = evalBitPolyMod p y a.val} +
      #{a : Fin p | evalBitPolyMod p x a.val ≠ evalBitPolyMod p y a.val} = p := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1),
      ← Finset.filter_or]
    have huniv : (Finset.univ.filter fun a : Fin p =>
        evalBitPolyMod p x a.val = evalBitPolyMod p y a.val ∨
        evalBitPolyMod p x a.val ≠ evalBitPolyMod p y a.val) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => em _
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  omega

/-! ### The systematic binary code and its decoder -/

/-- Output length of `systematicCode` on length-`n` inputs. -/
def systematicCodeLen (n : ℕ) : ℕ :=
  if n = 0 then 1 else n + systematicPrime n * 2 ^ Nat.clog 2 (systematicPrime n)

/-- Length-regular systematic binary code of relative Hamming distance at least `1 / 8`. -/
def systematicCode (x : List Bool) : List Bool :=
  if x.length = 0 then [true]
  else
    let p := systematicPrime x.length
    let k := Nat.clog 2 p
    x ++ (List.range p).flatMap (fun a => hadamardBlock k (evalBitPolyMod p x a))

/-- Exact decoder inverting `systematicCode`. -/
def systematicDecode (y : List Bool) : Option (List Bool) :=
  match (List.range (y.length + 1)).find? fun k => systematicCodeLen k == y.length with
  | none => none
  | some k =>
    let x := y.take k
    if systematicCode x == y then some x else none

/-- `systematicCodeLen n` is always at least `1`. -/
theorem one_le_systematicCodeLen (n : ℕ) : 1 ≤ systematicCodeLen n := by
  unfold systematicCodeLen
  split_ifs with h
  · exact le_rfl
  · omega

/-- `systematicCodeLen` is strictly increasing. -/
theorem strictMono_systematicCodeLen : StrictMono systematicCodeLen := by
  intro n₁ n₂ hlt
  unfold systematicCodeLen
  by_cases h1 : n₁ = 0
  · subst h1
    have h2 : n₂ ≠ 0 := by omega
    simp only [↓reduceIte, h2]
    have hspec := systematicPrime_spec (show 1 ≤ n₂ by omega)
    have hpow : 1 ≤ 2 ^ Nat.clog 2 (systematicPrime n₂) := Nat.one_le_two_pow
    have hprod : 2 ≤ systematicPrime n₂ * 2 ^ Nat.clog 2 (systematicPrime n₂) := by
      calc 2 ≤ systematicPrime n₂ * 1 := by have := hspec.1.two_le; omega
        _ ≤ _ := Nat.mul_le_mul_left _ hpow
    omega
  · have h2 : n₂ ≠ 0 := by omega
    simp only [h1, h2, ↓reduceIte]
    have hp : systematicPrime n₁ ≤ systematicPrime n₂ := monotone_systematicPrime hlt.le
    have hk : Nat.clog 2 (systematicPrime n₁) ≤ Nat.clog 2 (systematicPrime n₂) :=
      Nat.clog_mono_right 2 hp
    have hprod : systematicPrime n₁ * 2 ^ Nat.clog 2 (systematicPrime n₁) ≤
        systematicPrime n₂ * 2 ^ Nat.clog 2 (systematicPrime n₂) :=
      Nat.mul_le_mul hp (Nat.pow_le_pow_right (by omega) hk)
    omega

/-- Length regularity: `(systematicCode x).length` depends only on `x.length`. -/
theorem length_systematicCode (x : List Bool) :
    (systematicCode x).length = systematicCodeLen x.length := by
  unfold systematicCode systematicCodeLen
  split_ifs with h
  · rfl
  · simp [List.length_append, List.length_flatMap, length_hadamardBlock]

/-- Systematic prefix property: `x` is a prefix of `systematicCode x`. -/
theorem take_systematicCode (x : List Bool) : (systematicCode x).take x.length = x := by
  unfold systematicCode
  split_ifs with h
  · rw [h]; exact (List.eq_nil_of_length_eq_zero h).symm
  · simp

/-- `systematicCode` is injective. -/
theorem systematicCode_injective : Function.Injective systematicCode := by
  intro x y hxy
  have hlen_eq : systematicCodeLen x.length = systematicCodeLen y.length := by
    rw [← length_systematicCode x, ← length_systematicCode y, hxy]
  have hxlen : x.length = y.length := strictMono_systematicCodeLen.injective hlen_eq
  rw [← take_systematicCode x, ← take_systematicCode y, hxy, hxlen]

/-- `systematicDecode` is a left inverse of `systematicCode`. -/
theorem systematicDecode_systematicCode (x : List Bool) :
    systematicDecode (systematicCode x) = some x := by
  have hlen := length_systematicCode x
  have hle : x.length ≤ (systematicCode x).length := by
    rw [hlen]; unfold systematicCodeLen
    by_cases hx0 : x.length = 0 <;> simp [hx0]
  have hmem : x.length ∈ List.range ((systematicCode x).length + 1) :=
    List.mem_range.mpr (by omega)
  unfold systematicDecode
  cases hfind : (List.range ((systematicCode x).length + 1)).find?
      (fun k => systematicCodeLen k == (systematicCode x).length) with
  | none =>
    exact absurd (List.find?_eq_none.mp hfind x.length hmem) (by simp [hlen])
  | some k =>
    have hk_eq : systematicCodeLen k = systematicCodeLen x.length := by
      have hok := List.find?_some hfind
      simp only [beq_iff_eq, hlen] at hok
      exact hok
    have hk : k = x.length := strictMono_systematicCodeLen.injective hk_eq
    subst hk
    simp [take_systematicCode]

/-- `systematicDecode y = some x ↔ y = systematicCode x`. -/
theorem systematicDecode_eq_some_iff (y x : List Bool) :
    systematicDecode y = some x ↔ y = systematicCode x := by
  constructor
  · intro h
    unfold systematicDecode at h
    cases hfind : (List.range (y.length + 1)).find?
        (fun k => systematicCodeLen k == y.length) with
    | none => simp [hfind] at h
    | some k =>
      simp only [hfind] at h
      split_ifs at h with heq
      simp only [Option.some.injEq] at h
      subst h
      exact (beq_iff_eq.mp heq).symm
  · rintro rfl
    exact systematicDecode_systematicCode x

private theorem hammingCount_flatMap {α : Type*} (l : List α) (f g : α → List Bool)
    (hlen : ∀ a ∈ l, (f a).length = (g a).length) :
    hammingCount (l.flatMap f) (l.flatMap g) = (l.map fun a => hammingCount (f a) (g a)).sum := by
  induction l with
  | nil => simp [hammingCount]
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    rw [hammingCount_append (hlen a (List.mem_cons_self ..)),
      ih fun b hb => hlen b (List.mem_cons_of_mem a hb)]

private theorem list_sum_map_range_eq_fin_sum (p : ℕ) (f : ℕ → ℕ) :
    ((List.range p).map f).sum = ∑ a : Fin p, f a.val := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-- **Constant relative distance `≥ 1 / 8`**: distinct equal-length strings have `systematicCode`
codewords at relative Hamming distance at least `1 / 8`. -/
theorem relHammingDist_systematicCode_ge {x y : List Bool}
    (hlen : x.length = y.length) (hne : x ≠ y) :
    (1 / 8 : ℝ) ≤ relHammingDist (systematicCode x) (systematicCode y) := by
  have hn : 1 ≤ x.length := by
    by_contra h0
    have hx0 : x.length = 0 := by omega
    exact hne ((List.eq_nil_of_length_eq_zero hx0).trans
      (List.eq_nil_of_length_eq_zero (hlen.symm.trans hx0)).symm)
  set n := x.length with hn_def
  set p := systematicPrime n
  set k := Nat.clog 2 p
  have hspec := systematicPrime_spec hn
  have hpow_ge : p ≤ 2 ^ k := Nat.le_pow_clog (by decide) p
  have hn0 : n ≠ 0 := by omega
  have hclen_x : (systematicCode x).length = n + p * 2 ^ k := by
    rw [length_systematicCode, ← hn_def]; unfold systematicCodeLen; simp [hn0, p, k]
  have hclen_y : (systematicCode y).length = n + p * 2 ^ k := by
    rw [length_systematicCode, ← hlen]; unfold systematicCodeLen; simp [hn0, p, k]
  have hhc_ge : p * 2 ^ k ≤ 4 * hammingCount (systematicCode x) (systematicCode y) := by
    have hsuf_x : systematicCode x =
        x ++ (List.range p).flatMap (fun a => hadamardBlock k (evalBitPolyMod p x a)) := by
      unfold systematicCode; rw [← hn_def]; simp [hn0, p, k]
    have hsuf_y : systematicCode y =
        y ++ (List.range p).flatMap (fun a => hadamardBlock k (evalBitPolyMod p y a)) := by
      unfold systematicCode; rw [← hlen]; simp [hn0, p, k]
    rw [hsuf_x, hsuf_y, hammingCount_append hlen,
      hammingCount_flatMap (List.range p) _ _ (fun _ _ => by simp [length_hadamardBlock]),
      list_sum_map_range_eq_fin_sum]
    have hsum_lb :
        #{a : Fin p | evalBitPolyMod p x a.val ≠ evalBitPolyMod p y a.val} * 2 ^ k ≤
          2 * ∑ a : Fin p, hammingCount (hadamardBlock k (evalBitPolyMod p x a.val))
            (hadamardBlock k (evalBitPolyMod p y a.val)) := by
      rw [Finset.mul_sum]
      calc #{a : Fin p | evalBitPolyMod p x a.val ≠ evalBitPolyMod p y a.val} * 2 ^ k
          = ∑ _a ∈ Finset.univ.filter (fun a : Fin p =>
              evalBitPolyMod p x a.val ≠ evalBitPolyMod p y a.val), 2 ^ k := by simp
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin p =>
              evalBitPolyMod p x a.val ≠ evalBitPolyMod p y a.val),
              2 * hammingCount (hadamardBlock k (evalBitPolyMod p x a.val))
                (hadamardBlock k (evalBitPolyMod p y a.val)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hne_a := (Finset.mem_filter.mp ha).2
            have hvx : evalBitPolyMod p x a.val < 2 ^ k := by
              rw [evalBitPolyMod_eq_evalPolyList hspec.1.one_le]
              exact (evalPolyList_lt hspec.1.one_le a.val x).trans_le hpow_ge
            have hvy : evalBitPolyMod p y a.val < 2 ^ k := by
              rw [evalBitPolyMod_eq_evalPolyList hspec.1.one_le]
              exact (evalPolyList_lt hspec.1.one_le a.val y).trans_le hpow_ge
            rw [two_mul_hammingCount_hadamardBlock hvx hvy hne_a]
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hdis := two_mul_card_disagree_eval hspec.1 hlen hne hspec.2.1
    have hmul := Nat.mul_le_mul_right (2 ^ k) hdis
    nlinarith
  have hlen_le : (systematicCode x).length ≤ 2 * (p * 2 ^ k) := by
    have h1 : n ≤ p * 2 ^ k := calc n ≤ p := by omega
      _ = p * 1 := (Nat.mul_one p).symm
      _ ≤ p * 2 ^ k := Nat.mul_le_mul_left p Nat.one_le_two_pow
    omega
  rw [relHammingDist_of_eq_length (hclen_x.trans hclen_y.symm) (by omega)]
  have hpos : (0 : ℝ) < (systematicCode x).length := by
    exact_mod_cast (show 0 < (systematicCode x).length by omega)
  rw [div_le_div_iff₀ (by norm_num) hpos, one_mul]
  exact_mod_cast (show (systematicCode x).length ≤
      hammingCount (systematicCode x) (systematicCode y) * 8 by omega)

/-! ### Polynomial-time computability -/

private theorem isPolyTime_boolAnd :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2) (encPair encBool encBool) encBool :=
  .of_finite _

private theorem isPolyTime_boolOr :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 || p.2) (encPair encBool encBool) encBool :=
  .of_finite _

private theorem isPolyTime_boolXor :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 ^^ p.2) (encPair encBool encBool) encBool :=
  .of_finite _

private theorem isPolyTime_listBoolToBits :
    ComputableInPolyTime (id : List Bool → List Bool) (encList encBool) encBits := by
  have hsing : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := .of_finite _
  have hstep : ComputableInPolyTime (fun p : List Bool × Bool => p.1 ++ [p.2])
      (encPair encBits encBool) encBits :=
    bitsAppend (fst encBits encBool) (hsing.comp (snd encBits encBool))
  have hfold := foldl_of_bounded_growth (encIn := encList encBool) (encA := encBool)
    (encB := encBits) (encL := encList encBool) (step := fun acc b => acc ++ [b])
    (ComputableInPolyTime.id' (encIn := encList encBool)) (const []) hstep (growth := 1)
    fun s b => by simp [encBits_apply]
  exact polyTime_congr hfold fun l => by
    suffices ∀ init : List Bool, l.foldl (fun acc b => acc ++ [b]) init = init ++ l by
      simpa using this []
    induction l with
    | nil => intro init; simp
    | cons b tl ih => intro init; simp [ih]

private theorem isPolyTime_isPrimeBool :
    ComputableInPolyTime isPrimeBool encUnary encBool := by
  have hlt2 : ComputableInPolyTime (fun m : ℕ => !decide (m < 2)) encUnary encBool :=
    bool_not.comp (unary_lt' (ComputableInPolyTime.id' (encIn := encUnary)) (const 2))
  have htest : ComputableInPolyTime
      (fun q : ℕ × ℕ => decide (q.2 < 2) || !(q.1 % q.2 == 0))
      (encPair encUnary encUnary) encBool := by
    have h1 := unary_lt' (snd encUnary encUnary) (const 2)
    have h2 := bool_not.comp (unary_beq unary_mod (const 0))
    exact isPolyTime_boolOr.comp (h1.prod h2)
  have hall := allWith htest (ComputableInPolyTime.id' (encIn := encUnary))
    ComputableInPolyTime.range
  exact polyTime_congr (isPolyTime_boolAnd.comp (hlt2.prod hall)) fun _ => rfl

/-- `systematicPrime` is computable in polynomial time on unary input. -/
theorem isPolyTime_systematicPrime :
    ComputableInPolyTime systematicPrime encUnary encUnary := by
  have hlist : ComputableInPolyTime (fun n : ℕ => List.range (4 * n + 1))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (unary_add' (unary_mul' (const 4) (ComputableInPolyTime.id' (encIn := encUnary))) (const 1))
  have htest : ComputableInPolyTime
      (fun q : ℕ × ℕ => decide (2 * q.1 < q.2) && isPrimeBool q.2)
      (encPair encUnary encUnary) encBool := by
    have h1 := unary_lt' (unary_mul' (const 2) (fst encUnary encUnary)) (snd encUnary encUnary)
    have h2 := isPolyTime_isPrimeBool.comp (snd encUnary encUnary)
    exact isPolyTime_boolAnd.comp (h1.prod h2)
  have hfind := findWith htest (ComputableInPolyTime.id' (encIn := encUnary)) hlist
  exact polyTime_congr ((optionGetD encUnary).comp (hfind.prod (const 2))) fun _ => rfl

/-- `systematicCodeLen` is computable in polynomial time on unary input. -/
theorem isPolyTime_systematicCodeLen :
    ComputableInPolyTime systematicCodeLen encUnary encUnary := by
  have hcond := unary_beq (ComputableInPolyTime.id' (encIn := encUnary)) (const 0)
  have h2k := unary_pow_clog_const isPolyTime_systematicPrime 2 2
  have hmain := unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
    (unary_mul' isPolyTime_systematicPrime h2k)
  exact polyTime_congr (ite' hcond (const 1) hmain) fun n => by
    unfold systematicCodeLen
    by_cases hn : n = 0 <;> simp [hn]

private theorem isPolyTime_bitInnerProd :
    ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => bitInnerProd q.1 q.2.1 q.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encBool := by
  let encIn := encPair encUnary (encPair encUnary encUnary)
  let encS := encPair (encPair encUnary encUnary) encBool
  have hstep : ComputableInPolyTime bitInnerProdStep encS encS := by
    have h1 := fst (encPair encUnary encUnary) encBool
    have h2 := snd (encPair encUnary encUnary) encBool
    have hu := (fst encUnary encUnary).comp h1
    have hv := (snd encUnary encUnary).comp h1
    have hbit := isPolyTime_boolAnd.comp
      ((unary_beq (unary_mod.comp (hu.prod (const 2))) (const 1)).prod
       (unary_beq (unary_mod.comp (hv.prod (const 2))) (const 1)))
    have hnext := ((unary_div' hu (const 2)).prod (unary_div' hv (const 2))).prod
      (isPolyTime_boolXor.comp (h2.prod hbit))
    exact polyTime_congr hnext fun _ => rfl
  have hbound : PolyBounded (fun q : ℕ × (ℕ × ℕ) => (encIn q).length)
      (fun q => 4 * (q.2.1 + q.2.2) + 10) := by
    apply ComputableInPolyTime.polyBounded (input := encIn)
    have h2 := snd encUnary (encPair encUnary encUnary)
    exact unary_add' (unary_mul' (const 4)
      (unary_add' ((fst encUnary encUnary).comp h2) ((snd encUnary encUnary).comp h2))) (const 10)
  have hiter := ComputableInPolyTime.iterate (fst encUnary (encPair encUnary encUnary))
    ((snd encUnary (encPair encUnary encUnary)).prod (const false)) hstep hbound fun q i _ => by
      have hle : ∀ j, (bitInnerProdStep^[j] (q.2, false)).1.1 ≤ q.2.1 ∧
          (bitInnerProdStep^[j] (q.2, false)).1.2 ≤ q.2.2 := by
        intro j
        induction j with
        | zero => exact ⟨le_rfl, le_rfl⟩
        | succ j ih =>
          rw [Function.iterate_succ_apply']
          exact ⟨(Nat.div_le_self _ 2).trans ih.1, (Nat.div_le_self _ 2).trans ih.2⟩
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton]
      have := hle i
      omega
  exact polyTime_congr ((snd (encPair encUnary encUnary) encBool).comp hiter) fun _ => rfl

private theorem isPolyTime_evalBitPolyMod :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List Bool => evalBitPolyMod q.1.1 q.2 q.1.2)
      (encPair (encPair encUnary encUnary) encBits) encUnary := by
  let encP := encPair (encPair encUnary encUnary) encBits
  let encS := encPair encP (encPair encUnary encUnary)
  have hstep : ComputableInPolyTime evalPolyStep encS encS := by
    have h1 := fst encP (encPair encUnary encUnary)
    have h2 := snd encP (encPair encUnary encUnary)
    have hp := (fst encUnary encUnary).comp ((fst (encPair encUnary encUnary) encBits).comp h1)
    have ha := (snd encUnary encUnary).comp ((fst (encPair encUnary encUnary) encBits).comp h1)
    have hx := (snd (encPair encUnary encUnary) encBits).comp h1
    have hi := (fst encUnary encUnary).comp h2
    have hacc := (snd encUnary encUnary).comp h2
    have hxlen := (encoding_length encBits).comp hx
    have hidx := unary_sub' (unary_sub' hxlen (const 1)) hi
    have hbit := bitsGetDWithInput hx hidx false
    have hmod := unary_mod.comp
      ((unary_add' (bool_toUnary.comp hbit) (unary_mul' ha hacc)).prod hp)
    have hacc' := ite' (unary_beq hp (const 0)) (const 0) hmod
    have hres := h1.prod ((unary_add' hi (const 1)).prod hacc')
    exact polyTime_congr hres fun _ => rfl
  have hbound : PolyBounded (fun q : (ℕ × ℕ) × List Bool => (encP q).length)
      (fun q => 2 * (encP q).length + 2 * q.2.length + 2 * q.1.1 + 10) := by
    apply ComputableInPolyTime.polyBounded (input := encP)
    have hlenP := encoding_length encP
    have hxlen := (encoding_length encBits).comp (snd (encPair encUnary encUnary) encBits)
    have hp := (fst encUnary encUnary).comp (fst (encPair encUnary encUnary) encBits)
    exact unary_add' (unary_add' (unary_add' (unary_mul' (const 2) hlenP)
      (unary_mul' (const 2) hxlen)) (unary_mul' (const 2) hp)) (const 10)
  have hiter := ComputableInPolyTime.iterate
    ((encoding_length encBits).comp (snd (encPair encUnary encUnary) encBits))
    ((ComputableInPolyTime.id' (encIn := encP)).prod ((const 0).prod (const 0))) hstep hbound
    fun q j hj => by
      have hst : ∀ m, (evalPolyStep^[m] (q, (0, 0))).1 = q ∧
          (evalPolyStep^[m] (q, (0, 0))).2.1 = m ∧
          (evalPolyStep^[m] (q, (0, 0))).2.2 ≤ q.1.1 := by
        intro m
        induction m with
        | zero => exact ⟨rfl, rfl, Nat.zero_le _⟩
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          refine ⟨ih.1, by simp [evalPolyStep, ih.2.1], ?_⟩
          simp only [evalPolyStep, ih.1]
          split_ifs with hp0
          · exact Nat.zero_le _
          · have hne : q.1.1 ≠ 0 := fun h0 => hp0 (by simp [h0])
            exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)).le
      have hmj := hst j
      have hj' : j ≤ q.2.length := by simpa [encBits_apply] using hj
      simp only [length_encPair, encUnary_apply, List.length_replicate, hmj.1, hmj.2.1]
      omega
  exact polyTime_congr
    ((snd encUnary encUnary).comp ((snd encP (encPair encUnary encUnary)).comp hiter)) fun _ => rfl

private theorem isPolyTime_hadamardBlock :
    ComputableInPolyTime
      (fun q : List Bool × ℕ =>
        hadamardBlock (Nat.clog 2 (systematicPrime q.1.length))
          (evalBitPolyMod (systematicPrime q.1.length) q.1 q.2))
      (encPair encBits encUnary) (encList encBool) := by
  let encXA := encPair encBits encUnary
  have hx := fst encBits encUnary
  have ha := snd encBits encUnary
  have hp := isPolyTime_systematicPrime.comp ((encoding_length encBits).comp hx)
  have hk := (unary_clog_const 2).comp hp
  have h2k := unary_pow_clog_const hp 2 2
  have heval := isPolyTime_evalBitPolyMod.comp ((hp.prod ha).prod hx)
  have hbit : ComputableInPolyTime
      (fun p : (List Bool × ℕ) × ℕ =>
        bitInnerProd (Nat.clog 2 (systematicPrime p.1.1.length)) p.2
          (evalBitPolyMod (systematicPrime p.1.1.length) p.1.1 p.1.2))
      (encPair encXA encUnary) encBool :=
    polyTime_congr
      (isPolyTime_bitInnerProd.comp
        ((hk.comp (fst encXA encUnary)).prod
          ((snd encXA encUnary).prod (heval.comp (fst encXA encUnary)))))
      fun _ => rfl
  exact polyTime_congr (mapWithInput (ComputableInPolyTime.range.comp h2k) hbit) fun _ => rfl

private theorem isPolyTime_systematicSuffix :
    ComputableInPolyTime
      (fun x : List Bool =>
        (List.range (systematicPrime x.length)).flatMap fun a =>
          hadamardBlock (Nat.clog 2 (systematicPrime x.length))
            (evalBitPolyMod (systematicPrime x.length) x a))
      encBits (encList encBool) := by
  have hp := isPolyTime_systematicPrime.comp (encoding_length encBits)
  exact polyTime_congr
    (flatMapWithInput (ComputableInPolyTime.range.comp hp) isPolyTime_hadamardBlock)
    fun _ => rfl

/-- `systematicCode` is computable in polynomial time. -/
theorem isPolyTime_systematicCode :
    ComputableInPolyTime systematicCode encBits encBits := by
  have hx := ComputableInPolyTime.id' (encIn := encBits)
  have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary :=
    encoding_length encBits
  have hmain := bitsAppend hx (isPolyTime_listBoolToBits.comp isPolyTime_systematicSuffix)
  exact polyTime_congr (ite' (unary_beq hlen (const 0)) (const [true]) hmain) fun x => by
    unfold systematicCode
    by_cases hx0 : x.length = 0
    · simp [hx0]
    · simp [hx0]

/-- `systematicDecode` is computable in polynomial time. -/
theorem isPolyTime_systematicDecode :
    ComputableInPolyTime systematicDecode encBits (encOption encBits) := by
  have hy := ComputableInPolyTime.id' (encIn := encBits)
  have hlen : ComputableInPolyTime (fun y : List Bool => y.length) encBits encUnary :=
    encoding_length encBits
  have hrange := ComputableInPolyTime.range.comp (unary_add' hlen (const 1))
  have htest : ComputableInPolyTime
      (fun q : List Bool × ℕ => systematicCodeLen q.2 == q.1.length)
      (encPair encBits encUnary) encBool :=
    unary_beq (isPolyTime_systematicCodeLen.comp (snd encBits encUnary))
      (hlen.comp (fst encBits encUnary))
  have hfind := findWith htest hy hrange
  let bodyFn (y : List Bool) (k : ℕ) : Option (List Bool) :=
    if systematicCode (y.take k) == y then some (y.take k) else none
  have hbody : ComputableInPolyTime (fun q : List Bool × ℕ => bodyFn q.1 q.2)
      (encPair encBits encUnary) (encOption encBits) := by
    have hx := bitsTake
    have hchk := ComputableInPolyTime.beq (isPolyTime_systematicCode.comp hx) (fst encBits encUnary)
    exact polyTime_congr (ite' hchk ((optionSome encBits).comp hx) (const none)) fun _ => rfl
  exact polyTime_congr (optionElimWithInput (body := bodyFn) hfind (const none) hbody) fun y => by
    unfold systematicDecode
    dsimp only [bodyFn, Function.comp_apply]
    cases (List.range (y.length + 1)).find? (fun k => systematicCodeLen k == y.length) <;> simp

/-- If `S ∈ P encBits`, then `systematicCode '' S ∈ P encBits`. -/
theorem mem_P_image_systematicCode {S : Set (List Bool)} (hS : S ∈ P encBits) :
    systematicCode '' S ∈ P encBits := by
  obtain ⟨decS, hdecS, hmemS⟩ := hS
  refine ⟨fun y => (systematicDecode y).elim false decS,
    optionElimWithInput isPolyTime_systematicDecode (const false)
      (hdecS.comp (snd encBits encBits)), ?_⟩
  intro y
  dsimp only
  cases hdec : systematicDecode y with
  | none =>
    simp only [Option.elim_none, Bool.false_eq_true, iff_false]
    rintro ⟨x, -, rfl⟩
    rw [systematicDecode_systematicCode] at hdec
    simp at hdec
  | some x =>
    have hy : y = systematicCode x := (systematicDecode_eq_some_iff y x).mp hdec
    subst hy
    simp only [Option.elim_some, ← hmemS x]
    exact ⟨fun ⟨x', hx', heq⟩ => systematicCode_injective heq ▸ hx', fun hx => ⟨x, hx, rfl⟩⟩

/-- If `S ∈ P encBits`, then `systematicCode '' S ∈ UP encBits`. -/
theorem mem_UP_image_systematicCode {S : Set (List Bool)} (hS : S ∈ P encBits) :
    systematicCode '' S ∈ UP encBits :=
  P_subset_UP (mem_P_image_systematicCode hS)


end CslibFrontier.Code
