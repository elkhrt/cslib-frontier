module

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.PropertyTesting.Tolerant.Boolean

import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Double-Palindrome Language: Quadratic Circuits and Constant-Query `1/3`-Testing

Formalizes the binary double-palindrome language `{u u^R v v^R | u, v ∈ {0, 1}*}` together with:

1. Quadratic-size Boolean circuits (`n + c.size ≤ 18 * n * (n + 1)`) and membership in
   `Cslib.Circuits.Boolean.PPoly`.
2. An even–odd coordinate parity invariant and proximity upper bound
   `relDist(x, U) ≤ (1 + (p₀(x) - p₁(x))²) / 4` on even-length binary strings, yielding an explicit
   `120`-query two-sided `1/3`-tester across all input lengths together with a non-vacuity witness
   showing both the property and its `1/3`-far region are nonempty.

## Main definitions

* `CslibFrontier.PropertyTesting.Tolerant.DoublePalindrome`: double-palindrome property on
  `Fin n → Bool`.
* `CslibFrontier.PropertyTesting.Tolerant.doublePalindromeLanguage`: language `{u u^R v v^R}`.
* `CslibFrontier.PropertyTesting.Tolerant.IsDoublePalindromeSplit`: split-indexed characterization.

## Main results

* `CslibFrontier.PropertyTesting.Tolerant.exists_circuit_doublePalindrome` and
  `CslibFrontier.PropertyTesting.Tolerant.doublePalindrome_mem_PPoly`.
* `CslibFrontier.PropertyTesting.Tolerant.evenOnes_eq_oddOnes_of_doublePalindrome` and
  `CslibFrontier.PropertyTesting.Tolerant.exists_doublePalindrome_relHammingDist_le`.
* `CslibFrontier.PropertyTesting.Tolerant.exists_constantQuery_third_tester_doublePalindrome` and
  `CslibFrontier.PropertyTesting.Tolerant.exists_doublePalindrome_and_far_third`.
-/

public section

namespace CslibFrontier.PropertyTesting.Tolerant

open Cslib Convexity Cslib.Circuits Cslib.Circuits.Boolean Cslib.PCP Finset
open scoped BigOperators

/-! ### Definition and Coordinate Characterization of `U = {u u^R v v^R}` -/

/-- The binary double-palindrome property `U = {u u^R v v^R | u, v ∈ {0, 1}*}`. -/
def DoublePalindrome {n : ℕ} (x : Fin n → Bool) : Prop :=
  ∃ u v : List Bool, List.ofFn x = u ++ u.reverse ++ v ++ v.reverse

/-- The language `U = {u u^R v v^R | u, v ∈ {0, 1}*}` as a `Language Bool`. -/
def doublePalindromeLanguage : Language Bool :=
  {w : List Bool | ∃ u v : List Bool, w = u ++ u.reverse ++ v ++ v.reverse}

/-- Coordinate-level characterization of `u u^R v v^R` with `|u| = k` and `|v| = m - k` on
even-length strings `Fin (2 * m) → Bool`. -/
def IsDoublePalindromeSplit {m : ℕ} (k : Fin (m + 1)) (x : Fin (2 * m) → Bool) : Prop :=
  (∀ i : Fin k.val, x ⟨i.val, by omega⟩ = x ⟨2 * k.val - 1 - i.val, by omega⟩) ∧
  (∀ j : Fin (m - k.val),
    x ⟨2 * k.val + j.val, by omega⟩ = x ⟨2 * m - 1 - j.val, by omega⟩)

theorem isDoublePalindromeSplit_iff {m : ℕ} (k : Fin (m + 1)) (x : Fin (2 * m) → Bool) :
    IsDoublePalindromeSplit k x ↔
      (∀ i : Fin k.val, x ⟨i.val, by omega⟩ = x ⟨2 * k.val - 1 - i.val, by omega⟩) ∧
      (∀ j : Fin (m - k.val),
        x ⟨2 * k.val + j.val, by omega⟩ = x ⟨2 * m - 1 - j.val, by omega⟩) :=
  Iff.rfl

theorem not_doublePalindrome_of_odd {n : ℕ} (hn : n % 2 = 1) (x : Fin n → Bool) :
    ¬ DoublePalindrome x := by
  rintro ⟨u, v, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_ofFn, List.length_append, List.length_reverse] at hlen
  omega

/-- First index of the `p`-th matched pair in split `k : Fin (m + 1)` on `Fin (2 * m)`. -/
def splitPairLeft {m : ℕ} (k : Fin (m + 1)) (p : Fin m) : Fin (2 * m) :=
  if p.val < k.val then ⟨p.val, by omega⟩
  else ⟨k.val + p.val, by omega⟩

/-- Second (mirror) index of the `p`-th matched pair in split `k : Fin (m + 1)` on `Fin (2 * m)`. -/
def splitPairRight {m : ℕ} (k : Fin (m + 1)) (p : Fin m) : Fin (2 * m) :=
  if p.val < k.val then ⟨2 * k.val - 1 - p.val, by omega⟩
  else ⟨2 * m - 1 - (p.val - k.val), by omega⟩

theorem splitPair_disjoint_range {m : ℕ} (k : Fin (m + 1)) {p₁ p₂ : Fin m} :
    (splitPairLeft k p₁ = splitPairLeft k p₂ → p₁ = p₂) ∧
    (splitPairRight k p₁ = splitPairRight k p₂ → p₁ = p₂) ∧
    (splitPairLeft k p₁ ≠ splitPairRight k p₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    unfold splitPairLeft at heq
    split_ifs at heq <;> (have hv := Fin.mk.inj heq; ext; omega)
  · intro heq
    unfold splitPairRight at heq
    split_ifs at heq <;> (have hv := Fin.mk.inj heq; ext; omega)
  · intro heq
    unfold splitPairLeft splitPairRight at heq
    split_ifs at heq <;> (have hv := Fin.mk.inj heq; omega)

theorem isDoublePalindromeSplit_iff_forall_pair {m : ℕ} (k : Fin (m + 1))
    (x : Fin (2 * m) → Bool) :
    IsDoublePalindromeSplit k x ↔ ∀ p : Fin m, x (splitPairLeft k p) = x (splitPairRight k p) := by
  constructor
  · rintro ⟨hu, hv⟩ p
    unfold splitPairLeft splitPairRight
    split_ifs with hp
    · exact hu ⟨p.val, hp⟩
    · have h1 := hv ⟨p.val - k.val, by omega⟩
      have hidx : 2 * k.val + (p.val - k.val) = k.val + p.val := by omega
      simpa [hidx] using h1
  · intro hall
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have h := hall ⟨i.val, by omega⟩
      unfold splitPairLeft splitPairRight at h
      simp only [i.isLt] at h
      exact h
    · have h := hall ⟨k.val + j.val, by omega⟩
      unfold splitPairLeft splitPairRight at h
      have hnot : ¬ (k.val + j.val < k.val) := by omega
      simp only [hnot] at h
      have hidx1 : k.val + (k.val + j.val) = 2 * k.val + j.val := by omega
      have hidx2 : k.val + j.val - k.val = j.val := by omega
      simpa [hidx1, hidx2] using h

theorem doublePalindrome_iff_exists_split {m : ℕ} {x : Fin (2 * m) → Bool} :
    DoublePalindrome x ↔ ∃ k : Fin (m + 1), IsDoublePalindromeSplit k x := by
  constructor
  · rintro ⟨u, v, h⟩
    have hlen : 2 * m = 2 * u.length + 2 * v.length := by
      have hl := congrArg List.length h
      simp only [List.length_ofFn, List.length_append, List.length_reverse] at hl
      omega
    have : u.length ≤ m := by omega
    have hvl : v.length = m - u.length := by omega
    refine ⟨⟨u.length, by omega⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hget (idx : ℕ) (hidx : idx < 2 * m) :
          x ⟨idx, hidx⟩ = (u ++ u.reverse ++ v ++ v.reverse)[idx]'(by
            have hl := congrArg List.length h
            simp only [List.length_ofFn] at hl
            omega) := by
        have hg := congrArg (fun L : List Bool ↦ L[idx]?) h
        simp only [List.getElem?_ofFn, hidx, ↓reduceDIte] at hg
        have hlt : idx < (u ++ u.reverse ++ v ++ v.reverse).length := by
          have hl := congrArg List.length h
          simp only [List.length_ofFn] at hl
          omega
        rw [List.getElem?_eq_getElem hlt] at hg
        exact Option.some.inj hg
      rw [hget i.val (by omega), hget (2 * u.length - 1 - i.val) (by omega)]
      simp only [List.append_assoc]
      have hi1 : i.val < u.length := i.isLt
      have hi2 : ¬ (2 * u.length - 1 - i.val < u.length) := by omega
      have hi3 : 2 * u.length - 1 - i.val - u.length < u.reverse.length := by
        simp; omega
      rw [List.getElem_append_left hi1, List.getElem_append_right (by omega),
        List.getElem_append_left hi3, List.getElem_reverse]
      congr 1
      omega
    · have hget (idx : ℕ) (hidx : idx < 2 * m) :
          x ⟨idx, hidx⟩ = (u ++ u.reverse ++ v ++ v.reverse)[idx]'(by
            have hl := congrArg List.length h
            simp only [List.length_ofFn] at hl
            omega) := by
        have hg := congrArg (fun L : List Bool ↦ L[idx]?) h
        simp only [List.getElem?_ofFn, hidx, ↓reduceDIte] at hg
        have hlt : idx < (u ++ u.reverse ++ v ++ v.reverse).length := by
          have hl := congrArg List.length h
          simp only [List.length_ofFn] at hl
          omega
        rw [List.getElem?_eq_getElem hlt] at hg
        exact Option.some.inj hg
      have hjlt : j.val < m - u.length := j.isLt
      rw [hget (2 * u.length + j.val) (by omega), hget (2 * m - 1 - j.val) (by omega)]
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_reverse]
      congr 1
      simp only [List.length_reverse]
      omega
  · rintro ⟨k, hu, hv⟩
    let u : List Bool := List.ofFn fun i : Fin k.val ↦ x ⟨i.val, by omega⟩
    let v : List Bool := List.ofFn fun j : Fin (m - k.val) ↦ x ⟨2 * k.val + j.val, by omega⟩
    refine ⟨u, v, List.ext_getElem ?_ fun idx h1 h2 ↦ ?_⟩
    · simp only [u, v, List.length_ofFn, List.length_append, List.length_reverse]
      omega
    · rw [List.getElem_ofFn]
      simp only [List.append_assoc]
      have h1' : idx < 2 * m := by simpa [List.length_ofFn] using h1
      have hulen : u.length = k.val := by simp [u]
      have hvlen : v.length = m - k.val := by simp [v]
      by_cases hlt1 : idx < k.val
      · rw [List.getElem_append_left (by omega)]
        simp [u]
      · by_cases hlt2 : idx < 2 * k.val
        · rw [List.getElem_append_right (by omega),
            List.getElem_append_left (by simp [hulen]; omega),
            List.getElem_reverse]
          simp only [u, List.length_ofFn, List.getElem_ofFn]
          have hmirror := hu ⟨2 * k.val - 1 - idx, by omega⟩
          have heq : 2 * k.val - 1 - (2 * k.val - 1 - idx) = idx := by omega
          have hidx_eq : (⟨2 * k.val - 1 - (2 * k.val - 1 - idx), by omega⟩ : Fin (2 * m)) =
              ⟨idx, h1'⟩ := Fin.ext heq
          rw [← hidx_eq, ← hmirror]
          congr 1
          ext
          dsimp
          omega
        · by_cases hlt3 : idx < k.val + m
          · rw [List.getElem_append_right (by omega),
              List.getElem_append_right (by simp [hulen]; omega),
              List.getElem_append_left (by simp [hulen, hvlen]; omega)]
            simp only [v, List.getElem_ofFn]
            congr 1
            ext
            simp only [hulen, List.length_reverse]
            omega
          · rw [List.getElem_append_right (by omega),
              List.getElem_append_right (by simp [hulen]; omega),
              List.getElem_append_right (by simp [hulen, hvlen]; omega),
              List.getElem_reverse]
            simp only [v, List.length_ofFn, List.getElem_ofFn]
            have hmirror := hv ⟨2 * m - 1 - idx, by omega⟩
            have heq : 2 * m - 1 - (2 * m - 1 - idx) = idx := by omega
            have hidx_eq : (⟨2 * m - 1 - (2 * m - 1 - idx), by omega⟩ : Fin (2 * m)) =
                ⟨idx, h1'⟩ := Fin.ext heq
            rw [← hidx_eq, ← hmirror]
            congr 1
            ext
            simp only [hulen, List.length_reverse]
            omega

/-! ### Part 1: Polynomial-Size Circuits for `DoublePalindrome` -/

/-- Explicit quadratic polynomial bound `p(n) = 18 * n * (n + 1)` on the circuit size (plus input
wires) for deciding `DoublePalindrome` on `Fin n → Bool`, divisible by `n`. -/
def doublePalindromePolyBound (n : ℕ) : ℕ :=
  18 * n * (n + 1)

theorem doublePalindromePolyBound_eq_mul (n : ℕ) :
    doublePalindromePolyBound n = 18 * n * (n + 1) := by
  unfold doublePalindromePolyBound
  rfl

theorem dvd_doublePalindromePolyBound (n : ℕ) : n ∣ doublePalindromePolyBound n :=
  ⟨18 * (n + 1), by unfold doublePalindromePolyBound; ring⟩

private theorem synthesis_doublePalindrome_even (m : ℕ) :
    Synthesis interpretation (inputs (2 * m))
      {fun x : Fin (2 * m) → Bool ↦ by classical exact decide (DoublePalindrome x)}
      ((m + 1) * (m * 6 + 2) + 1) := by
  classical
  have hpair (k : Fin (m + 1)) (p : Fin m) :
      Synthesis interpretation (inputs (2 * m))
        {fun x : Fin (2 * m) → Bool ↦ !(x (splitPairLeft k p) ^^ x (splitPairRight k p))} 5 := by
    have hL : Synthesis interpretation (inputs (2 * m))
        {fun x : Fin (2 * m) → Bool ↦ x (splitPairLeft k p)} 0 :=
      Synthesis.of_mem ⟨splitPairLeft k p, rfl⟩
    have hR : Synthesis interpretation (inputs (2 * m))
        {fun x : Fin (2 * m) → Bool ↦ x (splitPairRight k p)} 0 :=
      Synthesis.of_mem ⟨splitPairRight k p, rfl⟩
    have hxor := Synthesis.xor hL hR
    simpa using hxor.not
  have hsplit (k : Fin (m + 1)) :
      ∃ g : BooleanFunction (2 * m),
        (∀ x, g x = true ↔ IsDoublePalindromeSplit k x) ∧
        Synthesis interpretation (inputs (2 * m)) {g} (m * 6 + 1) := by
    obtain ⟨g, hg_iff, hg_syn⟩ := Synthesis.exists_forall_mem
      (s := inputs (2 * m)) (Finset.univ : Finset (Fin m))
      (fun p x ↦ !(x (splitPairLeft k p) ^^ x (splitPairRight k p)))
      (c := 5) (m := m) (by simp) (fun p _ ↦ hpair k p)
    refine ⟨g, fun x ↦ ?_, hg_syn⟩
    rw [hg_iff, isDoublePalindromeSplit_iff_forall_pair]
    refine forall_congr' fun p ↦ ?_
    simp only [Finset.mem_univ, true_imp_iff]
    cases x (splitPairLeft k p) <;> cases x (splitPairRight k p) <;> simp
  choose g hg_iff hg_syn using hsplit
  obtain ⟨G, hG_iff, hG_syn⟩ := Synthesis.exists_exists_mem
    (s := inputs (2 * m)) (Finset.univ : Finset (Fin (m + 1))) g
    (c := m * 6 + 1) (m := m + 1) (by simp) (fun k _ ↦ hg_syn k)
  refine Synthesis.congr_iff hG_syn fun x ↦ ?_
  rw [hG_iff, decide_eq_true_iff, doublePalindrome_iff_exists_split]
  simp only [Finset.mem_univ, true_and, hg_iff]

/-- for every `n ≥ 1`, there exists
a Boolean circuit `c` deciding `DoublePalindrome` on `Fin n → Bool` with
`n + c.size ≤ doublePalindromePolyBound n` (`= 18 * n * (n + 1)`). -/
theorem exists_circuit_doublePalindrome {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : Circuit signature n 1,
      n + c.size ≤ doublePalindromePolyBound n ∧
      ∀ x : Fin n → Bool, c.eval interpretation x 0 = true ↔ DoublePalindrome x := by
  classical
  let f : BooleanFunction n := fun x ↦ decide (DoublePalindrome x)
  have hsyn : Synthesis interpretation (inputs n) {f} (17 * n * (n + 1)) := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hcost : (m + 1) * (m * 6 + 2) + 1 ≤ 17 * (2 * m) * (2 * m + 1) := by
        have hm1 : 1 ≤ m := by omega
        nlinarith
      exact (synthesis_doublePalindrome_even m).mono .rfl .rfl hcost
    · have hfalse : ∀ x : Fin (2 * m + 1) → Bool, f x = false := fun x ↦
        decide_eq_false (not_doublePalindrome_of_odd (by omega) x)
      exact (Synthesis.of_forall_eq_const false hfalse).mono .rfl .rfl (by nlinarith)
  have hcomp : complexity interpretation (single f) ≤ 17 * n * (n + 1) := hsyn.complexity_le
  obtain ⟨c, hc_comp, hc_size⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  refine ⟨c, ?_, fun x ↦ ?_⟩
  · unfold doublePalindromePolyBound
    nlinarith
  · have hev := congrFun (hc_comp x) 0
    simp only [single, f] at hev
    rw [hev, decide_eq_true_eq]

/-- The double-palindrome language belongs to `P/poly`. -/
theorem doublePalindrome_mem_PPoly : doublePalindromeLanguage ∈ PPoly := by
  classical
  have hbound : PolynomiallyBounded (fun n ↦ 17 * (n + 1) * (n + 2)) :=
    ((PolynomiallyBounded.const 17).mul (PolynomiallyBounded.id.add (.const 1))).mul
      (PolynomiallyBounded.id.add (.const 2))
  refine PPoly.of_synthesis (cost := fun n ↦ 17 * (n + 1) * (n + 2)) hbound fun n ↦ ?_
  have hslice : doublePalindromeLanguage.slice n = fun x ↦ decide (DoublePalindrome x) := by
    funext x
    simp only [Language.slice, doublePalindromeLanguage, DoublePalindrome]
    rfl
  rw [hslice]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact (synthesis_doublePalindrome_even m).mono .rfl .rfl (by nlinarith)
  · exact (Synthesis.of_forall_eq_const false fun x ↦
      decide_eq_false (not_doublePalindrome_of_odd (by omega) x)).mono .rfl .rfl (by nlinarith)

/-! ### Even-Odd Parity Invariant and Constant-Query `1/3`-Tester -/

private def evenIdx {m : ℕ} (a : Fin m) : Fin (2 * m) :=
  ⟨2 * a.val, by omega⟩

private def oddIdx {m : ℕ} (b : Fin m) : Fin (2 * m) :=
  ⟨2 * b.val + 1, by omega⟩

/-- Number of `true` bits at even indices of `x : Fin (2 * m) → Bool`. -/
def evenOnes {m : ℕ} (x : Fin (2 * m) → Bool) : ℕ :=
  #{a : Fin m | x (evenIdx a) = true}

/-- Number of `true` bits at odd indices of `x : Fin (2 * m) → Bool`. -/
def oddOnes {m : ℕ} (x : Fin (2 * m) → Bool) : ℕ :=
  #{b : Fin m | x (oddIdx b) = true}

/-- Fraction of `true` bits at even indices of `x : Fin (2 * m) → Bool`. -/
noncomputable def evenDensity {m : ℕ} (x : Fin (2 * m) → Bool) : ℝ :=
  (evenOnes x : ℝ) / (m : ℝ)

/-- Fraction of `true` bits at odd indices of `x : Fin (2 * m) → Bool`. -/
noncomputable def oddDensity {m : ℕ} (x : Fin (2 * m) → Bool) : ℝ :=
  (oddOnes x : ℝ) / (m : ℝ)

/-- Even index paired with odd index `2b + 1` in split `k : Fin m`. -/
private def evenPartner {m : ℕ} (k b : Fin m) : Fin m :=
  if h : b.val < k.val then ⟨k.val - 1 - b.val, by omega⟩
  else ⟨k.val + m - 1 - b.val, by omega⟩

private theorem evenPartner_involutive {m : ℕ} (k : Fin m) :
    Function.Involutive (evenPartner k) := by
  intro b
  unfold evenPartner
  split_ifs with h1 h2 h3
  · ext; dsimp; omega
  · dsimp at h2; omega
  · dsimp at h3; omega
  · ext; dsimp; omega

private theorem evenPartner_bijective_left {m : ℕ} (b : Fin m) :
    Function.Bijective (fun k : Fin m ↦ evenPartner k b) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun a : Fin m ↦
    if h : a.val + b.val + 1 < m then ⟨a.val + b.val + 1, h⟩
    else ⟨a.val + b.val + 1 - m, by omega⟩, ?_, ?_⟩
  · intro k
    dsimp only [evenPartner]
    by_cases h1 : b.val < k.val
    · simp only [h1, ↓reduceDIte]
      have h2 : k.val - 1 - b.val + b.val + 1 < m := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp; omega
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ (k.val + m - 1 - b.val + b.val + 1 < m) := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp; omega
  · intro a
    dsimp only [evenPartner]
    by_cases h1 : a.val + b.val + 1 < m
    · simp only [h1, ↓reduceDIte]
      have h2 : b.val < a.val + b.val + 1 := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp; omega
    · simp only [h1, ↓reduceDIte]
      have h2 : ¬ (b.val < a.val + b.val + 1 - m) := by omega
      simp only [h2, ↓reduceDIte]
      ext; dsimp; omega

/-- Every double palindrome of length `2m` has equal numbers of `true` bits at even and odd
indices. -/
theorem evenOnes_eq_oddOnes_of_doublePalindrome {m : ℕ} {x : Fin (2 * m) → Bool}
    (hx : DoublePalindrome x) : evenOnes x = oddOnes x := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [evenOnes, oddOnes]
  obtain ⟨k, hu, hv⟩ := doublePalindrome_iff_exists_split.mp hx
  let k' : Fin m := ⟨k.val % m, Nat.mod_lt _ hm⟩
  have hmatch : ∀ b : Fin m, x (oddIdx b) = x (evenIdx (evenPartner k' b)) := by
    intro b
    unfold evenPartner oddIdx evenIdx
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hkm | hkm
    · have hk' : k'.val = k.val := Nat.mod_eq_of_lt hkm
      split_ifs with hbk
      · have : b.val < k.val := hk' ▸ hbk
        by_cases h1 : 2 * b.val + 1 < k.val
        · have h := hu ⟨2 * b.val + 1, h1⟩
          refine h.trans (congrArg x (Fin.ext ?_))
          dsimp; omega
        · have h := hu ⟨2 * (k.val - 1 - b.val), by omega⟩
          refine (congrArg x (Fin.ext (by dsimp; omega))).trans
            (h.symm.trans (congrArg x (Fin.ext ?_)))
          dsimp; omega
      · have : ¬ (b.val < k.val) := hk' ▸ hbk
        by_cases h1 : 2 * b.val + 1 < k.val + m
        · have h := hv ⟨2 * b.val + 1 - 2 * k.val, by omega⟩
          refine (congrArg x (Fin.ext (by dsimp; omega))).trans
            (h.trans (congrArg x (Fin.ext ?_)))
          dsimp; omega
        · have h := hv ⟨2 * (k.val + m - 1 - b.val) - 2 * k.val, by omega⟩
          refine (congrArg x (Fin.ext (by dsimp; omega))).trans
            (h.symm.trans (congrArg x (Fin.ext ?_)))
          dsimp; omega
    · have hk' : k'.val = 0 := by simp [k', hkm]
      split_ifs with hbk
      · omega
      · by_cases h1 : 2 * b.val + 1 < m
        · have h := hu ⟨2 * b.val + 1, by omega⟩
          refine h.trans (congrArg x (Fin.ext ?_))
          dsimp; omega
        · have h := hu ⟨2 * (m - 1 - b.val), by omega⟩
          refine (congrArg x (Fin.ext (by dsimp; omega))).trans
            (h.symm.trans (congrArg x (Fin.ext ?_)))
          dsimp; omega
  unfold evenOnes oddOnes
  refine Finset.card_bij (fun a _ ↦ evenPartner k' a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hmatch, evenPartner_involutive k' a]
    exact ha
  · intro a₁ _ a₂ _ h12
    exact (evenPartner_involutive k').injective h12
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨evenPartner k' b, ?_, evenPartner_involutive k' b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hmatch b]
    exact hb

/-- For every `x : Fin (2 * m) → Bool` (`m ≥ 1`), averaging over all `m` splits produces a double
palindrome within relative Hamming distance `(p₀ (1 - p₁) + (1 - p₀) p₁) / 2`. -/
theorem exists_doublePalindrome_relHammingDist_le {m : ℕ} (hm : 0 < m) (x : Fin (2 * m) → Bool) :
    ∃ y : Fin (2 * m) → Bool, DoublePalindrome y ∧
      relHammingDist x y ≤
        (evenDensity x * (1 - oddDensity x) + (1 - evenDensity x) * oddDensity x) / 2 := by
  -- For each split k : Fin m, define y k agreeing with x on even indices and mirroring to odd ones.
  let y (k : Fin m) : Fin (2 * m) → Bool := fun idx ↦
    if idx.val % 2 = 0 then x idx
    else x (evenIdx (evenPartner k ⟨idx.val / 2, by omega⟩))
  have hy_dp (k : Fin m) : DoublePalindrome (y k) := by
    rw [doublePalindrome_iff_exists_split]
    refine ⟨⟨k.val, by omega⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi : i.val < k.val := i.isLt
      unfold y evenIdx evenPartner
      rcases Nat.even_or_odd i.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hmod1 : i.val % 2 = 0 := by omega
        have hmod2 : (2 * k.val - 1 - i.val) % 2 ≠ 0 := by omega
        have hdiv : (2 * k.val - 1 - i.val) / 2 < k.val := by omega
        simp only [hmod1, ↓reduceIte, hmod2, hdiv, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hmod1 : i.val % 2 ≠ 0 := by omega
        have hmod2 : (2 * k.val - 1 - i.val) % 2 = 0 := by omega
        have hdiv : i.val / 2 < k.val := by omega
        simp only [hmod1, ↓reduceIte, hmod2, hdiv, ↓reduceDIte]
        congr 1; ext; dsimp; omega
    · have hj : j.val < m - k.val := j.isLt
      unfold y evenIdx evenPartner
      rcases Nat.even_or_odd j.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hmod1 : (2 * k.val + j.val) % 2 = 0 := by omega
        have hmod2 : (2 * m - 1 - j.val) % 2 ≠ 0 := by omega
        have hdiv : ¬ ((2 * m - 1 - j.val) / 2 < k.val) := by omega
        simp only [hmod1, ↓reduceIte, hmod2, hdiv, ↓reduceDIte]
        congr 1; ext; dsimp; omega
      · have hmod1 : (2 * k.val + j.val) % 2 ≠ 0 := by omega
        have hmod2 : (2 * m - 1 - j.val) % 2 = 0 := by omega
        have hdiv : ¬ ((2 * k.val + j.val) / 2 < k.val) := by omega
        simp only [hmod1, ↓reduceIte, hmod2, hdiv, ↓reduceDIte]
        congr 1; ext; dsimp; omega
  have hhd_k (k : Fin m) : hammingDist x (y k) =
      #{b : Fin m | x (oddIdx b) ≠ x (evenIdx (evenPartner k b))} := by
    unfold hammingDist
    refine Finset.card_bij (fun idx _ ↦ ⟨idx.val / 2, by omega⟩) ?_ ?_ ?_
    · intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
      have hodd : idx.val % 2 ≠ 0 := by
        intro hev
        apply hidx
        simp [y, hev]
      have hidx_eq : idx = oddIdx ⟨idx.val / 2, by omega⟩ := by
        ext; dsimp [oddIdx]; omega
      rw [← hidx_eq]
      simpa [y, hodd] using hidx
    · intro idx₁ h1 idx₂ h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hodd1 : idx₁.val % 2 ≠ 0 := fun hev ↦ h1 (by simp [y, hev])
      have hodd2 : idx₂.val % 2 ≠ 0 := fun hev ↦ h2 (by simp [y, hev])
      have hval : idx₁.val / 2 = idx₂.val / 2 := congrArg Fin.val heq
      ext; omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨oddIdx b, ?_, by ext; dsimp [oddIdx]; omega⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hodd : (oddIdx b).val % 2 ≠ 0 := by dsimp [oddIdx]; omega
      have hdiv : (⟨(oddIdx b).val / 2, by dsimp [oddIdx]; omega⟩ : Fin m) = b := by
        ext; dsimp [oddIdx]; omega
      simpa [y, hodd, hdiv] using hb
  have hsum : ∑ k : Fin m, hammingDist x (y k) =
      evenOnes x * (m - oddOnes x) + (m - evenOnes x) * oddOnes x := by
    simp_rw [hhd_k]
    have h1 : ∑ k : Fin m, #{b : Fin m | x (oddIdx b) ≠ x (evenIdx (evenPartner k b))} =
        ∑ b : Fin m, ∑ k : Fin m,
          if x (oddIdx b) ≠ x (evenIdx (evenPartner k b)) then 1 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_boole, Nat.cast_id]
    rw [h1]
    have h2 : ∀ b : Fin m, (∑ k : Fin m,
        if x (oddIdx b) ≠ x (evenIdx (evenPartner k b)) then 1 else 0) =
        ∑ a : Fin m, if x (oddIdx b) ≠ x (evenIdx a) then 1 else 0 := fun b ↦
      Fintype.sum_bijective (fun k ↦ evenPartner k b) (evenPartner_bijective_left b) _ _ fun _ ↦ rfl
    simp_rw [h2]
    have h3 : ∀ b : Fin m, (∑ a : Fin m, if x (oddIdx b) ≠ x (evenIdx a) then 1 else 0) =
        if x (oddIdx b) = true then m - evenOnes x else evenOnes x := by
      intro b
      cases hb : x (oddIdx b) with
      | true =>
        simp only [↓reduceIte]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun a ↦ x (evenIdx a) = true)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have hfilt : (∑ a : Fin m, if true ≠ x (evenIdx a) then 1 else 0) =
            #{a : Fin m | ¬ x (evenIdx a) = true} := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext a; cases x (evenIdx a) <;> simp
        rw [hfilt]; unfold evenOnes; omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfilt : (∑ a : Fin m, if false ≠ x (evenIdx a) then 1 else 0) = evenOnes x := by
          rw [Finset.sum_boole, Nat.cast_id]
          unfold evenOnes; congr 1; ext a; cases x (evenIdx a) <;> simp
        exact hfilt
    simp_rw [h3]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hodd_c : #{b : Fin m | ¬ x (oddIdx b) = true} = m - oddOnes x := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun b ↦ x (oddIdx b) = true)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      unfold oddOnes; omega
    rw [hodd_c]
    unfold oddOnes
    ring
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun k ↦ hammingDist x (y k)) hne
  have hm_mul : m * hammingDist x (y k₀) ≤
      evenOnes x * (m - oddOnes x) + (m - evenOnes x) * oddOnes x := by
    rw [← hsum]
    calc m * hammingDist x (y k₀)
        = ∑ _k : Fin m, hammingDist x (y k₀) := by
            simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ k : Fin m, hammingDist x (y k) :=
            Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
  refine ⟨y k₀, hy_dp k₀, ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have he_le : evenOnes x ≤ m := by
    unfold evenOnes
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
      (fun a ↦ x (evenIdx a) = true)
  have ho_le : oddOnes x ≤ m := by
    unfold oddOnes
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin m))
      (fun b ↦ x (oddIdx b) = true)
  have hm_mul_r : (m : ℝ) * (hammingDist x (y k₀) : ℝ) ≤
      (evenOnes x : ℝ) * ((m : ℝ) - (oddOnes x : ℝ)) +
      ((m : ℝ) - (evenOnes x : ℝ)) * (oddOnes x : ℝ) := by
    have hnat : (m : ℝ) * (hammingDist x (y k₀) : ℝ) ≤
        ((evenOnes x * (m - oddOnes x) + (m - evenOnes x) * oddOnes x : ℕ) : ℝ) := by
      exact_mod_cast hm_mul
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ho_le, Nat.cast_sub he_le] at hnat
    exact hnat
  rw [relHammingDist_eq_div]
  unfold evenDensity oddDensity
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : (1 - (oddOnes x : ℝ) / m) = ((m : ℝ) - oddOnes x) / m := by field_simp
  have h2 : (1 - (evenOnes x : ℝ) / m) = ((m : ℝ) - evenOnes x) / m := by field_simp
  rw [h1, h2]
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  field_simp at hm_mul_r ⊢
  nlinarith

/-- Any `1/3`-far input `x : Fin (2 * m) → Bool` (`m ≥ 1`) satisfies
`|evenDensity x - oddDensity x| > 1/2`. -/
theorem half_lt_abs_density_sub_of_isFar_third {m : ℕ} (hm : 0 < m) {x : Fin (2 * m) → Bool}
    (hfar : IsFar DoublePalindrome (1 / 3) x) :
    1 / 2 < |evenDensity x - oddDensity x| := by
  obtain ⟨y, hy_dp, hy_dist⟩ := exists_doublePalindrome_relHammingDist_le hm x
  have hthird := hfar y hy_dp
  have hle : (1 / 3 : ℝ) ≤
      (evenDensity x * (1 - oddDensity x) + (1 - evenDensity x) * oddDensity x) / 2 :=
    hthird.trans hy_dist
  have hsq : (1 / 4 : ℝ) < (evenDensity x - oddDensity x) ^ 2 := by
    nlinarith [hle, sq_nonneg (evenDensity x + oddDensity x - 1)]
  have habs_sq : (1 / 2 : ℝ) ^ 2 < |evenDensity x - oddDensity x| ^ 2 := by
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg (evenDensity x - oddDensity x)]

/-- Elementary variance bound for `s` i.i.d. bounded samples (`|g a| ≤ 1`). -/
private theorem expect_sq_sum_sub_mean_le {α : Type*} [Fintype α] [Nonempty α]
    (s : ℕ) (g : α → ℝ) (hg : ∀ a, |g a| ≤ 1) :
    (𝔼 r : Fin s → α, ((∑ j : Fin s, g (r j)) - (s : ℝ) * (𝔼 a : α, g a)) ^ 2) ≤ (s : ℝ) := by
  set μ := 𝔼 a : α, g a
  let h : α → ℝ := fun a ↦ g a - μ
  have hh_mean : (𝔼 a : α, h a) = 0 := by
    simp only [h, Finset.expect_sub_distrib, Fintype.expect_const, sub_self, μ]
  have hh_sq : (𝔼 a : α, (h a) ^ 2) ≤ 1 := by
    have h1 : (𝔼 a : α, (h a) ^ 2) = (𝔼 a : α, (g a) ^ 2) - μ ^ 2 := by
      have hexp : ∀ a : α, (h a) ^ 2 = (g a) ^ 2 - 2 * μ * g a + μ ^ 2 := fun a ↦ by
        dsimp [h]; ring
      simp_rw [hexp]
      rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
        ← Finset.mul_expect]
      ring
    have hg2 : (𝔼 a : α, (g a) ^ 2) ≤ 1 := by
      calc 𝔼 a : α, (g a) ^ 2 ≤ 𝔼 _a : α, (1 : ℝ) := by
            refine Finset.expect_le_expect fun a _ ↦ ?_
            have ha := hg a
            rw [abs_le] at ha
            nlinarith
        _ = 1 := Fintype.expect_const (1 : ℝ)
    nlinarith [sq_nonneg μ]
  have hrewrite : ∀ r : Fin s → α,
      ((∑ j : Fin s, g (r j)) - (s : ℝ) * μ) ^ 2 =
        ∑ j : Fin s, ∑ k : Fin s, h (r j) * h (r k) := by
    intro r
    have hs : (∑ j : Fin s, g (r j)) - (s : ℝ) * μ = ∑ j : Fin s, h (r j) := by
      simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hs, sq, Finset.sum_mul_sum]
  simp_rw [hrewrite]
  rw [Finset.expect_sum_comm]
  trans ∑ j : Fin s, ∑ k : Fin s, (𝔼 r : Fin s → α, h (r j) * h (r k))
  · exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by rw [Finset.expect_sum_comm])
  · have hcoord_eq : ∀ j : Fin s, (𝔼 r : Fin s → α, h (r j) * h (r j)) = 𝔼 a : α, (h a) ^ 2 := by
      intro j
      have hcard_nat : Fintype.card (Fin s → α) =
          Fintype.card α * Fintype.card ({i : Fin s // i ≠ j} → α) := by
        have hsub : Fintype.card {i : Fin s // i ≠ j} = s - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin]
          have h1 : Fintype.card {i : Fin s // i = j} = 1 := by simp
          omega
        have hs : 1 ≤ s := Nat.pos_of_ne_zero (Fin.pos j).ne'
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hsub, ← pow_succ',
          Nat.sub_add_cancel hs]
      have hcard : (Fintype.card (Fin s → α) : ℝ) =
          (Fintype.card α : ℝ) * (Fintype.card ({i : Fin s // i ≠ j} → α) : ℝ) := by
        exact_mod_cast hcard_nat
      let e : (Fin s → α) ≃ α × ({i : Fin s // i ≠ j} → α) :=
        { toFun := fun r ↦ (r j, fun i ↦ r i.1)
          invFun := fun p i ↦ if hi : i = j then p.1 else p.2 ⟨i, hi⟩
          left_inv := fun r ↦ funext fun i ↦ by dsimp only; split_ifs with hi <;> simp [hi]
          right_inv := fun ⟨a, f⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, hi⟩ ↦ by simp [hi]) }
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hcard]
      have hsum_e : (∑ r : Fin s → α, h (r j) * h (r j)) =
          (Fintype.card ({i : Fin s // i ≠ j} → α) : ℝ) * ∑ a : α, (h a) ^ 2 := by
        rw [Fintype.sum_equiv e _ (fun p ↦ (h p.1) ^ 2) (fun r ↦ by simp [e, sq]),
          Fintype.sum_prod_type_right]
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_e]
      have hne : (Fintype.card ({i : Fin s // i ≠ j} → α) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      field_simp [hne]
    have hcoord_ne : ∀ j k : Fin s, j ≠ k →
        (𝔼 r : Fin s → α, h (r j) * h (r k)) = 0 := by
      intro j k hjk
      let e : (Fin s → α) ≃ (α × α) × ({i : Fin s // i ≠ j ∧ i ≠ k} → α) :=
        { toFun := fun r ↦ ((r j, r k), fun i ↦ r i.1)
          invFun := fun p i ↦
            if hj : i = j then p.1.1
            else if hk : i = k then p.1.2
            else p.2 ⟨i, hj, hk⟩
          left_inv := fun r ↦ funext fun i ↦ by
            dsimp only; split_ifs with hj hk
            · simp [hj]
            · simp [hk]
            · rfl
          right_inv := fun ⟨⟨a, b⟩, f⟩ ↦ Prod.ext
            (Prod.ext (by simp) (by simp [Ne.symm hjk]))
            (funext fun ⟨i, hj, hk⟩ ↦ by simp [hj, hk]) }
      rw [Fintype.expect_eq_sum_div_card]
      have hsum_e : (∑ r : Fin s → α, h (r j) * h (r k)) = 0 := by
        rw [Fintype.sum_equiv e _ (fun p ↦ h p.1.1 * h p.1.2) (fun r ↦ by simp [e]),
          Fintype.sum_prod_type_right]
        dsimp only
        rw [Finset.sum_const, nsmul_eq_mul, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
        have hsum0 : ∑ a : α, h a = 0 := by
          rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hh_mean
          exact hh_mean.resolve_right (by exact_mod_cast Fintype.card_ne_zero)
        simp [hsum0]
      simp [hsum_e]
    calc ∑ j : Fin s, ∑ k : Fin s, (𝔼 r : Fin s → α, h (r j) * h (r k))
        = ∑ j : Fin s, (𝔼 a : α, (h a) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j (fun k _ hkj ↦ hcoord_ne j k hkj.symm)
              (fun hmem ↦ absurd (Finset.mem_univ j) hmem), hcoord_eq j]
      _ ≤ ∑ _j : Fin s, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hh_sq
      _ = (s : ℝ) := by simp [Finset.sum_const]

/-- 120-query non-adaptive `1/3`-tester for `DoublePalindrome` on even length `2 * m`:
samples 60 pairs `(a_j, b_j)` of even and odd indices and accepts iff
`|∑ (x[2a_j] - x[2b_j+1])| < 15`. -/
private def doublePalindromeThirdTest (m : ℕ) :
    LocalTest (Fin (2 * m)) (Fin 60 → Fin m × Fin m) (Fin 60 × Fin 2) Bool where
  query r q := if q.2 = 0 then evenIdx (r q.1).1 else oddIdx (r q.1).2
  Accepts _ a :=
    |(∑ j : Fin 60, ((if a (j, 0) then (1 : ℤ) else 0) - (if a (j, 1) then 1 else 0)))| < 15

private instance instDecidableDoublePalindromeThirdTest (m : ℕ)
    (r : Fin 60 → Fin m × Fin m) (a : Fin 60 × Fin 2 → Bool) :
    Decidable ((doublePalindromeThirdTest m).Accepts r a) :=
  inferInstanceAs (Decidable (_ < (15 : ℤ)))

/-- `DoublePalindrome` admits a `120`-query two-sided `1/3`-tester at every input length `n`. -/
theorem exists_constantQuery_third_tester_doublePalindrome :
    ∃ T : ∀ n : ℕ, RandomizedDecisionTree (Fin n) Bool,
      ∀ n : ℕ, (T n).depth ≤ 120 ∧ IsTester (DoublePalindrome (n := n)) (1 / 3) (T n) := by
  suffices h : ∀ n : ℕ, ∃ μ : RandomizedDecisionTree (Fin n) Bool,
      μ.depth ≤ 120 ∧ IsTester (DoublePalindrome (n := n)) (1 / 3) μ by
    choose T hT using h
    exact ⟨T, hT⟩
  intro n
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨StdSimplex.single (.leaf true), by simp, ?_⟩
      refine ⟨fun x _ ↦ by simp; norm_num, fun x hfar ↦ ?_⟩
      have h0 : DoublePalindrome x := ⟨[], [], by simp⟩
      have hle := hfar x h0
      rw [relHammingDist_self] at hle
      linarith
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have : Nonempty (Fin 60 → Fin m × Fin m) := ⟨fun _ ↦ (⟨0, hm⟩, ⟨0, hm⟩)⟩
      let T := doublePalindromeThirdTest m
      refine ⟨localTestToRandomizedDecisionTree T, ?_, ?_⟩
      · have hd := depth_localTestToRandomizedDecisionTree_le T
        have hcard : FinEnum.card (Fin 60 × Fin 2) = 120 := by
          rw [FinEnum.card_eq_fintypeCard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        exact hd.trans_eq hcard
      · have hmean (x : Fin (2 * m) → Bool) :
            (𝔼 p : Fin m × Fin m,
              ((if x (evenIdx p.1) then (1 : ℝ) else 0) -
                (if x (oddIdx p.2) then 1 else 0))) =
              evenDensity x - oddDensity x := by
          rw [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
            Fintype.card_fin, Nat.cast_mul]
          have hsub : (∑ a : Fin m, ∑ b : Fin m,
              ((if x (evenIdx a) then (1 : ℝ) else 0) - (if x (oddIdx b) then 1 else 0))) =
              (m : ℝ) * (evenOnes x : ℝ) - (m : ℝ) * (oddOnes x : ℝ) := by
            trans ∑ a : Fin m, ((m : ℝ) * (if x (evenIdx a) then (1 : ℝ) else 0) - (oddOnes x : ℝ))
            · refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, Finset.sum_boole]
              rfl
            · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rfl
          rw [hsub]
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          unfold evenDensity oddDensity
          field_simp [hm0]
        have hvar (x : Fin (2 * m) → Bool) :
            (𝔼 r : Fin 60 → Fin m × Fin m,
              ((∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℝ) else 0) -
                  (if x (oddIdx (r j).2) then 1 else 0))) -
                60 * (evenDensity x - oddDensity x)) ^ 2) ≤ 60 := by
          have hg : ∀ p : Fin m × Fin m,
              |((if x (evenIdx p.1) then (1 : ℝ) else 0) -
                (if x (oddIdx p.2) then 1 else 0))| ≤ 1 := by
            intro p
            cases x (evenIdx p.1) <;> cases x (oddIdx p.2) <;> norm_num
          have hv := expect_sq_sum_sub_mean_le 60
            (fun p : Fin m × Fin m ↦ (if x (evenIdx p.1) then (1 : ℝ) else 0) -
              (if x (oddIdx p.2) then 1 else 0)) hg
          rw [hmean x] at hv
          simpa using hv
        refine ⟨fun x hx ↦ ?_, fun x hfar ↦ ?_⟩
        · -- Completeness: evenDensity x = oddDensity x, so P(|S| ≥ 15) ≤ 60/225 < 1/3.
          rw [acceptProb_localTestToRandomizedDecisionTree]
          have hdens : evenDensity x - oddDensity x = 0 := by
            unfold evenDensity oddDensity
            rw [evenOnes_eq_oddOnes_of_doublePalindrome hx, sub_self]
          have hv := hvar x
          simp only [hdens, mul_zero, sub_zero] at hv
          have hfail : 1 - T.acceptProb x ≤ 60 / 225 := by
            have h1 : 1 - T.acceptProb x =
                𝔼 r : Fin 60 → Fin m × Fin m, if ¬ T.Passes x r then (1 : ℝ) else 0 := by
              rw [LocalTest.one_sub_acceptProb, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
              congr 1
              norm_cast
              congr 1
              ext r
              simp
            rw [h1]
            have hmarkov : (225 : ℝ) *
                (𝔼 r : Fin 60 → Fin m × Fin m, if ¬ T.Passes x r then (1 : ℝ) else 0) ≤ 60 := by
              rw [Finset.mul_expect]
              refine (Finset.expect_le_expect fun r _ ↦ ?_).trans hv
              by_cases hpass_r : T.Passes x r
              · simp only [hpass_r, not_true_eq_false, ↓reduceIte, mul_zero]
                exact sq_nonneg _
              · simp only [hpass_r, not_false_eq_true, ↓reduceIte, mul_one]
                have hge15 : (15 : ℤ) ≤
                    |∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℤ) else 0) -
                      (if x (oddIdx (r j).2) then 1 else 0))| := by
                  simp only [LocalTest.Passes, T, doublePalindromeThirdTest, Fin.isValue,
                    ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, not_lt] at hpass_r
                  exact hpass_r
                have hge15_r : (15 : ℝ) ≤
                    |∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℝ) else 0) -
                      (if x (oddIdx (r j).2) then 1 else 0))| := by
                  have hcast : ((∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℤ) else 0) -
                      (if x (oddIdx (r j).2) then 1 else 0)) : ℤ) : ℝ) =
                      ∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℝ) else 0) -
                        (if x (oddIdx (r j).2) then 1 else 0)) := by
                    push_cast
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    cases x (evenIdx (r j).1) <;> cases x (oddIdx (r j).2) <;> simp
                  rw [← hcast, ← Int.cast_abs]
                  exact_mod_cast hge15
                nlinarith [sq_abs (∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℝ) else 0) -
                  (if x (oddIdx (r j).2) then 1 else 0)))]
            linarith
          linarith
        · -- Soundness: |evenDensity x - oddDensity x| > 1/2, so |S| < 15 → |S - 60μ| > 15.
          rw [acceptProb_localTestToRandomizedDecisionTree]
          have hgap := half_lt_abs_density_sub_of_isFar_third hm hfar
          have hv := hvar x
          have hmarkov : (225 : ℝ) * T.acceptProb x ≤ 60 := by
            rw [LocalTest.acceptProb, Finset.mul_expect]
            refine (Finset.expect_le_expect fun r _ ↦ ?_).trans hv
            split_ifs with hpass_r
            · rw [mul_one]
              have hlt15 : |∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℤ) else 0) -
                  (if x (oddIdx (r j).2) then 1 else 0))| < 15 := by
                simpa only [LocalTest.Passes, T, doublePalindromeThirdTest, Fin.isValue,
                  ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] using hpass_r
              have hlt15_r : |∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℝ) else 0) -
                  (if x (oddIdx (r j).2) then 1 else 0))| < 15 := by
                have hcast : ((∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℤ) else 0) -
                    (if x (oddIdx (r j).2) then 1 else 0)) : ℤ) : ℝ) =
                    ∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℝ) else 0) -
                      (if x (oddIdx (r j).2) then 1 else 0)) := by
                  push_cast
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  cases x (evenIdx (r j).1) <;> cases x (oddIdx (r j).2) <;> simp
                rw [← hcast, ← Int.cast_abs]
                exact_mod_cast hlt15
              set S := ∑ j : Fin 60, ((if x (evenIdx (r j).1) then (1 : ℝ) else 0) -
                (if x (oddIdx (r j).2) then 1 else 0))
              set D := 60 * (evenDensity x - oddDensity x)
              have hD_gt : 30 < |D| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60)]
                linarith
              have hdiff_gt : 15 < |S - D| := by
                have htri := abs_sub_abs_le_abs_sub D S
                rw [abs_sub_comm D S] at htri
                linarith
              nlinarith [sq_abs (S - D)]
            · rw [mul_zero]
              exact sq_nonneg _
          linarith
  · -- Odd length: DoublePalindrome is empty, so 0-query constant-false tester succeeds.
    have hemp : DoublePalindrome (n := 2 * m + 1) = fun _ ↦ False := by
      funext x
      exact propext ⟨fun h ↦ not_doublePalindrome_of_odd (by omega) x h, False.elim⟩
    rw [hemp]
    obtain ⟨μ, hd, ht⟩ := exists_oneSidedTester_empty (ι := Fin (2 * m + 1)) (1 / 3)
    exact ⟨μ, hd.trans (Nat.zero_le 120), ht.toIsTester⟩

/-- Non-vacuity witness for `DoublePalindrome` and `IsFar DoublePalindrome (1 / 3)` on every
nonempty even length `2 * m` (`m ≥ 1`): the all-false string lies in `DoublePalindrome`, while the
alternating string `0101…01` is at relative distance `1/2 ≥ 1/3` from `DoublePalindrome`. -/
theorem exists_doublePalindrome_and_far_third {m : ℕ} (hm : 0 < m) :
    ∃ x y : Fin (2 * m) → Bool,
      DoublePalindrome x ∧ IsFar (DoublePalindrome (n := 2 * m)) (1 / 3) y := by
  let x : Fin (2 * m) → Bool := fun _ ↦ false
  let y : Fin (2 * m) → Bool := fun i ↦ decide (i.val % 2 = 1)
  refine ⟨x, y, ?_, ?_⟩
  · rw [doublePalindrome_iff_exists_split]
    exact ⟨⟨0, by omega⟩, fun i ↦ False.elim (Nat.not_lt_zero i.val i.isLt), fun _ ↦ rfl⟩
  · intro z hz
    have hpar := evenOnes_eq_oddOnes_of_doublePalindrome hz
    have hhd : m ≤ hammingDist y z := by
      have hev : #{a : Fin m | y (evenIdx a) ≠ z (evenIdx a)} = evenOnes z := by
        unfold evenOnes
        congr 1; ext a
        have heven : (evenIdx a).val % 2 = 0 := by simp [evenIdx]
        simp [y, heven]
      have hodd : #{b : Fin m | y (oddIdx b) ≠ z (oddIdx b)} = m - oddOnes z := by
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun b ↦ z (oddIdx b) = true)
        rw [Finset.card_univ, Fintype.card_fin] at hpart
        have heq : #{b : Fin m | y (oddIdx b) ≠ z (oddIdx b)} =
            #{b : Fin m | ¬ z (oddIdx b) = true} := by
          congr 1; ext b
          have hoddv : (oddIdx b).val % 2 = 1 := by simp [oddIdx]
          cases z (oddIdx b) <;> simp [y, hoddv]
        rw [heq]
        unfold oddOnes at hpar ⊢
        omega
      have hsum : hammingDist y z =
          #{a : Fin m | y (evenIdx a) ≠ z (evenIdx a)} +
          #{b : Fin m | y (oddIdx b) ≠ z (oddIdx b)} := by
        let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
          { toFun := Sum.elim evenIdx oddIdx
            invFun := fun i ↦ if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
              else .inr ⟨i.val / 2, by omega⟩
            left_inv := by
              rintro (a | b)
              · simp [evenIdx]
              · have h2 : (2 * b.val + 1) / 2 = b.val := by omega
                simp [oddIdx, h2]
            right_inv := by
              intro i
              by_cases h : i.val % 2 = 0
              · simp only [h, ↓reduceDIte, Sum.elim_inl]
                ext; dsimp [evenIdx]; omega
              · simp only [h, ↓reduceDIte, Sum.elim_inr]
                ext; dsimp [oddIdx]; omega }
        unfold hammingDist
        have h1 : #{i : Fin (2 * m) | y i ≠ z i} =
            ∑ i : Fin (2 * m), if y i ≠ z i then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
        rw [h1, ← Fintype.sum_equiv e
          (Sum.elim (fun a ↦ if y (evenIdx a) ≠ z (evenIdx a) then 1 else 0)
            (fun b ↦ if y (oddIdx b) ≠ z (oddIdx b) then 1 else 0))
          (fun i ↦ if y i ≠ z i then 1 else 0) (fun u ↦ by rcases u with a | b <;> rfl),
          Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        rw [Finset.sum_boole, Nat.cast_id, Finset.sum_boole, Nat.cast_id]
      have ho_le : oddOnes z ≤ m := by
        calc oddOnes z ≤ #(Finset.univ : Finset (Fin m)) := Finset.card_filter_le _ _
          _ = m := by simp
      omega
    rw [relHammingDist_eq_div, Fintype.card_fin]
    have hm_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hm_pos]
    have hhd_r : (m : ℝ) ≤ (hammingDist y z : ℝ) := by exact_mod_cast hhd
    push_cast
    linarith

end CslibFrontier.PropertyTesting.Tolerant
