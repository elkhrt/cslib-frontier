module

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Synthesis
public import Cslib.Computability.Circuit.Synthesis
public import CslibFrontier.Foundations.Data.Code.Justesen
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Assignment Testers, Composition, and Justesen-Code Robustization

This module defines Boolean assignment testers and robust assignment testers (PCPs of proximity for
Boolean circuits) and proves two fundamental structural theorems under standard Lean axioms:

* **Composition** (`compose_robust_assignment_testers`): composing two robust assignment testers
  with matching robustness and proximity parameters multiplies test counts and combines soundness
  errors via `ε₁ + ε₂ - ε₁ * ε₂`.
* **Robustization** (`robustization`): converting any assignment tester into a robust assignment
  tester by encoding auxiliary symbol blocks with an explicit `F₂`-linear systematic Justesen code
  (`sysJustesenEnc`, linear block length and relative distance `≥ 1 / 256`) and replicating Boolean
  variables across each block, yielding robustness `1 / (512 * ℓ)` with polynomial local-circuit
  overhead.

## Main definitions

* `CslibFrontier.Computability.PCP.circuitInstSize`: combined input-plus-gate size of a Boolean
  circuit.
* `CslibFrontier.Computability.PCP.hammingFrac`: normalized Hamming distance between functions on a
  finite domain.
* `CslibFrontier.Computability.PCP.sysJustesenEnc`: explicit `F₂`-linear systematic Justesen code
  encoder.
* `CslibFrontier.Computability.PCP.AssignmentTester`: nonadaptive Boolean circuit assignment
  tester.
* `CslibFrontier.Computability.PCP.RobustAssignmentTester`: robust Boolean circuit assignment
  tester.

## Main results

* `CslibFrontier.Computability.PCP.sysJustesenEnc_dist`: constant relative distance (`≥ 1 / 256`)
  of the systematic Justesen code.
* `CslibFrontier.Computability.PCP.synthesis_sysJustesenCheck`: explicit quadratic-size Boolean
  circuit synthesis for systematic Justesen codeword verification.
* `CslibFrontier.Computability.PCP.compose_robust_assignment_testers`: composition of two robust
  assignment testers.
* `CslibFrontier.Computability.PCP.robustization`: robustization of an assignment tester into a
  robust assignment tester with constant-factor alphabet blowup and robustness `1 / (512 * ℓ)`.
-/

public section

namespace CslibFrontier.Computability.PCP

open Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Code
open scoped BigOperators

section Preliminaries

/-- Combined input-plus-gate instance size `n + φ.size` of a Boolean circuit `φ`. -/
@[expose]
def circuitInstSize {n : ℕ} (φ : Circuit signature n 1) : ℕ :=
  n + φ.size

/-- Normalized Hamming distance `δ(f, g) = Pr_{x}[f x ≠ g x]` between functions on a finite type. -/
@[expose]
noncomputable def hammingFrac {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β) : ℝ :=
  (#(Finset.univ.filter fun x : α => f x ≠ g x) : ℝ) / (Fintype.card α : ℝ)

theorem hammingFrac_nonneg {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β) :
    0 ≤ hammingFrac f g := by
  unfold hammingFrac
  positivity

theorem hammingFrac_le_one {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β] (f g : α → β) :
    hammingFrac f g ≤ 1 := by
  unfold hammingFrac
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le _ _

theorem hammingFrac_comm {α β : Type*} [Fintype α] [DecidableEq β] (f g : α → β) :
    hammingFrac f g = hammingFrac g f := by
  unfold hammingFrac
  rw [show (Finset.univ.filter fun x : α => f x ≠ g x) =
      (Finset.univ.filter fun x : α => g x ≠ f x) by ext x; simp [ne_comm]]

theorem hammingFrac_self {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    hammingFrac f f = 0 := by
  simp [hammingFrac]

theorem hammingFrac_triangle {α β : Type*} [Fintype α] [DecidableEq β] (f g h : α → β) :
    hammingFrac f h ≤ hammingFrac f g + hammingFrac g h := by
  classical
  unfold hammingFrac
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (Finset.univ.filter fun x : α => f x ≠ h x) ⊆
      (Finset.univ.filter fun x : α => f x ≠ g x) ∪
      (Finset.univ.filter fun x : α => g x ≠ h x) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    by_contra hnot
    push Not at hnot
    exact hx (hnot.1.trans hnot.2)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  exact_mod_cast hcard

variable {n : ℕ}

/-- Synthesis of binary XOR from two already-available Boolean functions (`5` gates). -/
theorem synthesis_xor_of_mem {s : Set (BooleanFunction n)} {f g : BooleanFunction n}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis interpretation s {fun x => xor (f x) (g x)} 5 := by
  have h1 : Synthesis interpretation s {fun x => !f x} 1 := (Synthesis.of_mem hf).not
  have h2 : Synthesis interpretation s {fun x => !g x} 1 := (Synthesis.of_mem hg).not
  have h12 := h1.union h2
  have h3 : Synthesis interpretation (s ∪ ({fun x => !f x} ∪ {fun x => !g x}))
      {fun x => (f x && !g x) || (!f x && g x)} 3 := by
    have ha : Synthesis interpretation (s ∪ ({fun x => !f x} ∪ {fun x => !g x}))
        {fun x => f x && !g x} 1 :=
      (Synthesis.of_mem (Set.mem_union_left _ hf)).and
        (Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_right _ rfl)))
    have hb : Synthesis interpretation (s ∪ ({fun x => !f x} ∪ {fun x => !g x}))
        {fun x => !f x && g x} 1 :=
      (Synthesis.of_mem (Set.mem_union_right _ (Set.mem_union_left _ rfl))).and
        (Synthesis.of_mem (Set.mem_union_left _ hg))
    exact ha.or hb
  have heq : (fun x => (f x && !g x) || (!f x && g x)) = (fun x => xor (f x) (g x)) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [← heq]
  exact h12.trans h3

/-- Synthesis of Boolean equality (`XNOR`) from two available functions (`6` gates). -/
theorem synthesis_beq_of_mem {s : Set (BooleanFunction n)} {f g : BooleanFunction n}
    (hf : f ∈ s) (hg : g ∈ s) :
    Synthesis interpretation s {fun x => f x == g x} 6 := by
  have heq : (fun x => !(xor (f x) (g x))) = (fun x => f x == g x) := by
    funext x; cases f x <;> cases g x <;> rfl
  rw [← heq]
  exact (synthesis_xor_of_mem hf hg).not


end Preliminaries

section SystematicJustesen

/-- Minimal scale `s ≥ 1` such that `w ≤ (16 * s) * 2 ^ (16 * s - 1)`. -/
def justesenScale (w : ℕ) : ℕ :=
  Nat.find (⟨w + 1, Nat.succ_pos w, by
    have h1 : w ≤ 2 ^ w := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ w ≤ 2 ^ (16 * (w + 1) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (16 * (w + 1) - 1) ≤ (16 * (w + 1)) * 2 ^ (16 * (w + 1) - 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega⟩ : ∃ s : ℕ, 1 ≤ s ∧ w ≤ (16 * s) * 2 ^ (16 * s - 1))

theorem justesenScale_pos (w : ℕ) : 1 ≤ justesenScale w :=
  (Nat.find_spec (show ∃ s : ℕ, 1 ≤ s ∧ w ≤ (16 * s) * 2 ^ (16 * s - 1) from
    ⟨w + 1, Nat.succ_pos w, by
      have h1 : w ≤ 2 ^ w := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ w ≤ 2 ^ (16 * (w + 1) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (16 * (w + 1) - 1) ≤ (16 * (w + 1)) * 2 ^ (16 * (w + 1) - 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega⟩)).1

theorem le_justesenCapacity (w : ℕ) :
    w ≤ (16 * justesenScale w) * 2 ^ (16 * justesenScale w - 1) :=
  (Nat.find_spec (show ∃ s : ℕ, 1 ≤ s ∧ w ≤ (16 * s) * 2 ^ (16 * s - 1) from
    ⟨w + 1, Nat.succ_pos w, by
      have h1 : w ≤ 2 ^ w := Nat.le_of_lt Nat.lt_two_pow_self
      have h2 : 2 ^ w ≤ 2 ^ (16 * (w + 1) - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (16 * (w + 1) - 1) ≤ (16 * (w + 1)) * 2 ^ (16 * (w + 1) - 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega⟩)).2

/-- Field bit-degree `b = 16 * justesenScale w ≥ 16`. -/
def justesenDeg (w : ℕ) : ℕ := 16 * justesenScale w

theorem justesenDeg_ne_zero (w : ℕ) : justesenDeg w ≠ 0 := by
  have := justesenScale_pos w
  unfold justesenDeg; omega

/-- Coordinate type of the `F₂`-linear Justesen parity block for `w`-bit messages. -/
abbrev JustesenCoord (w : ℕ) : Type :=
  (BinaryField (justesenDeg w))ˣ × (Fin 2 × Fin (justesenDeg w))

/-- Parity block length `L(w) = (2^b - 1) * (2 * b) = Θ(w + 1)`. -/
noncomputable def justesenParityLen (w : ℕ) : ℕ :=
  Fintype.card (JustesenCoord w)

/-- Systematic codeword length `w + L(w) = Θ(w + 1)`. -/
@[expose]
noncomputable def sysJustesenLen (w : ℕ) : ℕ :=
  w + justesenParityLen w

theorem justesenParityLen_bounds (w : ℕ) :
    w ≤ justesenParityLen w ∧ justesenParityLen w ≤ 2097120 * (w + 1) := by
  set s := justesenScale w
  have hs1 : 1 ≤ s := justesenScale_pos w
  have hcap := le_justesenCapacity w
  have hcard : justesenParityLen w = (2 ^ (16 * s) - 1) * (32 * s) := by
    unfold justesenParityLen JustesenCoord justesenDeg
    rw [Fintype.card_prod, Fintype.card_units, BinaryField.card (by omega),
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  rw [hcard]
  constructor
  · refine hcap.trans ?_
    have hpow : 2 ^ (16 * s - 1) ≤ 2 ^ (16 * s) - 1 := by
      have h2 : 2 ^ (16 * s) = 2 * 2 ^ (16 * s - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hpos : 1 ≤ 2 ^ (16 * s - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hmul : 16 * s ≤ 32 * s := by omega
    calc (16 * s) * 2 ^ (16 * s - 1) ≤ (32 * s) * (2 ^ (16 * s) - 1) :=
          Nat.mul_le_mul hmul hpow
      _ = (2 ^ (16 * s) - 1) * (32 * s) := mul_comm _ _
  · by_cases hs_eq : s = 1
    · rw [hs_eq]
      have hval : (2 ^ (16 * 1) - 1) * (32 * 1) = 2097120 := by decide
      rw [hval]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos w)
    · have hs2 : 2 ≤ s := by omega
      have hmin : ¬ (1 ≤ s - 1 ∧ w ≤ (16 * (s - 1)) * 2 ^ (16 * (s - 1) - 1)) :=
        Nat.find_min (show ∃ s : ℕ, 1 ≤ s ∧ w ≤ (16 * s) * 2 ^ (16 * s - 1) from
          ⟨w + 1, Nat.succ_pos w, by
            have h1 : w ≤ 2 ^ w := Nat.le_of_lt Nat.lt_two_pow_self
            have h2 : 2 ^ w ≤ 2 ^ (16 * (w + 1) - 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have h3 : 2 ^ (16 * (w + 1) - 1) ≤ (16 * (w + 1)) * 2 ^ (16 * (w + 1) - 1) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega⟩) (by omega : s - 1 < s)
      have hlt : (16 * (s - 1)) * 2 ^ (16 * (s - 1) - 1) < w := by
        have h1 : 1 ≤ s - 1 := by omega
        by_contra hle; exact hmin ⟨h1, not_lt.mp hle⟩
      have hpow : 2 ^ (16 * s) = 2 ^ 17 * 2 ^ (16 * (s - 1) - 1) := by
        rw [← pow_add]; congr 1; omega
      have h32 : 32 * s ≤ 4 * (16 * (s - 1)) := by omega
      calc (2 ^ (16 * s) - 1) * (32 * s)
          ≤ 2 ^ (16 * s) * (32 * s) := Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
        _ ≤ (2 ^ 17 * 2 ^ (16 * (s - 1) - 1)) * (4 * (16 * (s - 1))) := by
            rw [hpow]; exact Nat.mul_le_mul_left _ h32
        _ = 524288 * ((16 * (s - 1)) * 2 ^ (16 * (s - 1) - 1)) := by ring
        _ ≤ 524288 * w := Nat.mul_le_mul_left _ hlt.le
        _ ≤ 2097120 * (w + 1) := by omega

/-- `F₂`-linear Justesen parity encoder `Fin w → Bool ↦ JustesenCoord w → Bool`. -/
noncomputable def justesenParity (w : ℕ) (x : Fin w → Bool) : JustesenCoord w → Bool :=
  let b := justesenDeg w
  let K := 2 ^ (b - 1)
  let φ := BinaryField.equivBits (justesenDeg_ne_zero w)
  let P : Polynomial (BinaryField b) :=
    ∑ i : Fin K, Polynomial.C (φ.symm fun j : Fin b =>
      if h : (finProdFinEquiv (i, j) : ℕ) < w then x ⟨(finProdFinEquiv (i, j) : ℕ), h⟩ else false) *
      Polynomial.X ^ i.1
  justesen φ (fun u => P.eval (u : BinaryField b))

private theorem justesenParity_xor (w : ℕ) (x y : Fin w → Bool) (c : JustesenCoord w) :
    justesenParity w (fun i => xor (x i) (y i)) c =
      xor (justesenParity w x c) (justesenParity w y c) := by
  set b := justesenDeg w
  set K := 2 ^ (b - 1)
  let φ := BinaryField.equivBits (justesenDeg_ne_zero w)
  let mkPoly (v : Fin w → Bool) : Polynomial (BinaryField b) :=
    ∑ i : Fin K, Polynomial.C (φ.symm fun j : Fin b =>
      if h : (finProdFinEquiv (i, j) : ℕ) < w then v ⟨(finProdFinEquiv (i, j) : ℕ), h⟩ else false) *
      Polynomial.X ^ i.1
  have hpoly_sub : mkPoly (fun i => xor (x i) (y i)) = mkPoly x - mkPoly y := by
    dsimp only [mkPoly]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, ← map_sub, ← map_sub]
    congr 2
    apply congrArg φ.symm
    funext j
    change (if h : (finProdFinEquiv (i, j) : ℕ) < w then xor (x ⟨_, h⟩) (y ⟨_, h⟩) else false) =
      xor (if h : (finProdFinEquiv (i, j) : ℕ) < w then x ⟨_, h⟩ else false)
          (if h : (finProdFinEquiv (i, j) : ℕ) < w then y ⟨_, h⟩ else false)
    split_ifs <;> simp
  unfold justesenParity
  change justesen φ (fun u => (mkPoly (fun i => xor (x i) (y i))).eval (u : BinaryField b)) c = _
  rw [hpoly_sub]
  rcases c with ⟨u, hj⟩
  change wozencraft φ u ((mkPoly x - mkPoly y).eval (u : BinaryField b)) hj = _
  rw [Polynomial.eval_sub, wozencraft_sub]
  rfl

private theorem justesenParity_zero (w : ℕ) (c : JustesenCoord w) :
    justesenParity w (fun _ => false) c = false := by
  have h := justesenParity_xor w (fun _ => false) (fun _ => false) c
  have hxor : (fun _ : Fin w => xor false false) = fun _ => false := by funext _; rfl
  rw [hxor] at h
  cases hc : justesenParity w (fun _ => false) c <;> simp [hc] at h ⊢

/-- Linearity expansion of each parity bit as an XOR of input bits `x i`. -/
private theorem justesenParity_eq_xor_basis (w : ℕ) (x : Fin w → Bool) (c : JustesenCoord w) :
    justesenParity w x c =
      (List.finRange w).foldl (fun acc i =>
        xor acc (x i && justesenParity w (fun j => decide (j = i)) c)) false := by
  have hrec : ∀ k (hk : k ≤ w),
      justesenParity w (fun j => if j.1 < k then x j else false) c =
        ((List.finRange w).take k).foldl (fun acc i =>
          xor acc (x i && justesenParity w (fun j => decide (j = i)) c)) false := by
    intro k
    induction k with
    | zero =>
      intro _; simpa using justesenParity_zero w c
    | succ k ih =>
      intro hk
      have htake : (List.finRange w).take (k + 1) =
          (List.finRange w).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih (by omega)]
      have hsplit : (fun j : Fin w => if j.1 < k + 1 then x j else false) =
          fun j : Fin w => xor (if j.1 < k then x j else false)
            (if j = ⟨k, by omega⟩ then x ⟨k, by omega⟩ else false) := by
        funext j
        by_cases hjk : j.1 < k
        · have hne : j ≠ ⟨k, by omega⟩ := fun h => by rw [h] at hjk; exact Nat.lt_irrefl k hjk
          have hlt1 : j.1 < k + 1 := by omega
          simp [hjk, hne, hlt1]
        · by_cases hjeq : j.1 = k
          · have heq : j = ⟨k, by omega⟩ := Fin.ext hjeq
            rw [heq]; simp
          · have hne : j ≠ ⟨k, by omega⟩ := fun h => hjeq (congrArg Fin.val h)
            have hnlt1 : ¬ j.1 < k + 1 := by omega
            simp [hjk, hne, hnlt1]
      rw [hsplit, justesenParity_xor]
      congr 1
      cases hxk : x ⟨k, by omega⟩
      · simpa [hxk] using justesenParity_zero w c
      · simp
  have hfinal := hrec w le_rfl
  have hlhs : (fun j : Fin w => if j.1 < w then x j else false) = x := by
    funext j; simp [j.2]
  have hrhs : (List.finRange w).take w = List.finRange w := by simp
  rwa [hlhs, hrhs] at hfinal

/-- Distance bound for `justesenParity`: distinct `w`-bit strings differ on at least
`justesenParityLen w / 128` parity coordinates. -/
theorem justesenParity_dist {w : ℕ} {x y : Fin w → Bool} (hne : x ≠ y) :
    justesenParityLen w ≤ 128 * hammingDist (justesenParity w x) (justesenParity w y) := by
  set b := justesenDeg w
  set K := 2 ^ (b - 1)
  let φ := BinaryField.equivBits (justesenDeg_ne_zero w)
  let mkPoly (v : Fin w → Bool) : Polynomial (BinaryField b) :=
    ∑ i : Fin K, Polynomial.C (φ.symm fun j : Fin b =>
      if h : (finProdFinEquiv (i, j) : ℕ) < w then v ⟨(finProdFinEquiv (i, j) : ℕ), h⟩ else false) *
      Polynomial.X ^ i.1
  have hdeg : ∀ v, mkPoly v ∈ Polynomial.degreeLT (BinaryField b) K := fun v => by
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Polynomial.mem_degreeLT, Polynomial.C_mul_X_pow_eq_monomial]
    exact (Polynomial.degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
  have hmem : ∀ v, justesenParity w v ∈ justesenCode φ K := fun v =>
    ⟨_, eval_mem_reedSolomon _ (Polynomial.mem_degreeLT.mp (hdeg v)), rfl⟩
  have hcode_ne : justesenParity w x ≠ justesenParity w y := by
    intro heq
    have heval := justesen_injective φ heq
    have hpeq : mkPoly x = mkPoly y := by
      by_contra hne_p
      set diff := mkPoly x - mkPoly y
      have hdiff0 : diff ≠ 0 := sub_ne_zero.mpr hne_p
      have hsub_mem := (Polynomial.degreeLT (BinaryField b) K).sub_mem (hdeg x) (hdeg y)
      have hdeg_lt : diff.natDegree < K := by
        have hlt := Polynomial.mem_degreeLT.mp hsub_mem
        rw [Polynomial.degree_eq_natDegree hdiff0] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      have hroots : Finset.univ.image (Units.val : (BinaryField b)ˣ → BinaryField b) ⊆
          diff.roots.toFinset := by
        intro z hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff0, Polynomial.IsRoot,
          Polynomial.eval_sub, congrFun heval u, sub_self]
      have hcard := (Finset.card_le_card hroots).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' diff))
      rw [Finset.card_image_of_injective _ Units.val_injective, Finset.card_univ,
        Fintype.card_units, BinaryField.card (justesenDeg_ne_zero w)] at hcard
      have hK_le : K ≤ 2 ^ b - 1 := by
        have h2 : 2 ^ b = 2 * K := by
          dsimp only [K]
          rw [← pow_succ', Nat.sub_add_cancel
            (by have := justesenScale_pos w; unfold b justesenDeg; omega)]
        have hpos : 1 ≤ K := Nat.one_le_pow _ 2 (by decide)
        omega
      have hb_eq : 2 ^ b = 2 ^ justesenDeg w := rfl
      omega
    apply hne
    funext idx
    have hcap : w ≤ b * K := le_justesenCapacity w
    have hlt_cap : idx.1 < K * b := by
      rw [mul_comm]
      exact lt_of_lt_of_le idx.2 hcap
    obtain ⟨⟨i, j⟩, hij⟩ := (finProdFinEquiv (m := K) (n := b)).surjective ⟨idx.1, hlt_cap⟩
    have hcoeff := congrArg (fun p : Polynomial (BinaryField b) => p.coeff i.1) hpeq
    have hget : ∀ v, (mkPoly v).coeff i.1 =
        φ.symm (fun j' : Fin b =>
          if h : (finProdFinEquiv (i, j') : ℕ) < w then v ⟨(finProdFinEquiv (i, j') : ℕ), h⟩
          else false) := fun v => by
      dsimp only [mkPoly]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · simp
      · intro i' _ hne'
        have : i.1 ≠ i'.1 := fun h => hne' (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hget x, hget y] at hcoeff
    have hbits := congrFun (φ.symm.injective hcoeff) j
    have hij_val : (finProdFinEquiv (i, j) : ℕ) = idx.1 := congrArg Fin.val hij
    simpa [hij_val, idx.2] using hbits
  have hd := minDist_le_hammingDist (hmem x) (hmem y) hcode_ne
  have h := card_le_mul_minDist_justesenCode (justesenScale_pos w) φ
  refine Nat.cast_le.mp (h.trans ?_)
  rw [Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact hd

/-- Systematic `F₂`-linear Justesen codeword of `x : Fin w → Bool`, of length
`sysJustesenLen w = w + justesenParityLen w`: the first `w` bits are `x` itself, followed by
`justesenParity w x`. -/
noncomputable def sysJustesenEnc (w : ℕ) (x : Fin w → Bool) : Fin (sysJustesenLen w) → Bool :=
  fun k =>
    if hk : k.1 < w then x ⟨k.1, hk⟩
    else justesenParity w x ((Fintype.equivFin (JustesenCoord w)).symm ⟨k.1 - w, by
      have hk2 : k.1 < w + Fintype.card (JustesenCoord w) := k.2
      omega⟩)

/-- Systematic prefix property: the first `w` bits of `sysJustesenEnc w x` equal `x`. -/
theorem sysJustesenEnc_prefix {w : ℕ} (x : Fin w → Bool) (i : Fin w)
    {h : w ≤ sysJustesenLen w} :
    sysJustesenEnc w x (Fin.castLE h i) = x i := by
  unfold sysJustesenEnc
  simp only [Fin.val_castLE, i.2, dite_true, Fin.eta]

theorem sysJustesenEnc_dist {w : ℕ} {x y : Fin w → Bool} (hne : x ≠ y) :
    sysJustesenLen w ≤ 256 * hammingDist (sysJustesenEnc w x) (sysJustesenEnc w y) := by
  have hp := justesenParity_dist hne
  have hlen := (justesenParityLen_bounds w).1
  have hle_hd : hammingDist (justesenParity w x) (justesenParity w y) ≤
      hammingDist (sysJustesenEnc w x) (sysJustesenEnc w y) := by
    let e := Fintype.equivFin (JustesenCoord w)
    refine Finset.card_le_card_of_injOn
      (fun c : JustesenCoord w => (⟨w + (e c).1, by
        have := (e c).2; unfold sysJustesenLen justesenParityLen at *; omega⟩ :
        Fin (sysJustesenLen w))) ?_ ?_
    · intro c hc
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      have hnot : ¬ w + (e c).1 < w := by omega
      simp only [sysJustesenEnc, hnot, dite_false]
      have hidx : (⟨w + (e c).1 - w, by
          have := (e c).2; omega⟩ :
          Fin (Fintype.card (JustesenCoord w))) = e c := Fin.ext (by dsimp only; omega)
      rw [hidx, Equiv.symm_apply_apply]
      exact hc
    · intro c₁ _ c₂ _ heq
      have hval := congrArg Fin.val heq
      exact e.injective (Fin.ext (by dsimp only at hval; omega))
  have hsys : sysJustesenLen w = w + justesenParityLen w := rfl
  omega

/-- Synthesize the systematic Justesen validity check `decide (z = sysJustesenEnc w (z[0..w]))`
in `≤ (5 * w + 8) * justesenParityLen w + 1` Boolean gates. -/
theorem synthesis_sysJustesenCheck {n w : ℕ} {s : Set (BooleanFunction n)}
    (Z : Fin (sysJustesenLen w) → BooleanFunction n) (hZ : Set.range Z ⊆ s) :
    Synthesis interpretation s
      {fun x => decide (∀ k : Fin (sysJustesenLen w),
        Z k x = sysJustesenEnc w (fun i : Fin w => Z ⟨i.1, by unfold sysJustesenLen; omega⟩ x) k)}
      (justesenParityLen w * (5 * w + 8) + 1) := by
  let e := Fintype.equivFin (JustesenCoord w)
  have hsys_eq : sysJustesenLen w = w + Fintype.card (JustesenCoord w) := rfl
  -- For each parity coordinate `j`, synthesize `Z (w + j) == parity_j`.
  have hcoord : ∀ j : Fin (Fintype.card (JustesenCoord w)),
      Synthesis interpretation s
        {fun x => Z ⟨w + j.1, by omega⟩ x ==
          justesenParity w (fun i : Fin w => Z ⟨i.1, by unfold sysJustesenLen; omega⟩ x)
            (e.symm j)}
        (5 * w + 7) := by
    intro j
    have hfold : ∀ L : List (Fin w),
        Synthesis interpretation s
          {fun x => L.foldl (fun acc i =>
            xor acc (Z ⟨i.1, by unfold sysJustesenLen; omega⟩ x &&
              justesenParity w (fun j' => decide (j' = i)) (e.symm j))) false}
          (5 * L.length + 1) := by
      intro L
      induction L using List.reverseRecOn with
      | nil => exact Synthesis.const false
      | append_singleton L i ih =>
        let prevFn : BooleanFunction n := fun x => L.foldl (fun acc i' =>
          xor acc (Z ⟨i'.1, by unfold sysJustesenLen; omega⟩ x &&
            justesenParity w (fun j' => decide (j' = i')) (e.symm j))) false
        have hstep : (fun x => (L ++ [i]).foldl (fun acc i' =>
            xor acc (Z ⟨i'.1, by unfold sysJustesenLen; omega⟩ x &&
              justesenParity w (fun j' => decide (j' = i')) (e.symm j))) false) =
            (fun x => xor (prevFn x)
              (Z ⟨i.1, by unfold sysJustesenLen; omega⟩ x &&
                justesenParity w (fun j' => decide (j' = i)) (e.symm j))) := by
          funext x
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hstep, List.length_append, List.length_singleton]
        cases hbit : justesenParity w (fun j' => decide (j' = i)) (e.symm j)
        · simp only [Bool.and_false, Bool.xor_false]
          exact ih.mono Set.Subset.rfl Set.Subset.rfl (by omega)
        · simp only [Bool.and_true]
          have hZ_i : Z ⟨i.1, by unfold sysJustesenLen; omega⟩ ∈ s := hZ ⟨_, rfl⟩
          have hxor := synthesis_xor_of_mem (s := s ∪ {prevFn})
            (Set.mem_union_right s (Set.mem_singleton prevFn)) (Set.mem_union_left {prevFn} hZ_i)
          exact (ih.trans hxor).mono Set.Subset.rfl Set.Subset.rfl (by omega)
    have hpar := hfold (List.finRange w)
    rw [List.length_finRange] at hpar
    let parFn : BooleanFunction n := fun x =>
      justesenParity w (fun i : Fin w => Z ⟨i.1, by unfold sysJustesenLen; omega⟩ x) (e.symm j)
    have hpar_eq : (fun x => (List.finRange w).foldl (fun acc i =>
        xor acc (Z ⟨i.1, by unfold sysJustesenLen; omega⟩ x &&
          justesenParity w (fun j' => decide (j' = i)) (e.symm j))) false) = parFn := by
      funext x; exact (justesenParity_eq_xor_basis w _ (e.symm j)).symm
    rw [hpar_eq] at hpar
    have hbeq := synthesis_beq_of_mem (s := s ∪ {parFn})
      (Set.mem_union_left {parFn} (hZ ⟨⟨w + j.1, by omega⟩, rfl⟩))
      (Set.mem_union_right s (Set.mem_singleton parFn))
    exact (hpar.trans hbeq).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  have hall := Synthesis.forall_mem (s := s)
    (Finset.univ : Finset (Fin (Fintype.card (JustesenCoord w))))
    (fun j x => Z ⟨w + j.1, by omega⟩ x ==
      justesenParity w (fun i : Fin w => Z ⟨i.1, by unfold sysJustesenLen; omega⟩ x) (e.symm j))
    (fun _ => 5 * w + 7) (fun j _ => hcoord j)
  refine hall.mono Set.Subset.rfl ?_ ?_
  · intro f hf
    rw [Set.mem_singleton_iff] at hf ⊢
    subst hf
    funext x
    simp only [Finset.mem_univ, true_implies, beq_iff_eq]
    refine decide_eq_decide.mpr ⟨fun h j => ?_, fun h k => ?_⟩
    · have hk := h ⟨w + j.1, by omega⟩
      unfold sysJustesenEnc at hk
      have hnot : ¬ w + j.1 < w := by omega
      simp only [hnot, dite_false] at hk
      have hidx : (⟨w + j.1 - w, by have := j.2; omega⟩ :
          Fin (Fintype.card (JustesenCoord w))) = j := Fin.ext (by dsimp only; omega)
      rw [hidx] at hk
      exact hk
    · unfold sysJustesenEnc
      by_cases hk : k.1 < w
      · simp [hk]
      · simp only [hk, dite_false]
        have hk_sub : k.1 - w < Fintype.card (JustesenCoord w) := by have := k.2; omega
        have hk_eq : k = ⟨w + (k.1 - w), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hj := h ⟨k.1 - w, hk_sub⟩
        rw [← hk_eq] at hj
        exact hj
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hlen_eq : justesenParityLen w = Fintype.card (JustesenCoord w) := rfl
    rw [← hlen_eq]

/-- Synthesize checking that all `w'` bits in a block are equal (`8 * w' + 1` gates). -/
theorem synthesis_allEqual {n w' : ℕ} (hw' : 1 ≤ w') {s : Set (BooleanFunction n)}
    (Z : Fin w' → BooleanFunction n) (hZ : Set.range Z ⊆ s) :
    Synthesis interpretation s
      {fun x => decide (∀ b : Fin w', Z b x = Z ⟨0, hw'⟩ x)} (8 * w' + 1) := by
  have hall := Synthesis.forall_mem (s := s)
    (Finset.univ : Finset (Fin w'))
    (fun b x => Z b x == Z ⟨0, hw'⟩ x)
    (fun _ => 6)
    (fun b _ => synthesis_beq_of_mem (hZ ⟨b, rfl⟩) (hZ ⟨⟨0, hw'⟩, rfl⟩))
  refine hall.mono Set.Subset.rfl ?_ ?_
  · intro f hf
    rw [Set.mem_singleton_iff] at hf ⊢
    subst hf
    funext x
    simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

private theorem synthesis_of_program_wires {n k g : ℕ} {s : Set (BooleanFunction n)}
    (p : Program signature k g) (W : Fin k → BooleanFunction n) (hW : Set.range W ⊆ s) :
    Synthesis interpretation s
      (Set.range fun j : Fin g => fun x => p.eval interpretation (fun i => W i x) j) g := by
  induction p with
  | empty =>
    have hemp : (Set.range fun j : Fin 0 => fun x =>
        (Program.empty : Program signature k 0).eval interpretation (fun i => W i x) j) = ∅ := by
      ext f; simp
    rw [hemp]
    exact Synthesis.of_subset (Set.empty_subset _)
  | @gate g' p line ih =>
    set prevS := Set.range fun j : Fin g' => fun x => p.eval interpretation (fun i => W i x) j
    let args : Fin (signature.Arity line.op) → BooleanFunction n := fun i x =>
      Wire.elim (fun a => W a x) (p.eval interpretation (fun a => W a x)) (line.wires i)
    have hargs : ∀ i, args i ∈ s ∪ prevS := fun i => by
      dsimp only [args]
      cases line.wires i with
      | input idx => exact Set.mem_union_left _ (hW ⟨idx, rfl⟩)
      | gate prev => exact Set.mem_union_right _ ⟨prev, rfl⟩
    have hgate := Synthesis.gate (I := interpretation) (s := s ∪ prevS) line.op args hargs
    refine (ih.comp hgate).mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    cases j using Fin.lastCases with
    | last =>
      refine Set.mem_union_right _ (Set.mem_singleton_iff.mpr (funext fun x => ?_))
      dsimp only
      rw [Program.eval_gate_last, Line.eval]
      rfl
    | cast j' =>
      exact Set.mem_union_left _ ⟨j', funext fun x => (Program.eval_gate_castSucc _ _ _ _ _).symm⟩

/-- Synthesize a circuit `C : Circuit signature k 1` from wire functions
`W : Fin k → BooleanFunction n` in `s`, using at most `C.size` gates. -/
theorem synthesis_of_circuit_wires {n k : ℕ} {s : Set (BooleanFunction n)}
    (C : Circuit signature k 1) (W : Fin k → BooleanFunction n) (hW : Set.range W ⊆ s) :
    Synthesis interpretation s {fun x => C.eval interpretation (fun i => W i x) 0} C.size := by
  have hall := synthesis_of_program_wires C.program W hW
  change Synthesis interpretation s
    {fun x => C.program.trace interpretation (fun i => W i x) (C.outputs 0)} C.size
  cases C.outputs 0 with
  | input idx =>
    exact (Synthesis.of_mem (hW ⟨idx, rfl⟩)).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
  | gate prev =>
    exact hall.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ⟨prev, rfl⟩) le_rfl

end SystematicJustesen

section AssignmentTesterDefs

/-- An assignment `σ : Fin n → Bool` is `δ`-far from every satisfying assignment of `φ`.
When `φ` is unsatisfiable, every `σ` satisfies `IsFarFromSat φ δ σ` vacuously. -/
@[expose]
def IsFarFromSat {n : ℕ} (φ : Circuit signature n 1) (δ : ℝ) (σ : Fin n → Bool) : Prop :=
  ∀ σ' : Fin n → Bool, φ.eval interpretation σ' 0 = true → δ ≤ hammingFrac σ σ'

/-- Variable queried by a slot of a local test circuit `ψ_i`: an input Boolean variable (`X`), an
auxiliary Boolean variable (`Y_bool`, replicated across its `w`-bit block), or an auxiliary
`w`-bit symbol variable (`Y_sym`). -/
inductive ATVar (n numAuxBool numAuxSym : ℕ) where
  | inp (x : Fin n)
  | auxBool (y : Fin numAuxBool)
  | auxSym (y : Fin numAuxSym)

/-- The system of `R` local Boolean circuits `{ψ₁, …, ψ_R}` produced by an assignment tester on an
`n`-input Boolean circuit. Each `ψ_i` reads `ℓ` variables from `X ∪ Y_bool ∪ Y_sym`, presented as
`ℓ` blocks of `w` bits (`ℓ * w` Boolean input wires), and has gate size `≤ s`. -/
structure AssignmentTesterSystem (n R s ℓ w : ℕ) where
  /-- Number of auxiliary Boolean variables. -/
  numAuxBool : ℕ
  /-- Number of auxiliary `w`-bit symbol variables. -/
  numAuxSym : ℕ
  /-- The `ℓ` variables queried by test `i : Fin R`. -/
  vars : Fin R → Fin ℓ → ATVar n numAuxBool numAuxSym
  /-- The Boolean decision circuit `ψ_i` on `ℓ * w` input wires. -/
  circuit : Fin R → Circuit signature (ℓ * w) 1
  /-- Each local circuit has size at most `s` (`ℓ * w + (circuit i).size ≤ s`). -/
  size_le : ∀ i, circuitInstSize (circuit i) ≤ s

namespace AssignmentTesterSystem

/-- Auxiliary assignment `(τ_b, τ_s)` for an `AssignmentTesterSystem`. -/
abbrev AuxAssign {n R s ℓ w : ℕ} (Ψ : AssignmentTesterSystem n R s ℓ w) : Type :=
  (Fin Ψ.numAuxBool → Bool) × (Fin Ψ.numAuxSym → (Fin w → Bool))

/-- Restricted local view `(σ ∪ τ)|_{Vars(ψ_i)}` as an `ℓ * w`-bit input to `ψ_i`. Each Boolean
variable (`X` or `Y_bool`) is replicated across all `w` bits of its block. -/
@[expose]
def localView {n R s ℓ w : ℕ} (Ψ : AssignmentTesterSystem n R s ℓ w)
    (σ : Fin n → Bool) (τ : Ψ.AuxAssign) (i : Fin R) : Fin (ℓ * w) → Bool :=
  fun k =>
    let p := finProdFinEquiv.symm k
    match Ψ.vars i p.1 with
    | ATVar.inp x => σ x
    | ATVar.auxBool y => τ.1 y
    | ATVar.auxSym y => τ.2 y p.2

/-- Local test `i` accepts `(σ, τ)` iff `ψ_i` evaluates to `true` on `localView σ τ i`. -/
@[expose]
def accepts {n R s ℓ w : ℕ} (Ψ : AssignmentTesterSystem n R s ℓ w)
    (σ : Fin n → Bool) (τ : Ψ.AuxAssign) (i : Fin R) : Bool :=
  (Ψ.circuit i).eval interpretation (Ψ.localView σ τ i) 0

end AssignmentTesterSystem

/-- A Boolean circuit assignment tester (PCP of proximity) with
parameters `(R, s, ℓ, δ, ε, w)` parameterized by `m = circuitInstSize φ = n + φ.size`. -/
structure AssignmentTester (R s ℓ w : ℕ → ℕ) (δ ε : ℕ → ℝ) where
  /-- Reduction outputting the local circuit system for each Boolean circuit `φ`. -/
  reduce : ∀ {n : ℕ} (φ : Circuit signature n 1),
    AssignmentTesterSystem n (R (circuitInstSize φ)) (s (circuitInstSize φ))
      (ℓ (circuitInstSize φ)) (w (circuitInstSize φ))
  /-- Non-degeneracy: `R(m) ≥ 1`, `ℓ(m) ≥ 1`, `w(m) ≥ 1`. -/
  R_pos : ∀ m, 1 ≤ R m
  ℓ_pos : ∀ m, 1 ≤ ℓ m
  w_pos : ∀ m, 1 ≤ w m
  /-- Completeness: every satisfying `σ` of `φ` extends to `τ` satisfying all `ψ_i`. -/
  completeness : ∀ {n : ℕ} (φ : Circuit signature n 1) (σ : Fin n → Bool),
    φ.eval interpretation σ 0 = true →
    ∃ τ : (reduce φ).AuxAssign, ∀ i, (reduce φ).accepts σ τ i = true
  /-- Soundness: if `σ` is `δ(m)`-far from every satisfying assignment of `φ`, then for every
  `τ`, at least a `(1 - ε(m))`-fraction of tests reject. -/
  soundness : ∀ {n : ℕ} (φ : Circuit signature n 1) (σ : Fin n → Bool),
    IsFarFromSat φ (δ (circuitInstSize φ)) σ →
    ∀ τ : (reduce φ).AuxAssign,
      (1 - ε (circuitInstSize φ)) * (R (circuitInstSize φ) : ℝ) ≤
        (#(Finset.univ.filter fun i => (reduce φ).accepts σ τ i = false) : ℝ)

/-- A robust Boolean circuit assignment tester with
parameters `(R, s, ℓ, δ, ε, w, ρ)`. -/
structure RobustAssignmentTester (R s ℓ w : ℕ → ℕ) (δ ε ρ : ℕ → ℝ) where
  /-- Reduction outputting the local circuit system for each Boolean circuit `φ`. -/
  reduce : ∀ {n : ℕ} (φ : Circuit signature n 1),
    AssignmentTesterSystem n (R (circuitInstSize φ)) (s (circuitInstSize φ))
      (ℓ (circuitInstSize φ)) (w (circuitInstSize φ))
  /-- Non-degeneracy: `R(m) ≥ 1`, `ℓ(m) ≥ 1`, `w(m) ≥ 1`. -/
  R_pos : ∀ m, 1 ≤ R m
  ℓ_pos : ∀ m, 1 ≤ ℓ m
  w_pos : ∀ m, 1 ≤ w m
  /-- Completeness: every satisfying `σ` of `φ` extends to `τ` satisfying all `ψ_i`. -/
  completeness : ∀ {n : ℕ} (φ : Circuit signature n 1) (σ : Fin n → Bool),
    φ.eval interpretation σ 0 = true →
    ∃ τ : (reduce φ).AuxAssign, ∀ i, (reduce φ).accepts σ τ i = true
  /-- Robust Soundness: if `σ` is `δ(m)`-far from every satisfying assignment of `φ`, then for
  every `τ`, on at least a `(1 - ε(m))`-fraction of tests `i`, `localView σ τ i` is `ρ(m)`-far
  from every satisfying Boolean input of `ψ_i`. -/
  robust_soundness : ∀ {n : ℕ} (φ : Circuit signature n 1) (σ : Fin n → Bool),
    IsFarFromSat φ (δ (circuitInstSize φ)) σ →
    ∀ τ : (reduce φ).AuxAssign,
      (1 - ε (circuitInstSize φ)) * (R (circuitInstSize φ) : ℝ) ≤
        (#(open scoped Classical in Finset.univ.filter fun i =>
          IsFarFromSat ((reduce φ).circuit i) (ρ (circuitInstSize φ))
            ((reduce φ).localView σ τ i)) : ℝ)

/-- Every robust assignment tester with `0 < ρ(m)` is in particular an assignment tester. -/
def RobustAssignmentTester.toAssignmentTester {R s ℓ w : ℕ → ℕ} {δ ε ρ : ℕ → ℝ}
    (A : RobustAssignmentTester R s ℓ w δ ε ρ) (hρ : ∀ m, 0 < ρ m) :
    AssignmentTester R s ℓ w δ ε where
  reduce := A.reduce
  R_pos := A.R_pos
  ℓ_pos := A.ℓ_pos
  w_pos := A.w_pos
  completeness := A.completeness
  soundness := by
    intro n φ σ hfar τ
    classical
    refine (A.robust_soundness φ σ hfar τ).trans ?_
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hacc
    have ht : (A.reduce φ).accepts σ τ i = true := Bool.eq_true_of_not_eq_false hacc
    have h0 := hi ((A.reduce φ).localView σ τ i) ht
    rw [hammingFrac_self] at h0
    linarith [hρ (circuitInstSize φ)]

end AssignmentTesterDefs

/-! ### Composition of Robust Assignment Testers -/

section CompositionLemma

private theorem decide_eq_decide_of_iff_rt {p q : Prop} {d₁ : Decidable p} {d₂ : Decidable q}
    (h : p ↔ q) : @decide p d₁ = @decide q d₂ := by
  cases d₁ <;> cases d₂ <;> simp_all

private def padCircuit1 {n : ℕ} (φ : Circuit signature n 1) : Circuit signature n 1 where
  size := φ.size + 1
  program := φ.program.gate ⟨Op.const true, fun i => i.elim0⟩
  outputs := fun o =>
    match φ.outputs o with
    | .input idx => .input idx
    | .gate prev => .gate prev.castSucc

private theorem padCircuit1_instSize {n : ℕ} (φ : Circuit signature n 1) :
    circuitInstSize (padCircuit1 φ) = circuitInstSize φ + 1 := by
  simp [circuitInstSize, padCircuit1]; omega

private theorem padCircuit1_eval {n : ℕ} (φ : Circuit signature n 1) (x : Fin n → Bool) :
    (padCircuit1 φ).eval interpretation x 0 = φ.eval interpretation x 0 := by
  change (padCircuit1 φ).program.trace interpretation x ((padCircuit1 φ).outputs 0) =
    φ.program.trace interpretation x (φ.outputs 0)
  dsimp only [padCircuit1]
  cases hout : φ.outputs 0 with
  | input idx => rfl
  | gate prev => exact Program.eval_gate_castSucc _ _ _ _ _

private def padCircuit {n : ℕ} (φ : Circuit signature n 1) : ℕ → Circuit signature n 1
  | 0 => φ
  | extra + 1 => padCircuit1 (padCircuit φ extra)

private theorem padCircuit_instSize {n : ℕ} (φ : Circuit signature n 1) (extra : ℕ) :
    circuitInstSize (padCircuit φ extra) = circuitInstSize φ + extra := by
  induction extra with
  | zero => simp [padCircuit]
  | succ k ih => rw [padCircuit, padCircuit1_instSize, ih]; omega

private theorem padCircuit_eval {n : ℕ} (φ : Circuit signature n 1) (extra : ℕ)
    (x : Fin n → Bool) :
    (padCircuit φ extra).eval interpretation x 0 = φ.eval interpretation x 0 := by
  induction extra with
  | zero => rfl
  | succ k ih => rw [padCircuit, padCircuit1_eval, ih]

private def castATSystem {n : ℕ} {R s ℓ w : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Ψ : AssignmentTesterSystem n (R m₁) (s m₁) (ℓ m₁) (w m₁)) :
    AssignmentTesterSystem n (R m₂) (s m₂) (ℓ m₂) (w m₂) :=
  h ▸ Ψ

private theorem castATSystem_completeness {n : ℕ} {R s ℓ w : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Ψ : AssignmentTesterSystem n (R m₁) (s m₁) (ℓ m₁) (w m₁)) {σ : Fin n → Bool}
    (hex : ∃ τ : Ψ.AuxAssign, ∀ j, Ψ.accepts σ τ j = true) :
    ∃ τ : (castATSystem h Ψ).AuxAssign, ∀ j, (castATSystem h Ψ).accepts σ τ j = true := by
  subst h; exact hex

private theorem castATSystem_robust_soundness {n : ℕ} {R s ℓ w : ℕ → ℕ} {ρ : ℕ → ℝ}
    {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Ψ : AssignmentTesterSystem n (R m₁) (s m₁) (ℓ m₁) (w m₁)) {σ : Fin n → Bool} {B : ℝ}
    (hB : ∀ τ : Ψ.AuxAssign,
      B ≤ (#(open scoped Classical in Finset.univ.filter fun j =>
        IsFarFromSat (Ψ.circuit j) (ρ m₁) (Ψ.localView σ τ j)) : ℝ))
    (τ' : (castATSystem h Ψ).AuxAssign) :
    B ≤ (#(open scoped Classical in Finset.univ.filter fun j =>
      IsFarFromSat ((castATSystem h Ψ).circuit j) (ρ m₂)
        ((castATSystem h Ψ).localView σ τ' j)) : ℝ) := by
  subst h; exact hB τ'

/-- Composing two robust
assignment-testers `𝒜₁` and `𝒜₂` with `ρ₁(n) ≥ δ₂(s₁(n))` produces a robust assignment-tester
`𝒜₃` with parameters:
* `R₃(n) = R₁(n) * R₂(s₁(n))`
* `s₃(n) = s₂(s₁(n))`
* `ℓ₃(n) = ℓ₂(s₁(n))`
* `δ₃(n) = δ₁(n)`
* `ε₃(n) = ε₁(n) + ε₂(s₁(n)) - ε₁(n) * ε₂(s₁(n))`
* `w₃(n) = w₂(s₁(n))`
* `ρ₃(n) = ρ₂(s₁(n))`. -/
noncomputable def compose_robust_assignment_testers
    {R₁ s₁ ℓ₁ w₁ R₂ s₂ ℓ₂ w₂ : ℕ → ℕ} {δ₁ ε₁ ρ₁ δ₂ ε₂ ρ₂ : ℕ → ℝ}
    (A₁ : RobustAssignmentTester R₁ s₁ ℓ₁ w₁ δ₁ ε₁ ρ₁)
    (A₂ : RobustAssignmentTester R₂ s₂ ℓ₂ w₂ δ₂ ε₂ ρ₂)
    (hρδ : ∀ m, δ₂ (s₁ m) ≤ ρ₁ m)
    (hε₁_le : ∀ m, ε₁ m ≤ 1)
    (hε₂_le : ∀ m, ε₂ m ≤ 1) :
    RobustAssignmentTester
      (fun m => R₁ m * R₂ (s₁ m))
      (fun m => s₂ (s₁ m))
      (fun m => ℓ₂ (s₁ m))
      (fun m => w₂ (s₁ m))
      δ₁
      (fun m => ε₁ m + ε₂ (s₁ m) - ε₁ m * ε₂ (s₁ m))
      (fun m => ρ₂ (s₁ m)) := by
  let padΨ {n : ℕ} (φ : Circuit signature n 1) (i : Fin (R₁ (circuitInstSize φ))) :
      Circuit signature (ℓ₁ (circuitInstSize φ) * w₁ (circuitInstSize φ)) 1 :=
    let m := circuitInstSize φ
    padCircuit ((A₁.reduce φ).circuit i) (s₁ m - circuitInstSize ((A₁.reduce φ).circuit i))
  have hpadSize : ∀ {n : ℕ} (φ : Circuit signature n 1) (i : Fin (R₁ (circuitInstSize φ))),
      circuitInstSize (padΨ φ i) = s₁ (circuitInstSize φ) := fun φ i => by
    dsimp only [padΨ]
    rw [padCircuit_instSize]
    exact Nat.add_sub_of_le ((A₁.reduce φ).size_le i)
  let Ψ₂ {n : ℕ} (φ : Circuit signature n 1) (i : Fin (R₁ (circuitInstSize φ))) :
      AssignmentTesterSystem (ℓ₁ (circuitInstSize φ) * w₁ (circuitInstSize φ))
        (R₂ (s₁ (circuitInstSize φ))) (s₂ (s₁ (circuitInstSize φ)))
        (ℓ₂ (s₁ (circuitInstSize φ))) (w₂ (s₁ (circuitInstSize φ))) :=
    castATSystem (hpadSize φ i) (A₂.reduce (padΨ φ i))
  let AuxBoolT {n : ℕ} (φ : Circuit signature n 1) : Type :=
    Fin (A₁.reduce φ).numAuxBool ⊕
      (Fin (A₁.reduce φ).numAuxSym × Fin (w₁ (circuitInstSize φ))) ⊕
      (Σ i : Fin (R₁ (circuitInstSize φ)), Fin (Ψ₂ φ i).numAuxBool)
  let AuxSymT {n : ℕ} (φ : Circuit signature n 1) : Type :=
    Σ i : Fin (R₁ (circuitInstSize φ)), Fin (Ψ₂ φ i).numAuxSym
  let eB {n : ℕ} (φ : Circuit signature n 1) :
      AuxBoolT φ ≃ Fin (Fintype.card (AuxBoolT φ)) :=
    Fintype.equivFin (AuxBoolT φ)
  let eS {n : ℕ} (φ : Circuit signature n 1) :
      AuxSymT φ ≃ Fin (Fintype.card (AuxSymT φ)) :=
    Fintype.equivFin (AuxSymT φ)
  let red {n : ℕ} (φ : Circuit signature n 1) :
      AssignmentTesterSystem n (R₁ (circuitInstSize φ) * R₂ (s₁ (circuitInstSize φ)))
        (s₂ (s₁ (circuitInstSize φ))) (ℓ₂ (s₁ (circuitInstSize φ)))
        (w₂ (s₁ (circuitInstSize φ))) :=
    { numAuxBool := Fintype.card (AuxBoolT φ)
      numAuxSym := Fintype.card (AuxSymT φ)
      vars := fun ij q =>
        let p := finProdFinEquiv.symm ij
        let i := p.1
        let j := p.2
        match (Ψ₂ φ i).vars j q with
        | ATVar.inp k =>
            let kw := finProdFinEquiv.symm k
            match (A₁.reduce φ).vars i kw.1 with
            | ATVar.inp x => ATVar.inp x
            | ATVar.auxBool y => ATVar.auxBool (eB φ (Sum.inl y))
            | ATVar.auxSym y => ATVar.auxBool (eB φ (Sum.inr (Sum.inl (y, kw.2))))
        | ATVar.auxBool y => ATVar.auxBool (eB φ (Sum.inr (Sum.inr ⟨i, y⟩)))
        | ATVar.auxSym y => ATVar.auxSym (eS φ ⟨i, y⟩)
      circuit := fun ij =>
        let p := finProdFinEquiv.symm ij
        (Ψ₂ φ p.1).circuit p.2
      size_le := fun ij =>
        let p := finProdFinEquiv.symm ij
        (Ψ₂ φ p.1).size_le p.2 }
  exact
    { reduce := red
      R_pos := fun m => Nat.mul_pos (A₁.R_pos m) (A₂.R_pos (s₁ m))
      ℓ_pos := fun m => A₂.ℓ_pos (s₁ m)
      w_pos := fun m => A₂.w_pos (s₁ m)
      completeness := by
        intro n φ σ hsat
        set m := circuitInstSize φ
        let Ψ₁ := A₁.reduce φ
        obtain ⟨τ₁, hτ₁⟩ := A₁.completeness φ σ hsat
        have hτ₂_ex : ∀ i : Fin (R₁ m), ∃ τ₂ : (Ψ₂ φ i).AuxAssign,
            ∀ j : Fin (R₂ (s₁ m)), (Ψ₂ φ i).accepts (Ψ₁.localView σ τ₁ i) τ₂ j = true := fun i =>
          castATSystem_completeness (hpadSize φ i) (A₂.reduce (padΨ φ i))
            (A₂.completeness (padΨ φ i) (Ψ₁.localView σ τ₁ i)
              (by rw [padCircuit_eval]; exact hτ₁ i))
        let τB : Fin (Fintype.card (AuxBoolT φ)) → Bool := fun idx =>
          match (eB φ).symm idx with
          | Sum.inl y => τ₁.1 y
          | Sum.inr (Sum.inl yb) => τ₁.2 yb.1 yb.2
          | Sum.inr (Sum.inr ⟨i, y⟩) => (hτ₂_ex i).choose.1 y
        let τS : Fin (Fintype.card (AuxSymT φ)) → (Fin (w₂ (s₁ m)) → Bool) := fun idx =>
          let ⟨i, y⟩ := (eS φ).symm idx
          (hτ₂_ex i).choose.2 y
        refine ⟨(τB, τS), fun ij => ?_⟩
        set i := (finProdFinEquiv.symm ij).1
        set j := (finProdFinEquiv.symm ij).2
        have hview : (red φ).localView σ (τB, τS) ij =
            (Ψ₂ φ i).localView (Ψ₁.localView σ τ₁ i) (hτ₂_ex i).choose j := by
          funext k
          dsimp only [AssignmentTesterSystem.localView, red, Ψ₁, i, j]
          cases hvar : (Ψ₂ φ (finProdFinEquiv.symm ij).1).vars (finProdFinEquiv.symm ij).2
              (finProdFinEquiv.symm k).1 with
          | inp k₁ =>
            dsimp only
            cases hvar1 : (A₁.reduce φ).vars (finProdFinEquiv.symm ij).1
                (finProdFinEquiv.symm k₁).1 with
            | inp x => rfl
            | auxBool y => simp only [τB, Equiv.symm_apply_apply]
            | auxSym y => simp only [τB, Equiv.symm_apply_apply]
          | auxBool y => simp only [τB, Equiv.symm_apply_apply]
          | auxSym y => simp only [τS, Equiv.symm_apply_apply]
        change ((Ψ₂ φ i).circuit j).eval interpretation ((red φ).localView σ (τB, τS) ij) 0 = true
        rw [hview]
        exact (hτ₂_ex i).choose_spec j
      robust_soundness := by
        classical
        intro n φ σ hfar τ
        set m := circuitInstSize φ
        let Ψ₁ := A₁.reduce φ
        let τ₁ : Ψ₁.AuxAssign :=
          (fun y => τ.1 (eB φ (Sum.inl y)),
           fun y b => τ.1 (eB φ (Sum.inr (Sum.inl (y, b)))))
        let τ₂ (i : Fin (R₁ m)) : (Ψ₂ φ i).AuxAssign :=
          (fun y => τ.1 (eB φ (Sum.inr (Sum.inr ⟨i, y⟩))),
           fun y => τ.2 (eS φ ⟨i, y⟩))
        have hview_eq : ∀ (i : Fin (R₁ m)) (j : Fin (R₂ (s₁ m))),
            (red φ).localView σ τ (finProdFinEquiv (i, j)) =
              (Ψ₂ φ i).localView (Ψ₁.localView σ τ₁ i) (τ₂ i) j := fun i j => by
          funext k
          dsimp only [AssignmentTesterSystem.localView, red, Ψ₁]
          generalize hp : finProdFinEquiv.symm (finProdFinEquiv (i, j)) = p
          rw [Equiv.symm_apply_apply] at hp
          subst hp
          dsimp only
          cases hvar : (Ψ₂ φ i).vars j (finProdFinEquiv.symm k).1 with
          | inp k₁ =>
            dsimp only
            cases hvar1 : (A₁.reduce φ).vars i (finProdFinEquiv.symm k₁).1 with
            | inp x => rfl
            | auxBool y => rfl
            | auxSym y => rfl
          | auxBool y => rfl
          | auxSym y => rfl
        let Good₁ := Finset.univ.filter fun i : Fin (R₁ m) =>
          IsFarFromSat (Ψ₁.circuit i) (ρ₁ m) (Ψ₁.localView σ τ₁ i)
        have hGood₁ : (1 - ε₁ m) * (R₁ m : ℝ) ≤ (Good₁.card : ℝ) :=
          A₁.robust_soundness φ σ hfar τ₁
        have hGood₂ : ∀ i ∈ Good₁,
            (1 - ε₂ (s₁ m)) * (R₂ (s₁ m) : ℝ) ≤
              (#(Finset.univ.filter fun j : Fin (R₂ (s₁ m)) =>
                IsFarFromSat ((Ψ₂ φ i).circuit j) (ρ₂ (s₁ m))
                  ((Ψ₂ φ i).localView (Ψ₁.localView σ τ₁ i) (τ₂ i) j)) : ℝ) := by
          intro i hi
          have hfar_i : IsFarFromSat (Ψ₁.circuit i) (ρ₁ m) (Ψ₁.localView σ τ₁ i) :=
            (Finset.mem_filter.mp hi).2
          have hfar_pad : IsFarFromSat (padΨ φ i) (δ₂ (circuitInstSize (padΨ φ i)))
              (Ψ₁.localView σ τ₁ i) := by
            intro u hu
            rw [padCircuit_eval] at hu
            have h1 := hfar_i u hu
            have h2 : δ₂ (circuitInstSize (padΨ φ i)) ≤ ρ₁ m := by
              rw [hpadSize φ i]; exact hρδ m
            exact h2.trans h1
          have hinner := castATSystem_robust_soundness (hpadSize φ i) (A₂.reduce (padΨ φ i))
            (A₂.robust_soundness (padΨ φ i) (Ψ₁.localView σ τ₁ i) hfar_pad) (τ₂ i)
          simpa [hpadSize φ i, Ψ₂] using hinner
        have hfib : #(Finset.univ.filter fun ij : Fin (R₁ m * R₂ (s₁ m)) =>
            IsFarFromSat ((red φ).circuit ij) (ρ₂ (s₁ m)) ((red φ).localView σ τ ij)) =
            ∑ i : Fin (R₁ m), #(Finset.univ.filter fun j : Fin (R₂ (s₁ m)) =>
              IsFarFromSat ((Ψ₂ φ i).circuit j) (ρ₂ (s₁ m))
                ((Ψ₂ φ i).localView (Ψ₁.localView σ τ₁ i) (τ₂ i) j)) := by
          have hbij : #(Finset.univ.filter fun ij : Fin (R₁ m * R₂ (s₁ m)) =>
              IsFarFromSat ((red φ).circuit ij) (ρ₂ (s₁ m)) ((red φ).localView σ τ ij)) =
              #(Finset.univ.filter fun p : Fin (R₁ m) × Fin (R₂ (s₁ m)) =>
                IsFarFromSat ((Ψ₂ φ p.1).circuit p.2) (ρ₂ (s₁ m))
                  ((Ψ₂ φ p.1).localView (Ψ₁.localView σ τ₁ p.1) (τ₂ p.1) p.2)) := by
            refine Finset.card_bij (fun ij _ => finProdFinEquiv.symm ij) ?_
              (fun _ _ _ _ h => finProdFinEquiv.symm.injective h) ?_
            · intro ij hij
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
              have hve := hview_eq (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2
              rw [Prod.mk.eta, Equiv.apply_symm_apply] at hve
              rwa [← hve]
            · intro p hp
              refine ⟨finProdFinEquiv p, ?_, Equiv.symm_apply_apply _ p⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              have hve := hview_eq p.1 p.2
              have hcirc : (red φ).circuit (finProdFinEquiv p) = (Ψ₂ φ p.1).circuit p.2 := by
                simp only [red, Equiv.symm_apply_apply]
              rw [hcirc, hve]
              exact hp
          rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.card_filter]
        have hcoeff : 1 - (ε₁ m + ε₂ (s₁ m) - ε₁ m * ε₂ (s₁ m)) = (1 - ε₁ m) * (1 - ε₂ (s₁ m)) :=
          by ring
        have h1m1 : 0 ≤ 1 - ε₁ m := sub_nonneg.mpr (hε₁_le m)
        have h1m2 : 0 ≤ 1 - ε₂ (s₁ m) := sub_nonneg.mpr (hε₂_le (s₁ m))
        have hmain_calc : (1 - (ε₁ m + ε₂ (s₁ m) - ε₁ m * ε₂ (s₁ m))) *
            ((R₁ m * R₂ (s₁ m) : ℕ) : ℝ) ≤
            (#(Finset.univ.filter fun ij : Fin (R₁ m * R₂ (s₁ m)) =>
              IsFarFromSat ((red φ).circuit ij) (ρ₂ (s₁ m)) ((red φ).localView σ τ ij)) : ℝ) := by
          calc (1 - (ε₁ m + ε₂ (s₁ m) - ε₁ m * ε₂ (s₁ m))) * ((R₁ m * R₂ (s₁ m) : ℕ) : ℝ)
              = ((1 - ε₁ m) * (R₁ m : ℝ)) * ((1 - ε₂ (s₁ m)) * (R₂ (s₁ m) : ℝ)) := by
                  rw [hcoeff, Nat.cast_mul]; ring
            _ ≤ (Good₁.card : ℝ) * ((1 - ε₂ (s₁ m)) * (R₂ (s₁ m) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hGood₁ (mul_nonneg h1m2 (Nat.cast_nonneg _))
            _ = ∑ _i ∈ Good₁, ((1 - ε₂ (s₁ m)) * (R₂ (s₁ m) : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ Good₁, (#(Finset.univ.filter fun j : Fin (R₂ (s₁ m)) =>
                  IsFarFromSat ((Ψ₂ φ i).circuit j) (ρ₂ (s₁ m))
                    ((Ψ₂ φ i).localView (Ψ₁.localView σ τ₁ i) (τ₂ i) j)) : ℝ) :=
                  Finset.sum_le_sum hGood₂
            _ ≤ ∑ i : Fin (R₁ m), (#(Finset.univ.filter fun j : Fin (R₂ (s₁ m)) =>
                  IsFarFromSat ((Ψ₂ φ i).circuit j) (ρ₂ (s₁ m))
                    ((Ψ₂ φ i).localView (Ψ₁.localView σ τ₁ i) (τ₂ i) j)) : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
            _ = (#(Finset.univ.filter fun ij : Fin (R₁ m * R₂ (s₁ m)) =>
                  IsFarFromSat ((red φ).circuit ij) (ρ₂ (s₁ m)) ((red φ).localView σ τ ij)) : ℝ) :=
                  by rw [← Nat.cast_sum, ← hfib]
        exact hmain_calc }

end CompositionLemma


section Robustization

private def decodeRobInput {n R s ℓ w w' : ℕ} (Ψ : AssignmentTesterSystem n R s ℓ w)
    (hw'_pos : 1 ≤ w') (hw_le : w ≤ w') (i : Fin R) (u : Fin (ℓ * w') → Bool) :
    Fin (ℓ * w) → Bool := fun k =>
  let p := finProdFinEquiv.symm k
  match Ψ.vars i p.1 with
  | ATVar.inp _ => u (finProdFinEquiv (p.1, ⟨0, hw'_pos⟩))
  | ATVar.auxBool _ => u (finProdFinEquiv (p.1, ⟨0, hw'_pos⟩))
  | ATVar.auxSym _ => u (finProdFinEquiv (p.1, Fin.castLE hw_le p.2))

private theorem robustization_circuit_spec {R s ℓ w : ℕ → ℕ} {δ ε : ℕ → ℝ}
    (A : AssignmentTester R s ℓ w δ ε) {n : ℕ} (φ : Circuit signature n 1)
    (i : Fin (R (circuitInstSize φ))) :
    let m := circuitInstSize φ
    let Ψ := A.reduce φ
    let w' := sysJustesenLen (w m)
    have hw'_pos : 1 ≤ w' := by have := A.w_pos m; unfold w' sysJustesenLen; omega
    have hw_le_w' : w m ≤ w' := Nat.le_add_right _ _
    ∃ C : Circuit signature (ℓ m * w') 1,
      circuitInstSize C ≤ s m + ℓ m * (w' + justesenParityLen (w m) * (5 * w m + 8) +
        8 * w' + 10) + 10 ∧
      ∀ u : Fin (ℓ m * w') → Bool,
        C.eval interpretation u 0 = true ↔
          (Ψ.circuit i).eval interpretation (decodeRobInput Ψ hw'_pos hw_le_w' i u) 0 = true ∧
            ∀ slot : Fin (ℓ m),
              match Ψ.vars i slot with
              | ATVar.auxSym _ =>
                  ∀ b : Fin w', u (finProdFinEquiv (slot, b)) =
                    sysJustesenEnc (w m)
                      (fun j : Fin (w m) => u (finProdFinEquiv (slot, Fin.castLE hw_le_w' j))) b
              | _ =>
                  ∀ b : Fin w', u (finProdFinEquiv (slot, b)) =
                    u (finProdFinEquiv (slot, ⟨0, hw'_pos⟩)) := by
  classical
  dsimp only
  let m := circuitInstSize φ
  let Ψ := A.reduce φ
  let w' := sysJustesenLen (w m)
  have hw'_pos : 1 ≤ w' := by have := A.w_pos m; unfold w' sysJustesenLen; omega
  have hw_le_w' : w m ≤ w' := Nat.le_add_right _ _
  let W_dec : Fin (ℓ m * w m) → BooleanFunction (ℓ m * w') := fun k u =>
    decodeRobInput Ψ hw'_pos hw_le_w' i u k
  have hW_dec : Set.range W_dec ⊆ inputs (ℓ m * w') := by
    rintro _ ⟨k, rfl⟩
    dsimp only [W_dec, decodeRobInput]
    cases Ψ.vars i (finProdFinEquiv.symm k).1
    · exact ⟨finProdFinEquiv ((finProdFinEquiv.symm k).1, ⟨0, hw'_pos⟩), rfl⟩
    · exact ⟨finProdFinEquiv ((finProdFinEquiv.symm k).1, ⟨0, hw'_pos⟩), rfl⟩
    · exact ⟨finProdFinEquiv ((finProdFinEquiv.symm k).1,
        Fin.castLE hw_le_w' (finProdFinEquiv.symm k).2), rfl⟩
  have hbase := synthesis_of_circuit_wires (Ψ.circuit i) W_dec hW_dec
  let slotPred (slot : Fin (ℓ m)) : BooleanFunction (ℓ m * w') := fun u =>
    match Ψ.vars i slot with
    | ATVar.auxSym _ =>
        decide (∀ b : Fin w', u (finProdFinEquiv (slot, b)) =
          sysJustesenEnc (w m)
            (fun j : Fin (w m) => u (finProdFinEquiv (slot, Fin.castLE hw_le_w' j))) b)
    | _ =>
        decide (∀ b : Fin w', u (finProdFinEquiv (slot, b)) =
          u (finProdFinEquiv (slot, ⟨0, hw'_pos⟩)))
  have hslot : ∀ slot : Fin (ℓ m),
      Synthesis interpretation (inputs (ℓ m * w')) {slotPred slot}
        (justesenParityLen (w m) * (5 * w m + 8) + 8 * w' + 2) := fun slot => by
    dsimp only [slotPred]
    cases hvar : Ψ.vars i slot with
    | inp _ =>
      exact (synthesis_allEqual hw'_pos (fun b u => u (finProdFinEquiv (slot, b)))
        (fun _ ⟨b, hb⟩ => hb ▸ ⟨finProdFinEquiv (slot, b), rfl⟩)).mono
        Set.Subset.rfl Set.Subset.rfl (by omega)
    | auxBool _ =>
      exact (synthesis_allEqual hw'_pos (fun b u => u (finProdFinEquiv (slot, b)))
        (fun _ ⟨b, hb⟩ => hb ▸ ⟨finProdFinEquiv (slot, b), rfl⟩)).mono
        Set.Subset.rfl Set.Subset.rfl (by omega)
    | auxSym _ =>
      exact (synthesis_sysJustesenCheck (w := w m) (fun b u => u (finProdFinEquiv (slot, b)))
        (fun _ ⟨b, hb⟩ => hb ▸ ⟨finProdFinEquiv (slot, b), rfl⟩)).mono
        Set.Subset.rfl Set.Subset.rfl (by omega)
  have hslots := Synthesis.forall_mem (s := inputs (ℓ m * w'))
    (Finset.univ : Finset (Fin (ℓ m))) slotPred
    (fun _ => justesenParityLen (w m) * (5 * w m + 8) + 8 * w' + 2)
    (fun slot _ => hslot slot)
  have hcomb := hbase.and hslots
  obtain ⟨C, hCeval, hCsize⟩ := hcomb.exists_circuit
  refine ⟨C, ?_, fun u => ?_⟩
  · have hψsize : (Ψ.circuit i).size ≤ s m :=
      (Nat.le_add_left _ _).trans (Ψ.size_le i)
    have hsum : (∑ _slot : Fin (ℓ m),
        (justesenParityLen (w m) * (5 * w m + 8) + 8 * w' + 2 + 1)) =
        ℓ m * (justesenParityLen (w m) * (5 * w m + 8) + 8 * w' + 3) := by
      simp [Finset.sum_const, smul_eq_mul]
    unfold circuitInstSize
    rw [hsum] at hCsize
    have hC_le : C.size ≤ (Ψ.circuit i).size +
        (ℓ m * (justesenParityLen (w m) * (5 * w m + 8) + 8 * w' + 3) + 1) + 1 := hCsize
    have hbound : ℓ m * w' + ((Ψ.circuit i).size +
        (ℓ m * (justesenParityLen (w m) * (5 * w m + 8) + 8 * w' + 3) + 1) + 1) ≤
        s m + ℓ m * (w' + justesenParityLen (w m) * (5 * w m + 8) + 8 * w' + 10) + 10 := by
      nlinarith only [hψsize]
    exact (Nat.add_le_add_left hC_le _).trans hbound
  · have hC0 := congrFun (hCeval u) 0
    dsimp only [single] at hC0
    rw [hC0, Bool.and_eq_true]
    simp only [decide_eq_true_iff]
    refine and_congr Iff.rfl ?_
    simp only [Finset.mem_univ, true_implies, slotPred]
    refine forall_congr' fun slot => ?_
    cases (A.reduce φ).vars i slot <;> exact decide_eq_true_iff

private noncomputable def robustizationReduce {R s ℓ w : ℕ → ℕ} {δ ε : ℕ → ℝ}
    (A : AssignmentTester R s ℓ w δ ε) {n : ℕ} (φ : Circuit signature n 1) :
    AssignmentTesterSystem n (R (circuitInstSize φ))
      (s (circuitInstSize φ) + ℓ (circuitInstSize φ) *
        (sysJustesenLen (w (circuitInstSize φ)) +
          justesenParityLen (w (circuitInstSize φ)) * (5 * w (circuitInstSize φ) + 8) +
          8 * sysJustesenLen (w (circuitInstSize φ)) + 10) + 10)
      (ℓ (circuitInstSize φ)) (sysJustesenLen (w (circuitInstSize φ))) where
  numAuxBool := (A.reduce φ).numAuxBool
  numAuxSym := (A.reduce φ).numAuxSym
  vars := (A.reduce φ).vars
  circuit := fun i => (robustization_circuit_spec A φ i).choose
  size_le := fun i => (robustization_circuit_spec A φ i).choose_spec.1

private theorem robustization_completeness {R s ℓ w : ℕ → ℕ} {δ ε : ℕ → ℝ}
    (A : AssignmentTester R s ℓ w δ ε) {n : ℕ} (φ : Circuit signature n 1)
    (σ : Fin n → Bool) (hsat : φ.eval interpretation σ 0 = true) :
    ∃ τ : (robustizationReduce A φ).AuxAssign,
      ∀ i, (robustizationReduce A φ).accepts σ τ i = true := by
  set m := circuitInstSize φ
  let Ψ := A.reduce φ
  obtain ⟨τ, hτ⟩ := A.completeness φ σ hsat
  refine ⟨(τ.1, fun y => sysJustesenEnc (w m) (τ.2 y)), fun i => ?_⟩
  change ((robustization_circuit_spec A φ i).choose).eval interpretation
    ((robustizationReduce A φ).localView σ (τ.1, fun y => sysJustesenEnc (w m) (τ.2 y)) i) 0 = true
  rw [(robustization_circuit_spec A φ i).choose_spec.2]
  have hw_le : w m ≤ sysJustesenLen (w m) := Nat.le_add_right _ _
  have hw'_pos : 1 ≤ sysJustesenLen (w m) := by
    have := A.w_pos m; unfold sysJustesenLen; omega
  have hdec : decodeRobInput Ψ hw'_pos hw_le i
      ((robustizationReduce A φ).localView σ (τ.1, fun y => sysJustesenEnc (w m) (τ.2 y)) i) =
      Ψ.localView σ τ i := by
    funext k
    dsimp only [decodeRobInput, AssignmentTesterSystem.localView, robustizationReduce, Ψ]
    cases hvar : (A.reduce φ).vars i (finProdFinEquiv.symm k).1 with
    | inp x => simp only [Equiv.symm_apply_apply, hvar]
    | auxBool y => simp only [Equiv.symm_apply_apply, hvar]
    | auxSym y =>
      simp only [Equiv.symm_apply_apply, hvar]
      exact sysJustesenEnc_prefix (τ.2 y) _
  refine ⟨by rw [hdec]; exact hτ i, fun slot => ?_⟩
  dsimp only [AssignmentTesterSystem.localView, robustizationReduce, Ψ]
  cases hvar : (A.reduce φ).vars i slot with
  | inp x => intro b; simp only [Equiv.symm_apply_apply, hvar]
  | auxBool y => intro b; simp only [Equiv.symm_apply_apply, hvar]
  | auxSym y =>
    intro b
    simp only [Equiv.symm_apply_apply, hvar]
    congr 1
    funext j
    exact (sysJustesenEnc_prefix (τ.2 y) j).symm

private theorem robustization_robust_soundness {R s ℓ w : ℕ → ℕ} {δ ε : ℕ → ℝ}
    (A : AssignmentTester R s ℓ w δ ε) {n : ℕ} (φ : Circuit signature n 1)
    (σ : Fin n → Bool) (hfar : IsFarFromSat φ (δ (circuitInstSize φ)) σ)
    (τ' : (robustizationReduce A φ).AuxAssign) :
    (1 - ε (circuitInstSize φ)) * (R (circuitInstSize φ) : ℝ) ≤
      (#(open scoped Classical in Finset.univ.filter fun i =>
        IsFarFromSat ((robustizationReduce A φ).circuit i)
          (1 / (512 * (ℓ (circuitInstSize φ) : ℝ)))
          ((robustizationReduce A φ).localView σ τ' i)) : ℝ) := by
  classical
  let m := circuitInstSize φ
  let Ψ := A.reduce φ
  let w' := sysJustesenLen (w m)
  have hw'_pos : 1 ≤ w' := by have := A.w_pos m; unfold w' sysJustesenLen; omega
  have hℓ_pos : 1 ≤ ℓ m := A.ℓ_pos m
  have hw_le_w' : w m ≤ w' := Nat.le_add_right _ _
  let τ_s (y : Fin Ψ.numAuxSym) : Fin (w m) → Bool :=
    (Finset.exists_min_image (Finset.univ : Finset (Fin (w m) → Bool))
      (fun z => hammingDist (sysJustesenEnc (w m) z) (τ'.2 y)) Finset.univ_nonempty).choose
  have hτ_s_min : ∀ y z, hammingDist (sysJustesenEnc (w m) (τ_s y)) (τ'.2 y) ≤
      hammingDist (sysJustesenEnc (w m) z) (τ'.2 y) := fun y z =>
    (Finset.exists_min_image (Finset.univ : Finset (Fin (w m) → Bool))
      (fun z => hammingDist (sysJustesenEnc (w m) z) (τ'.2 y))
      Finset.univ_nonempty).choose_spec.2 z (Finset.mem_univ z)
  have hbase := A.soundness φ σ hfar (τ'.1, τ_s)
  refine hbase.trans ?_
  refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro u hu
  change ((robustization_circuit_spec A φ i).choose).eval interpretation u 0 = true at hu
  rw [(robustization_circuit_spec A φ i).choose_spec.2] at hu
  obtain ⟨hu_sat, hu_code⟩ := hu
  let uDec : Fin (ℓ m * w m) → Bool := decodeRobInput Ψ hw'_pos hw_le_w' i u
  have hdiff_view : uDec ≠ Ψ.localView σ (τ'.1, τ_s) i := by
    intro heq
    have hsat' : ((A.reduce φ).circuit i).eval interpretation
        (Ψ.localView σ (τ'.1, τ_s) i) 0 = true :=
      (congrArg (fun f => ((A.reduce φ).circuit i).eval interpretation f 0) heq).symm.trans hu_sat
    exact Bool.noConfusion (hsat'.symm.trans hi)
  have hex_slot : ∃ slot : Fin (ℓ m), ∃ j : Fin (w m),
      uDec (finProdFinEquiv (slot, j)) ≠
        Ψ.localView σ (τ'.1, τ_s) i (finProdFinEquiv (slot, j)) := by
    by_contra hall
    push Not at hall
    apply hdiff_view
    funext k
    have h := hall (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h
  obtain ⟨slot, j, hslot_ne⟩ := hex_slot
  let blockView : Fin w' → Bool := fun b =>
    (robustizationReduce A φ).localView σ τ' i (finProdFinEquiv (slot, b))
  let blockU : Fin w' → Bool := fun b => u (finProdFinEquiv (slot, b))
  have hblock_dist : w' ≤ 512 * hammingDist blockView blockU := by
    have hslot_code := hu_code slot
    dsimp only [uDec, decodeRobInput, AssignmentTesterSystem.localView, Ψ] at hslot_ne
    simp only [Equiv.symm_apply_apply] at hslot_ne
    cases hvar : (A.reduce φ).vars i slot with
    | inp x =>
      rw [hvar] at hslot_ne hslot_code
      dsimp only at hslot_ne hslot_code
      have hall_ne : ∀ b : Fin w', blockView b ≠ blockU b := fun b => by
        simp only [blockView, blockU, AssignmentTesterSystem.localView, robustizationReduce,
          Equiv.symm_apply_apply, hvar, hslot_code b]
        exact hslot_ne.symm
      have hhd : hammingDist blockView blockU = w' := by
        unfold hammingDist
        rw [show (Finset.univ.filter fun b : Fin w' => blockView b ≠ blockU b) =
            Finset.univ by ext b; simp [hall_ne b], Finset.card_univ, Fintype.card_fin]
      omega
    | auxBool y =>
      rw [hvar] at hslot_ne hslot_code
      dsimp only at hslot_ne hslot_code
      have hall_ne : ∀ b : Fin w', blockView b ≠ blockU b := fun b => by
        simp only [blockView, blockU, AssignmentTesterSystem.localView, robustizationReduce,
          Equiv.symm_apply_apply, hvar, hslot_code b]
        exact hslot_ne.symm
      have hhd : hammingDist blockView blockU = w' := by
        unfold hammingDist
        rw [show (Finset.univ.filter fun b : Fin w' => blockView b ≠ blockU b) =
            Finset.univ by ext b; simp [hall_ne b], Finset.card_univ, Fintype.card_fin]
      omega
    | auxSym y =>
      rw [hvar] at hslot_ne hslot_code
      dsimp only at hslot_ne hslot_code
      let zU : Fin (w m) → Bool := fun j' =>
        u (finProdFinEquiv (slot, Fin.castLE hw_le_w' j'))
      have hz_ne : zU ≠ τ_s y := fun heq => hslot_ne (congrFun heq j)
      have hbv : blockView = τ'.2 y := by
        funext b
        simp [blockView, AssignmentTesterSystem.localView, robustizationReduce,
          Equiv.symm_apply_apply, hvar]
      have hbu : blockU = sysJustesenEnc (w m) zU := funext hslot_code
      rw [hbv, hbu]
      have hcode_dist := sysJustesenEnc_dist hz_ne
      have htri : hammingDist (sysJustesenEnc (w m) zU) (sysJustesenEnc (w m) (τ_s y)) ≤
          hammingDist (sysJustesenEnc (w m) zU) (τ'.2 y) +
          hammingDist (τ'.2 y) (sysJustesenEnc (w m) (τ_s y)) :=
        hammingDist_triangle _ _ _
      have hmin := hτ_s_min y zU
      have hsym1 : hammingDist (τ'.2 y) (sysJustesenEnc (w m) (τ_s y)) =
          hammingDist (sysJustesenEnc (w m) (τ_s y)) (τ'.2 y) := hammingDist_comm _ _
      have hsym2 : hammingDist (sysJustesenEnc (w m) zU) (τ'.2 y) =
          hammingDist (τ'.2 y) (sysJustesenEnc (w m) zU) := hammingDist_comm _ _
      omega
  have htot_dist : hammingDist blockView blockU ≤
      #(Finset.univ.filter fun k : Fin (ℓ m * w') =>
        (robustizationReduce A φ).localView σ τ' i k ≠ u k) := by
    unfold hammingDist
    refine Finset.card_le_card_of_injOn (fun b : Fin w' => finProdFinEquiv (slot, b)) ?_ ?_
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact hb
    · intro b₁ _ b₂ _ heq
      exact (Prod.mk.inj (finProdFinEquiv.injective heq)).2
  unfold hammingFrac
  have hcard_eq : (Fintype.card (Fin (ℓ m * w')) : ℝ) = (ℓ m : ℝ) * (w' : ℝ) := by
    simp
  rw [hcard_eq]
  have hden_pos : (0 : ℝ) < (ℓ m : ℝ) * (w' : ℝ) := by
    have h1 : (0 : ℝ) < ℓ m := by exact_mod_cast hℓ_pos
    have h2 : (0 : ℝ) < w' := by exact_mod_cast hw'_pos
    positivity
  rw [div_le_div_iff₀ (by positivity) hden_pos]
  have hleR : (w' : ℝ) ≤ 512 * (#(Finset.univ.filter fun k : Fin (ℓ m * w') =>
      (robustizationReduce A φ).localView σ τ' i k ≠ u k) : ℝ) := by
    have : w' ≤ 512 * #(Finset.univ.filter fun k : Fin (ℓ m * w') =>
        (robustizationReduce A φ).localView σ τ' i k ≠ u k) :=
      hblock_dist.trans (Nat.mul_le_mul_left 512 htot_dist)
    exact_mod_cast this
  have hℓR : (0 : ℝ) < ℓ m := by exact_mod_cast hℓ_pos
  nlinarith only [hleR, hℓR]

/-- Converting any assignment
tester `𝒜` with parameters `(R, s, ℓ, δ, ε, w)` into a robust assignment tester `𝒜'` with
parameters `R' = R`, `ℓ' = ℓ`, `δ' = δ`, `ε' = ε`, `w' = sysJustesenLen w ≤ 2097121 * (w + 1)`,
`ρ' = 1 / (512 * ℓ)`, and `s' = s + ℓ * (w' + L(w)*(5w+8) + 8*w' + 10) + 10`. -/
noncomputable def robustization {R s ℓ w : ℕ → ℕ} {δ ε : ℕ → ℝ}
    (A : AssignmentTester R s ℓ w δ ε) :
    RobustAssignmentTester R
      (fun m => s m + ℓ m * (sysJustesenLen (w m) + justesenParityLen (w m) * (5 * w m + 8) +
        8 * sysJustesenLen (w m) + 10) + 10)
      ℓ
      (fun m => sysJustesenLen (w m))
      δ ε
      (fun m => 1 / (512 * (ℓ m : ℝ))) where
  reduce := robustizationReduce A
  R_pos := A.R_pos
  ℓ_pos := A.ℓ_pos
  w_pos := fun m => by have := A.w_pos m; unfold sysJustesenLen; omega
  completeness := fun φ σ hsat => robustization_completeness A φ σ hsat
  robust_soundness := fun φ σ hfar τ' => robustization_robust_soundness A φ σ hfar τ'

end Robustization

end CslibFrontier.Computability.PCP
