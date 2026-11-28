module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AltFormula
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Depth-3 Circuit Lower Bounds for Majority via Local CNF Enumeration

This module provides reusable complexity-theoretic reductions linking depth-3 alternating Boolean
formulas (`Σ^k_3` circuits, represented as `Cslib.Circuits.Boolean.AltFormula n 3` evaluated with
root disjunction), `k`-CNF satisfiability, and local Hamming-ball solution enumeration:

* Width-bounded `k`-CNFs, literal-flipping reductions around an arbitrary center assignment, and
  Hamming-sphere solution sets `enumSolutions`.
* A generic covering reduction showing that any upper bound `B > 0` on the number of satisfying
  assignments of Hamming weight `⌈n / 2⌉` for `k`-CNFs having no lighter satisfying assignment
  yields a `choose n ⌈n / 2⌉ / B` lower bound on the top-level fan-in of any `Σ^k_3` formula
  computing `Cslib.majority n`.
* An odd-to-even restriction lemma fixing the last input bit to `true` while preserving `Σ^k_3`
  bottom fan-in and top-level size.
* A generic decision reduction from `k`-SAT to local Hamming-sphere enumeration up to radius
  `⌊n / 2⌋` around the all-false and all-true assignments.
* An exact binomial-tail entropy upper bound `∑_{i=0}^k choose n i ≤ 2^{n H_2(k / n)}` for
  `0 < n` and `2 * k ≤ n`.

## Main definitions

* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.IsKCNF`: width-`k` CNF predicate.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.flipCNF`, `xorAssign`: literal flipping
  around a reference assignment.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.enumSolutions`: satisfying assignments
  at exact Hamming distance `t` from a center assignment.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.IsSigma3k`, `ComputesSigma3`:
  `Σ^k_3` alternating formulas computing a Boolean function.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.restrictLastTrueSigma3`: restricting
  the last variable of a `Σ_3` formula to `true`.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.ksatDecideFromEnum`: deciding `k`-SAT
  from a local Hamming-sphere enumeration oracle.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.binEntropyBits`: base-2 binary entropy.

## Main results

* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.eval_flipCNF`: evaluation equivariance
  under literal flipping.
* `SigmaThree.sigma3k_majority_lower_bound_of_enum_bound`: generic `Σ^k_3` Majority lower bound
  from local enumeration upper bounds.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.restrictLastTrueSigma3_majority`:
  odd-to-even `Σ^k_3` Majority restriction preserving size and width.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.ksatDecideFromEnum_eq_true_iff`:
  correctness of the `k`-SAT to local enumeration reduction.
* `CslibFrontier.Computability.Circuit.Boolean.SigmaThree.sum_choose_le_two_pow_binEntropy`:
  exact binomial-tail entropy upper bound.
-/

public section

namespace CslibFrontier.Computability.Circuit.Boolean.SigmaThree

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Logic.PL Finset

section KCNFAndFlip

variable {V : Type*}

/-- A CNF formula is a `k`-CNF when every clause contains at most `k` literals. -/
@[expose] def IsKCNF (k : ℕ) (F : CNF V) : Prop :=
  ∀ c ∈ F, c.length ≤ k

/-- Pointwise XOR of two Boolean assignments. -/
@[expose] def xorAssign (y α : V → Bool) : V → Bool :=
  fun v ↦ xor (y v) (α v)

/-- Flip the polarity of a literal on coordinates where `α` is `true`. -/
@[expose] def flipLiteral (α : V → Bool) (l : Literal V) : Literal V :=
  (l.1, xor l.2 (α l.1))

/-- Flip literals of a clause according to an assignment `α`. -/
@[expose] def flipClause (α : V → Bool) (c : Clause V) : Clause V :=
  c.map (flipLiteral α)

/-- Flip literals of a CNF formula according to an assignment `α`. -/
@[expose] def flipCNF (α : V → Bool) (F : CNF V) : CNF V :=
  F.map (flipClause α)

theorem isKCNF_flipCNF {k : ℕ} (α : V → Bool) {F : CNF V} (hF : IsKCNF k F) :
    IsKCNF k (flipCNF α F) := by
  intro c hc
  rw [flipCNF, List.mem_map] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  simpa [flipClause] using hF c' hc'

theorem eval_flipLiteral (α y : V → Bool) (l : Literal V) :
    Literal.eval y (flipLiteral α l) = Literal.eval (xorAssign y α) l := by
  obtain ⟨v, b⟩ := l
  simp only [flipLiteral, xorAssign, Literal.eval]
  cases y v <;> cases α v <;> cases b <;> rfl

theorem eval_flipClause (α y : V → Bool) (c : Clause V) :
    (flipClause α c).eval y = c.eval (xorAssign y α) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    rw [flipClause, List.map_cons, Clause.eval_cons, Clause.eval_cons, eval_flipLiteral,
      ← flipClause, ih]

/-- Evaluation equivariance: `(flipCNF α F).eval y = F.eval (xorAssign y α)`. -/
theorem eval_flipCNF (α y : V → Bool) (F : CNF V) :
    (flipCNF α F).eval y = F.eval (xorAssign y α) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    rw [flipCNF, List.map_cons, CNF.eval_cons, CNF.eval_cons, eval_flipClause, ← flipCNF, ih]

theorem hammingDist_xorAssign_right [Fintype V] (y α : V → Bool) :
    hammingDist (xorAssign y α) α = weight y := by
  unfold hammingDist weight xorAssign
  congr 1
  ext v
  cases hy : y v <;> cases hα : α v <;> simp [hy, hα]

/-- Satisfying assignments of `F` at exact Hamming distance `t` from `α`. -/
@[expose] def enumSolutions {n : ℕ} (F : CNF (Fin n)) (α : BitString n) (t : ℕ) :
    Finset (BitString n) :=
  Finset.univ.filter fun β ↦ F.eval β = true ∧ hammingDist β α = t

theorem mem_enumSolutions {n : ℕ} {F : CNF (Fin n)} {α β : BitString n} {t : ℕ} :
    β ∈ enumSolutions F α t ↔ F.eval β = true ∧ hammingDist β α = t := by
  simp [enumSolutions]

end KCNFAndFlip

section Sigma3Circuits

/-- A depth-3 alternating formula `C : AltFormula n 3` (disjunction of CNFs) is a `Σ^k_3` circuit
when every CNF in `C` is a `k`-CNF. -/
@[expose] def IsSigma3k (k : ℕ) {n : ℕ} (C : AltFormula n 3) : Prop :=
  ∀ F ∈ C, IsKCNF k F

/-- A depth-3 alternating formula `C` computes `f` as an Or-And-Or (`Σ_3`) circuit when
`AltFormula.eval .or C x = f x` for all `x`. -/
@[expose] def ComputesSigma3 {n : ℕ} (C : AltFormula n 3) (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, AltFormula.eval .or C x = f x

theorem eval_or_altFormula3_eq_true_iff {n : ℕ} (C : AltFormula n 3) (x : BitString n) :
    AltFormula.eval .or C x = true ↔ ∃ F ∈ C, CNF.eval x F = true := by
  change (C.any fun F : CNF (Fin n) ↦ CNF.eval x F) = true ↔ _
  exact List.any_eq_true

private lemma card_weightLayer (n t : ℕ) :
    (Finset.univ.filter fun x : BitString n ↦ weight x = t).card = n.choose t := by
  have hbij : (Finset.univ.filter fun x : BitString n ↦ weight x = t).card =
      ((Finset.univ : Finset (Fin n)).powersetCard t).card := by
    refine Finset.card_nbij' (fun x ↦ Finset.univ.filter fun v ↦ x v = true)
      (fun S v ↦ decide (v ∈ S)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ] at hx ⊢
      exact hx
    · intro S hS
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ] at hS ⊢
      change (Finset.univ.filter fun v : Fin n ↦ decide (v ∈ S) = true).card = t
      simpa using hS
    · intro x _
      funext v
      cases h : x v <;> simp [h]
    · intro S _
      ext v
      simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Generic covering reduction for `Σ^k_3` circuits computing `Cslib.majority n`: if every
`k`-CNF over `n` variables with no satisfying assignment of weight `< ⌈n / 2⌉` has at most `B`
satisfying assignments of weight `⌈n / 2⌉`, then every `Σ^k_3` circuit computing `majority n`
contains at least `choose n ⌈n / 2⌉ / B` top-level CNFs. -/
theorem sigma3k_majority_lower_bound_of_enum_bound {n k : ℕ} {B : ℝ} (hB : 0 < B)
    (hEnum : ∀ F : CNF (Fin n), IsKCNF k F →
      (∀ x : BitString n, CNF.eval x F = true → (n + 1) / 2 ≤ weight x) →
      (#{x : BitString n | CNF.eval x F = true ∧ weight x = (n + 1) / 2} : ℝ) ≤ B)
    {C : AltFormula n 3} (hC_k : IsSigma3k k C) (hC_maj : ComputesSigma3 C (majority n)) :
    ((n.choose ((n + 1) / 2) : ℝ) / B) ≤ (C.length : ℝ) := by
  rw [div_le_iff₀ hB]
  set t := (n + 1) / 2
  have hcover : (Finset.univ.filter fun x : BitString n ↦ weight x = t) ⊆
      (C.toFinset).biUnion fun F : CNF (Fin n) ↦ Finset.univ.filter fun x : BitString n ↦
        CNF.eval x F = true ∧ weight x = t := by
    intro x hx
    have hwt : weight x = t := (Finset.mem_filter.mp hx).2
    have hmaj : majority n x = true := majority_eq_true_iff.mpr hwt.ge
    have hev : AltFormula.eval .or C x = true := (hC_maj x).trans hmaj
    rw [eval_or_altFormula3_eq_true_iff] at hev
    obtain ⟨F, hFC, hFx⟩ := hev
    exact Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr hFC,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hFx, hwt⟩⟩
  have hcard_nat : n.choose t ≤
      ∑ F ∈ C.toFinset, #{x : BitString n | CNF.eval x F = true ∧ weight x = t} := by
    rw [← card_weightLayer n t]
    exact (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hcard_real : (n.choose t : ℝ) ≤
      ∑ F ∈ C.toFinset, (#{x : BitString n | CNF.eval x F = true ∧ weight x = t} : ℝ) := by
    exact_mod_cast hcard_nat
  have hterm : ∀ F ∈ C.toFinset,
      (#{x : BitString n | CNF.eval x F = true ∧ weight x = t} : ℝ) ≤ B := by
    intro F hF
    have hFC : F ∈ C := List.mem_toFinset.mp hF
    refine hEnum F (hC_k F hFC) fun x hFx ↦ ?_
    have hev : AltFormula.eval .or C x = true :=
      (eval_or_altFormula3_eq_true_iff C x).mpr ⟨F, hFC, hFx⟩
    exact majority_eq_true_iff.mp ((hC_maj x).symm.trans hev)
  calc
    (n.choose t : ℝ)
      ≤ ∑ F ∈ C.toFinset, (#{x : BitString n | CNF.eval x F = true ∧ weight x = t} : ℝ) :=
        hcard_real
    _ ≤ ∑ _F ∈ C.toFinset, B := Finset.sum_le_sum hterm
    _ = (C.toFinset.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C.length : ℝ) * B := by
      gcongr
      exact_mod_cast List.toFinset_card_le C

private def restrictLastLiteral {n : ℕ} (l : Literal (Fin (n + 1))) :
    Option (Option (Literal (Fin n))) :=
  Fin.lastCases (if l.2 then none else some none) (fun i ↦ some (some (i, l.2))) l.1

private def restrictLastClause {n : ℕ} : Clause (Fin (n + 1)) → Option (Clause (Fin n))
  | [] => some []
  | l :: cs =>
    match restrictLastLiteral l, restrictLastClause cs with
    | none, _ => none
    | _, none => none
    | some none, some c' => some c'
    | some (some l'), some c' => some (l' :: c')

/-- Restrict a CNF on `Fin (n + 1)` by fixing the last coordinate to `true`. -/
def restrictLastTrueCNF {n : ℕ} (F : CNF (Fin (n + 1))) : CNF (Fin n) :=
  F.filterMap restrictLastClause

/-- Restrict a `Σ_3` formula on `Fin (n + 1)` by fixing the last coordinate to `true`. -/
def restrictLastTrueSigma3 {n : ℕ} (C : AltFormula (n + 1) 3) : AltFormula n 3 :=
  C.map restrictLastTrueCNF

private lemma eval_restrictLastClause {n : ℕ} (c : Clause (Fin (n + 1))) (x : BitString n) :
    match restrictLastClause c with
    | none => c.eval (Fin.snoc x true) = true
    | some c' => c'.eval x = c.eval (Fin.snoc x true) ∧ c'.length ≤ c.length := by
  induction c with
  | nil => simp [restrictLastClause]
  | cons l cs ih =>
    rcases l with ⟨idx, pol⟩
    cases hcs : restrictLastClause cs with
    | none =>
      rw [hcs] at ih
      refine Fin.lastCases ?_ ?_ idx
      · cases pol <;> simp [restrictLastClause, restrictLastLiteral, hcs, ih]
      · intro i; simp [restrictLastClause, restrictLastLiteral, hcs, ih]
    | some c' =>
      rw [hcs] at ih
      obtain ⟨heval, hlen⟩ := ih
      refine Fin.lastCases ?_ ?_ idx
      · cases pol with
        | true => simp [restrictLastClause, restrictLastLiteral, hcs]
        | false =>
          simp only [restrictLastClause, restrictLastLiteral, Fin.lastCases_last,
            Bool.false_eq_true, ↓reduceIte, hcs, Clause.eval_cons, Literal.eval_mk,
            Fin.snoc_last, List.length_cons]
          exact ⟨by simpa using heval, Nat.le_succ_of_le hlen⟩
      · intro i
        simp only [restrictLastClause, restrictLastLiteral, Fin.lastCases_castSucc, hcs,
          Clause.eval_cons, Literal.eval_mk, Fin.snoc_castSucc, heval, List.length_cons,
          Nat.add_le_add_iff_right]
        exact ⟨trivial, hlen⟩

theorem eval_restrictLastTrueCNF {n : ℕ} (F : CNF (Fin (n + 1))) (x : BitString n) :
    CNF.eval x (restrictLastTrueCNF F) = CNF.eval (Fin.snoc x true) F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [restrictLastTrueCNF, List.filterMap_cons]
    have hc := eval_restrictLastClause c x
    cases hrc : restrictLastClause c with
    | none =>
      rw [hrc] at hc
      rw [CNF.eval_cons, hc, Bool.true_and, ← restrictLastTrueCNF, ih]
    | some c' =>
      rw [hrc] at hc
      rw [CNF.eval_cons, CNF.eval_cons, hc.1, ← restrictLastTrueCNF, ih]

theorem isKCNF_restrictLastTrueCNF {n k : ℕ} {F : CNF (Fin (n + 1))} (hF : IsKCNF k F) :
    IsKCNF k (restrictLastTrueCNF F) := by
  intro c' hc'
  rw [restrictLastTrueCNF, List.mem_filterMap] at hc'
  obtain ⟨c, hcF, hrc⟩ := hc'
  have hprop := eval_restrictLastClause c (fun _ ↦ false)
  rw [hrc] at hprop
  exact hprop.2.trans (hF c hcF)

/-- Restricting the last coordinate of a `Σ^k_3` formula computing `majority (2 * m + 1)` to `true`
yields a `Σ^k_3` formula of the exact same top-level size computing `majority (2 * m)`. -/
theorem restrictLastTrueSigma3_majority {m k : ℕ} {C : AltFormula (2 * m + 1) 3}
    (hC_k : IsSigma3k k C) (hC_maj : ComputesSigma3 C (majority (2 * m + 1))) :
    IsSigma3k k (restrictLastTrueSigma3 C) ∧
      (restrictLastTrueSigma3 C).length = C.length ∧
      ComputesSigma3 (restrictLastTrueSigma3 C) (majority (2 * m)) := by
  refine ⟨?_, List.length_map _, fun x ↦ ?_⟩
  · intro F' hF'
    rw [restrictLastTrueSigma3, List.mem_map] at hF'
    obtain ⟨F, hFC, rfl⟩ := hF'
    exact isKCNF_restrictLastTrueCNF (hC_k F hFC)
  · rw [Bool.eq_iff_iff, eval_or_altFormula3_eq_true_iff]
    have hsnoc : AltFormula.eval .or C (Fin.snoc x true) =
        majority (2 * m + 1) (Fin.snoc x true) := hC_maj (Fin.snoc x true)
    have hwt : weight (Fin.snoc x true) = weight x + 1 := by
      rw [weight_eq_sum_toNat, weight_eq_sum_toNat, Fin.sum_univ_castSucc]
      simp [Fin.snoc]
    have hmaj_eq : majority (2 * m + 1) (Fin.snoc x true) = majority (2 * m) x := by
      rw [Bool.eq_iff_iff, majority_eq_true_iff, majority_eq_true_iff, hwt]
      omega
    rw [← hmaj_eq, ← hsnoc, eval_or_altFormula3_eq_true_iff]
    constructor
    · rintro ⟨F', hF', hF'x⟩
      rw [restrictLastTrueSigma3, List.mem_map] at hF'
      obtain ⟨F, hFC, rfl⟩ := hF'
      rw [eval_restrictLastTrueCNF] at hF'x
      exact ⟨F, hFC, hF'x⟩
    · rintro ⟨F, hFC, hFx⟩
      refine ⟨restrictLastTrueCNF F, List.mem_map.mpr ⟨F, hFC, rfl⟩, ?_⟩
      rwa [eval_restrictLastTrueCNF]

end Sigma3Circuits

section KSATReduction

/-- Scan Hamming spheres of radius `0, 1, ..., ⌊n / 2⌋` around `α` using a local enumeration
oracle. -/
def ksatSearchFrom {n : ℕ} (F : CNF (Fin n)) (α : BitString n)
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n)) : Bool :=
  F.eval α || (List.range (n / 2)).any fun i ↦ !(enumSolver F α (i + 1)).isEmpty

/-- Decide satisfiability of a `k`-CNF by scanning up to radius `⌊n / 2⌋` from `0^n` and `1^n`. -/
def ksatDecideFromEnum {n : ℕ} (F : CNF (Fin n))
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n)) : Bool :=
  ksatSearchFrom F (fun _ ↦ false) enumSolver || ksatSearchFrom F (fun _ ↦ true) enumSolver

private lemma ksatSearchFrom_eq_true_iff {n k : ℕ} {F : CNF (Fin n)} (hF : IsKCNF k F)
    (α : BitString n)
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n))
    (hSound : ∀ F' α' t, IsKCNF k F' →
      (∀ β, F'.eval β = true → t ≤ hammingDist β α') →
      ∀ β, β ∈ enumSolver F' α' t ↔ F'.eval β = true ∧ hammingDist β α' = t) :
    ksatSearchFrom F α enumSolver = true ↔
      ∃ β : BitString n, F.eval β = true ∧ hammingDist β α ≤ n / 2 := by
  constructor
  · intro h
    simp only [ksatSearchFrom, Bool.or_eq_true, List.any_eq_true, List.mem_range,
      Bool.not_eq_true'] at h
    rcases h with hα | ⟨i, hi, hne⟩
    · exact ⟨α, hα, by simp⟩
    · by_cases hlt : ∃ β, F.eval β = true ∧ hammingDist β α < i + 1
      · obtain ⟨β, hβ, hd⟩ := hlt
        exact ⟨β, hβ, by omega⟩
      · push Not at hlt
        obtain ⟨β, hβ⟩ := List.exists_mem_of_ne_nil _ (List.isEmpty_eq_false_iff.mp hne)
        have hspec := (hSound F α (i + 1) hF hlt β).mp hβ
        exact ⟨β, hspec.1, by omega⟩
  · rintro ⟨β, hβ, hdist⟩
    by_cases h0 : F.eval α = true
    · simp [ksatSearchFrom, h0]
    · classical
      let S : Finset ℕ := (Finset.range (n / 2 + 1)).filter fun d ↦
        ∃ γ : BitString n, F.eval γ = true ∧ hammingDist γ α = d
      have hSne : S.Nonempty := ⟨hammingDist β α, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), β, hβ, rfl⟩⟩
      set d₀ := S.min' hSne
      have hd₀_mem := Finset.min'_mem S hSne
      simp only [S, Finset.mem_filter, Finset.mem_range] at hd₀_mem
      obtain ⟨hd₀_le, γ₀, hγ₀, hd₀_eq⟩ := hd₀_mem
      have hd₀_le_half : d₀ ≤ n / 2 := Nat.lt_succ_iff.mp hd₀_le
      have hd₀_pos : 0 < d₀ := by
        by_contra hzero
        have hd0 : d₀ = 0 := by omega
        have heq : γ₀ = α := hammingDist_eq_zero.mp (hd₀_eq.trans hd0)
        exact h0 (heq ▸ hγ₀)
      have h_none_lt : ∀ γ : BitString n, F.eval γ = true → d₀ ≤ hammingDist γ α := by
        intro γ hγ
        by_contra hlt
        push Not at hlt
        have hmem : hammingDist γ α ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), γ, hγ, rfl⟩
        have hmin := Finset.min'_le S _ hmem
        omega
      have hγ_in : γ₀ ∈ enumSolver F α d₀ :=
        (hSound F α d₀ hF h_none_lt γ₀).mpr ⟨hγ₀, hd₀_eq⟩
      simp only [ksatSearchFrom, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        Bool.not_eq_true', List.isEmpty_eq_false_iff]
      refine Or.inr ⟨d₀ - 1, by omega, ?_⟩
      have hsub : d₀ - 1 + 1 = d₀ := by omega
      rw [hsub]
      exact List.ne_nil_of_mem hγ_in

/-- Correctness of reducing `k`-SAT to local Hamming-sphere enumeration up to radius `⌊n / 2⌋`
from `0^n` and `1^n`. -/
theorem ksatDecideFromEnum_eq_true_iff {n k : ℕ} {F : CNF (Fin n)} (hF : IsKCNF k F)
    (enumSolver : CNF (Fin n) → BitString n → ℕ → List (BitString n))
    (hSound : ∀ F' α' t, IsKCNF k F' →
      (∀ β, F'.eval β = true → t ≤ hammingDist β α') →
      ∀ β, β ∈ enumSolver F' α' t ↔ F'.eval β = true ∧ hammingDist β α' = t) :
    ksatDecideFromEnum F enumSolver = true ↔ F.Satisfiable := by
  rw [ksatDecideFromEnum, Bool.or_eq_true,
    ksatSearchFrom_eq_true_iff hF _ enumSolver hSound,
    ksatSearchFrom_eq_true_iff hF _ enumSolver hSound]
  constructor
  · rintro (⟨β, hβ, _⟩ | ⟨β, hβ, _⟩)
    · exact ⟨β, hβ⟩
    · exact ⟨β, hβ⟩
  · rintro ⟨β, hβ⟩
    have hd0 : hammingDist β (fun _ ↦ false) = weight β := by
      rw [weight_eq_hammingNorm]; rfl
    have hd1 : hammingDist β (fun _ ↦ true) = n - weight β := by
      have hsum : hammingDist β (fun _ ↦ true) + weight β = n := by
        have h := weight_not_add β
        simp only [Fintype.card_fin] at h
        have h' : hammingDist β (fun _ ↦ true) = weight (fun i ↦ !β i) := by
          rw [← hammingDist_xorAssign_right (fun i ↦ !β i) (fun _ ↦ true)]
          congr 1
          funext i
          unfold xorAssign
          dsimp only
          cases β i <;> rfl
        omega
      omega
    have hle : weight β ≤ n := weight_le_length β
    by_cases hw : weight β ≤ n / 2
    · exact Or.inl ⟨β, hβ, by omega⟩
    · exact Or.inr ⟨β, hβ, by omega⟩

end KSATReduction

section BinomialEntropy

/-- Binary entropy in bits: `H_2(x) = -(x log x + (1 - x) log (1 - x)) / log 2`. -/
@[expose] noncomputable def binEntropyBits (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2

/-- Exact binomial-tail entropy bound: for `0 < n` and `2 * k ≤ n`,
`∑_{i=0}^k choose n i ≤ 2^{n H_2(k / n)}`. -/
theorem sum_choose_le_two_pow_binEntropy {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n) :
    (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * binEntropyBits ((k : ℝ) / n)) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [binEntropyBits]
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hkn : k ≤ n := by omega
    have hlt_n : k < n := by omega
    set p : ℝ := (k : ℝ) / (n : ℝ)
    have hp_pos : 0 < p := div_pos hkpos hnpos
    have h1mp_pos : 0 < 1 - p := by
      have : p < 1 := (div_lt_one hnpos).mpr (by exact_mod_cast hlt_n)
      linarith
    have hp_le : p ≤ 1 - p := by
      have : p ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hnpos (by norm_num)]
        have : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
        linarith
      linarith
    have hbinom : (1 : ℝ) = ∑ i ∈ Finset.range (n + 1),
        p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
      have h := add_pow p (1 - p) n
      simp only [add_sub_cancel, one_pow] at h
      exact h
    have hsub : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
      Finset.range_mono (by omega)
    have hterm_ge : ∀ i ∈ Finset.range (k + 1),
        p ^ k * (1 - p) ^ (n - k) ≤ p ^ i * (1 - p) ^ (n - i) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hki : k = i + (k - i) := by omega
      have hni : n - i = (k - i) + (n - k) := by omega
      have hpow_le : p ^ (k - i) ≤ (1 - p) ^ (k - i) :=
        pow_le_pow_left₀ hp_pos.le hp_le (k - i)
      have h1 : 0 ≤ p ^ i := pow_nonneg hp_pos.le i
      have h2 : 0 ≤ (1 - p) ^ (n - k) := pow_nonneg h1mp_pos.le (n - k)
      have h3 : p ^ i * p ^ (k - i) * (1 - p) ^ (n - k) ≤
          p ^ i * (1 - p) ^ (k - i) * (1 - p) ^ (n - k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le h1) h2
      have hpk : p ^ k = p ^ i * p ^ (k - i) := by conv_lhs => rw [hki, pow_add]
      have h1ni : (1 - p) ^ (n - i) = (1 - p) ^ (k - i) * (1 - p) ^ (n - k) := by
        conv_lhs => rw [hni, pow_add]
      rw [hpk, h1ni]
      linarith
    have hprod_le : p ^ k * (1 - p) ^ (n - k) *
        (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ≤ 1 := by
      calc
        p ^ k * (1 - p) ^ (n - k) * (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ))
          = ∑ i ∈ Finset.range (k + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose i : ℝ) := by
              rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ Finset.range (k + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
              refine Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_right (hterm_ge i hi) (Nat.cast_nonneg _)
        _ ≤ ∑ i ∈ Finset.range (n + 1), p ^ i * (1 - p) ^ (n - i) * (n.choose i : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by positivity
        _ = 1 := hbinom.symm
    have hpow_eq : p ^ k * (1 - p) ^ (n - k) =
        ((2 : ℝ) ^ ((n : ℝ) * binEntropyBits p))⁻¹ := by
      have hlhs_pos : 0 < p ^ k * (1 - p) ^ (n - k) := by positivity
      have hlog_lhs : Real.log (p ^ k * (1 - p) ^ (n - k)) =
          (n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) := by
        rw [Real.log_mul (pow_pos hp_pos k).ne' (pow_pos h1mp_pos (n - k)).ne',
          Real.log_pow, Real.log_pow]
        have hnp : (n : ℝ) * p = (k : ℝ) := mul_div_cancel₀ _ hnpos.ne'
        have hn1p : (n : ℝ) * (1 - p) = ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hkn, mul_sub, mul_one, hnp]
        have hcalc : (n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)) =
            ((n : ℝ) * p) * Real.log p + ((n : ℝ) * (1 - p)) * Real.log (1 - p) := by ring
        rw [hcalc, hnp, hn1p]
      have h2eq : (2 : ℝ) ^ ((n : ℝ) * binEntropyBits p) =
          Real.exp (-((n : ℝ) * (p * Real.log p + (1 - p) * Real.log (1 - p)))) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), binEntropyBits]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
        congr 1
        field_simp
      rw [h2eq, ← Real.exp_neg, neg_neg, ← hlog_lhs, Real.exp_log hlhs_pos]
    have h2pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropyBits p) := by positivity
    rw [hpow_eq] at hprod_le
    have := mul_le_mul_of_nonneg_left hprod_le h2pos.le
    rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul, mul_one] at this
    exact this

end BinomialEntropy

end CslibFrontier.Computability.Circuit.Boolean.SigmaThree
