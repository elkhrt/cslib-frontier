/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Addition
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low-Weight Chevalley-Warning Theorem over `𝔽₂`

Formalizes Warning's Second Theorem, the Croot–Lev–Pach (CLP) matrix rank bound for shift matrices
`(x, y) ↦ f(x + y)` on the Boolean cube, sumset common-solution existence, and the binomial
low-weight Chevalley-Warning theorem over `ZMod 2`.

## Main results

* `warning_second_zmod_bitString`: Warning's Second Theorem over `ZMod 2` (`2 ^ (n - D) ≤ #sols`).
* `clp_matrix_rank_le`: CLP matrix rank bound `rank(f(x + y)) ≤ 2 * ∑_{i ≤ ⌊r/2⌋} C(n, i)`.
* `common_solution_sumset_exists_ne`: if `|A| > 2 * ∑_{i ≤ ⌊Δ/2⌋} C(n, i)` where `A` consists of
  common solutions, then `A + A` contains a nonzero common solution.
* `lowWeight_chevalleyWarning_binomial`: if `D < n` and
  `2^(D + 1) * ∑_{i ≤ ⌊Δ/2⌋} C(n, i) < ∑_{i ≤ ⌊w/2⌋} C(n, i)`, then `F` has a nonzero common
  solution of Hamming weight at most `w`.
-/

public section

namespace CslibFrontier.Foundations.BooleanAnalysis.LowDegree

open Cslib Cslib.BitString
open Finset Matrix Module

/-! ### Polynomial Evaluation, Degree Sums, and Hamming Weight -/

/-- Evaluate a multivariate polynomial over `ZMod 2` on a bitstring. -/
@[expose] noncomputable def evalZMod {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) : ZMod 2 :=
  MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) f

theorem evalZMod_eq_eval {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    evalZMod f x = MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) f := rfl

private theorem aeval_bitVal_apply {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) :
    MvPolynomial.aeval (fun i (y : BitString n) => bitVal (ZMod 2) (y i)) f x = evalZMod f x := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [evalZMod]
  | add p q hp hq => simp [evalZMod, hp, hq]
  | mul_X p i hp => simp [evalZMod, hp]

theorem evalZMod_mem_lowDegree {n r : ℕ} {f : MvPolynomial (Fin n) (ZMod 2)}
    (hf : f.totalDegree ≤ r) :
    evalZMod f ∈ lowDegree (ZMod 2) (Fin n) r := by
  rw [lowDegree_eq_map_restrictTotalDegree]
  refine ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf, ?_⟩
  funext x
  exact aeval_bitVal_apply f x

/-- Sum of nonlinear degrees (`totalDegree > 1`) of a finite polynomial system. -/
@[expose] noncomputable def nonlinearDegree {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) : ℕ :=
  ∑ i with 1 < (F i).totalDegree, (F i).totalDegree

/-- Total cumulative degree of a finite polynomial system. -/
@[expose] noncomputable def cumulativeDegree {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) : ℕ :=
  ∑ i, (F i).totalDegree

/-- Common Boolean solutions to a system `F` of polynomials over `ZMod 2`. -/
@[expose] def IsCommonSolution {n : ℕ} {ι : Type*}
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) : Prop :=
  ∀ i, evalZMod (F i) x = 0

/-- Hamming weight of a bitstring. -/
@[expose] def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  #{i : Fin n | x i = true}

theorem hammingWeight_eq_card {n : ℕ} (x : BitString n) :
    hammingWeight x = #{i : Fin n | x i = true} := rfl

theorem hammingWeight_add_le {n : ℕ} (x y : BitString n) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  have hsub : ({i : Fin n | (x + y) i = true} : Finset (Fin n)) ⊆
      ({i : Fin n | x i = true} : Finset (Fin n)) ∪
        ({i : Fin n | y i = true} : Finset (Fin n)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Bool.add_eq_xor] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx : x i <;> cases hy : y i <;> simp_all
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem card_finset_card_le_eq_sum_choose (n k : ℕ) :
    #{S : Finset (Fin n) | #S ≤ k} = ∑ j ∈ Finset.range (k + 1), Nat.choose n j := by
  classical
  have huniv : Finset.univ.filter (fun S : Finset (Fin n) => #S ≤ k) =
      (Finset.range (k + 1)).biUnion
        (fun j => Finset.univ.filter fun S : Finset (Fin n) => #S = j) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨#S, h, rfl⟩, fun ⟨j, hj, hS⟩ => hS ▸ hj⟩
  rw [huniv, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hpc := Finset.card_powersetCard j (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at hpc
    rw [← hpc]
    congr 1
    ext S
    simp [Finset.mem_powersetCard]
  · intro i _ j _ hij
    exact Finset.disjoint_filter.mpr fun S _ h1 h2 => hij (h1.symm.trans h2)

/-! ### BitString / `ZMod 2` Bridges -/

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hz : z.val = 0 ∨ z.val = 1 := by have := ZMod.val_lt z; omega
  rcases hz with h | h
  · exact Or.inl (ZMod.val_injective 2 (by simpa using h))
  · exact Or.inr (ZMod.val_injective 2 (h.trans (by decide : (1 : ZMod 2).val = 1).symm))

private def bitStringZModEquiv (n : ℕ) : BitString n ≃ (Fin n → ZMod 2) where
  toFun x i := bitVal (ZMod 2) (x i)
  invFun v i := decide (v i = 1)
  left_inv x := funext fun i => by cases hx : x i <;> simp [bitVal, hx]
  right_inv v := funext fun i => by rcases zmod2_cases (v i) with h | h <;> simp [bitVal, h]

private theorem bitStringZModEquiv_zero (n : ℕ) : bitStringZModEquiv n 0 = 0 := by
  funext i; simp [bitStringZModEquiv, bitVal]

private theorem evalZMod_eq_eval_equiv {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) : evalZMod f x = MvPolynomial.eval (bitStringZModEquiv n x) f :=
  rfl

private theorem card_sols_bitString_eq_zmod {n : ℕ} (S : Finset (MvPolynomial (Fin n) (ZMod 2))) :
    (Finset.univ.filter fun x : BitString n => ∀ f ∈ S, evalZMod f x = 0).card =
      (Finset.univ.filter fun v : Fin n → ZMod 2 => ∀ f ∈ S, MvPolynomial.eval v f = 0).card := by
  refine Finset.card_bij (fun x _ => bitStringZModEquiv n x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
  · intro x₁ _ x₂ _ h; exact (bitStringZModEquiv n).injective h
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨(bitStringZModEquiv n).symm v, ?_, (bitStringZModEquiv n).apply_symm_apply v⟩
    intro f hf
    rw [evalZMod_eq_eval_equiv, (bitStringZModEquiv n).apply_symm_apply v]
    exact hv f hf

/-! ### Warning's Second Theorem over `𝔽₂` -/

private theorem card_nonzero_hyperplanes_through {n : ℕ} (v : Fin n → ZMod 2) (hv : v ≠ 0) :
    (Finset.univ.filter fun c : Fin n → ZMod 2 => c ≠ 0 ∧ c ⬝ᵥ v = 0).card =
      2 ^ (n - 1) - 1 := by
  classical
  have hex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_one : v i₀ = 1 := (zmod2_cases (v i₀)).resolve_left hi₀
  have hn_pos : 1 ≤ n := Fin.pos i₀
  let toggle : (Fin n → ZMod 2) → (Fin n → ZMod 2) := fun c i => if i = i₀ then c i + 1 else c i
  have htoggle_invol : Function.Involutive toggle := by
    intro c; funext i
    by_cases hi : i = i₀
    · subst hi; simp only [toggle, ite_true, add_assoc]
      rw [show (1 + 1 : ZMod 2) = 0 by decide, add_zero]
    · simp [toggle, hi]
  have htoggle_dot (c : Fin n → ZMod 2) : toggle c ⬝ᵥ v = c ⬝ᵥ v + 1 := by
    simp only [dotProduct, toggle]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ (fun i => c i * v i) (Finset.mem_univ i₀)]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (if i = i₀ then c i + 1 else c i) * v i =
        ∑ i ∈ Finset.univ.erase i₀, c i * v i :=
      Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    simp only [ite_true]
    rw [hi₀_one, mul_one, mul_one, hrest]; ring
  let A₀ := Finset.univ.filter fun c : Fin n → ZMod 2 => c ⬝ᵥ v = 0
  let A₁ := Finset.univ.filter fun c : Fin n → ZMod 2 => c ⬝ᵥ v = 1
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_filter.mpr fun c _ h0 h1 => by
    rw [h0] at h1; exact zero_ne_one h1
  have hunion : A₀ ∪ A₁ = Finset.univ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A₀, A₁]
    rcases zmod2_cases (c ⬝ᵥ v) with h | h <;> simp [h]
  have hbij : A₀.card = A₁.card := by
    refine Finset.card_bij (fun c _ => toggle c) ?_ ?_ ?_
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₀, A₁] at hc ⊢
      rw [htoggle_dot, hc, zero_add]
    · intro c₁ _ c₂ _ h; exact htoggle_invol.injective h
    · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A₀, A₁] at hc ⊢
      refine ⟨toggle c, ?_, htoggle_invol c⟩; rw [htoggle_dot, hc]; decide
  have hA0_card : A₀.card = 2 ^ (n - 1) := by
    have hsum : A₀.card + A₁.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn_pos]
    omega
  have h0_mem : (0 : Fin n → ZMod 2) ∈ A₀ := by simp [A₀, zero_dotProduct]
  have hfilt : Finset.univ.filter (fun c : Fin n → ZMod 2 => c ≠ 0 ∧ c ⬝ᵥ v = 0) =
      A₀.erase 0 := by ext c; simp [A₀, and_comm]
  rw [hfilt, Finset.card_erase_of_mem h0_mem, hA0_card]

private theorem warning_second_zmod : ∀ (m n : ℕ) (S : Finset (MvPolynomial (Fin n) (ZMod 2)))
    (x₀ : Fin n → ZMod 2), (∀ f ∈ S, MvPolynomial.eval x₀ f = 0) →
    m ≤ n - ∑ f ∈ S, f.totalDegree →
    2 ^ m ≤
      (Finset.univ.filter fun v : Fin n → ZMod 2 => ∀ f ∈ S, MvPolynomial.eval v f = 0).card := by
  intro m
  induction m with
  | zero =>
    intro n S x₀ hx₀ _; rw [pow_zero]
    exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  | succ m ih =>
    intro n S x₀ hx₀ hm
    let A : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun v => ∀ f ∈ S, MvPolynomial.eval v f = 0
    have hx₀_mem : x₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
    have hn_pos : m + 1 ≤ n := by omega
    by_cases hm0 : m = 0
    · subst hm0
      have hsum_lt : (∑ f ∈ S, f.totalDegree) < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]; omega
      have hdvd : 2 ∣
          Fintype.card {v : Fin n → ZMod 2 // ∀ f ∈ S, MvPolynomial.eval v f = 0} :=
        char_dvd_card_solutions_of_sum_lt (K := ZMod 2) (σ := Fin n)
          (s := S) (f := id) 2 hsum_lt
      have hcard_eq :
          Fintype.card {v : Fin n → ZMod 2 // ∀ f ∈ S, MvPolynomial.eval v f = 0} = A.card := by
        rw [Fintype.card_subtype]
      rw [hcard_eq] at hdvd
      have hA_pos : 0 < A.card := Finset.card_pos.mpr ⟨x₀, hx₀_mem⟩
      rcases hdvd with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by rintro rfl; omega
      rw [pow_one, hk]; omega
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      let lin (c : Fin n → ZMod 2) : MvPolynomial (Fin n) (ZMod 2) :=
        ∑ i : Fin n, MvPolynomial.C (c i) * (MvPolynomial.X i - MvPolynomial.C (x₀ i))
      have hlin_deg (c : Fin n → ZMod 2) : (lin c).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        calc
          (MvPolynomial.C (c i) * (MvPolynomial.X i - MvPolynomial.C (x₀ i))).totalDegree
            ≤ (MvPolynomial.C (c i)).totalDegree +
                (MvPolynomial.X i - MvPolynomial.C (x₀ i)).totalDegree :=
              MvPolynomial.totalDegree_mul _ _
          _ = (MvPolynomial.X i - MvPolynomial.C (x₀ i)).totalDegree := by
                rw [MvPolynomial.totalDegree_C, zero_add]
          _ ≤ max (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)).totalDegree
                (MvPolynomial.C (x₀ i)).totalDegree := MvPolynomial.totalDegree_sub _ _
          _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]
      have hlin_eval (c v : Fin n → ZMod 2) : MvPolynomial.eval v (lin c) = c ⬝ᵥ (v - x₀) := by
        simp [lin, dotProduct]
      have hlin_x₀ (c : Fin n → ZMod 2) : MvPolynomial.eval x₀ (lin c) = 0 := by simp [hlin_eval]
      have hc_bound (c : Fin n → ZMod 2) (hc : c ≠ 0) :
          2 ^ m ≤
            (Finset.univ.filter fun v : Fin n → ZMod 2 => v ∈ A ∧ c ⬝ᵥ (v - x₀) = 0).card := by
        let S' := insert (lin c) S
        have hx₀' : ∀ f ∈ S', MvPolynomial.eval x₀ f = 0 := by
          intro f hf; rcases Finset.mem_insert.mp hf with rfl | hfS
          · exact hlin_x₀ c
          · exact hx₀ f hfS
        have hsum_le : ∑ f ∈ S', f.totalDegree ≤ (∑ f ∈ S, f.totalDegree) + 1 := by
          dsimp only [S']
          by_cases hmem : lin c ∈ S
          · rw [Finset.insert_eq_of_mem hmem]; omega
          · rw [Finset.sum_insert hmem, add_comm]; exact Nat.add_le_add_left (hlin_deg c) _
        have ih_c := ih n S' x₀ hx₀' (by omega)
        refine ih_c.trans (Finset.card_le_card fun v hv => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S', Finset.mem_insert] at hv ⊢
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun f hf => hv f (Or.inr hf)⟩, ?_⟩
        rw [← hlin_eval c v]; exact hv (lin c) (Or.inl rfl)
      let C := Finset.univ.filter fun c : Fin n → ZMod 2 => c ≠ 0
      let A' := A.erase x₀
      let rel : (Fin n → ZMod 2) → (Fin n → ZMod 2) → Prop := fun c v => c ⬝ᵥ (v - x₀) = 0
      have hdouble :
          ∑ c ∈ C, (A'.filter fun v => rel c v).card =
            ∑ v ∈ A', (C.filter fun c => rel c v).card := by
        calc
          ∑ c ∈ C, (A'.filter fun v => rel c v).card
            = ∑ c ∈ C, ∑ v ∈ A', if rel c v then 1 else 0 :=
              Finset.sum_congr rfl fun c _ => Finset.card_filter _ _
          _ = ∑ v ∈ A', ∑ c ∈ C, if rel c v then 1 else 0 := Finset.sum_comm
          _ = ∑ v ∈ A', (C.filter fun c => rel c v).card :=
              Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
      have hleft_ge : C.card * (2 ^ m - 1) ≤ ∑ c ∈ C, (A'.filter fun v => rel c v).card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun c hc => ?_
        have hsub : (Finset.univ.filter fun v : Fin n → ZMod 2 => v ∈ A ∧ rel c v) =
            insert x₀ (A'.filter fun v => rel c v) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, A']
          constructor
          · rintro ⟨hvA, hvrel⟩
            by_cases hvx : v = x₀
            · exact Or.inl hvx
            · exact Or.inr ⟨⟨hvx, hvA⟩, hvrel⟩
          · rintro (rfl | ⟨⟨_, hvA⟩, hvrel⟩)
            · exact ⟨hx₀_mem, by simp [rel]⟩
            · exact ⟨hvA, hvrel⟩
        have hc_b := hc_bound c (Finset.mem_filter.mp hc).2
        rw [hsub] at hc_b
        have hle := hc_b.trans (Finset.card_insert_le _ _)
        omega
      have hright_eq : ∑ v ∈ A', (C.filter fun c => rel c v).card =
          A'.card * (2 ^ (n - 1) - 1) := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv_ne : v - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hv).1
        have hfilt_eq : C.filter (fun c => rel c v) =
            Finset.univ.filter fun c : Fin n → ZMod 2 => c ≠ 0 ∧ c ⬝ᵥ (v - x₀) = 0 := by
          ext c; simp [C, rel, and_comm]
        rw [hfilt_eq, card_nonzero_hyperplanes_through (v - x₀) hv_ne]
      have hC_card : C.card = 2 ^ n - 1 := by
        have h0_univ : (0 : Fin n → ZMod 2) ∈ Finset.univ := Finset.mem_univ _
        have hC_eq : C = Finset.univ.erase 0 := by ext c; simp [C]
        rw [hC_eq, Finset.card_erase_of_mem h0_univ, Finset.card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
      have hineq : (2 ^ n - 1) * (2 ^ m - 1) ≤ (A.card - 1) * (2 ^ (n - 1) - 1) := by
        rw [← hC_card, ← Finset.card_erase_of_mem hx₀_mem, ← hright_eq, ← hdouble]
        exact hleft_ge
      by_contra hlt; push Not at hlt; change A.card < 2 ^ (m + 1) at hlt
      have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      have hA_le : A.card - 1 ≤ 2 ^ (m + 1) - 2 := by omega
      have hpow_m : 1 ≤ 2 ^ m - 1 := by have : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2; omega
      have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hmul_le : (A.card - 1) * (2 ^ (n - 1) - 1) ≤ (2 ^ (m + 1) - 2) * (2 ^ (n - 1) - 1) :=
        Nat.mul_le_mul_right _ hA_le
      have hpow_nZ : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by exact_mod_cast hpow_n
      have hpow_m1Z : (2 : ℤ) ^ (m + 1) = 2 * (2 : ℤ) ^ m := by exact_mod_cast hpow_m1
      have hbound_le : (2 ^ (m + 1) - 2) * (2 ^ (n - 1) - 1) = (2 ^ n - 2) * (2 ^ m - 1) := by
        zify [show 2 ≤ 2 ^ (m + 1) by linarith [show 2 ≤ 2 ^ m from Nat.le_self_pow (by omega) 2],
          show 1 ≤ 2 ^ (n - 1) from Nat.one_le_pow _ _ (by norm_num),
          show 2 ≤ 2 ^ n from Nat.le_self_pow (by omega) 2,
          show 1 ≤ 2 ^ m from Nat.one_le_pow _ _ (by norm_num)]
        rw [hpow_nZ, hpow_m1Z]; ring
      have hlt_strict : (2 ^ n - 2) * (2 ^ m - 1) < (2 ^ n - 1) * (2 ^ m - 1) := by
        have hn2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpow_m
      omega

private theorem sum_image_le_nat {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → β) (g : β → ℕ) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hmem]; omega
    · rw [Finset.sum_insert hmem]; omega

section WarningSecond
/-- **Warning's Second Theorem over `𝔽₂`**: If `0` is a common solution of `F`, then
`F` has at least `2 ^ (n - cumulativeDegree F)` common solutions in `BitString n`. -/
theorem warning_second_zmod_bitString {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) (h0 : IsCommonSolution F 0) :
    2 ^ (n - cumulativeDegree F) ≤
      (@Finset.filter (BitString n) (fun x : BitString n => IsCommonSolution F x)
        (Classical.decPred _) Finset.univ).card := by
  classical
  let S : Finset (MvPolynomial (Fin n) (ZMod 2)) := Finset.univ.image F
  have hx₀ : ∀ f ∈ S, MvPolynomial.eval (bitStringZModEquiv n 0) f = 0 := by
    rintro f hf; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf; exact h0 i
  have hsum_le : ∑ f ∈ S, f.totalDegree ≤ cumulativeDegree F :=
    sum_image_le_nat Finset.univ F MvPolynomial.totalDegree
  have hcw := warning_second_zmod (n - cumulativeDegree F) n S (bitStringZModEquiv n 0) hx₀
    (Nat.sub_le_sub_left hsum_le n)
  have hsol_eq :
      (Finset.univ.filter fun x : BitString n => IsCommonSolution F x).card =
        (Finset.univ.filter fun x : BitString n => ∀ f ∈ S, evalZMod f x = 0).card := by
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (∀ i, evalZMod (F i) x = 0) ↔ ∀ f ∈ S, evalZMod f x = 0
    exact ⟨fun hx f hf => let ⟨i, _, hi⟩ := Finset.mem_image.mp hf; hi ▸ hx i,
      fun hf i => hf (F i) (Finset.mem_image_of_mem F (Finset.mem_univ i))⟩
  rw [hsol_eq, card_sols_bitString_eq_zmod]
  exact hcw
end WarningSecond

/-! ### Croot-Lev-Pach Rank Bound and Sumset Common Solutions -/

/-- **Croot-Lev-Pach Matrix Rank Bound**: For any `f : MvPolynomial (Fin n) (ZMod 2)` of degree
`≤ r`, the `2^n × 2^n` matrix `M_{x,y} = f(x + y)` over `ZMod 2` has rank at most
`2 * binom(n, ≤ ⌊r/2⌋)`. -/
theorem clp_matrix_rank_le {n r : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (hf : f.totalDegree ≤ r) :
    Matrix.rank (Matrix.of fun x y : BitString n => evalZMod f (x + y)) ≤
      2 * #{S : Finset (Fin n) | #S ≤ r / 2} := by
  classical
  let M : Matrix (BitString n) (BitString n) (ZMod 2) :=
    Matrix.of fun x y => evalZMod f (x + y)
  let W := lowDegree (ZMod 2) (Fin n) (r / 2)
  have hf_le : f.totalDegree ≤ r / 2 + r / 2 + 1 := hf.trans (by omega)
  have hmem : evalZMod f ∈ lowDegree (ZMod 2) (Fin n) (r / 2 + r / 2 + 1) :=
    evalZMod_mem_lowDegree hf_le
  obtain ⟨l, l', hl, hl', heq⟩ := hasSliceDecomposition_add (K := ZMod 2) (ι := Fin n)
    (r / 2) (r / 2) (evalZMod f) hmem
  let T : Module.Dual (ZMod 2) W →ₗ[ZMod 2] (BitString n → ZMod 2) :=
    { toFun := fun φ x => φ ⟨l' x, hl' x⟩
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
  have hrange_le : LinearMap.range M.mulVecLin ≤ W ⊔ LinearMap.range T := by
    rintro _ ⟨v, rfl⟩
    refine Submodule.mem_sup.mpr ⟨fun x => ∑ y : BitString n, v y * l x y, ?_,
      fun x => ∑ y : BitString n, v y * l' x y, ?_, ?_⟩
    · have hcomb : (fun x => ∑ y : BitString n, v y * l x y) =
          ∑ y : BitString n, v y • fun x => l x y := by
        ext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcomb]; exact Submodule.sum_mem _ fun y _ => W.smul_mem _ (hl y)
    · let φ : Module.Dual (ZMod 2) W :=
        { toFun := fun w => ∑ y : BitString n, v y * w.1 y
          map_add' := fun w₁ w₂ => by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w => by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring }
      refine ⟨φ, by ext x; rfl⟩
    · ext x
      simp only [Pi.add_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
        Matrix.of_apply, heq x, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
  have hdim_W : Module.finrank (ZMod 2) W = #{S : Finset (Fin n) | #S ≤ r / 2} :=
    finrank_lowDegree (r / 2)
  have hrank : M.rank ≤
      Module.finrank (ZMod 2)
        (W ⊔ LinearMap.range T : Submodule (ZMod 2) (BitString n → ZMod 2)) := by
    change Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin) ≤ _
    exact Submodule.finrank_mono hrange_le
  have hsup :
      Module.finrank (ZMod 2)
          (W ⊔ LinearMap.range T : Submodule (ZMod 2) (BitString n → ZMod 2)) ≤
        Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) (LinearMap.range T) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range T)
    exact Nat.le.intro h
  have hrange_T : Module.finrank (ZMod 2) (LinearMap.range T) ≤ Module.finrank (ZMod 2) W :=
    (LinearMap.finrank_range_le T).trans Subspace.dual_finrank_eq.le
  calc
    M.rank ≤
        Module.finrank (ZMod 2)
          (W ⊔ LinearMap.range T : Submodule (ZMod 2) (BitString n → ZMod 2)) := hrank
    _ ≤ Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) (LinearMap.range T) := hsup
    _ ≤ Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) W := Nat.add_le_add_left hrange_T _
    _ = 2 * #{S : Finset (Fin n) | #S ≤ r / 2} := by rw [hdim_W, two_mul]

private theorem bitVal_xor_zmod2 (a b : Bool) :
    bitVal (ZMod 2) (a ^^ b) = bitVal (ZMod 2) a + bitVal (ZMod 2) b := by
  cases a <;> cases b <;> decide

private theorem evalZMod_add_of_totalDegree_le_one {n : ℕ}
    (p : MvPolynomial (Fin n) (ZMod 2)) (hp : p.totalDegree ≤ 1) (hp0 : evalZMod p 0 = 0)
    (x y : BitString n) :
    evalZMod p (x + y) = evalZMod p x + evalZMod p y := by
  have hlin (z : BitString n) :
      evalZMod p z = ∑ m ∈ p.support, p.coeff m * MvPolynomial.eval (bitStringZModEquiv n z)
        (MvPolynomial.monomial m 1) := by
    rw [evalZMod_eq_eval_equiv]; conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => by simp only [MvPolynomial.eval_monomial, one_mul]
  have hcoeff0 : p.coeff 0 = 0 := by
    have hz : (fun i : Fin n => bitVal (ZMod 2) ((0 : BitString n) i)) = 0 := by
      funext i; simp [bitVal]
    have hp0' : MvPolynomial.eval (0 : Fin n → ZMod 2) p = 0 := by
      rw [← hz]; exact hp0
    rwa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at hp0'
  have hmon (m : Fin n →₀ ℕ) (hm : m ∈ p.support) :
      p.coeff m * MvPolynomial.eval (bitStringZModEquiv n (x + y)) (MvPolynomial.monomial m 1) =
        p.coeff m * MvPolynomial.eval (bitStringZModEquiv n x) (MvPolynomial.monomial m 1) +
        p.coeff m * MvPolynomial.eval (bitStringZModEquiv n y) (MvPolynomial.monomial m 1) := by
    have hdeg_m : m.sum (fun _ k => k) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hp
    by_cases hm0 : m = 0
    · subst hm0; simp [hcoeff0]
    · have hex : ∃ i ∈ m.support, m i = 1 := by
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hm0
        have hi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        have hi_le : m i ≤ m.sum (fun _ k => k) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        exact ⟨i, hi, by omega⟩
      obtain ⟨i, hi_supp, hi1⟩ := hex
      have hm_eq : m = Finsupp.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj; simp [hi1]
        · have hj0 : m j = 0 := by
            by_contra hjne
            have hj_supp : j ∈ m.support := Finsupp.mem_support_iff.mpr hjne
            have hsum2 : m i + m j ≤ m.sum (fun _ k => k) := by
              have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := by
                intro k hk; rcases Finset.mem_insert.mp hk with rfl | hkj
                · exact hi_supp
                · rw [Finset.mem_singleton.mp hkj]; exact hj_supp
              change m i + m j ≤ ∑ k ∈ m.support, m k
              simpa [Finset.sum_pair (Ne.symm hj)] using
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
            omega
          simp [hj, hj0]
      subst hm_eq
      simp only [MvPolynomial.eval_monomial, one_mul, bitStringZModEquiv, Equiv.coe_fn_mk,
        Pi.add_apply, Bool.add_eq_xor, bitVal_xor_zmod2]
      rw [Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
        Finsupp.prod_single_index (by simp), pow_one, pow_one, pow_one]
      ring
  rw [hlin (x + y), hlin x, hlin y, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hmon

/-- **Sumset Common-Solution Bound**: For any family `F` over `ZMod 2` vanishing at `0` and any
set `A` of common solutions of size `|A| > 2 * binom(n, ≤ ⌊Δ / 2⌋)`, `A + A` contains a nonzero
common solution. -/
theorem common_solution_sumset_exists_ne {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) (h0 : IsCommonSolution F 0)
    (A : Finset (BitString n)) (hA_sol : ∀ a ∈ A, IsCommonSolution F a)
    (hA_card : 2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2} < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x + y ≠ 0 ∧ IsCommonSolution F (x + y) := by
  classical
  by_contra hnone; push Not at hnone
  let I_nl : Finset ι := Finset.univ.filter fun i => 1 < (F i).totalDegree
  let g : MvPolynomial (Fin n) (ZMod 2) := ∏ i ∈ I_nl, (1 + F i)
  have hg_deg : g.totalDegree ≤ nonlinearDegree F := by
    calc
      g.totalDegree ≤ ∑ i ∈ I_nl, (1 + F i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ i ∈ I_nl, (F i).totalDegree :=
            Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_add _ _).trans (by simp)
      _ = nonlinearDegree F := rfl
  have hg_one_iff (x : BitString n) :
      evalZMod g x = 1 ↔ ∀ i ∈ I_nl, evalZMod (F i) x = 0 := by
    simp only [g, evalZMod_eq_eval, map_prod, map_add, map_one]
    constructor
    · intro hprod i hi
      have hfac : 1 + MvPolynomial.eval (fun j => bitVal (ZMod 2) (x j)) (F i) = 1 := by
        by_contra hne
        have h0' : 1 + MvPolynomial.eval (fun j => bitVal (ZMod 2) (x j)) (F i) = 0 :=
          (zmod2_cases _).resolve_right hne
        have hp0 := Finset.prod_eq_zero
          (f := fun j => 1 + MvPolynomial.eval (fun k => bitVal (ZMod 2) (x k)) (F j)) hi h0'
        rw [hp0] at hprod; exact zero_ne_one hprod
      calc
        MvPolynomial.eval (fun j => bitVal (ZMod 2) (x j)) (F i)
          = (1 + MvPolynomial.eval (fun j => bitVal (ZMod 2) (x j)) (F i)) - 1 := by ring
        _ = 0 := by rw [hfac, sub_self]
    · intro hzero; exact Finset.prod_eq_one fun i hi => by rw [hzero i hi, add_zero]
  have hg_zero_iff (x : BitString n) :
      evalZMod g x = 0 ↔ ¬ ∀ i ∈ I_nl, evalZMod (F i) x = 0 := by
    constructor
    · intro h0' h; rw [(hg_one_iff x).mpr h] at h0'; exact one_ne_zero h0'
    · intro h; rcases zmod2_cases (evalZMod g x) with hg | hg
      · exact hg
      · exact absurd ((hg_one_iff x).mp hg) h
  let M : Matrix (BitString n) (BitString n) (ZMod 2) :=
    Matrix.of fun x y => evalZMod g (x + y)
  let N : Matrix A A (ZMod 2) := M.submatrix Subtype.val Subtype.val
  have hN_eq_one : N = 1 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [N, M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply]
    have hyy : y + y = 0 := funext fun i => by
      simp only [Pi.add_apply, Bool.add_eq_xor, Pi.zero_apply]
      cases y i <;> decide
    by_cases hxy : (⟨x, hx⟩ : A) = ⟨y, hy⟩
    · have hxy' : x = y := congrArg Subtype.val hxy
      simp only [hxy, ite_true]
      rw [hxy', hyy]
      exact (hg_one_iff 0).mpr fun i _ => h0 i
    · have hxy_ne : x + y ≠ 0 := by
        intro h0'; apply hxy; apply Subtype.ext
        have hsum : (x + y) + y = 0 + y := congrArg (· + y) h0'
        rwa [add_assoc, hyy, add_zero, zero_add] at hsum
      simp only [hxy, ite_false]
      refine (hg_zero_iff (x + y)).mpr fun hnl => hnone x hx y hy hxy_ne fun i => ?_
      by_cases hi : i ∈ I_nl
      · exact hnl i hi
      · have hdeg1 : (F i).totalDegree ≤ 1 := by
          simp only [I_nl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi
        rw [evalZMod_add_of_totalDegree_le_one (F i) hdeg1 (h0 i) x y, hA_sol x hx i,
          hA_sol y hy i, add_zero]
  have hrank_N : N.rank = A.card := by rw [hN_eq_one, Matrix.rank_one, Fintype.card_coe]
  have hrank_le : N.rank ≤ M.rank := Matrix.rank_submatrix_le _ _ _
  have hclp := clp_matrix_rank_le g hg_deg
  have hle_A : A.card ≤ 2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2} := calc
    A.card = N.rank := hrank_N.symm
    _ ≤ M.rank := hrank_le
    _ ≤ 2 * #{S : Finset (Fin n) | #S ≤ g.totalDegree / 2} := clp_matrix_rank_le g le_rfl
    _ ≤ 2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2} := by
        refine Nat.mul_le_mul_left 2 (Finset.card_le_card fun S hS => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        exact hS.trans (Nat.div_le_div_right hg_deg)
  omega

/-! ### Binomial Low-Weight Chevalley-Warning Theorem over `𝔽₂` -/

private def hammingBall (n : ℕ) (v : BitString n) (k : ℕ) : Finset (BitString n) :=
  Finset.univ.filter fun u => hammingWeight (v + u) ≤ k

private theorem card_hammingBall (n : ℕ) (v : BitString n) (k : ℕ) :
    (hammingBall n v k).card = #{S : Finset (Fin n) | #S ≤ k} := by
  refine Finset.card_bij (fun u _ => Finset.univ.filter fun i => (v + u) i = true) ?_ ?_ ?_
  · intro u hu
    simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu
  · intro u₁ _ u₂ _ h; funext i
    have hi : (v + u₁) i = (v + u₂) i := by
      have hi_mem : i ∈ (Finset.univ.filter fun j => (v + u₁) j = true) ↔
          i ∈ (Finset.univ.filter fun j => (v + u₂) j = true) := by rw [h]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi_mem
      cases h1 : (v + u₁) i <;> cases h2 : (v + u₂) i <;> simp_all
    simpa [Pi.add_apply, Bool.add_eq_xor] using congrArg (v i ^^ ·) hi
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    let u : BitString n := fun i => v i ^^ decide (i ∈ S)
    have hset : (Finset.univ.filter fun i => (v + u) i = true) = S := by
      ext i; simp [u, Pi.add_apply, Bool.add_eq_xor]
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hammingWeight_eq_card, hset]; exact hS⟩, hset⟩

/-- **Binomial Low-Weight Chevalley-Warning Theorem**: Let `F` be a family of polynomials over
`ZMod 2` vanishing at `0` with `D = cumulativeDegree F < n` and `Δ = nonlinearDegree F`. For any
`w : ℕ` satisfying `2^(D + 1) * binom(n, ≤ ⌊Δ/2⌋) < binom(n, ≤ ⌊w/2⌋)`, there exists a nonzero
common solution `x` with `hammingWeight x ≤ w`. -/
theorem lowWeight_chevalleyWarning_binomial {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) (h0 : IsCommonSolution F 0)
    (hdeg : cumulativeDegree F < n) {w : ℕ}
    (hw : 2 ^ (cumulativeDegree F + 1) *
        #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2} <
      #{S : Finset (Fin n) | #S ≤ w / 2}) :
    ∃ x : BitString n, x ≠ 0 ∧ IsCommonSolution F x ∧ hammingWeight x ≤ w := by
  classical
  by_contra hnone; push Not at hnone
  let A : Finset (BitString n) := Finset.univ.filter fun x => IsCommonSolution F x
  have hinter_le (v : BitString n) :
      (hammingBall n v (w / 2) ∩ A).card ≤
        2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2} := by
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx, y, hy, hxy_ne, hxy_sol⟩ :=
      common_solution_sumset_exists_ne F h0 (hammingBall n v (w / 2) ∩ A)
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2) hgt
    have hwx : hammingWeight (v + x) ≤ w / 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
    have hwy : hammingWeight (v + y) ≤ w / 2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
    have hsum_w : hammingWeight (x + y) ≤ w := by
      have heq : x + y = (v + x) + (v + y) := by
        funext i; cases h1 : x i <;> cases h2 : y i <;> cases h3 : v i <;>
          simp [Pi.add_apply, Bool.add_eq_xor, h1, h2, h3]
      rw [heq]; exact (hammingWeight_add_le _ _).trans (by omega)
    exact (hnone (x + y) hxy_ne hxy_sol).not_ge hsum_w
  have hdouble :
      ∑ a ∈ A, (hammingBall n a (w / 2)).card =
        ∑ v : BitString n, (hammingBall n v (w / 2) ∩ A).card := by
    have hstep1 : ∑ a ∈ A, (hammingBall n a (w / 2)).card =
        ∑ a ∈ A, ∑ v : BitString n, if hammingWeight (a + v) ≤ w / 2 then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun a _ => Finset.card_filter _ _
    have hstep2 : ∑ v : BitString n, (hammingBall n v (w / 2) ∩ A).card =
        ∑ v : BitString n, ∑ a ∈ A, if hammingWeight (v + a) ≤ w / 2 then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hfilt : hammingBall n v (w / 2) ∩ A =
          A.filter (fun u => hammingWeight (v + u) ≤ w / 2) := by
        ext u; simp [hammingBall, and_comm]
      rw [hfilt, Finset.card_filter]
    rw [hstep1, hstep2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
    rw [add_comm v a]
  have h51 := warning_second_zmod_bitString F h0
  have hleft_ge :
      2 ^ (n - cumulativeDegree F) * #{S : Finset (Fin n) | #S ≤ w / 2} ≤
        ∑ a ∈ A, (hammingBall n a (w / 2)).card := by
    have hconst : ∑ a ∈ A, (hammingBall n a (w / 2)).card =
        A.card * #{S : Finset (Fin n) | #S ≤ w / 2} := by
      simp_rw [card_hammingBall, Finset.sum_const, smul_eq_mul]
    rw [hconst]
    exact Nat.mul_le_mul_right _ h51
  have hright_le :
      ∑ v : BitString n, (hammingBall n v (w / 2) ∩ A).card ≤
        2 ^ n * (2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2}) := by
    calc
      ∑ v : BitString n, (hammingBall n v (w / 2) ∩ A).card
        ≤ ∑ _v : BitString n, 2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2} :=
          Finset.sum_le_sum fun v _ => hinter_le v
      _ = 2 ^ n * (2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2}) := by
          simp [Finset.sum_const, Fintype.card_bool]
  have hpow_eq : 2 ^ n = 2 ^ (n - cumulativeDegree F) * 2 ^ cumulativeDegree F := by
    rw [← pow_add, Nat.sub_add_cancel hdeg.le]
  have hcomb :
      2 ^ (n - cumulativeDegree F) * #{S : Finset (Fin n) | #S ≤ w / 2} ≤
        2 ^ (n - cumulativeDegree F) *
          (2 ^ (cumulativeDegree F + 1) * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2}) := by
    calc
      2 ^ (n - cumulativeDegree F) * #{S : Finset (Fin n) | #S ≤ w / 2}
        ≤ ∑ a ∈ A, (hammingBall n a (w / 2)).card := hleft_ge
      _ = ∑ v : BitString n, (hammingBall n v (w / 2) ∩ A).card := hdouble
      _ ≤ 2 ^ n * (2 * #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2}) := hright_le
      _ = 2 ^ (n - cumulativeDegree F) *
            (2 ^ (cumulativeDegree F + 1) *
              #{S : Finset (Fin n) | #S ≤ nonlinearDegree F / 2}) := by
            rw [hpow_eq, pow_succ]; ring
  have hpos2 : 0 < 2 ^ (n - cumulativeDegree F) := Nat.pow_pos (by norm_num)
  have hfinal := Nat.le_of_mul_le_mul_left hcomb hpos2
  omega

end CslibFrontier.Foundations.BooleanAnalysis.LowDegree
