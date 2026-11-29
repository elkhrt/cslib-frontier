/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.Hypercube
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Parity Balance, Gotsman–Linial Equivalence, and Sensitivity Product Bounds

This module provides reusable Boolean-analysis and query-complexity results relating the degree,
parity balance, one-sided sensitivities `s₀(f)` and `s₁(f)`, and induced hypercube subgraphs:

* `CslibFrontier.QueryComplexity.edge_degree_prod_ge_of_card_gt`: every induced subgraph `V` of
  the `n`-cube (`1 ≤ n`) with `2^n < 2 * |V|` contains an adjacent pair `(x, y)` whose induced
  degrees multiply to at least `n`.
* `CslibFrontier.QueryComplexity.IsParityBalanced` and
  `CslibFrontier.QueryComplexity.degree_eq_card_iff_not_isParityBalanced`: full multilinear degree
  characterization via parity balance (`1 ≤ n`).
* `CslibFrontier.QueryComplexity.gotsman_linial_iff`: the equivalence between induced-subgraph
  degree lower bounds and sensitivity-versus-degree lower bounds for monotone functions.
* `CslibFrontier.QueryComplexity.exists_adj_degree_le_sensitivityAt_mul` and
  `CslibFrontier.QueryComplexity.degree_le_sensitivityFor_false_mul_true`: `deg(f) ≤ s₀(f) s₁(f)`,
  witnessed on an adjacent pair `(x, y)` whenever `1 ≤ deg(f)`.
-/

public section

namespace CslibFrontier.QueryComplexity

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Function

/-- Every induced subgraph `V` of the `n`-cube (`1 ≤ n`) with more than half of the vertices
contains an adjacent pair `(x, x ⊕ e_i)` whose induced degrees multiply to at least `n`. -/
theorem edge_degree_prod_ge_of_card_gt {n : ℕ} (hn : 1 ≤ n) {V : Finset (BitString n)}
    (hV : 2 ^ n < 2 * #V) :
    ∃ x ∈ V, ∃ i : Fin n, update x i (!x i) ∈ V ∧
      n ≤ #{j : Fin n | update x j (!x j) ∈ V} *
        #{j : Fin n | update (update x i (!x i)) j (!(update x i (!x i) j)) ∈ V} := by
  have hV' : 2 ^ Fintype.card (Fin n) < 2 * #V := by simpa [Fintype.card_fin] using hV
  obtain ⟨v, hv, hv0, hvV, hS⟩ :=
    exists_nonneg_ne_zero_sqrt_card_mul_le_sum hV' (univ : Finset (Fin n))
  obtain ⟨x, -, hx⟩ := exists_max_image univ v univ_nonempty
  have hpos : 0 < v x := lt_of_not_ge fun h =>
    hv0 (funext fun y => le_antisymm ((hx y (mem_univ y)).trans h) (hv y))
  have hxV : x ∈ V := by_contra fun h => hpos.ne' (hvV x h)
  let nb : BitString n → Finset (Fin n) := fun y =>
    univ.filter fun j => update y j (!y j) ∈ V
  have hcard_univ : #(univ : Finset (Fin n)) = n := by simp
  have hsqrt_x : √(n : ℝ) * v x ≤ ∑ i ∈ nb x, v (update x i (!x i)) := by
    simpa only [nb, hcard_univ, filter_univ_mem] using hS x
  have hbound : (n : ℝ) * v x ≤
      ∑ i ∈ nb x, (#(nb (update x i (!x i))) : ℝ) * v x := by
    have hn_sq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc (n : ℝ) * v x
        = √(n : ℝ) * (√(n : ℝ) * v x) := by rw [← mul_assoc, hn_sq]
      _ ≤ √(n : ℝ) * ∑ i ∈ nb x, v (update x i (!x i)) :=
          mul_le_mul_of_nonneg_left hsqrt_x (Real.sqrt_nonneg _)
      _ = ∑ i ∈ nb x, √(n : ℝ) * v (update x i (!x i)) := by rw [mul_sum]
      _ ≤ ∑ i ∈ nb x, ∑ j ∈ nb (update x i (!x i)),
            v (update (update x i (!x i)) j (!(update x i (!x i) j))) := by
          refine sum_le_sum fun i _ => ?_
          simpa only [nb, hcard_univ, filter_univ_mem] using hS (update x i (!x i))
      _ ≤ ∑ i ∈ nb x, (#(nb (update x i (!x i))) : ℝ) * v x := by
          refine sum_le_sum fun i _ => ?_
          calc ∑ j ∈ nb (update x i (!x i)),
                v (update (update x i (!x i)) j (!(update x i (!x i) j)))
              ≤ ∑ _j ∈ nb (update x i (!x i)), v x :=
                sum_le_sum fun j _ => hx _ (mem_univ _)
            _ = (#(nb (update x i (!x i))) : ℝ) * v x := by
                rw [sum_const, nsmul_eq_mul]
  have hsum_ge : (n : ℝ) ≤ ∑ i ∈ nb x, (#(nb (update x i (!x i))) : ℝ) := by
    rw [← sum_mul] at hbound
    exact le_of_mul_le_mul_right hbound hpos
  have hne_nb : (nb x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, sum_empty] at hsum_ge
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  obtain ⟨i, hi_mem, hi_max⟩ := exists_max_image (nb x)
    (fun j => #(nb (update x j (!x j)))) hne_nb
  have hnat_sum : n ≤ ∑ j ∈ nb x, #(nb (update x j (!x j))) := by
    exact_mod_cast hsum_ge
  have hprod : n ≤ #(nb x) * #(nb (update x i (!x i))) := by
    calc n ≤ ∑ j ∈ nb x, #(nb (update x j (!x j))) := hnat_sum
      _ ≤ ∑ _j ∈ nb x, #(nb (update x i (!x i))) := sum_le_sum fun j hj => hi_max j hj
      _ = #(nb x) * #(nb (update x i (!x i))) := by rw [sum_const, smul_eq_mul]
  exact ⟨x, hxV, i, (mem_filter.mp hi_mem).2, hprod⟩

/-- A Boolean function is parity-balanced if equally many even-parity and odd-parity inputs
evaluate to `true`. -/
def IsParityBalanced {n : ℕ} (f : BooleanFunction n) : Prop :=
  #(univ.filter fun x => f x = true ∧ parity n x = false) =
    #(univ.filter fun x => f x = true ∧ parity n x = true)

private theorem fourierCoeff_bitVal_univ_eq {n : ℕ} (f : BooleanFunction n) :
    fourierCoeff (fun x => bitVal ℝ (f x)) univ =
      ((#(univ.filter fun x => f x = true ∧ parity n x = false) : ℝ) -
        (#(univ.filter fun x => f x = true ∧ parity n x = true) : ℝ)) / 2 ^ n := by
  rw [fourierCoeff_eq_sum, Fintype.card_fin]
  congr 1
  let sE := univ.filter fun x : BitString n => f x = true ∧ parity n x = false
  let sO := univ.filter fun x : BitString n => f x = true ∧ parity n x = true
  have hchi : ∀ x : BitString n, chi ℝ univ x = (-1 : ℝ) ^ (parity n x).toNat := fun x =>
    chi_eq_neg_one_pow_parityOn univ x
  have hsplit : ∑ x : BitString n, bitVal ℝ (f x) * chi ℝ univ x =
      ∑ x ∈ sE ∪ sO, bitVal ℝ (f x) * chi ℝ univ x := by
    rw [← sum_filter_of_ne (p := fun x => f x = true)]
    · refine sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [sE, sO, mem_union, mem_filter, mem_univ, true_and]
      cases parity n x <;> simp
    · intro x _ hnz
      by_contra hnot
      apply hnz
      have hf : f x = false := Bool.eq_false_iff.mpr hnot
      simp [hf]
  have hdisj : Disjoint sE sO := by
    rw [Finset.disjoint_left]
    intro x hxE hxO
    simp only [sE, sO, mem_filter, mem_univ, true_and] at hxE hxO
    simp_all
  rw [hsplit, sum_union hdisj]
  have hE : ∑ x ∈ sE, bitVal ℝ (f x) * chi ℝ univ x = (#sE : ℝ) := by
    calc ∑ x ∈ sE, bitVal ℝ (f x) * chi ℝ univ x
        = ∑ _x ∈ sE, (1 : ℝ) := by
          refine sum_congr rfl fun x hx => ?_
          simp only [sE, mem_filter, mem_univ, true_and] at hx
          rw [hx.1, bitVal_true, hchi, hx.2]
          norm_num
      _ = (#sE : ℝ) := by simp
  have hO : ∑ x ∈ sO, bitVal ℝ (f x) * chi ℝ univ x = -(#sO : ℝ) := by
    calc ∑ x ∈ sO, bitVal ℝ (f x) * chi ℝ univ x
        = ∑ _x ∈ sO, (-1 : ℝ) := by
          refine sum_congr rfl fun x hx => ?_
          simp only [sO, mem_filter, mem_univ, true_and] at hx
          rw [hx.1, bitVal_true, hchi, hx.2]
          norm_num
      _ = -(#sO : ℝ) := by simp
  rw [hE, hO, sub_eq_add_neg]

private theorem fourierCoeff_signVal_univ_ne_zero_iff_degree_eq {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) :
    fourierCoeff (fun x => signVal (f x)) univ ≠ 0 ↔ degree f = n := by
  constructor
  · intro hne
    have hle := card_le_degree_of_fourierCoeff_ne_zero hne
    rw [card_univ, Fintype.card_fin] at hle
    exact le_antisymm (degree_le_card f) hle
  · intro hdeg
    have hpos : BitString.totalDegree (fun x => signVal (f x)) ≠ 0 := by
      rw [← degree_eq_totalDegree_signVal, hdeg]
      omega
    obtain ⟨S, hScard, hne⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos
    rw [← degree_eq_totalDegree_signVal, hdeg] at hScard
    have hS : S = univ := eq_univ_of_card S (by simpa [Fintype.card_fin] using hScard)
    rwa [← hS]

/-- For `1 ≤ n`, a Boolean function has full degree `n` if and only if it is not parity-balanced.
-/
theorem degree_eq_card_iff_not_isParityBalanced {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    degree f = n ↔ ¬ IsParityBalanced f := by
  have huniv_ne : (univ : Finset (Fin n)) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, mem_univ _⟩
  have hrel : fourierCoeff (fun x => signVal (f x)) univ =
      (-2 : ℝ) * fourierCoeff (fun x => bitVal ℝ (f x)) univ := by
    have hfun : (fun x => signVal (f x)) =
        fun x => (1 : ℝ) - 2 * bitVal ℝ (f x) := funext fun x => by
      simp [signVal_eq_one_sub_two_mul_bitVal]
    rw [hfun, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_const_mul]
    simp [huniv_ne]
  rw [← fourierCoeff_signVal_univ_ne_zero_iff_degree_eq hn, hrel, mul_ne_zero_iff,
    and_iff_right (by norm_num), fourierCoeff_bitVal_univ_eq, div_ne_zero_iff,
    and_iff_left (pow_ne_zero _ two_ne_zero), sub_ne_zero]
  exact not_congr ⟨fun h => Nat.cast_injective h, fun h => by rw [h]⟩

/-- For any `n : ℕ`, if `f` is not parity-balanced then `deg(f) = n`. -/
theorem degree_eq_card_of_not_isParityBalanced {n : ℕ} {f : BooleanFunction n}
    (h : ¬ IsParityBalanced f) : degree f = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.le_zero.mp (degree_le_card f)
  · exact (degree_eq_card_iff_not_isParityBalanced hn f).mpr h

private noncomputable def liftInput {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (u : BitString d) : BitString n :=
  fun i => if hi : i ∈ S then u (e.symm ⟨i, hi⟩) else c i

private theorem liftInput_sensitivityAt_le {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (f : BooleanFunction n) (u : BitString d) :
    sensitivityAt (fun v => f (liftInput S c e v)) u ≤ sensitivityAt f (liftInput S c e u) := by
  let f' : BooleanFunction d := fun v => f (liftInput S c e v)
  have himg : (sensitiveCoords f' u).image (fun j => (e j).1) ⊆
      sensitiveCoords f (liftInput S c e u) := by
    intro i hi
    rw [mem_image] at hi
    rcases hi with ⟨j, hj, rfl⟩
    rw [mem_sensitiveCoords] at hj ⊢
    change f' (update u j (!u j)) ≠ f' u at hj
    change f (update (liftInput S c e u) (e j).1 (!liftInput S c e u (e j).1)) ≠
        f (liftInput S c e u)
    have hupd : update (liftInput S c e u) (e j).1 (!liftInput S c e u (e j).1) =
        liftInput S c e (update u j (!u j)) := by
      funext k
      by_cases hk : k = (e j).1
      · subst hk
        simp only [update_self, liftInput, (e j).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.symm_apply_apply]
      · rw [update_of_ne hk]
        by_cases hkS : k ∈ S
        · have hkj : e.symm ⟨k, hkS⟩ ≠ j := by
            intro heq
            apply hk
            have := congrArg (fun t => (e t).1) heq
            simpa using this
          simp [liftInput, hkS, update_of_ne hkj]
        · simp [liftInput, hkS]
    rwa [hupd]
  calc sensitivityAt f' u
      = #(sensitiveCoords f' u) := rfl
    _ = #((sensitiveCoords f' u).image (fun j => (e j).1)) := by
        symm
        exact card_image_of_injective _ fun j₁ j₂ h => e.injective (Subtype.ext h)
    _ ≤ #(sensitiveCoords f (liftInput S c e u)) := card_le_card himg
    _ = sensitivityAt f (liftInput S c e u) := rfl

private theorem exists_restriction_full_degree_fourier {n d : ℕ} {f : BooleanFunction n}
    {S : Finset (Fin n)} (e : Fin d ≃ S)
    (hne : fourierCoeff (fun x => signVal (f x)) S ≠ 0) :
    ∃ c : BitString n,
      fourierCoeff (fun u : BitString d => signVal (f (liftInput S c e u))) univ ≠ 0 := by
  let fw : BitString n × BitString d ≃ BitString n × BitString d :=
    { toFun := fun p => (liftInput S p.1 e p.2, fun j => p.1 (e j).1)
      invFun := fun q => (fun i => if hi : i ∈ S then q.2 (e.symm ⟨i, hi⟩) else q.1 i,
        fun j => q.1 (e j).1)
      left_inv := fun ⟨c, u⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · by_cases hi : i ∈ S <;> simp [liftInput, hi]
        · simp [liftInput, (e j).2]
      right_inv := fun ⟨x, v⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · by_cases hi : i ∈ S <;> simp [liftInput, hi]
        · simp [(e j).2] }
  have hchi : ∀ (c : BitString n) (u : BitString d),
      chi ℝ univ u = chi ℝ S (liftInput S c e u) := by
    intro c u
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    have hprod : ∏ i ∈ S, signVal (liftInput S c e u i) =
        ∏ x : S, signVal (liftInput S c e u x.1) := by
      rw [← Finset.prod_coe_sort S]
    rw [hprod, ← e.prod_comp]
    refine prod_congr rfl fun j _ => ?_
    simp [liftInput, (e j).2]
  have hsum_eq : ∑ c : BitString n, ∑ u : BitString d,
      signVal (f (liftInput S c e u)) * chi ℝ univ u =
      2 ^ d * ∑ x : BitString n, signVal (f x) * chi ℝ S x := by
    calc ∑ c : BitString n, ∑ u : BitString d,
          signVal (f (liftInput S c e u)) * chi ℝ univ u
        = ∑ p : BitString n × BitString d,
            signVal (f (liftInput S p.1 e p.2)) * chi ℝ univ p.2 := by
          rw [Fintype.sum_prod_type]
      _ = ∑ p : BitString n × BitString d,
            signVal (f (liftInput S p.1 e p.2)) * chi ℝ S (liftInput S p.1 e p.2) := by
          refine Fintype.sum_congr _ _ fun ⟨c, u⟩ => ?_
          rw [hchi c u]
      _ = ∑ q : BitString n × BitString d, signVal (f q.1) * chi ℝ S q.1 :=
          Fintype.sum_equiv fw _ _ (fun ⟨c, u⟩ => rfl)
      _ = ∑ _v : BitString d, ∑ x : BitString n, signVal (f x) * chi ℝ S x := by
          rw [Fintype.sum_prod_type_right]
      _ = 2 ^ d * ∑ x : BitString n, signVal (f x) * chi ℝ S x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hnonzero : (∑ c : BitString n, ∑ u : BitString d,
      signVal (f (liftInput S c e u)) * chi ℝ univ u) ≠ 0 := by
    rw [hsum_eq, mul_ne_zero_iff]
    refine ⟨pow_ne_zero _ two_ne_zero, ?_⟩
    rw [fourierCoeff_eq_sum, div_ne_zero_iff] at hne
    exact hne.1
  obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hnonzero
  refine ⟨c, ?_⟩
  rw [fourierCoeff_eq_sum, div_ne_zero_iff]
  exact ⟨hc, pow_ne_zero _ two_ne_zero⟩

private theorem parity_update_ne {n : ℕ} (x : BitString n) (i : Fin n) :
    parity n (update x i (!x i)) ≠ parity n x := by
  have h := parityOn_update_not (mem_univ i) x
  change parity n (update x i (!x i)) = !parity n x at h
  rw [h]
  cases parity n x <;> decide

/-- **Gotsman–Linial equivalence**: for any monotone `h : ℕ → ℝ`, induced-subgraph degree
lower bounds on unbalanced subsets of the cube are equivalent to sensitivity-versus-degree lower
bounds on Boolean functions. -/
theorem gotsman_linial_iff {h : ℕ → ℝ} (_hh : Monotone h) :
    (∀ (n : ℕ) (S : Finset (BitString n)), 2 * #S ≠ 2 ^ n →
      (∃ x ∈ S, h n ≤ (#{i : Fin n | update x i (!x i) ∈ S} : ℝ)) ∨
        (∃ x ∈ Sᶜ, h n ≤ (#{i : Fin n | update x i (!x i) ∈ Sᶜ} : ℝ))) ↔
    (∀ (n : ℕ) (f : BooleanFunction n), h (degree f) ≤ (sensitivity f : ℝ)) := by
  constructor
  · intro hgraph n f
    rcases Nat.eq_zero_or_pos (degree f) with hd0 | hdpos
    · have hS0 : 2 * #(univ : Finset (BitString 0)) ≠ 2 ^ 0 := by decide
      rcases hgraph 0 univ hS0 with ⟨x, _, hx⟩ | ⟨x, hx, _⟩
      · have hdeg0 : #{i : Fin 0 | update x i (!x i) ∈ (univ : Finset (BitString 0))} = 0 := by
          simp
        rw [hdeg0, Nat.cast_zero] at hx
        rw [hd0]
        exact hx.trans (Nat.cast_nonneg _)
      · simp only [compl_univ, notMem_empty] at hx
    · set d := degree f
      have hpos_td : BitString.totalDegree (fun x => signVal (f x)) ≠ 0 := by
        rw [← degree_eq_totalDegree_signVal]; omega
      obtain ⟨T, hTcard, hTfourier⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos_td
      rw [← degree_eq_totalDegree_signVal] at hTcard
      have e : Fin d ≃ T := (finCongr hTcard.symm).trans T.equivFin.symm
      obtain ⟨c, hc⟩ := exists_restriction_full_degree_fourier e hTfourier
      let f' : BooleanFunction d := fun u => f (liftInput T c e u)
      let S : Finset (BitString d) := univ.filter fun u => f' u = parity d u
      have hcard_ne : 2 * #S ≠ 2 ^ d := by
        intro heq
        apply hc
        rw [fourierCoeff_eq_sum]
        have hsum : ∑ u : BitString d, signVal (f' u) * chi ℝ univ u = 0 := by
          have hterm : ∀ u : BitString d, signVal (f' u) * chi ℝ univ u =
              if u ∈ S then (1 : ℝ) else -1 := by
            intro u
            rw [chi_eq_signVal_parityOn, ← signVal_xor]
            change signVal (f' u ^^ parity d u) = _
            have hu : u ∈ S ↔ f' u = parity d u := by simp [S]
            by_cases hmem : u ∈ S
            · simp [hmem, hu.mp hmem]
            · have hne' : f' u ≠ parity d u := fun h => hmem (hu.mpr h)
              have hxor : (f' u ^^ parity d u) = true := by
                cases hf : f' u <;> cases hp : parity d u <;> simp_all
              simp [hmem, hxor]
          simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
          have hc_add := Finset.card_filter_add_card_filter_not (s := univ)
            (fun u : BitString d => u ∈ S)
          have hcard_univ : #(univ : Finset (BitString d)) = 2 ^ d := by simp
          rw [hcard_univ] at hc_add
          have hSfilt : #{u : BitString d | u ∈ S} = #S := by
            rw [filter_mem_eq_inter, univ_inter]
          have hSc : (#{u : BitString d | u ∉ S} : ℝ) = (2 ^ d : ℝ) - (#S : ℝ) := by
            have hle_S : #S ≤ 2 ^ d := by rw [← hcard_univ]; exact card_le_univ S
            have : #{u : BitString d | u ∉ S} = 2 ^ d - #S := by omega
            rw [this, Nat.cast_sub hle_S]
            push_cast; rfl
          rw [hSfilt, hSc]
          have heqR : 2 * (#S : ℝ) = (2 ^ d : ℝ) := by exact_mod_cast heq
          linarith
        rw [hsum, zero_div]
      have hsens_pt : ∀ (K : Finset (BitString d))
          (hK : ∀ u ∈ K, ∀ j : Fin d, update u j (!u j) ∈ K → f' u ≠ f' (update u j (!u j)))
          (u : BitString d), u ∈ K → #{j : Fin d | update u j (!u j) ∈ K} ≤ sensitivityAt f' u := by
        intro K hK u huK
        refine card_le_sensitivityAt fun j hj => ?_
        rw [mem_filter] at hj
        change f' (update u j (!u j)) ≠ f' u
        exact (hK u huK j hj.2).symm
      rcases hgraph d S hcard_ne with ⟨u, huS, hu_deg⟩ | ⟨u, huSc, hu_deg⟩
      · have hK : ∀ a ∈ S, ∀ j : Fin d, update a j (!a j) ∈ S →
            f' a ≠ f' (update a j (!a j)) := by
          intro a ha j haj
          simp only [S, mem_filter, mem_univ, true_and] at ha haj
          rw [ha, haj]
          exact (parity_update_ne a j).symm
        have hle1 : (#{j : Fin d | update u j (!u j) ∈ S} : ℝ) ≤ sensitivityAt f' u := by
          exact_mod_cast hsens_pt S hK u huS
        have hle2 : (sensitivityAt f' u : ℝ) ≤ sensitivityAt f (liftInput T c e u) := by
          exact_mod_cast liftInput_sensitivityAt_le T c e f u
        exact hu_deg.trans (hle1.trans (hle2.trans
          (Nat.cast_le.mpr (sensitivityAt_le_sensitivity _ _))))
      · have hK : ∀ a ∈ Sᶜ, ∀ j : Fin d, update a j (!a j) ∈ Sᶜ →
            f' a ≠ f' (update a j (!a j)) := by
          intro a ha j haj
          simp only [S, mem_compl, mem_filter, mem_univ, true_and] at ha haj
          have h1 : f' a = !parity d a := Bool.eq_not_iff.mpr ha
          have h2 : f' (update a j (!a j)) = !parity d (update a j (!a j)) :=
            Bool.eq_not_iff.mpr haj
          intro heq
          apply parity_update_ne a j
          rw [h1, h2] at heq
          cases pa : parity d a <;> cases pb : parity d (update a j (!a j)) <;> simp_all
        have hle1 : (#{j : Fin d | update u j (!u j) ∈ Sᶜ} : ℝ) ≤ sensitivityAt f' u := by
          exact_mod_cast hsens_pt Sᶜ hK u huSc
        have hle2 : (sensitivityAt f' u : ℝ) ≤ sensitivityAt f (liftInput T c e u) := by
          exact_mod_cast liftInput_sensitivityAt_le T c e f u
        exact hu_deg.trans (hle1.trans (hle2.trans
          (Nat.cast_le.mpr (sensitivityAt_le_sensitivity _ _))))
  · intro hsens n S hS
    let f : BooleanFunction n := fun x => Bool.xor (decide (x ∈ S)) (parity n x)
    have hf_fourier : fourierCoeff (fun x => signVal (f x)) univ ≠ 0 := by
      have hprod : ∀ x : BitString n, signVal (f x) * chi ℝ univ x =
          if x ∈ S then (-1 : ℝ) else 1 := by
        intro x
        rw [chi_eq_signVal_parityOn, ← signVal_xor]
        have hxor : (f x ^^ parityOn univ x) = decide (x ∈ S) := by
          change Bool.xor (Bool.xor (decide (x ∈ S)) (parity n x)) (parity n x) = decide (x ∈ S)
          simp
        rw [hxor]
        by_cases hx : x ∈ S <;> simp [hx]
      rw [fourierCoeff_eq_sum, div_ne_zero_iff]
      refine ⟨?_, pow_ne_zero _ two_ne_zero⟩
      have hsum : ∑ x : BitString n, signVal (f x) * chi ℝ univ x =
          (2 ^ n : ℝ) - 2 * (#S : ℝ) := by
        simp only [hprod, sum_ite, sum_const, nsmul_eq_mul, mul_neg, mul_one]
        have hc := Finset.card_filter_add_card_filter_not (s := univ)
          (fun x : BitString n => x ∈ S)
        have hcard_univ : #(univ : Finset (BitString n)) = 2 ^ n := by simp
        rw [hcard_univ] at hc
        have hSfilt : #{x : BitString n | x ∈ S} = #S := by
          rw [filter_mem_eq_inter, univ_inter]
        have hcomp : (#{x : BitString n | x ∉ S} : ℝ) = (2 ^ n : ℝ) - (#S : ℝ) := by
          have hle_S : #S ≤ 2 ^ n := by rw [← hcard_univ]; exact card_le_univ S
          have : #{x : BitString n | x ∉ S} = 2 ^ n - #S := by omega
          rw [this, Nat.cast_sub hle_S]
          push_cast; rfl
        rw [hSfilt]
        linarith
      rw [hsum, sub_ne_zero]
      exact_mod_cast hS.symm
    have hdeg : degree f = n := by
      refine le_antisymm (degree_le_card f) ?_
      have hle := card_le_degree_of_fourierCoeff_ne_zero hf_fourier
      rwa [card_univ, Fintype.card_fin] at hle
    have hs := hsens n f
    rw [hdeg] at hs
    obtain ⟨x, _, hx_eq⟩ := exists_mem_eq_sup univ univ_nonempty (sensitivityAt f)
    have hx_le : h n ≤ (sensitivityAt f x : ℝ) := by
      have hs_def : sensitivity f = univ.sup (sensitivityAt f) := rfl
      rw [hs_def, hx_eq] at hs
      exact hs
    have hsens_eq : ∀ y : BitString n,
        (y ∈ S → sensitivityAt f y = #{i : Fin n | update y i (!y i) ∈ S}) ∧
        (y ∈ Sᶜ → sensitivityAt f y = #{i : Fin n | update y i (!y i) ∈ Sᶜ}) := by
      intro y
      have hcoord : ∀ i : Fin n, IsSensitiveCoord f y i ↔
          ((y ∈ S ∧ update y i (!y i) ∈ S) ∨ (y ∈ Sᶜ ∧ update y i (!y i) ∈ Sᶜ)) := by
        intro i
        change f (update y i (!y i)) ≠ f y ↔ _
        have hpar : parity n (update y i (!y i)) = !parity n y := by
          have := parity_update_ne y i
          cases ha : parity n y <;> cases hb : parity n (update y i (!y i)) <;> simp_all
        simp only [f, hpar, mem_compl]
        by_cases hy : y ∈ S <;> by_cases hfy : update y i (!y i) ∈ S <;>
          cases parity n y <;> simp [hy, hfy]
      have hsensAt_def : sensitivityAt f y = #(sensitiveCoords f y) := rfl
      constructor
      · intro hyS
        rw [hsensAt_def]
        congr 1
        ext i
        simp only [mem_sensitiveCoords, mem_filter, mem_univ, true_and, hcoord]
        constructor
        · rintro (⟨_, h⟩ | ⟨hnot, _⟩)
          · exact h
          · exact (mem_compl.mp hnot hyS).elim
        · intro hfi
          exact Or.inl ⟨hyS, hfi⟩
      · intro hySc
        rw [hsensAt_def]
        congr 1
        ext i
        simp only [mem_sensitiveCoords, mem_filter, mem_univ, true_and, hcoord]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, hfi⟩)
          · exact (mem_compl.mp hySc h).elim
          · exact hfi
        · intro hfi
          exact Or.inr ⟨hySc, hfi⟩
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨x, hxS, (hsens_eq x).1 hxS ▸ hx_le⟩
    · have hxSc : x ∈ Sᶜ := mem_compl.mpr hxS
      exact Or.inr ⟨x, hxSc, (hsens_eq x).2 hxSc ▸ hx_le⟩

private theorem liftInput_update_comm {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (u : BitString d) (j : Fin d) :
    update (liftInput S c e u) (e j).1 (!liftInput S c e u (e j).1) =
      liftInput S c e (update u j (!u j)) := by
  funext k
  by_cases hk : k = (e j).1
  · subst hk
    simp only [update_self, liftInput, (e j).2, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply]
  · rw [update_of_ne hk]
    by_cases hkS : k ∈ S
    · have hkj : e.symm ⟨k, hkS⟩ ≠ j := fun h => hk (by
        have := congrArg (fun t => (e t).1) h
        simpa using this)
      simp [liftInput, hkS, update_of_ne hkj]
    · simp [liftInput, hkS]

/-- If `1 ≤ deg(f)`, then there exist adjacent inputs `x` and `update x i (!x i)` with
`f x = false`, `f (update x i (!x i)) = true`, and `deg(f) ≤ s(f, x) * s(f, update x i (!x i))`. -/
theorem exists_adj_degree_le_sensitivityAt_mul {n : ℕ} {f : BooleanFunction n}
    (hpos : 1 ≤ degree f) :
    ∃ x : BitString n, ∃ i : Fin n,
      f x = false ∧ f (update x i (!x i)) = true ∧
        degree f ≤ sensitivityAt f x * sensitivityAt f (update x i (!x i)) := by
  set d := degree f
  have hpos_td : BitString.totalDegree (fun x => signVal (f x)) ≠ 0 := by
    rw [← degree_eq_totalDegree_signVal]; omega
  obtain ⟨T, hTcard, hTfourier⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos_td
  rw [← degree_eq_totalDegree_signVal] at hTcard
  have e : Fin d ≃ T := (finCongr hTcard.symm).trans T.equivFin.symm
  obtain ⟨c, hc⟩ := exists_restriction_full_degree_fourier e hTfourier
  let f' : BooleanFunction d := fun u => f (liftInput T c e u)
  let S : Finset (BitString d) := univ.filter fun u => f' u = parity d u
  have hcard_ne : 2 * #S ≠ 2 ^ d := by
    intro heq
    apply hc
    rw [fourierCoeff_eq_sum]
    have hsum : ∑ u : BitString d, signVal (f' u) * chi ℝ univ u = 0 := by
      have hterm : ∀ u : BitString d, signVal (f' u) * chi ℝ univ u =
          if u ∈ S then (1 : ℝ) else -1 := by
        intro u
        rw [chi_eq_signVal_parityOn, ← signVal_xor]
        change signVal (f' u ^^ parity d u) = _
        have hu : u ∈ S ↔ f' u = parity d u := by simp [S]
        by_cases hmem : u ∈ S
        · simp [hmem, hu.mp hmem]
        · have hne' : f' u ≠ parity d u := fun h => hmem (hu.mpr h)
          have hxor : (f' u ^^ parity d u) = true := by
            cases hf : f' u <;> cases hp : parity d u <;> simp_all
          simp [hmem, hxor]
      simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
      have hc_add := Finset.card_filter_add_card_filter_not (s := univ)
        (fun u : BitString d => u ∈ S)
      have hcard_univ : #(univ : Finset (BitString d)) = 2 ^ d := by simp
      rw [hcard_univ] at hc_add
      have hSfilt : #{u : BitString d | u ∈ S} = #S := by
        rw [filter_mem_eq_inter, univ_inter]
      have hSc : (#{u : BitString d | u ∉ S} : ℝ) = (2 ^ d : ℝ) - (#S : ℝ) := by
        have hle_S : #S ≤ 2 ^ d := by rw [← hcard_univ]; exact card_le_univ S
        have : #{u : BitString d | u ∉ S} = 2 ^ d - #S := by omega
        rw [this, Nat.cast_sub hle_S]
        push_cast; rfl
      rw [hSfilt, hSc]
      have heqR : 2 * (#S : ℝ) = (2 ^ d : ℝ) := by exact_mod_cast heq
      linarith
    rw [hsum, zero_div]
  have hSc_add : #S + #(Sᶜ) = 2 ^ d := by
    rw [card_add_card_compl]
    simp
  have hgt : 2 ^ d < 2 * #S ∨ 2 ^ d < 2 * #(Sᶜ) := by omega
  have handle_set : ∀ (K : Finset (BitString d)), 2 ^ d < 2 * #K →
      (∀ u ∈ K, ∀ j : Fin d, update u j (!u j) ∈ K → f' u ≠ f' (update u j (!u j))) →
      ∃ x : BitString n, ∃ i : Fin n,
        f x = false ∧ f (update x i (!x i)) = true ∧
          d ≤ sensitivityAt f x * sensitivityAt f (update x i (!x i)) := by
    intro K hK_card hK_diff
    obtain ⟨u, huK, j, hjK, hprod⟩ := edge_degree_prod_ge_of_card_gt hpos hK_card
    let v := update u j (!u j)
    have hdeg_le : ∀ w ∈ K, #{k : Fin d | update w k (!w k) ∈ K} ≤ sensitivityAt f' w := by
      intro w hwK
      refine card_le_sensitivityAt fun k hk => ?_
      rw [mem_filter] at hk
      change f' (update w k (!w k)) ≠ f' w
      exact (hK_diff w hwK k hk.2).symm
    have hprod' : d ≤ sensitivityAt f' u * sensitivityAt f' v :=
      hprod.trans (Nat.mul_le_mul (hdeg_le u huK) (hdeg_le v hjK))
    have hsens_u : d ≤ sensitivityAt f (liftInput T c e u) *
        sensitivityAt f (liftInput T c e v) :=
      hprod'.trans (Nat.mul_le_mul
        (liftInput_sensitivityAt_le T c e f u) (liftInput_sensitivityAt_le T c e f v))
    have hadj : liftInput T c e v =
        update (liftInput T c e u) (e j).1 (!liftInput T c e u (e j).1) :=
      (liftInput_update_comm T c e u j).symm
    have hadj_rev : liftInput T c e u =
        update (liftInput T c e v) (e j).1 (!liftInput T c e v (e j).1) := by
      have hvv : u = update v j (!v j) := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [v]
        · simp [v, hk]
      calc liftInput T c e u = liftInput T c e (update v j (!v j)) := congrArg _ hvv
        _ = update (liftInput T c e v) (e j).1 (!liftInput T c e v (e j).1) :=
            (liftInput_update_comm T c e v j).symm
    have hne_fv := hK_diff u huK j hjK
    cases hfu : f' u <;> cases hfv : f' v
    · exact absurd (hfu.trans hfv.symm) hne_fv
    · exact ⟨liftInput T c e u, (e j).1, hfu, hadj ▸ hfv, hadj ▸ hsens_u⟩
    · exact ⟨liftInput T c e v, (e j).1, hfv, hadj_rev ▸ hfu, hadj_rev ▸ (by rwa [mul_comm])⟩
    · exact absurd (hfu.trans hfv.symm) hne_fv
  rcases hgt with hS_gt | hSc_gt
  · refine handle_set S hS_gt fun u hu j hj => ?_
    simp only [S, mem_filter, mem_univ, true_and] at hu hj
    rw [hu, hj]
    exact (parity_update_ne u j).symm
  · refine handle_set Sᶜ hSc_gt fun u hu j hj => ?_
    simp only [S, mem_compl, mem_filter, mem_univ, true_and] at hu hj
    have h1 : f' u = !parity d u := Bool.eq_not_iff.mpr hu
    have h2 : f' (update u j (!u j)) = !parity d (update u j (!u j)) :=
      Bool.eq_not_iff.mpr hj
    intro heq
    apply parity_update_ne u j
    rw [h1, h2] at heq
    cases pa : parity d u <;> cases pb : parity d (update u j (!u j)) <;> simp_all

/-- For every Boolean function `f`, `deg(f) ≤ s₀(f) * s₁(f)`. -/
theorem degree_le_sensitivityFor_false_mul_true {n : ℕ} (f : BooleanFunction n) :
    degree f ≤ sensitivityFor f false * sensitivityFor f true := by
  rcases Nat.eq_zero_or_pos (degree f) with h0 | hpos
  · simp [h0]
  · obtain ⟨x, i, hx, hy, hprod⟩ := exists_adj_degree_le_sensitivityAt_mul hpos
    exact hprod.trans (Nat.mul_le_mul
      (sensitivityAt_le_sensitivityFor hx) (sensitivityAt_le_sensitivityFor hy))

end CslibFrontier.QueryComplexity

end
