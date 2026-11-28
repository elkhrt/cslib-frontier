module
-- upstream: candidate

public import CslibFrontier.Probability.KWiseIndependent.Restriction
public import CslibFrontier.Probability.SmallBias
public import Cslib.Foundations.Data.BitString
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `k`-Wise `p`-Bounded Random Subset Families

A random subset family `Λ : ι → Finset X` over a finite seed space `ι` is **`k`-wise `p`-bounded**
(`Cslib.Probability.IsKWisePBounded k p Λ`) if for every subset `B : Finset X` of cardinality at
most `k`, the uniform seed probability that `B ⊆ Λ i` is at most `p ^ #B`.

This property generalizes `k`-wise independence to one-sided upper tail bounds on subset containment
and is the standard pseudorandomness condition for derandomizing random-restriction arguments.

## Main definitions

* `Cslib.Probability.IsKWisePBounded`: one-sided `k`-wise `p`-bounded containment for a finite
  family of subsets `Λ : ι → Finset X`.

## Main results

* `Cslib.Probability.IsKWisePBounded.mono_k`, `Cslib.Probability.IsKWisePBounded.mono_p`:
  monotonicity in the independence parameter `k` and probability bound `p`.
* `Cslib.Probability.IsKWisePBounded.inter_prod`: intersecting two independent families over
  `ι₁ × ι₂` multiplies their upper bounds `p * q`.
* `Cslib.Probability.IsKWiseIndependentHash.bucket_isKWisePBounded`: every level set
  `{x : X | h i x = u}` of a `k`-wise independent hash family `h : ι → X → Y` is `k`-wise
  `(1 / Fintype.card Y)`-bounded.
* `Cslib.Probability.isKWisePBounded_dyadicBlocks`: sampling `a` independent uniform bits per
  coordinate and retaining coordinates whose `a`-bit block is all-`true` yields a `k`-wise
  `(1 / 2) ^ a`-bounded family for every `k : ℕ`.
-/

public section

namespace Cslib.Probability

open Finset Fintype
open scoped BigOperators

section Basic

variable {ι X : Type*} [Fintype ι] [DecidableEq X]

/-- A finite family of subsets `Λ : ι → Finset X` is `k`-wise `p`-bounded if for every
`B : Finset X` with `#B ≤ k`, the fraction of seeds `i : ι` with `B ⊆ Λ i` is at most `p ^ #B`. -/
def IsKWisePBounded (k : ℕ) (p : ℝ) (Λ : ι → Finset X) : Prop :=
  ∀ B : Finset X, #B ≤ k →
    ((#{i : ι | B ⊆ Λ i} : ℝ) / (Fintype.card ι : ℝ)) ≤ p ^ #B

/-- Monotonicity of `IsKWisePBounded` in the degree parameter `k`. -/
theorem IsKWisePBounded.mono_k {k₁ k₂ : ℕ} {p : ℝ} {Λ : ι → Finset X}
    (h : IsKWisePBounded k₂ p Λ) (hk : k₁ ≤ k₂) :
    IsKWisePBounded k₁ p Λ :=
  fun B hB => h B (le_trans hB hk)

/-- Monotonicity of `IsKWisePBounded` in the probability bound `p` (for `0 ≤ p₁ ≤ p₂`). -/
theorem IsKWisePBounded.mono_p {k : ℕ} {p₁ p₂ : ℝ} {Λ : ι → Finset X}
    (h : IsKWisePBounded k p₁ Λ) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) :
    IsKWisePBounded k p₂ Λ :=
  fun B hB => le_trans (h B hB) (pow_le_pow_left₀ hp₁ hp #B)

/-- Every subset family is `0`-wise `p`-bounded on any finite seed space. -/
theorem isKWisePBounded_zero (p : ℝ) (Λ : ι → Finset X) :
    IsKWisePBounded 0 p Λ := by
  intro B hB
  have hB0 : #B = 0 := Nat.le_zero.mp hB
  rw [hB0, pow_zero]
  by_cases hι : Fintype.card ι = 0
  · simp [hι]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hι
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (Finset.univ : Finset ι) (fun i => B ⊆ Λ i)

/-- Every subset family is `k`-wise `1`-bounded. -/
theorem isKWisePBounded_one (k : ℕ) (Λ : ι → Finset X) :
    IsKWisePBounded k 1 Λ := by
  intro B _
  rw [one_pow]
  by_cases hι : Fintype.card ι = 0
  · simp [hι]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hι
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le (Finset.univ : Finset ι) (fun i => B ⊆ Λ i)

/-- Intersecting two independent random subset families on `ι₁ × ι₂` multiplies their `k`-wise
upper bounds. -/
theorem IsKWisePBounded.inter_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {k : ℕ} {p q : ℝ} {Λ₁ : ι₁ → Finset X} {Λ₂ : ι₂ → Finset X}
    (hp : 0 ≤ p) (h₁ : IsKWisePBounded k p Λ₁) (h₂ : IsKWisePBounded k q Λ₂) :
    IsKWisePBounded k (p * q) (fun u : ι₁ × ι₂ => Λ₁ u.1 ∩ Λ₂ u.2) := by
  intro B hB
  have hfilt :
      Finset.univ.filter (fun u : ι₁ × ι₂ => B ⊆ Λ₁ u.1 ∩ Λ₂ u.2) =
      (Finset.univ.filter fun i₁ : ι₁ => B ⊆ Λ₁ i₁) ×ˢ
        (Finset.univ.filter fun i₂ : ι₂ => B ⊆ Λ₂ i₂) := by
    ext ⟨i₁, i₂⟩
    simp [Finset.subset_inter_iff]
  rw [hfilt, Finset.card_product, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm,
    mul_pow]
  exact mul_le_mul (h₁ B hB) (h₂ B hB) (by positivity) (pow_nonneg hp #B)

end Basic

section HashBucket

variable {ι X Y : Type*} [Fintype ι] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]

/-- Every bucket `{x : X | h i x = u}` of a `k`-wise independent hash family `h : ι → X → Y`
is `k`-wise `(1 / Fintype.card Y)`-bounded. -/
theorem IsKWiseIndependentHash.bucket_isKWisePBounded {k : ℕ} {h : ι → X → Y}
    (hh : IsKWiseIndependentHash k h) (u : Y) :
    IsKWisePBounded k (1 / (Fintype.card Y : ℝ))
      (fun i : ι => Finset.univ.filter fun x : X => h i x = u) := by
  intro B hB
  have hι_ne : (Fintype.card ι : ℝ) ≠ 0 := by
    have := hh.nonempty
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard := hh.card_filter_restrict_eq hB (fun _ : B => u)
  have hfilt_eq :
      Finset.univ.filter (fun i : ι => B ⊆ Finset.univ.filter fun x : X => h i x = u) =
      Finset.univ.filter (fun i : ι => B.restrict (h i) = fun _ : B => u) := by
    ext i
    simp [Finset.subset_iff, funext_iff, Finset.restrict]
  rw [hfilt_eq]
  have hcast : ((Fintype.card Y : ℝ) ^ #B) *
      ((#{i : ι | B.restrict (h i) = fun _ : B => u} : ℝ)) = (Fintype.card ι : ℝ) := by
    exact_mod_cast hcard
  have hpow_ne : ((Fintype.card Y : ℝ) ^ #B) ≠ 0 := pow_ne_zero #B hY_ne
  rw [one_div_pow]
  exact le_of_eq (by
    rw [div_eq_iff hι_ne]
    calc
      (#{i : ι | B.restrict (h i) = fun _ : B => u} : ℝ)
        = (1 / (Fintype.card Y : ℝ) ^ #B) *
            ((Fintype.card Y : ℝ) ^ #B *
              (#{i : ι | B.restrict (h i) = fun _ : B => u} : ℝ)) := by
            field_simp [hpow_ne]
      _ = 1 / (Fintype.card Y : ℝ) ^ #B * (Fintype.card ι : ℝ) := by rw [hcast])

end HashBucket

section DyadicBlocks

/-- Exact dyadic block-sampling subset family: coordinate `i : Fin n` is included iff all `a`
independent Boolean coins in `z i : Fin a → Bool` are `true`. -/
def dyadicBlockSubset (a n : ℕ) (z : Fin n → Fin a → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∀ j : Fin a, z i j = true

/-- `dyadicBlockSubset a n` is `k`-wise `(1 / 2) ^ a`-bounded for every `k : ℕ`. -/
theorem isKWisePBounded_dyadicBlocks (a n k : ℕ) :
    IsKWisePBounded k ((1 / 2 : ℝ) ^ a) (dyadicBlockSubset a n) := by
  intro B _
  have hcard :
      ((#{z : Fin n → Fin a → Bool | B ⊆ dyadicBlockSubset a n z} : ℝ)) =
        ∑ z : Fin n → Fin a → Bool,
          ∏ i : Fin n,
            if i ∈ B then (if z i = fun _ => true then (1 : ℝ) else 0) else 1 := by
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hiff : B ⊆ dyadicBlockSubset a n z ↔ ∀ i ∈ B, z i = fun _ => true := by
      simp [dyadicBlockSubset, Finset.subset_iff, funext_iff]
    by_cases hsub : B ⊆ dyadicBlockSubset a n z
    · have hall := hiff.mp hsub
      simp only [hsub, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ B
      · simp only [hi, hall i hi, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    · simp only [hsub, ↓reduceIte]
      have hnot : ¬∀ i ∈ B, z i = fun _ => true := fun h => hsub (hiff.mpr h)
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀B, hi₀ne⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀B, hi₀ne, ↓reduceIte])
  rw [hcard,
    (Fintype.prod_sum (fun (i : Fin n) (x : Fin a → Bool) =>
      if i ∈ B then (if x = fun _ => true then (1 : ℝ) else 0) else 1)).symm]
  have hcoord : ∀ i : Fin n,
      (∑ x : Fin a → Bool, if i ∈ B then (if x = fun _ => true then (1 : ℝ) else 0) else 1) =
      if i ∈ B then (1 : ℝ) else (2 ^ a : ℝ) := by
    intro i
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcompl : (Finset.univ.filter (fun i : Fin n => i ∉ B)).card = n - #B := by
    have h1 : Finset.univ.filter (fun i : Fin n => i ∉ B) = Finset.univ \ B := by
      ext i; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  rw [hcompl]
  have hBle : #B ≤ n := by simpa using B.card_le_univ
  have hcard_tot : (Fintype.card (Fin n → Fin a → Bool) : ℝ) = ((2 : ℝ) ^ a) ^ n := by
    simp [Fintype.card_fin, Fintype.card_bool]
  rw [hcard_tot]
  have hsplit : ((2 : ℝ) ^ a) ^ n = ((2 : ℝ) ^ a) ^ (n - #B) * ((2 : ℝ) ^ a) ^ #B := by
    rw [← pow_add, show n - #B + #B = n by omega]
  rw [hsplit]
  have hne1 : ((2 : ℝ) ^ a) ^ (n - #B) ≠ 0 := by positivity
  have hne2 : ((2 : ℝ) ^ a) ^ #B ≠ 0 := by positivity
  have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
  exact le_of_eq (by
    rw [one_div_pow]
    field_simp [hne1, hne2]
    rw [← mul_pow, mul_one_div_cancel h2a_ne, one_pow])

end DyadicBlocks

end Cslib.Probability
