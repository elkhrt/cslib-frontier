module

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.ParityRandomization.Helper

import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subspace Parity Randomization for Low-Degree `𝔽₂`-Polynomials

This module proves the subspace re-randomization theorem for low-degree `𝔽₂`-polynomials
unconditionally under
standard Lean axioms:

- `expect_comp_linComb` and `expect_mul_comp_linComb`: pairwise independence of random `𝔽₂`-linear
  combinations `linComb u c` (`c ≠ 0`).
- `lemma_biased_poly_decomp`: pairwise-independent subspace-derivative decomposition of any
  degree-`d` `𝔽₂`-polynomial with a large Fourier coefficient into an `ℓ₁`-ball around a
  low-dimensional degree-`(d - 1)` subspace plus small `L₂` error.
- `lemma_subspace_decomp`: greedy structure-vs.-randomness decomposition of a `k`-dimensional
  subspace `V ≤ lowDegree (ZMod 2) (Fin n) d`.
- `subspace_parity_randomization_deg1`: base case `d = 1` via pivot coordinates.
- `subspace_parity_randomization`: full induction on degree `d`, yielding
  `|S| ≤ (k * log₂(2 / ε)) ^ ((9 * max d 1) ^ d)` with `Δ_S(e(f)) ≤ ε` for all `f ∈ V`.
-/

open scoped BigOperators
open Cslib Cslib.BitString Finset

namespace CslibFrontier.Foundations.BooleanAnalysis

public section

/-! ### Auxiliary linear-algebra and numeric helpers -/

private theorem module_finite_of_fintype {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Finite M] : Module.Finite R M := by
  let _ : Fintype M := Fintype.ofFinite M
  exact ⟨⟨Finset.univ, by simp⟩⟩

private theorem finrank_sup_le_add {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (W₁ W₂ : Submodule (ZMod 2) V) [Module.Finite (ZMod 2) W₁] [Module.Finite (ZMod 2) W₂] :
    Module.finrank (ZMod 2) ↥(W₁ ⊔ W₂) ≤
      Module.finrank (ZMod 2) W₁ + Module.finrank (ZMod 2) W₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  omega

private theorem finrank_span_singleton_le_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (v : V) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v}) ≤ 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hv : v = 0
  · subst hv
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · exact (finrank_span_singleton hv).le

private theorem submodule_eq_of_le_of_finrank_le {α : Type*} [Finite α]
    {U V : Submodule (ZMod 2) (α → ZMod 2)}
    (hUV : U ≤ V) (hle : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) U) :
    U = V := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcardU : Fintype.card U = 2 ^ Module.finrank (ZMod 2) U := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := U)
  have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
  let sU : Finset (α → ZMod 2) := Finset.univ.filter (fun f => f ∈ U)
  let sV : Finset (α → ZMod 2) := Finset.univ.filter (fun f => f ∈ V)
  have hsub : sU ⊆ sV := fun f hf => by
    simp only [sU, sV, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact hUV hf
  have hcard_le : #sV ≤ #sU := by
    have hsU : #sU = Fintype.card U := (Fintype.card_subtype _).symm
    have hsV : #sV = Fintype.card V := (Fintype.card_subtype _).symm
    rw [hsU, hsV, hcardU, hcardV]
    exact Nat.pow_le_pow_right (by norm_num) hle
  have heq : sU = sV := Finset.eq_of_subset_of_card_le hsub hcard_le
  ext f
  have := Finset.ext_iff.mp heq f
  simpa only [sU, sV, Finset.mem_filter, Finset.mem_univ, true_and] using this

private theorem pow_add_one_le_add_one_pow {a : ℝ} (ha : 0 ≤ a) :
    ∀ m : ℕ, 1 ≤ m → a ^ m + 1 ≤ (a + 1) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have ih' := ih (by omega)
      have hnn : 0 ≤ a ^ (m + 1) := pow_nonneg ha _
      calc
        a ^ (m + 2) + 1 = a ^ (m + 1) * a + 1 := by rw [pow_succ]
        _ ≤ (a ^ (m + 1) + 1) * (a + 1) := by nlinarith
        _ ≤ (a + 1) ^ (m + 1) * (a + 1) := mul_le_mul_of_nonneg_right ih' (by linarith)
        _ = (a + 1) ^ (m + 2) := (pow_succ _ _).symm

/-! ### Pairwise independence of `linComb u c` over random `u : Fin ℓ → BitString n` -/

private theorem expect_update_coord {ℓ n : ℕ} (j₀ : Fin ℓ)
    (F : (Fin ℓ → BitString n) → ℝ) :
    (𝔼 u : Fin ℓ → BitString n, F u) =
      𝔼 u : Fin ℓ → BitString n, 𝔼 w : BitString n, F (Function.update u j₀ w) := by
  have hconst : ∀ w : BitString n,
      (𝔼 u : Fin ℓ → BitString n, F (Function.update u j₀ (u j₀ + w))) =
        𝔼 u : Fin ℓ → BitString n, F u := by
    intro w
    let e : (Fin ℓ → BitString n) ≃ (Fin ℓ → BitString n) :=
      { toFun := fun u => Function.update u j₀ (u j₀ + w)
        invFun := fun u => Function.update u j₀ (u j₀ + w)
        left_inv := fun u => by
          funext j
          by_cases hj : j = j₀
          · subst hj
            simp only [Function.update_self]
            funext i
            simp only [Pi.add_apply, Bool.add_eq_xor]
            cases u j i <;> cases w i <;> rfl
          · simp [Function.update_of_ne hj]
        right_inv := fun u => by
          funext j
          by_cases hj : j = j₀
          · subst hj
            simp only [Function.update_self]
            funext i
            simp only [Pi.add_apply, Bool.add_eq_xor]
            cases u j i <;> cases w i <;> rfl
          · simp [Function.update_of_ne hj] }
    exact Fintype.expect_equiv e _ _ (fun _ => rfl)
  have havg : (𝔼 u : Fin ℓ → BitString n, F u) =
      𝔼 w : BitString n, 𝔼 u : Fin ℓ → BitString n, F (Function.update u j₀ (u j₀ + w)) := by
    simp_rw [hconst, expect_const univ_nonempty]
  rw [havg, Finset.expect_comm]
  refine expect_congr rfl fun u _ => ?_
  exact Fintype.expect_equiv (Equiv.addLeft (u j₀)) _ _ (fun _ => rfl)

private theorem linComb_update_of_true {ℓ n : ℕ} (u : Fin ℓ → BitString n) (c : BitString ℓ)
    {j₀ : Fin ℓ} (hj₀ : c j₀ = true) (w : BitString n) :
    linComb (Function.update u j₀ w) c =
      w + ∑ j ∈ Finset.univ.erase j₀, if c j then u j else 0 := by
  simp only [linComb]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self, hj₀]
  simp only [↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem linComb_update_of_false {ℓ n : ℕ} (u : Fin ℓ → BitString n) (c : BitString ℓ)
    {j₀ : Fin ℓ} (hj₀ : c j₀ = false) (w : BitString n) :
    linComb (Function.update u j₀ w) c = linComb u c := by
  simp only [linComb]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = j₀
  · subst hj; simp [hj₀]
  · simp [Function.update_of_ne hj]

/-- For every nonzero mask `c : BitString ℓ`, `linComb u c` is uniformly distributed on
`BitString n` when `u : Fin ℓ → BitString n` is uniform. -/
theorem expect_comp_linComb {ℓ n : ℕ} {c : BitString ℓ} (hc : c ≠ 0) (g : BitString n → ℝ) :
    𝔼 u : Fin ℓ → BitString n, g (linComb u c) = 𝔼 v : BitString n, g v := by
  have hex : ∃ j₀ : Fin ℓ, c j₀ = true := by
    by_contra hall
    push Not at hall
    apply hc
    funext j
    cases h : c j
    · rfl
    · exact absurd h (hall j)
  obtain ⟨j₀, hj₀⟩ := hex
  rw [expect_update_coord j₀]
  have hinner : ∀ u : Fin ℓ → BitString n,
      (𝔼 w : BitString n, g (linComb (Function.update u j₀ w) c)) = 𝔼 v : BitString n, g v := by
    intro u
    simp_rw [linComb_update_of_true u c hj₀]
    exact Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
  simp_rw [hinner, expect_const univ_nonempty]

/-- For distinct nonzero masks `c₁ ≠ c₂`, `linComb u c₁` and `linComb u c₂` are independent. -/
theorem expect_mul_comp_linComb {ℓ n : ℕ} {c₁ c₂ : BitString ℓ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hne : c₁ ≠ c₂) (g₁ g₂ : BitString n → ℝ) :
    𝔼 u : Fin ℓ → BitString n, g₁ (linComb u c₁) * g₂ (linComb u c₂) =
      (𝔼 v : BitString n, g₁ v) * (𝔼 v : BitString n, g₂ v) := by
  have hdiff : ∃ j₀ : Fin ℓ, c₁ j₀ ≠ c₂ j₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hdiff
  cases h1 : c₁ j₀ <;> cases h2 : c₂ j₀
  · exact absurd (h1.trans h2.symm) hj₀
  · rw [expect_update_coord j₀]
    have hinner : ∀ u : Fin ℓ → BitString n,
        (𝔼 w : BitString n,
          g₁ (linComb (Function.update u j₀ w) c₁) * g₂ (linComb (Function.update u j₀ w) c₂)) =
        g₁ (linComb u c₁) * (𝔼 v : BitString n, g₂ v) := by
      intro u
      simp_rw [linComb_update_of_false u c₁ h1, linComb_update_of_true u c₂ h2, ← mul_expect]
      congr 1
      exact Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
    simp_rw [hinner, ← expect_mul, expect_comp_linComb hc₁]
  · rw [expect_update_coord j₀]
    have hinner : ∀ u : Fin ℓ → BitString n,
        (𝔼 w : BitString n,
          g₁ (linComb (Function.update u j₀ w) c₁) * g₂ (linComb (Function.update u j₀ w) c₂)) =
        (𝔼 v : BitString n, g₁ v) * g₂ (linComb u c₂) := by
      intro u
      simp_rw [linComb_update_of_true u c₁ h1, linComb_update_of_false u c₂ h2, ← expect_mul]
      congr 1
      exact Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
    simp_rw [hinner, ← mul_expect, expect_comp_linComb hc₂]
  · exact absurd (h1.trans h2.symm) hj₀

/-! ### Structure of a polynomial with a large Fourier coefficient -/

private theorem card_filter_one_le_card_le {ℓ d : ℕ} :
    #(Finset.univ.filter fun T : Finset (Fin ℓ) => 1 ≤ #T ∧ #T ≤ d) ≤ (ℓ + 1) ^ d := by
  have hsub : (Finset.univ.filter fun T : Finset (Fin ℓ) => 1 ≤ #T ∧ #T ≤ d) ⊆
      (Finset.univ.filter fun T : Finset (Fin ℓ) => #T ≤ d) := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact hT.2
  exact (Finset.card_le_card hsub).trans (by
    simpa [Fintype.card_fin] using card_filter_card_le_le_pow (ι := Fin ℓ) d)

private theorem exists_le_expect {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ∃ a : α, f a ≤ 𝔼 x : α, f x := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨a, ?_⟩
  have hle : (𝔼 _x : α, f a) ≤ 𝔼 x : α, f x := expect_le_expect fun x _ => ha x (mem_univ x)
  simpa [expect_const univ_nonempty] using hle

/-- Biased polynomial decomposition: if `f ∈ lowDegree (ZMod 2) (Fin n) d`
(`d ≥ 2`) has `|f̂(T₀)| ≥ η > 0`, and `ℓ ≥ 1` satisfies `1 / (η² (2^ℓ - 1)) ≤ δ²`, then there
exists a subspace `W ≤ lowDegree (ZMod 2) (Fin n) (d - 1)` of dimension at most `(ℓ + 1)^d + 1`
and `G ∈ B(W, 1 / η)` with `√(𝔼 (e(f) - G)²) ≤ δ`. -/
theorem lemma_biased_poly_decomp {n d ℓ : ℕ} (hd : 2 ≤ d) (hℓ : 1 ≤ ℓ)
    {f : BitString n → ZMod 2} (hf : f ∈ lowDegree (ZMod 2) (Fin n) d)
    (T₀ : Finset (Fin n)) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ)
    (hfc : η ≤ |BitString.fourierCoeff (charZ2 f) T₀|)
    (hℓ_bd : 1 / (η ^ 2 * ((2 : ℝ) ^ ℓ - 1)) ≤ δ ^ 2) :
    ∃ (W : Submodule (ZMod 2) (BitString n → ZMod 2)) (G : BitString n → ℝ),
      W ≤ lowDegree (ZMod 2) (Fin n) (d - 1) ∧
      Module.finrank (ZMod 2) W ≤ (ℓ + 1) ^ d + 1 ∧
      InSubspaceBall W (1 / η) G ∧
      Real.sqrt (𝔼 x : BitString n, (charZ2 f x - G x) ^ 2) ≤ δ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h : BitString n → ZMod 2 := f + linForm T₀
  have hh_deg : h ∈ lowDegree (ZMod 2) (Fin n) d :=
    Submodule.add_mem _ hf (lowDegree_mono (by omega) (linForm_mem_lowDegree T₀))
  let β : ℝ := biasZ2 h
  have hβ_eq : β = BitString.fourierCoeff (charZ2 f) T₀ := biasZ2_add_linForm f T₀
  have hβ_abs : η ≤ |β| := hβ_eq ▸ hfc
  have hβ_ne : β ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hβ_abs; linarith
  let M : ℕ := 2 ^ ℓ - 1
  have h2ℓ_gt : (1 : ℝ) < (2 : ℝ) ^ ℓ := by
    have h2 : (2 : ℕ) ≤ 2 ^ ℓ := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
    exact_mod_cast (by omega : 1 < 2 ^ ℓ)
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ ℓ - 1 := by
    have h1 : 1 ≤ 2 ^ ℓ := Nat.one_le_pow ℓ 2 (by norm_num)
    simp only [M, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hcard_erase : (#(Finset.univ.erase (0 : BitString ℓ)) : ℝ) = (M : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Cslib.BitString.card]
  let Gu : (Fin ℓ → BitString n) → BitString n → ℝ := fun u x =>
    (1 / (β * (M : ℝ))) *
      ∑ c ∈ Finset.univ.erase (0 : BitString ℓ), charZ2 (derivDir (linComb u c) h) x
  have herr_point : ∀ x : BitString n,
      (𝔼 u : Fin ℓ → BitString n, (Gu u x - charZ2 h x) ^ 2) ≤ 1 / (β ^ 2 * (M : ℝ)) := by
    intro x
    let Z : BitString ℓ → (Fin ℓ → BitString n) → ℝ := fun c u =>
      charZ2 h (x + linComb u c) - β
    have hdiff : ∀ u : Fin ℓ → BitString n,
        (Gu u x - charZ2 h x) ^ 2 =
          (1 / (β * (M : ℝ))) ^ 2 *
            ∑ c₁ ∈ Finset.univ.erase (0 : BitString ℓ),
              ∑ c₂ ∈ Finset.univ.erase (0 : BitString ℓ), Z c₁ u * Z c₂ u := by
      intro u
      have hlin : Gu u x - charZ2 h x =
          (charZ2 h x / (β * (M : ℝ))) *
            ∑ c ∈ Finset.univ.erase (0 : BitString ℓ), Z c u := by
        have hsumZ : (∑ c ∈ Finset.univ.erase (0 : BitString ℓ), Z c u) =
            (∑ c ∈ Finset.univ.erase (0 : BitString ℓ), charZ2 h (x + linComb u c)) -
              (M : ℝ) * β := by
          simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_erase]
        have hGu : Gu u x = (charZ2 h x / (β * (M : ℝ))) *
            ∑ c ∈ Finset.univ.erase (0 : BitString ℓ), charZ2 h (x + linComb u c) := by
          simp only [Gu, charZ2_derivDir, ← Finset.sum_mul]
          ring
        rw [hGu, hsumZ]
        field_simp [hβ_ne, hM_pos.ne']
      rw [hlin, mul_pow, div_pow, charZ2_sq, sq (∑ c ∈ Finset.univ.erase (0 : BitString ℓ), Z c u),
        Finset.sum_mul_sum]
      ring
    simp_rw [hdiff, ← mul_expect]
    rw [expect_sum_comm]
    have hinner : ∀ c₁ ∈ Finset.univ.erase (0 : BitString ℓ),
        (𝔼 u : Fin ℓ → BitString n,
          ∑ c₂ ∈ Finset.univ.erase (0 : BitString ℓ), Z c₁ u * Z c₂ u) = 1 - β ^ 2 := by
      intro c₁ hc₁
      rw [expect_sum_comm]
      have hc₁_ne : c₁ ≠ 0 := Finset.ne_of_mem_erase hc₁
      have hEz : (𝔼 v : BitString n, (charZ2 h (x + v) - β)) = 0 := by
        rw [expect_sub_distrib, expect_const univ_nonempty, biasZ2_comp_add, sub_self]
      rw [Finset.sum_eq_single c₁]
      · have hsqv : (𝔼 u : Fin ℓ → BitString n, Z c₁ u * Z c₁ u) =
            𝔼 v : BitString n, (charZ2 h (x + v) - β) ^ 2 := by
          simp_rw [Z, ← sq]
          exact expect_comp_linComb hc₁_ne (fun v => (charZ2 h (x + v) - β) ^ 2)
        rw [hsqv]
        have hexp : ∀ v : BitString n,
            (charZ2 h (x + v) - β) ^ 2 = 1 - 2 * β * charZ2 h (x + v) + β ^ 2 := fun v => by
          have := charZ2_sq h (x + v); nlinarith
        simp_rw [hexp, expect_add_distrib, expect_sub_distrib, expect_const univ_nonempty,
          ← mul_expect]
        rw [biasZ2_comp_add]
        simp only [β]
        ring
      · intro c₂ hc₂ hne
        have hc₂_ne : c₂ ≠ 0 := Finset.ne_of_mem_erase hc₂
        have hind := expect_mul_comp_linComb hc₁_ne hc₂_ne (Ne.symm hne)
          (fun v => charZ2 h (x + v) - β) (fun v => charZ2 h (x + v) - β)
        simpa [Z, hEz] using hind
      · intro hnot; exact absurd hc₁ hnot
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard_erase]
    have h1 : (1 / (β * (M : ℝ))) ^ 2 * ((M : ℝ) * (1 - β ^ 2)) =
        (1 - β ^ 2) / (β ^ 2 * (M : ℝ)) := by
      field_simp [hβ_ne, hM_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg β]) (by positivity)
  have herr_avg : (𝔼 u : Fin ℓ → BitString n, 𝔼 x : BitString n, (Gu u x - charZ2 h x) ^ 2) ≤
      1 / (η ^ 2 * ((2 : ℝ) ^ ℓ - 1)) := by
    rw [Finset.expect_comm]
    calc
      𝔼 x : BitString n, 𝔼 u : Fin ℓ → BitString n, (Gu u x - charZ2 h x) ^ 2
          ≤ 𝔼 _x : BitString n, (1 / (β ^ 2 * (M : ℝ))) :=
            expect_le_expect fun x _ => herr_point x
      _ = 1 / (β ^ 2 * (M : ℝ)) := expect_const univ_nonempty _
      _ ≤ 1 / (η ^ 2 * ((2 : ℝ) ^ ℓ - 1)) := by
            rw [hM_cast]
            have hηsq : η ^ 2 ≤ β ^ 2 := by
              rw [← sq_abs β]
              exact sq_le_sq' (by linarith) hβ_abs
            exact one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_right hηsq (by linarith))
  obtain ⟨u, hu⟩ := exists_le_expect
    (fun u : Fin ℓ → BitString n => 𝔼 x : BitString n, (Gu u x - charZ2 h x) ^ 2)
  have hu_le : (𝔼 x : BitString n, (Gu u x - charZ2 h x) ^ 2) ≤ δ ^ 2 :=
    hu.trans (herr_avg.trans hℓ_bd)
  let gens : Finset (BitString n → ZMod 2) :=
    (Finset.univ.filter fun T : Finset (Fin ℓ) => 1 ≤ #T ∧ #T ≤ d).image
      (fun T => iterDeriv u T h)
  let W' : Submodule (ZMod 2) (BitString n → ZMod 2) := Submodule.span (ZMod 2) (gens : Set _)
  let W : Submodule (ZMod 2) (BitString n → ZMod 2) := W' ⊔ Submodule.span (ZMod 2) {linForm T₀}
  have hW_deg : W ≤ lowDegree (ZMod 2) (Fin n) (d - 1) := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      rintro g hg
      simp only [gens, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and] at hg
      rcases hg with ⟨T, ⟨hT1, hTd⟩, rfl⟩
      have hmem := iterDeriv_mem_lowDegree u T hh_deg
      simp only [hTd, ↓reduceIte] at hmem
      exact lowDegree_mono (by omega) hmem
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact lowDegree_mono (by omega) (linForm_mem_lowDegree T₀)
  have hW_dim : Module.finrank (ZMod 2) W ≤ (ℓ + 1) ^ d + 1 := by
    have : Module.Finite (ZMod 2) W' := module_finite_of_fintype
    have : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) {linForm T₀}) :=
      module_finite_of_fintype
    have h1 : Module.finrank (ZMod 2) W ≤
        Module.finrank (ZMod 2) W' +
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {linForm T₀}) :=
      finrank_sup_le_add W' (Submodule.span (ZMod 2) {linForm T₀})
    have h2 : Module.finrank (ZMod 2) W' ≤ (ℓ + 1) ^ d :=
      (finrank_span_finset_le_card gens).trans
        (Finset.card_image_le.trans card_filter_one_le_card_le)
    have h3 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {linForm T₀}) ≤ 1 :=
      finrank_span_singleton_le_one (linForm T₀)
    omega
  let G : BitString n → ℝ := fun x => Gu u x * charZ2 (linForm T₀) x
  have hG_ball : InSubspaceBall W (1 / η) G := by
    let s := Finset.univ.erase (0 : BitString ℓ)
    have hcard_s : Fintype.card s = M := by
      rw [Fintype.card_coe]
      exact_mod_cast hcard_erase
    let e : Fin M ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    refine ⟨M, fun _ => 1 / (β * (M : ℝ)), fun i => derivDir (linComb u (e i).1) h + linForm T₀,
      ?_, ?_, ?_⟩
    · intro i
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (derivDir_linComb_mem_span u (e i).1 hh_deg))
        (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        abs_div, abs_one, abs_mul, abs_of_pos hM_pos]
      have hsimp : (M : ℝ) * (1 / (|β| * (M : ℝ))) = 1 / |β| := by
        field_simp [hM_pos.ne', abs_ne_zero.mpr hβ_ne]
      rw [hsimp]
      exact one_div_le_one_div_of_le hη hβ_abs
    · intro x
      simp only [G, Gu, charZ2_add]
      have hsum : (∑ c ∈ s, charZ2 (derivDir (linComb u c) h) x) * charZ2 (linForm T₀) x =
          ∑ i : Fin M, charZ2 (derivDir (linComb u (e i).1) h) x * charZ2 (linForm T₀) x := by
        rw [Finset.sum_mul, ← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
      rw [mul_assoc, hsum, Finset.mul_sum]
  have hG_err : Real.sqrt (𝔼 x : BitString n, (charZ2 f x - G x) ^ 2) ≤ δ := by
    have hpt : ∀ x : BitString n, (charZ2 f x - G x) ^ 2 = (Gu u x - charZ2 h x) ^ 2 := by
      intro x
      have hf_eq : charZ2 f x = charZ2 h x * charZ2 (linForm T₀) x := by
        have hadd : f = h + linForm T₀ := by
          funext y; simp only [h, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
        rw [hadd, charZ2_add]
      rw [hf_eq]
      simp only [G]
      have h1 : charZ2 h x * charZ2 (linForm T₀) x - Gu u x * charZ2 (linForm T₀) x =
          -(Gu u x - charZ2 h x) * charZ2 (linForm T₀) x := by ring
      rw [h1, mul_pow, neg_sq, charZ2_sq, mul_one]
    simp_rw [hpt]
    exact (Real.sqrt_le_sqrt hu_le).trans_eq (Real.sqrt_sq hδ.le)
  exact ⟨W, G, hW_deg, hW_dim, hG_ball, hG_err⟩

/-! ### Greedy structure-vs.-randomness decomposition for subspaces -/

private theorem subspace_decomp_aux {n d ℓ₀ k : ℕ} (hd : 2 ≤ d) (hℓ₀ : 1 ≤ ℓ₀)
    (V : Submodule (ZMod 2) (BitString n → ZMod 2))
    (hVdeg : V ≤ lowDegree (ZMod 2) (Fin n) d)
    (hVdim : Module.finrank (ZMod 2) V ≤ k)
    {η δ₀ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ₀ : 0 < δ₀)
    (hℓ₀_bd : 1 / (η ^ 2 * ((2 : ℝ) ^ ℓ₀ - 1)) ≤ δ₀ ^ 2) :
    ∀ (rem : ℕ) (U W : Submodule (ZMod 2) (BitString n → ZMod 2)),
      U ≤ V →
      W ≤ lowDegree (ZMod 2) (Fin n) (d - 1) →
      Module.finrank (ZMod 2) U + rem = k →
      Module.finrank (ZMod 2) W ≤ Module.finrank (ZMod 2) U * ((ℓ₀ + 1) ^ d + 1) →
      (∀ f ∈ U, ∃ G : BitString n → ℝ,
        InSubspaceBall W ((1 / η) ^ Module.finrank (ZMod 2) U) G ∧
        Real.sqrt (𝔼 x : BitString n, (charZ2 f x - G x) ^ 2) ≤
          (Module.finrank (ZMod 2) U : ℝ) * (1 / η) ^ Module.finrank (ZMod 2) U * δ₀) →
      ∃ (U' W' : Submodule (ZMod 2) (BitString n → ZMod 2)),
        U' ≤ V ∧
        W' ≤ lowDegree (ZMod 2) (Fin n) (d - 1) ∧
        Module.finrank (ZMod 2) W' ≤ k * ((ℓ₀ + 1) ^ d + 1) ∧
        (∀ f ∈ U', ∃ G : BitString n → ℝ,
          InSubspaceBall W' ((1 / η) ^ k) G ∧
          Real.sqrt (𝔼 x : BitString n, (charZ2 f x - G x) ^ 2) ≤
            (k : ℝ) * (1 / η) ^ k * δ₀) ∧
        (∀ f ∈ V, f ∉ U' → ∀ T : Finset (Fin n), |BitString.fourierCoeff (charZ2 f) T| < η) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro rem
  induction rem with
  | zero =>
    intro U W hUV hWdeg hUdim hWdim hUapprox
    have hUeq : Module.finrank (ZMod 2) U = k := by omega
    have hVU : U = V := submodule_eq_of_le_of_finrank_le hUV (by omega)
    refine ⟨U, W, hUV, hWdeg, hUeq ▸ hWdim, ?_, ?_⟩
    · intro f hf
      simpa only [hUeq] using hUapprox f hf
    · intro f hf hnot
      exact absurd (hVU.symm ▸ hf) hnot
  | succ rem ih =>
    intro U W hUV hWdeg hUdim hWdim hUapprox
    by_cases hdone : ∀ f ∈ V, f ∉ U →
        ∀ T : Finset (Fin n), |BitString.fourierCoeff (charZ2 f) T| < η
    · have hUle : Module.finrank (ZMod 2) U ≤ k := by omega
      have h1η_ge : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1.le
      have hpow_le : (1 / η) ^ Module.finrank (ZMod 2) U ≤ (1 / η) ^ k :=
        pow_le_pow_right₀ h1η_ge hUle
      refine ⟨U, W, hUV, hWdeg, hWdim.trans (Nat.mul_le_mul_right _ hUle), ?_, hdone⟩
      intro f hf
      obtain ⟨G, hGb, hGerr⟩ := hUapprox f hf
      refine ⟨G, inSubspaceBall_mono_radius hpow_le hGb, hGerr.trans ?_⟩
      have hUcast : (Module.finrank (ZMod 2) U : ℝ) ≤ (k : ℝ) := by exact_mod_cast hUle
      have h1 : (Module.finrank (ZMod 2) U : ℝ) * (1 / η) ^ Module.finrank (ZMod 2) U ≤
          (k : ℝ) * (1 / η) ^ k :=
        mul_le_mul hUcast hpow_le (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h1 hδ₀.le
    · push Not at hdone
      obtain ⟨f₀, hf₀V, hf₀U, T₀, hT₀⟩ := hdone
      obtain ⟨Wf, Gf, hWf_deg, hWf_dim, hGf_ball, hGf_err⟩ :=
        lemma_biased_poly_decomp hd hℓ₀ (hVdeg hf₀V) T₀ hη0 hδ₀ hT₀ hℓ₀_bd
      let U₁ : Submodule (ZMod 2) (BitString n → ZMod 2) :=
        U ⊔ Submodule.span (ZMod 2) {f₀}
      let W₁ : Submodule (ZMod 2) (BitString n → ZMod 2) := W ⊔ Wf
      have hU₁V : U₁ ≤ V := sup_le hUV (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₀V))
      have hW₁deg : W₁ ≤ lowDegree (ZMod 2) (Fin n) (d - 1) := sup_le hWdeg hWf_deg
      have hdisj : Disjoint U (Submodule.span (ZMod 2) {f₀}) := by
        rw [Submodule.disjoint_def]
        intro g hgU hgf₀
        rw [Submodule.mem_span_singleton] at hgf₀
        rcases hgf₀ with ⟨c, rfl⟩
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · simp
        · rw [one_smul] at hgU; exact absurd hgU hf₀U
      have hf₀_ne : f₀ ≠ 0 := fun h0 => hf₀U (h0 ▸ Submodule.zero_mem U)
      have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {f₀}) = 1 :=
        finrank_span_singleton hf₀_ne
      have : Module.Finite (ZMod 2) U := module_finite_of_fintype
      have : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) {f₀}) := module_finite_of_fintype
      have hU₁_dim : Module.finrank (ZMod 2) U₁ = Module.finrank (ZMod 2) U + 1 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span (ZMod 2) {f₀})
        have hinf : U ⊓ Submodule.span (ZMod 2) {f₀} = ⊥ := disjoint_iff.mp hdisj
        rw [hinf, finrank_bot, add_zero, hspan_dim] at hadd
        exact hadd
      have hW₁_dim : Module.finrank (ZMod 2) W₁ ≤
          Module.finrank (ZMod 2) U₁ * ((ℓ₀ + 1) ^ d + 1) := by
        have : Module.Finite (ZMod 2) W := module_finite_of_fintype
        have : Module.Finite (ZMod 2) Wf := module_finite_of_fintype
        have hsup : Module.finrank (ZMod 2) W₁ ≤
            Module.finrank (ZMod 2) W + Module.finrank (ZMod 2) Wf :=
          finrank_sup_le_add W Wf
        rw [hU₁_dim, Nat.add_mul, one_mul]
        omega
      have hU₁_approx : ∀ f ∈ U₁, ∃ G : BitString n → ℝ,
          InSubspaceBall W₁ ((1 / η) ^ Module.finrank (ZMod 2) U₁) G ∧
          Real.sqrt (𝔼 x : BitString n, (charZ2 f x - G x) ^ 2) ≤
            (Module.finrank (ZMod 2) U₁ : ℝ) * (1 / η) ^ Module.finrank (ZMod 2) U₁ * δ₀ := by
        intro f hf
        rcases Submodule.mem_sup.mp hf with ⟨u, hu, v, hv, rfl⟩
        rw [Submodule.mem_span_singleton] at hv
        rcases hv with ⟨c, rfl⟩
        have h1η_ge : 1 ≤ 1 / η := (one_le_div hη0).mpr hη1.le
        obtain ⟨Gu, hGu_ball, hGu_err⟩ := hUapprox u hu
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul, add_zero]
          have hpow : (1 / η) ^ Module.finrank (ZMod 2) U ≤ (1 / η) ^ Module.finrank (ZMod 2) U₁ :=
            pow_le_pow_right₀ h1η_ge (by omega)
          refine ⟨Gu, inSubspaceBall_mono_radius hpow
            (inSubspaceBall_mono_subspace le_sup_left hGu_ball), hGu_err.trans ?_⟩
          have hcast : (Module.finrank (ZMod 2) U : ℝ) ≤ (Module.finrank (ZMod 2) U₁ : ℝ) := by
            exact_mod_cast (by omega : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) U₁)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hcast hpow (by positivity) (by positivity)) hδ₀.le
        · rw [one_smul]
          let G := fun x => Gf x * Gu x
          have hGball : InSubspaceBall W₁ ((1 / η) ^ Module.finrank (ZMod 2) U₁) G := by
            have hmul := inSubspaceBall_mul hGf_ball hGu_ball
            rw [sup_comm] at hmul
            have hpow : (1 / η) * (1 / η) ^ Module.finrank (ZMod 2) U =
                (1 / η) ^ Module.finrank (ZMod 2) U₁ := by
              rw [hU₁_dim, pow_succ, mul_comm]
            exact hpow ▸ hmul
          have hGerr : Real.sqrt (𝔼 x : BitString n, (charZ2 (u + f₀) x - G x) ^ 2) ≤
              (Module.finrank (ZMod 2) U₁ : ℝ) * (1 / η) ^ Module.finrank (ZMod 2) U₁ * δ₀ := by
            rw [add_comm u f₀]
            have hprod := sqrt_expect_sq_charZ2_add_sub_mul_le
              (by positivity : (0 : ℝ) ≤ (1 / η) ^ Module.finrank (ZMod 2) U)
              (inSubspaceBall_abs_le hGu_ball) hGf_err hGu_err
            refine hprod.trans ?_
            have hU1c : (Module.finrank (ZMod 2) U₁ : ℝ) = (Module.finrank (ZMod 2) U : ℝ) + 1 := by
              rw [hU₁_dim]; push_cast; ring
            have hpow : (1 / η) ^ Module.finrank (ZMod 2) U ≤
                (1 / η) ^ Module.finrank (ZMod 2) U₁ :=
              pow_le_pow_right₀ h1η_ge (by omega)
            have hrhs : (Module.finrank (ZMod 2) U : ℝ) * (1 / η) ^ Module.finrank (ZMod 2) U * δ₀ +
                (1 / η) ^ Module.finrank (ZMod 2) U * δ₀ =
                ((Module.finrank (ZMod 2) U : ℝ) +
                  1) * (1 / η) ^ Module.finrank (ZMod 2) U * δ₀ := by
              ring
            rw [hrhs, hU1c]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by positivity)) hδ₀.le
          exact ⟨G, hGball, hGerr⟩
      exact ih U₁ W₁ hU₁V hW₁deg (by omega) hW₁_dim hU₁_approx

/-- Structure vs. randomness for subspaces: decomposes `V ≤ lowDegree ... d`
(`dim V ≤ k`, `d ≥ 2`) into `U ≤ V` approximated by `B(W, (1/η)^k)` (`W ≤ lowDegree ... (d - 1)`)
and `V \ U` with all Fourier coefficients `< η`. -/
theorem lemma_subspace_decomp {n d ℓ₀ k : ℕ} (hd : 2 ≤ d) (hℓ₀ : 1 ≤ ℓ₀) (hk : 1 ≤ k)
    (V : Submodule (ZMod 2) (BitString n → ZMod 2))
    (hVdeg : V ≤ lowDegree (ZMod 2) (Fin n) d)
    (hVdim : Module.finrank (ZMod 2) V ≤ k)
    {η δ : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hδ : 0 < δ)
    (hℓ₀_bd : 1 / (η ^ 2 * ((2 : ℝ) ^ ℓ₀ - 1)) ≤ (δ / ((k : ℝ) * (1 / η) ^ k)) ^ 2) :
    ∃ (U W : Submodule (ZMod 2) (BitString n → ZMod 2)),
      U ≤ V ∧
      W ≤ lowDegree (ZMod 2) (Fin n) (d - 1) ∧
      Module.finrank (ZMod 2) W ≤ k * ((ℓ₀ + 1) ^ d + 1) ∧
      (∀ f ∈ U, ∃ G : BitString n → ℝ,
        InSubspaceBall W ((1 / η) ^ k) G ∧
        Real.sqrt (𝔼 x : BitString n, (charZ2 f x - G x) ^ 2) ≤ δ) ∧
      (∀ f ∈ V, f ∉ U → ∀ T : Finset (Fin n), |BitString.fourierCoeff (charZ2 f) T| < η) := by
  let δ₀ : ℝ := δ / ((k : ℝ) * (1 / η) ^ k)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hbase : ∀ f ∈ (⊥ : Submodule (ZMod 2) (BitString n → ZMod 2)), ∃ G : BitString n → ℝ,
      InSubspaceBall (⊥ : Submodule (ZMod 2) (BitString n → ZMod 2))
        ((1 / η) ^ Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (BitString n → ZMod 2))) G ∧
      Real.sqrt (𝔼 x : BitString n, (charZ2 f x - G x) ^ 2) ≤
        (Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (BitString n → ZMod 2)) : ℝ) *
          (1 / η) ^ Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (BitString n →
            ZMod 2)) * δ₀ := by
    intro f hf
    rw [Submodule.mem_bot] at hf
    subst hf
    refine ⟨fun _ => 1, ?_, ?_⟩
    · simpa [finrank_bot] using inSubspaceBall_one (⊥ : Submodule (ZMod 2) (BitString n → ZMod 2))
    · simp [finrank_bot, charZ2_zero]
  obtain ⟨U, W, hUV, hWdeg, hWdim, hUapprox, hVrem⟩ :=
    subspace_decomp_aux hd hℓ₀ V hVdeg hVdim hη0 hη1 hδ₀_pos hℓ₀_bd
      k ⊥ ⊥ bot_le bot_le (by simp [finrank_bot]) (by simp [finrank_bot]) hbase
  have hcancel : (k : ℝ) * (1 / η) ^ k * δ₀ = δ := by
    have hk_ne : (k : ℝ) ≠ 0 := by positivity
    have hpow_ne : (1 / η) ^ k ≠ 0 := by positivity
    simp only [δ₀]
    field_simp [hk_ne, hpow_ne]
  refine ⟨U, W, hUV, hWdeg, hWdim, ?_, hVrem⟩
  intro f hf
  simpa only [hcancel] using hUapprox f hf

/-! ### Base cases `d = 0` and `d = 1` (pivot columns) -/

/-- Pivot column selection: every subspace `A ≤ (Fin n → ZMod 2)` is determined by at most
`finrank A` coordinates. -/
private theorem exists_pivot_coords {n : ℕ} :
    ∀ (r : ℕ) (A : Submodule (ZMod 2) (Fin n → ZMod 2)),
      Module.finrank (ZMod 2) A ≤ r →
      ∃ S : Finset (Fin n), #S ≤ r ∧ ∀ a ∈ A, (∀ i ∈ S, a i = 0) → a = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro r
  induction r with
  | zero =>
    intro A hA
    have : Module.Finite (ZMod 2) A := module_finite_of_fintype
    have hbot : A = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    refine ⟨∅, by simp, fun a ha _ => ?_⟩
    rw [hbot, Submodule.mem_bot] at ha
    exact ha
  | succ r ih =>
    intro A hA
    by_cases hbot : A = ⊥
    · refine ⟨∅, by simp, fun a ha _ => ?_⟩
      rw [hbot, Submodule.mem_bot] at ha
      exact ha
    · obtain ⟨a₀, ha₀A, ha₀ne⟩ : ∃ a₀ ∈ A, a₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hbot (eq_bot_iff.mpr hall)
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, a₀ i₀ ≠ 0 := Function.ne_iff.mp ha₀ne
      let A' : Submodule (ZMod 2) (Fin n → ZMod 2) :=
        A ⊓ LinearMap.ker (LinearMap.proj (R := ZMod 2) i₀)
      have hlt : A' < A := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro hEq
        have hmem : a₀ ∈ A' := hEq ▸ ha₀A
        exact hi₀ hmem.2
      have hdim' : Module.finrank (ZMod 2) A' ≤ r := by
        have : Module.Finite (ZMod 2) A := module_finite_of_fintype
        have hstrict := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      obtain ⟨S', hS'card, hS'spec⟩ := ih A' hdim'
      refine ⟨insert i₀ S', (Finset.card_insert_le i₀ S').trans (by omega), fun a ha hzero => ?_⟩
      have ha' : a ∈ A' := ⟨ha, hzero i₀ (Finset.mem_insert_self i₀ S')⟩
      exact hS'spec a ha' fun i hi => hzero i (Finset.mem_insert_of_mem hi)

/-- Every function in `lowDegree (ZMod 2) (Fin n) 1` is affine: `f x = f 0 + linForm T x`. -/
private theorem eq_const_add_linForm_of_mem_lowDegree_one {n : ℕ} {f : BitString n → ZMod 2}
    (hf : f ∈ lowDegree (ZMod 2) (Fin n) 1) :
    f = (fun _ => f 0) +
      linForm (Finset.univ.filter fun i : Fin n => f (Pi.single i true) + f 0 ≠ 0) := by
  classical
  let linPart : (BitString n → ZMod 2) → (Fin n → ZMod 2) :=
    fun g i => g (Pi.single i true) + g 0
  have hrepr : ∀ g ∈ lowDegree (ZMod 2) (Fin n) 1, ∀ x : BitString n,
      g x = g 0 + ∑ i : Fin n, linPart g i * bitVal (ZMod 2) (x i) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨M, hM, rfl⟩
      have hM1 : #M ≤ 1 := hM
      intro x
      by_cases hM0 : M = ∅
      · subst hM0
        have hlp : ∀ i : Fin n, linPart (monomial (ZMod 2) ∅) i = 0 := fun i => by
          simp [linPart, CharTwo.add_self_eq_zero]
        simp_rw [hlp, zero_mul, Finset.sum_const_zero, add_zero, monomial_empty, Pi.one_apply]
      · have hcard1 : #M = 1 := by
          have hpos : 0 < #M := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM0)
          omega
        obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
        have hzero : monomial (ZMod 2) {j} 0 = 0 := by
          simp [monomial, Bool.zero_eq_false, bitVal]
        have hlp : ∀ i : Fin n, linPart (monomial (ZMod 2) {j}) i = if i = j then 1 else 0 := by
          intro i
          simp only [linPart, monomial_singleton]
          by_cases hij : i = j
          · subst hij; simp [bitVal]
          · simp [hij, Bool.zero_eq_false, bitVal]
        rw [hzero, zero_add]
        simp_rw [hlp, ite_mul, one_mul, zero_mul]
        simp [monomial_singleton]
    | zero =>
      intro x; simp [linPart]
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      intro x
      simp only [Pi.add_apply, linPart]
      rw [ih₁ x, ih₂ x]
      have hlin : ∀ i : Fin n,
          (g₁ (Pi.single i true) + g₂ (Pi.single i true) + (g₁ 0 + g₂ 0)) * bitVal (ZMod 2) (x i) =
            linPart g₁ i * bitVal (ZMod 2) (x i) + linPart g₂ i * bitVal (ZMod 2) (x i) := by
        intro i; simp only [linPart]; ring
      simp_rw [hlin, Finset.sum_add_distrib]
      ring
    | smul c g _ ih =>
      intro x
      simp only [Pi.smul_apply, smul_eq_mul, linPart]
      rw [ih x, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [linPart]; ring
  funext x
  rw [hrepr f hf x]
  simp only [Pi.add_apply, linForm]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_eq_zero_or_one (linPart f i) with h0 | h1
  · simp only [linPart] at h0 ⊢; rw [h0]; simp
  · simp only [linPart] at h1 ⊢; rw [h1]; simp

/-- Base case `d = 1`: every `k`-dimensional subspace of degree-`1` functions is completely
re-randomized (`Δ_S = 0`) by a pivot set `S` of size at most `k`. -/
theorem subspace_parity_randomization_deg1 {n k : ℕ}
    (V : Submodule (ZMod 2) (BitString n → ZMod 2))
    (hVdeg : V ≤ lowDegree (ZMod 2) (Fin n) 1)
    (hVdim : Module.finrank (ZMod 2) V ≤ k) :
    ∃ S : Finset (Fin n), #S ≤ k ∧ ∀ f ∈ V, deltaS S (charZ2 f) = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let L : (BitString n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun f i => f (Pi.single i true) + f 0
      map_add' := fun f g => by funext i; simp only [Pi.add_apply]; ring
      map_smul' := fun c f => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let A : Submodule (ZMod 2) (Fin n → ZMod 2) := V.map L
  have : Module.Finite (ZMod 2) V := module_finite_of_fintype
  have hAdim : Module.finrank (ZMod 2) A ≤ k := (Submodule.finrank_map_le L V).trans hVdim
  obtain ⟨S, hScard, hSspec⟩ := exists_pivot_coords k A hAdim
  refine ⟨S, hScard, fun f hf => ?_⟩
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n => L f i ≠ 0
  have hfeq : f = (fun _ => f 0) + linForm T :=
    eq_const_add_linForm_of_mem_lowDegree_one (hVdeg hf)
  have hchar : charZ2 f = fun x => signZ2 (f 0) * chi ℝ T x := by
    funext x
    conv_lhs => rw [hfeq]
    rw [charZ2_add, charZ2_linForm]
    rfl
  rw [deltaS_eq_sum_fourierCoeff_sq]
  refine Finset.sum_eq_zero fun U hU => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
  rw [hchar, fourierCoeff_const_mul, fourierCoeff_chi]
  have hUT : T ≠ U := by
    intro hEq
    subst hEq
    have hzero : ∀ i ∈ S, L f i = 0 := by
      intro i hi
      by_contra hne
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      exact Finset.disjoint_left.mp hU.2 hiT hi
    have hL0 : L f = 0 := hSspec (L f) ⟨f, hf, rfl⟩ hzero
    have hTe : T = ∅ := by
      ext i; simp [T, hL0]
    exact hU.1 hTe
  simp [hUT]

/-! ### Main Theorem: Subspace Re-randomization -/

private theorem inv_eta_sq_two_pow_sub_one_le {a : ℝ} (ha : 0 < a) :
    let ℓ : ℕ := Nat.ceil (Real.logb 2 (2 * a)) + 1
    1 ≤ ℓ ∧ 1 / ((2 : ℝ) ^ ℓ - 1) ≤ 1 / a := by
  intro ℓ
  refine ⟨by omega, ?_⟩
  have hle : Real.logb 2 (2 * a) ≤ (Nat.ceil (Real.logb 2 (2 * a)) : ℝ) :=
    Nat.le_ceil _
  have hpow : 2 * a ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 * a))) := by
    have h1 : (2 : ℝ) ^ (Real.logb 2 (2 * a)) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 * a)) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast] at h1
    exact h1
  have h2ℓ : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 * a))) := by
    simp only [ℓ, pow_succ, mul_comm]
  have hsub : a ≤ (2 : ℝ) ^ ℓ - 1 := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 (2 * a))) :=
      one_le_pow₀ (by norm_num)
    linarith
  exact one_div_le_one_div_of_le ha hsub

private theorem inductive_size_bound {d k k' ℓ ℓ₀ : ℕ} (hd1 : 1 ≤ d) (hk : 1 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hℓ_eq : ℓ = Nat.ceil (2 * Real.logb 2 (2 / ε)))
    (hℓ₀_eq : ℓ₀ = Nat.ceil (Real.logb 2
      (2 * (1 / ((ε / (2 : ℝ) ^ (k + 1)) ^ 2 *
        ((Real.sqrt ε / 4) / ((k : ℝ) * (1 / (ε / (2 : ℝ) ^ (k + 1))) ^ k)) ^ 2)))) + 1)
    (hk'_le_sum : (k' : ℝ) ≤ max ((k : ℝ) * (((ℓ₀ : ℝ) + 1) ^ (d + 1) + 1) +
      (k : ℝ) * ((ℓ : ℝ) + 1) ^ (d + 1)) 1) :
    ((k' : ℝ) * Real.logb 2 (2 / ((ε ^ 2 / 16) * (ε / (2 : ℝ) ^ (k + 1)) ^ (2 * k)))) ^
        ((9 * max d 1) ^ d) ≤
      ((k : ℝ) * Real.logb 2 (2 / ε)) ^ ((9 * max (d + 1) 1) ^ (d + 1)) := by
  let L : ℝ := Real.logb 2 (2 / ε)
  let X : ℝ := (k : ℝ) * L
  let η : ℝ := ε / (2 : ℝ) ^ (k + 1)
  let δ : ℝ := Real.sqrt ε / 4
  let a₀ : ℝ := 1 / (η ^ 2 * (δ / ((k : ℝ) * (1 / η) ^ k)) ^ 2)
  let ε' : ℝ := (ε ^ 2 / 16) * η ^ (2 * k)
  have hL_gt2 : 2 < L := by
    simp only [L]
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    rw [this, lt_div_iff₀ hε0]
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hX_gt2 : 2 < X := by nlinarith
  have hk_le_X : (k : ℝ) ≤ X / 2 := by nlinarith
  have hL_le_X : L ≤ X := by nlinarith
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    rw [div_lt_one (by positivity)]
    linarith
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' < 1 / 2 := by
    have h1 : ε ^ 2 / 16 < 1 / 2 := by nlinarith
    have h2 : η ^ (2 * k) ≤ 1 := pow_le_one₀ hη0.le hη1.le
    have hnn : 0 ≤ ε ^ 2 / 16 := by positivity
    simp only [ε']
    nlinarith
  have hlog_inv_η : Real.logb 2 (1 / η) = (k : ℝ) + L := by
    have hrew : 1 / η = (2 : ℝ) ^ k * (2 / ε) := by
      simp only [η, pow_succ]
      field_simp [hε0.ne']
    rw [hrew, Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hℓ_le : (ℓ : ℝ) + 1 ≤ 3 * X := by
    have hceil : (ℓ : ℝ) < 2 * L + 1 := by
      rw [hℓ_eq]; exact Nat.ceil_lt_add_one (by positivity)
    linarith
  have h2a₀_le : 2 * a₀ ≤ (2 : ℝ) ^ (5 + 2 * k) * (1 / η) ^ (2 * k + 3) := by
    have hrew : 2 * a₀ = (32 * (k : ℝ) ^ 2 / ε) * (1 / η) ^ (2 * k + 2) := by
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε0.le
      have hne_k : (k : ℝ) ≠ 0 := by positivity
      have hne_η : η ≠ 0 := hη0.ne'
      have hne_ε : ε ≠ 0 := hε0.ne'
      have hsub : (δ / ((k : ℝ) * (1 / η) ^ k)) ^ 2 =
          (ε / 16) / ((k : ℝ) ^ 2 * (1 / η) ^ (2 * k)) := by
        dsimp only [δ]
        rw [div_pow, div_pow, mul_pow, hsq, ← pow_mul, mul_comm k 2]
        norm_num
      have hpow_η : (1 / η) ^ (2 * k + 2) = (1 / η) ^ 2 * (1 / η) ^ (2 * k) := by
        rw [← pow_add, add_comm]
      have hne_p : (1 / η) ^ (2 * k) ≠ 0 := by positivity
      dsimp only [a₀]
      rw [hsub, hpow_η, one_div_pow]
      field_simp [hne_k, hne_η, hne_ε, hne_p]
      ring
    rw [hrew]
    have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hksq : (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * k) := by
      have h4 : (2 : ℝ) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [h4]
      exact pow_le_pow_left₀ (by positivity) hk_le_pow 2
    have hε_le_η : 1 / ε ≤ 1 / η := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      simp only [η]
      rw [one_div_div]
      exact (div_le_div_iff₀ hε0 hε0).mpr (by nlinarith)
    calc
      (32 * (k : ℝ) ^ 2 / ε) * (1 / η) ^ (2 * k + 2)
          = 32 * (k : ℝ) ^ 2 * (1 / ε) * (1 / η) ^ (2 * k + 2) := by ring
      _ ≤ 32 * (2 : ℝ) ^ (2 * k) * (1 / η) * (1 / η) ^ (2 * k + 2) := by
            have h1 : 32 * (k : ℝ) ^ 2 ≤ 32 * (2 : ℝ) ^ (2 * k) := by linarith
            have h2 : 32 * (k : ℝ) ^ 2 * (1 / ε) ≤ 32 * (2 : ℝ) ^ (2 * k) * (1 / η) :=
              mul_le_mul h1 hε_le_η (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (2 : ℝ) ^ (5 + 2 * k) * (1 / η) ^ (2 * k + 3) := by
            rw [pow_add, pow_succ]
            norm_num
            ring
  have hℓ₀_2 : (ℓ₀ : ℝ) + 2 ≤ 12 * X ^ 2 := by
    have h2a₀_pos : 0 < 2 * a₀ := by positivity
    have hlog_le : Real.logb 2 (2 * a₀) ≤
        (5 + 2 * (k : ℝ)) + (2 * (k : ℝ) + 3) * ((k : ℝ) + L) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2a₀_pos h2a₀_le
      have hrhs : Real.logb 2 ((2 : ℝ) ^ (5 + 2 * k) * (1 / η) ^ (2 * k + 3)) =
          (5 + 2 * (k : ℝ)) + (2 * (k : ℝ) + 3) * ((k : ℝ) + L) := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num), mul_one, hlog_inv_η]
        push_cast; ring
      exact h1.trans_eq hrhs
    have hceil : (Nat.ceil (Real.logb 2 (2 * a₀)) : ℝ) ≤ max (Real.logb 2 (2 * a₀)) 0 + 1 := by
      by_cases hnonneg : 0 ≤ Real.logb 2 (2 * a₀)
      · rw [max_eq_left hnonneg]
        exact (Nat.ceil_lt_add_one hnonneg).le
      · push Not at hnonneg
        rw [Nat.ceil_eq_zero.mpr hnonneg.le, max_eq_right hnonneg.le]
        norm_num
    have hmax_le : max (Real.logb 2 (2 * a₀)) 0 ≤
        (5 + 2 * (k : ℝ)) + (2 * (k : ℝ) + 3) * ((k : ℝ) + L) :=
      max_le hlog_le (by positivity)
    have hℓ₀_c : (ℓ₀ : ℝ) + 2 = (Nat.ceil (Real.logb 2 (2 * a₀)) : ℝ) + 3 := by
      rw [hℓ₀_eq]; push_cast; ring
    rw [hℓ₀_c]
    have hkk : (k : ℝ) ^ 2 ≤ X ^ 2 / 4 := by nlinarith
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    have hkL : (k : ℝ) * L = X := rfl
    have hexpand : (5 + 2 * (k : ℝ)) + (2 * (k : ℝ) + 3) * ((k : ℝ) + L) + 4 =
        9 + 5 * (k : ℝ) + 3 * L + 2 * (k : ℝ) ^ 2 + 2 * ((k : ℝ) * L) := by ring
    linarith [hexpand, hkk, hX2, hk_le_X, hL_le_X, hX_gt2, hceil, hmax_le]
  have h12X_le : 12 * X ^ 2 ≤ X ^ 6 := by
    have h12 : (12 : ℝ) ≤ X ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX_gt2.le 4
      linarith
    calc
      12 * X ^ 2 ≤ X ^ 4 * X ^ 2 := mul_le_mul_of_nonneg_right h12 (sq_nonneg X)
      _ = X ^ 6 := by ring
  have hk'_le : (k' : ℝ) ≤ X ^ (6 * (d + 1) + 1) := by
    have h1 : ((ℓ₀ : ℝ) + 1) ^ (d + 1) + 1 ≤ (12 * X ^ 2) ^ (d + 1) := by
      have hadd1 : ((ℓ₀ : ℝ) + 1) ^ (d + 1) + 1 ≤ ((ℓ₀ : ℝ) + 2) ^ (d + 1) := by
        have hbin := pow_add_one_le_add_one_pow (a := (ℓ₀ : ℝ) + 1) (by positivity)
          (d + 1) (by omega)
        simpa [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using hbin
      exact hadd1.trans (pow_le_pow_left₀ (by positivity) hℓ₀_2 _)
    have h2 : ((ℓ : ℝ) + 1) ^ (d + 1) ≤ (12 * X ^ 2) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hsum : (k : ℝ) * (((ℓ₀ : ℝ) + 1) ^ (d + 1) + 1) + (k : ℝ) * ((ℓ : ℝ) + 1) ^ (d + 1) ≤
        2 * (k : ℝ) * (12 * X ^ 2) ^ (d + 1) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hm1 := mul_le_mul_of_nonneg_left h1 hk0
      have hm2 := mul_le_mul_of_nonneg_left h2 hk0
      linarith
    have h2k_le : 2 * (k : ℝ) ≤ X := by linarith
    have hbd : 2 * (k : ℝ) * (12 * X ^ 2) ^ (d + 1) ≤ X ^ (6 * (d + 1) + 1) := by
      calc
        2 * (k : ℝ) * (12 * X ^ 2) ^ (d + 1)
            ≤ X * (X ^ 6) ^ (d + 1) :=
              mul_le_mul h2k_le (pow_le_pow_left₀ (by positivity) h12X_le _)
                (by positivity) (by positivity)
        _ = X ^ (6 * (d + 1) + 1) := by rw [← pow_mul, pow_succ, mul_comm]
    exact hk'_le_sum.trans (max_le (hsum.trans hbd) (one_le_pow₀ (by linarith)))
  have hlog_ε'_le : Real.logb 2 (2 / ε') ≤ X ^ 5 := by
    have hrew : 2 / ε' = 8 * (2 / ε) ^ 2 * (1 / η) ^ (2 * k) := by
      dsimp only [ε']
      rw [one_div_pow]
      have hne_ηk : η ^ (2 * k) ≠ 0 := by positivity
      field_simp [hε0.ne', hne_ηk]
      ring
    rw [hrew, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, hlog_inv_η]
    have hlog8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [hlog8]
    have h8X : 3 + 2 * L + ((2 * k : ℕ) : ℝ) * ((k : ℝ) + L) ≤ 5 * X ^ 2 := by
      have hkk : (k : ℝ) ^ 2 ≤ X ^ 2 / 4 := by nlinarith only [hk_le_X, hk1, hX_gt2]
      have hX2 : 2 * X ≤ X ^ 2 := by nlinarith only [hX_gt2]
      have hkL : (k : ℝ) * L = X := rfl
      have hcast : ((2 * k : ℕ) : ℝ) * ((k : ℝ) + L) = 2 * (k : ℝ) ^ 2 + 2 * ((k : ℝ) * L) := by
        push_cast; ring
      rw [hcast]
      linarith only [hkk, hX2, hkL, hL_le_X, hX_gt2]
    have h5X : 5 * X ^ 2 ≤ X ^ 5 := by
      have h5 : (5 : ℝ) ≤ X ^ 3 := by
        have h23 : (2 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX_gt2.le 3
        linarith only [h23]
      calc
        5 * X ^ 2 ≤ X ^ 3 * X ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg X)
        _ = X ^ 5 := by ring
    change 3 + 2 * L + ((2 * k : ℕ) : ℝ) * ((k : ℝ) + L) ≤ X ^ 5
    linarith only [h8X, h5X]
  have hlog_nn : 0 ≤ Real.logb 2 (2 / ε') := by
    refine Real.logb_nonneg (by norm_num) ?_
    rw [one_le_div hε'0]
    linarith only [hε'1]
  have hX'_le : (k' : ℝ) * Real.logb 2 (2 / ε') ≤ X ^ (9 * (d + 1)) := by
    calc
      (k' : ℝ) * Real.logb 2 (2 / ε') ≤ X ^ (6 * (d + 1) + 1) * X ^ 5 :=
        mul_le_mul hk'_le hlog_ε'_le hlog_nn (by positivity)
      _ = X ^ (6 * (d + 1) + 6) := by rw [← pow_add]
      _ ≤ X ^ (9 * (d + 1)) := pow_le_pow_right₀ (by linarith only [hX_gt2]) (by omega)
  have hexp_le : 9 * (d + 1) * (9 * max d 1) ^ d ≤ (9 * max (d + 1) 1) ^ (d + 1) := by
    have hmax1 : max d 1 = d := Nat.max_eq_left hd1
    have hmax2 : max (d + 1) 1 = d + 1 := Nat.max_eq_left (by omega)
    rw [hmax1, hmax2, pow_succ, mul_comm _ (9 * (d + 1))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
  have hX'_nn : 0 ≤ (k' : ℝ) * Real.logb 2 (2 / ε') := mul_nonneg (Nat.cast_nonneg k') hlog_nn
  change ((k' : ℝ) * Real.logb 2 (2 / ε')) ^ ((9 * max d 1) ^ d) ≤
    X ^ ((9 * max (d + 1) 1) ^ (d + 1))
  calc
    ((k' : ℝ) * Real.logb 2 (2 / ε')) ^ ((9 * max d 1) ^ d)
        ≤ (X ^ (9 * (d + 1))) ^ ((9 * max d 1) ^ d) := pow_le_pow_left₀ hX'_nn hX'_le _
    _ = X ^ (9 * (d + 1) * (9 * max d 1) ^ d) := by rw [← pow_mul]
    _ ≤ X ^ ((9 * max (d + 1) 1) ^ (d + 1)) :=
          pow_le_pow_right₀ (by linarith only [hX_gt2]) hexp_le

/-- Subspace parity randomization: for every degree `d`, every subspace
`V ≤ lowDegree (ZMod 2) (Fin n) d` of dimension at most `k` (`k ≥ 1`), and every `ε ∈ (0, 1 / 2)`,
there exists `S ⊆ Fin n` of size `|S| ≤ (k * log₂(2 / ε)) ^ ((9 * max d 1) ^ d)` such that
`Δ_S(e(f)) ≤ ε` for every `f ∈ V`. -/
theorem subspace_parity_randomization (d : ℕ) :
    ∀ {n k : ℕ} (_hk : 1 ≤ k) (V : Submodule (ZMod 2) (BitString n → ZMod 2))
      (_hVdeg : V ≤ lowDegree (ZMod 2) (Fin n) d)
      (_hVdim : Module.finrank (ZMod 2) V ≤ k)
      {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1 / 2),
    ∃ S : Finset (Fin n),
      (#S : ℝ) ≤ ((k : ℝ) * Real.logb 2 (2 / ε)) ^ ((9 * max d 1) ^ d) ∧
      ∀ f ∈ V, deltaS S (charZ2 f) ≤ ε := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction d with
  | zero =>
    intro n k _hk V hVdeg _ ε hε0 hε1
    refine ⟨∅, ?_, ?_⟩
    · have hL : 2 < Real.logb 2 (2 / ε) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this, lt_div_iff₀ hε0]
        linarith
      have hX : (0 : ℝ) ≤ (k : ℝ) * Real.logb 2 (2 / ε) :=
        mul_nonneg (Nat.cast_nonneg k) (by linarith)
      simpa only [Finset.card_empty, Nat.cast_zero, pow_zero, pow_one] using hX
    · intro f hf
      have hconst : ∀ x : BitString n, f x = f 0 := by
        intro x
        have hderiv := derivDir_mem_lowDegree x (hVdeg hf)
        simp only [↓reduceIte] at hderiv
        have h0 := congrFun hderiv 0
        simp only [derivDir, zero_add, Pi.zero_apply] at h0
        have : f x + f 0 + f 0 = 0 + f 0 := congrArg (· + f 0) h0
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      have hchar : charZ2 f = fun _ => signZ2 (f 0) := funext fun x => by simp [charZ2, hconst x]
      rw [hchar, deltaS_const]
      exact hε0.le
  | succ d ih =>
    intro n k hk V hVdeg hVdim ε hε0 hε1
    by_cases hd0 : d = 0
    · subst hd0
      obtain ⟨S, hScard, hS0⟩ := subspace_parity_randomization_deg1 V hVdeg hVdim
      refine ⟨S, ?_, fun f hf => by rw [hS0 f hf]; exact hε0.le⟩
      have hL : 2 < Real.logb 2 (2 / ε) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this, lt_div_iff₀ hε0]
        linarith
      have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hX_ge : (k : ℝ) ≤ (k : ℝ) * Real.logb 2 (2 / ε) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have hX_gt1 : 1 ≤ (k : ℝ) * Real.logb 2 (2 / ε) := by nlinarith
      calc
        (#S : ℝ) ≤ (k : ℝ) := by exact_mod_cast hScard
        _ ≤ (k : ℝ) * Real.logb 2 (2 / ε) := hX_ge
        _ = ((k : ℝ) * Real.logb 2 (2 / ε)) ^ 1 := (pow_one _).symm
        _ ≤ ((k : ℝ) * Real.logb 2 (2 / ε)) ^ ((9 * max 1 1) ^ 1) :=
              pow_le_pow_right₀ hX_gt1 (by norm_num)
    · -- Inductive step for `d + 1 ≥ 2`.
      classical
      have hd1 : 1 ≤ d := by omega
      have hd2 : 2 ≤ d + 1 := by omega
      let L : ℝ := Real.logb 2 (2 / ε)
      let X : ℝ := (k : ℝ) * L
      have hL_gt2 : 2 < L := by
        simp only [L]
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        have : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        rw [this, lt_div_iff₀ hε0]
        linarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hX_gt2 : 2 < X := by nlinarith
      have hk_le_X : (k : ℝ) ≤ X / 2 := by nlinarith
      have hL_le_X : L ≤ X := by nlinarith
      let η : ℝ := ε / (2 : ℝ) ^ (k + 1)
      have hη0 : 0 < η := by positivity
      have hη1 : η < 1 := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        rw [div_lt_one (by positivity)]
        linarith
      have hlog_inv_η : Real.logb 2 (1 / η) = (k : ℝ) + L := by
        have hrew : 1 / η = (2 : ℝ) ^ k * (2 / ε) := by
          simp only [η, pow_succ]
          field_simp [hε0.ne']
        rw [hrew, Real.logb_mul (by positivity) (by positivity),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      let δ : ℝ := Real.sqrt ε / 4
      have hδ0 : 0 < δ := by positivity
      let a₀ : ℝ := 1 / (η ^ 2 * (δ / ((k : ℝ) * (1 / η) ^ k)) ^ 2)
      have ha₀_pos : 0 < a₀ := by positivity
      let ℓ₀ : ℕ := Nat.ceil (Real.logb 2 (2 * a₀)) + 1
      have hℓ₀_spec := inv_eta_sq_two_pow_sub_one_le ha₀_pos
      have hℓ₀_ge1 : 1 ≤ ℓ₀ := hℓ₀_spec.1
      have hℓ₀_bd : 1 / (η ^ 2 * ((2 : ℝ) ^ ℓ₀ - 1)) ≤ (δ / ((k : ℝ) * (1 / η) ^ k)) ^ 2 := by
        have h1 : 1 / ((2 : ℝ) ^ ℓ₀ - 1) ≤ 1 / a₀ := hℓ₀_spec.2
        have h2 : 1 / a₀ = η ^ 2 * (δ / ((k : ℝ) * (1 / η) ^ k)) ^ 2 := by
          simp only [a₀, one_div_one_div]
        rw [h2] at h1
        have hdiv : 1 / (η ^ 2 * ((2 : ℝ) ^ ℓ₀ - 1)) = (1 / ((2 : ℝ) ^ ℓ₀ - 1)) / η ^ 2 := by
          field_simp
        rw [hdiv, div_le_iff₀ (by positivity)]
        linarith
      obtain ⟨U, W₁, hUV, hW₁deg, hW₁dim, hUapprox, hVrem⟩ :=
        lemma_subspace_decomp hd2 hℓ₀_ge1 hk V hVdeg hVdim hη0 hη1 hδ0 hℓ₀_bd
      let ℓ : ℕ := Nat.ceil (2 * L)
      have h2ℓ_ge : 4 / ε ^ 2 ≤ (2 : ℝ) ^ ℓ := by
        have h1 : (2 : ℝ) ^ (2 * L) ≤ (2 : ℝ) ^ (ℓ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        rw [Real.rpow_natCast] at h1
        have h2 : (2 : ℝ) ^ (2 * L) = 4 / ε ^ 2 := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          norm_num [div_pow]
        linarith
      have hinv2ℓ : 1 / (2 : ℝ) ^ ℓ ≤ ε ^ 2 / 4 := by
        have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 4 / ε ^ 2) h2ℓ_ge
        simpa [one_div_div] using h
      let Vrem : Finset (BitString n → ZMod 2) :=
        Finset.univ.filter fun f : BitString n → ZMod 2 => f ∈ V ∧ f ∉ U
      have hVrem_card : (#Vrem : ℝ) ≤ (2 : ℝ) ^ k := by
        have hsub : Vrem ⊆ (Finset.univ.filter fun f : BitString n → ZMod 2 => f ∈ V) := by
          intro f hf
          simp only [Vrem, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          exact hf.1
        have hcardV : #(Finset.univ.filter fun f : BitString n → ZMod 2 => f ∈ V) =
            Fintype.card V := (Fintype.card_subtype _).symm
        have hcard_eq : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
          simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
        have hnat : #Vrem ≤ 2 ^ k := by
          calc
            #Vrem ≤ #(Finset.univ.filter fun f : BitString n → ZMod 2 => f ∈ V) :=
              Finset.card_le_card hsub
            _ = 2 ^ Module.finrank (ZMod 2) V := hcardV.trans hcard_eq
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hVdim
        exact_mod_cast hnat
      let badSum : (Fin ℓ → BitString n) → ℝ := fun u =>
        ∑ f ∈ Vrem, (1 / (2 : ℝ) ^ ℓ) *
          ∑ c ∈ Finset.univ.erase (0 : BitString ℓ), biasZ2 (derivDir (linComb u c) f) ^ 2
      have hbad_avg : (𝔼 u : Fin ℓ → BitString n, badSum u) ≤ ε ^ 2 / 4 := by
        simp only [badSum]
        rw [expect_sum_comm]
        have hterm : ∀ f ∈ Vrem,
            (𝔼 u : Fin ℓ → BitString n, (1 / (2 : ℝ) ^ ℓ) *
              ∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
                biasZ2 (derivDir (linComb u c) f) ^ 2) ≤ η ^ 2 := by
          intro f hf
          simp only [Vrem, Finset.mem_filter, Finset.mem_univ, true_and] at hf
          rw [← mul_expect, expect_sum_comm]
          have hcomp : ∀ c ∈ Finset.univ.erase (0 : BitString ℓ),
              (𝔼 u : Fin ℓ → BitString n, biasZ2 (derivDir (linComb u c) f) ^ 2) ≤ η ^ 2 := by
            intro c hc
            rw [expect_comp_linComb (Finset.ne_of_mem_erase hc)
              (fun v => biasZ2 (derivDir v f) ^ 2)]
            exact expect_sq_biasZ2_derivDir_le f hη0.le
              (fun T => (hVrem f hf.1 hf.2 T).le)
          have hsum_le : (∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
              𝔼 u : Fin ℓ → BitString n, biasZ2 (derivDir (linComb u c) f) ^ 2) ≤
              (2 : ℝ) ^ ℓ * η ^ 2 := by
            calc
              _ ≤ ∑ _c ∈ Finset.univ.erase (0 : BitString ℓ), η ^ 2 := Finset.sum_le_sum hcomp
              _ = (#(Finset.univ.erase (0 : BitString ℓ)) : ℝ) * η ^ 2 := by
                    simp [nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ ℓ * η ^ 2 := by
                    have hle : #(Finset.univ.erase (0 : BitString ℓ)) ≤ 2 ^ ℓ :=
                      (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg η)
          calc
            (1 / (2 : ℝ) ^ ℓ) * _ ≤ (1 / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ * η ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = η ^ 2 := by field_simp
        calc
          ∑ f ∈ Vrem, 𝔼 u : Fin ℓ → BitString n, (1 / (2 : ℝ) ^ ℓ) *
              ∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
                biasZ2 (derivDir (linComb u c) f) ^ 2
              ≤ ∑ _f ∈ Vrem, η ^ 2 := Finset.sum_le_sum hterm
          _ = (#Vrem : ℝ) * η ^ 2 := by simp [nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ k * η ^ 2 := mul_le_mul_of_nonneg_right hVrem_card (sq_nonneg η)
          _ ≤ ε ^ 2 / 4 := by
                have heq : (2 : ℝ) ^ k * η ^ 2 = ε ^ 2 / (4 * (2 : ℝ) ^ k) := by
                  simp only [η, pow_succ]
                  field_simp
                  norm_num
                rw [heq]
                have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
                exact div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)
      obtain ⟨u, hu_bad⟩ := exists_le_expect badSum
      have hu_each : ∀ f ∈ V, f ∉ U →
          (1 / (2 : ℝ) ^ ℓ) * ∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
            biasZ2 (derivDir (linComb u c) f) ^ 2 ≤ ε ^ 2 / 4 := by
        intro f hfV hfU
        have hfmem : f ∈ Vrem := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfV, hfU⟩
        have hsingle : (1 / (2 : ℝ) ^ ℓ) * ∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
            biasZ2 (derivDir (linComb u c) f) ^ 2 ≤ badSum u :=
          Finset.single_le_sum (f := fun g => (1 / (2 : ℝ) ^ ℓ) *
              ∑ c ∈ Finset.univ.erase (0 : BitString ℓ), biasZ2 (derivDir (linComb u c) g) ^ 2)
            (fun g _ => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hfmem
        exact hsingle.trans (hu_bad.trans hbad_avg)
      let Ts : Finset (Finset (Fin ℓ)) :=
        Finset.univ.filter fun T : Finset (Fin ℓ) => 1 ≤ #T ∧ #T ≤ d + 1
      let W₂ : Submodule (ZMod 2) (BitString n → ZMod 2) :=
        ⨆ T ∈ Ts, V.map (iterDerivLinear u T)
      have hW₂deg : W₂ ≤ lowDegree (ZMod 2) (Fin n) d := by
        refine iSup₂_le fun T hT => ?_
        simp only [Ts, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rintro _ ⟨f, hfV, rfl⟩
        rw [iterDerivLinear_apply]
        have hmem := iterDeriv_mem_lowDegree u T (hVdeg hfV)
        simp only [hT.2, ↓reduceIte] at hmem
        exact lowDegree_mono (by omega) hmem
      have hW₂dim : Module.finrank (ZMod 2) W₂ ≤ k * (ℓ + 1) ^ (d + 1) := by
        have : Module.Finite (ZMod 2) V := module_finite_of_fintype
        have hsub : ∀ s : Finset (Finset (Fin ℓ)),
            Module.finrank (ZMod 2) ↥(⨆ T ∈ s, V.map (iterDerivLinear u T)) ≤ #s * k := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
            have : Module.Finite (ZMod 2) (V.map (iterDerivLinear u a)) :=
              module_finite_of_fintype
            have : Module.Finite (ZMod 2) ↥(⨆ T ∈ s, V.map (iterDerivLinear u T)) :=
              module_finite_of_fintype
            refine (finrank_sup_le_add _ _).trans ?_
            have h1 : Module.finrank (ZMod 2) (V.map (iterDerivLinear u a)) ≤ k :=
              (Submodule.finrank_map_le _ V).trans hVdim
            omega
        calc
          Module.finrank (ZMod 2) W₂ ≤ #Ts * k := hsub Ts
          _ = k * #Ts := Nat.mul_comm _ _
          _ ≤ k * (ℓ + 1) ^ (d + 1) := Nat.mul_le_mul_left k card_filter_one_le_card_le
      let W : Submodule (ZMod 2) (BitString n → ZMod 2) := W₁ ⊔ W₂
      have hWdeg : W ≤ lowDegree (ZMod 2) (Fin n) d := sup_le hW₁deg hW₂deg
      let k' : ℕ := max (Module.finrank (ZMod 2) W) 1
      have hk'1 : 1 ≤ k' := le_max_right _ _
      have hWdim : Module.finrank (ZMod 2) W ≤ k' := le_max_left _ _
      let ε' : ℝ := (ε ^ 2 / 16) * η ^ (2 * k)
      have hε'0 : 0 < ε' := by positivity
      have hε'1 : ε' < 1 / 2 := by
        have h1 : ε ^ 2 / 16 < 1 / 2 := by nlinarith
        have h2 : η ^ (2 * k) ≤ 1 := pow_le_one₀ hη0.le hη1.le
        have hnn : 0 ≤ ε ^ 2 / 16 := by positivity
        simp only [ε']
        nlinarith
      obtain ⟨S, hScard, hSdelta⟩ := ih hk'1 W hWdeg hWdim hε'0 hε'1
      have hSvalid : ∀ f ∈ V, deltaS S (charZ2 f) ≤ ε := by
        intro f hfV
        by_cases hfU : f ∈ U
        · obtain ⟨G, hGball, hGerr⟩ := hUapprox f hfU
          have hW₁S : ∀ g ∈ W₁, deltaS S (charZ2 g) ≤ ε' := fun g hg =>
            hSdelta g (Submodule.mem_sup_left hg)
          have hGdelta := sqrt_deltaS_le_of_inSubspaceBall hGball hW₁S
          have hε'_le : ε' ≤ (ε / 16) * η ^ (2 * k) := by
            simp only [ε']
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
          have hGdelta2 : Real.sqrt (deltaS S G) ≤ Real.sqrt ε / 4 := by
            refine hGdelta.trans ?_
            have hsqrt_le : Real.sqrt ε' ≤ (Real.sqrt ε / 4) * η ^ k := by
              rw [Real.sqrt_le_left (by positivity)]
              refine hε'_le.trans_eq ?_
              conv_rhs => rw [mul_pow, div_pow, Real.sq_sqrt hε0.le, ← pow_mul, mul_comm k 2]
              norm_num
            calc
              (1 / η) ^ k * Real.sqrt ε' ≤ (1 / η) ^ k * ((Real.sqrt ε / 4) * η ^ k) :=
                mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
              _ = Real.sqrt ε / 4 := by
                    rw [one_div_pow]
                    have hne : η ^ k ≠ 0 := by positivity
                    field_simp [hne]
          have hHdelta : Real.sqrt (deltaS S (fun x => charZ2 f x - G x)) ≤ δ :=
            (Real.sqrt_le_sqrt (deltaS_le_expect_sq S _)).trans hGerr
          have hdecomp : charZ2 f = fun x => G x + (charZ2 f x - G x) := funext fun x => by ring
          have hsqrt : Real.sqrt (deltaS S (charZ2 f)) ≤ Real.sqrt ε / 2 := by
            conv_lhs => rw [hdecomp]
            refine (sqrt_deltaS_add_le S G _).trans ?_
            simp only [δ] at hHdelta
            linarith
          have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (deltaS S (charZ2 f))]) hsqrt
          rw [Real.sq_sqrt (deltaS_nonneg S _), div_pow, Real.sq_sqrt hε0.le] at hsq
          linarith
        · have hmiracle := phiS_charZ2_sq_le_derivDir S f u
          have hderiv_mem : ∀ c : BitString ℓ, derivDir (linComb u c) f ∈ W₂ := by
            intro c
            have hspan := derivDir_linComb_mem_span u c (hVdeg hfV)
            have hle : Submodule.span (ZMod 2)
                ((Finset.univ.filter fun T : Finset (Fin ℓ) => 1 ≤ #T ∧ #T ≤ d + 1).image
                  (fun T => iterDeriv u T f) : Set (BitString n → ZMod 2)) ≤ W₂ := by
              rw [Submodule.span_le]
              rintro g hg
              simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
                Finset.mem_univ, true_and] at hg
              rcases hg with ⟨T, hT, rfl⟩
              have hTmem : T ∈ Ts := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩
              exact Submodule.mem_iSup_of_mem T
                (Submodule.mem_iSup_of_mem hTmem ⟨f, hfV, iterDerivLinear_apply u T f⟩)
            exact hle hspan
          have hε'_le2 : ε' ≤ ε ^ 2 / 4 := by
            have hη_le : η ^ (2 * k) ≤ 1 := pow_le_one₀ hη0.le hη1.le
            simp only [ε']
            nlinarith
          have hsum_delta : (1 / (2 : ℝ) ^ ℓ) *
              ∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
                deltaS S (charZ2 (derivDir (linComb u c) f)) ≤ ε ^ 2 / 4 := by
            have hle : (∑ c ∈ Finset.univ.erase (0 : BitString ℓ),
                deltaS S (charZ2 (derivDir (linComb u c) f))) ≤ (2 : ℝ) ^ ℓ * (ε ^ 2 / 4) := by
              calc
                _ ≤ ∑ _c ∈ Finset.univ.erase (0 : BitString ℓ), (ε ^ 2 / 4) :=
                      Finset.sum_le_sum fun c _ =>
                        (hSdelta _ (Submodule.mem_sup_right (hderiv_mem c))).trans hε'_le2
                _ = (#(Finset.univ.erase (0 : BitString ℓ)) : ℝ) * (ε ^ 2 / 4) := by
                      simp [nsmul_eq_mul]
                _ ≤ (2 : ℝ) ^ ℓ * (ε ^ 2 / 4) := by
                      have hc : #(Finset.univ.erase (0 : BitString ℓ)) ≤ 2 ^ ℓ :=
                        (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
                      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
            calc
              (1 / (2 : ℝ) ^ ℓ) * _ ≤ (1 / (2 : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ * (ε ^ 2 / 4)) :=
                mul_le_mul_of_nonneg_left hle (by positivity)
              _ = ε ^ 2 / 4 := by field_simp
          have hsum_bias := hu_each f hfV hfU
          have hphi_sq : phiS S (charZ2 f) ^ 2 ≤ ε ^ 2 := by
            rw [Finset.sum_add_distrib, mul_add] at hmiracle
            linarith
          have hphi_le : phiS S (charZ2 f) ≤ ε := by
            have hnn := phiS_nonneg S (charZ2 f)
            nlinarith
          exact (deltaS_le_phiS S (charZ2 f)).trans hphi_le
      refine ⟨S, hScard.trans ?_, hSvalid⟩
      have hk'_le_sum : (k' : ℝ) ≤
          max ((k : ℝ) * (((ℓ₀ : ℝ) + 1) ^ (d + 1) + 1) + (k : ℝ) * ((ℓ : ℝ) + 1) ^ (d + 1)) 1 := by
        have : Module.Finite (ZMod 2) W₁ := module_finite_of_fintype
        have : Module.Finite (ZMod 2) W₂ := module_finite_of_fintype
        have hW_sum : (Module.finrank (ZMod 2) W : ℝ) ≤
            (k : ℝ) * (((ℓ₀ : ℝ) + 1) ^ (d + 1) + 1) + (k : ℝ) * ((ℓ : ℝ) + 1) ^ (d + 1) := by
          have hsup : Module.finrank (ZMod 2) W ≤
              Module.finrank (ZMod 2) W₁ + Module.finrank (ZMod 2) W₂ :=
            finrank_sup_le_add W₁ W₂
          have hnat : Module.finrank (ZMod 2) W ≤
              k * ((ℓ₀ + 1) ^ (d + 1) + 1) + k * (ℓ + 1) ^ (d + 1) := by omega
          exact_mod_cast hnat
        have hk'_cast : (k' : ℝ) = max (Module.finrank (ZMod 2) W : ℝ) 1 := by
          simp only [k', Nat.cast_max, Nat.cast_one]
        rw [hk'_cast]
        exact max_le_max_right 1 hW_sum
      exact inductive_size_bound hd1 hk hε0 hε1 rfl rfl hk'_le_sum

end

end CslibFrontier.Foundations.BooleanAnalysis
