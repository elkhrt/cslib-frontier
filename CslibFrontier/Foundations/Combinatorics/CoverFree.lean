module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Cover-Free Set Families via Reed–Solomon Polynomials

This module defines `r`-cover-free finite set families (superimposed codes) and gives an explicit
deterministic construction using low-degree univariate polynomials over binary finite fields
`GF(2^r)`. For all `2 ≤ k ≤ n`, the construction yields a `(k - 1)`-cover-free family of uniform
`q`-subsets of a ground set of size `q²` with `k · log_k n ≤ q ≤ 4k · log_k n` and cardinality at
least `max(n, ⌈√(n k log_k n)⌉)`.

## Main definitions

* `CslibFrontier.Foundations.Combinatorics.IsCoverFree`: predicate for an `r`-cover-free family.

## Main results

* `CslibFrontier.Foundations.Combinatorics.exists_reedSolomon_coverFree`: deterministic
  Reed–Solomon construction of `(k - 1)`-cover-free uniform set families.
-/

public section

namespace CslibFrontier.Foundations.Combinatorics

/-- A finite set family `ℋ` is `r`-cover-free if no member `H ∈ ℋ` is contained in the union of at
most `r` other members of `ℋ`. -/
def IsCoverFree {α : Type*} [DecidableEq α] (r : ℕ) (ℋ : Finset (Finset α)) : Prop :=
  ∀ H ∈ ℋ, ∀ 𝒢 ⊆ ℋ.erase H, 𝒢.card ≤ r → ¬ (H ⊆ 𝒢.biUnion id)

/-- Deterministic Reed–Solomon construction of a `(k - 1)`-cover-free family of uniform
`q`-subsets of `Fin (q * q)` for all `2 ≤ k ≤ n`. -/
theorem exists_reedSolomon_coverFree {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    ∃ (q : ℕ) (ℋ : Finset (Finset (Fin (q * q)))),
      (k : ℝ) * Real.logb k n ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 4 * (k : ℝ) * Real.logb k n ∧
      (∀ H ∈ ℋ, H.card = q) ∧
      IsCoverFree (k - 1) ℋ ∧
      n ≤ ℋ.card ∧
      Real.sqrt ((n : ℝ) * (k : ℝ) * Real.logb k n) ≤ (ℋ.card : ℝ) := by
  have hk1R : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have hkposR : (0 : ℝ) < (k : ℝ) := by positivity
  have hnposR : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb (k : ℝ) (n : ℝ) := by
    rw [← Real.logb_self_eq_one hk1R]
    exact Real.logb_le_logb_of_le hk1R hkposR (by exact_mod_cast hn)
  let L : ℕ := Nat.ceil (Real.logb (k : ℝ) (n : ℝ))
  have hL_ge : Real.logb (k : ℝ) (n : ℝ) ≤ (L : ℝ) := Nat.le_ceil _
  have hL_pos : 1 ≤ L := by
    have : (1 : ℝ) ≤ (L : ℝ) := le_trans hlog_ge1 hL_ge
    exact_mod_cast this
  have hL_le : (L : ℝ) ≤ 2 * Real.logb (k : ℝ) (n : ℝ) := by
    have hlt : (L : ℝ) < Real.logb (k : ℝ) (n : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hn_le_kL : n ≤ k ^ L := by
    have h1 : (n : ℝ) ≤ (k : ℝ) ^ (L : ℝ) :=
      (Real.logb_le_iff_le_rpow hk1R hnposR).mp hL_ge
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  let r : ℕ := Nat.clog 2 (k * L)
  have hkL_gt1 : 1 < k * L := by nlinarith
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (k * L)
    rw [show Nat.clog 2 (k * L) = 0 from hr0, pow_zero] at hle
    omega
  let q : ℕ := 2 ^ r
  have hq_ge : k * L ≤ q := Nat.le_pow_clog (by norm_num : 1 < 2) (k * L)
  have hq_lt : q < 2 * (k * L) := by
    have hpred : 2 ^ r.pred < k * L := Nat.pow_pred_clog_lt_self 2 hkL_gt1
    have hpow : q = 2 * 2 ^ r.pred := by
      have hsucc : r = r.pred + 1 := (Nat.succ_pred_eq_of_pos hr_pos).symm
      conv_lhs => rw [show q = 2 ^ r from rfl, hsucc, pow_succ, mul_comm]
    omega
  have hq_ge_R : (k : ℝ) * Real.logb k n ≤ (q : ℝ) := by
    have h1 : ((k * L : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    push_cast at h1
    have h2 : (k : ℝ) * Real.logb k n ≤ (k : ℝ) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hL_ge (by positivity)
    linarith
  have hq_le_R : (q : ℝ) ≤ 4 * (k : ℝ) * Real.logb k n := by
    have h1 : (q : ℝ) ≤ 2 * ((k : ℝ) * (L : ℝ)) := by
      have : (q : ℝ) < (2 * (k * L) : ℕ) := by exact_mod_cast hq_lt
      push_cast at this
      linarith
    have h2 : (k : ℝ) * (L : ℝ) ≤ (k : ℝ) * (2 * Real.logb k n) :=
      mul_le_mul_of_nonneg_left hL_le (by positivity)
    linarith
  let d : ℕ := (q - 1) / (k - 1) + 1
  have hq_ge_k : k ≤ q := le_trans (by nlinarith) hq_ge
  have hd_ge2 : 2 ≤ d := by
    have : 1 ≤ (q - 1) / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hd_geL : L ≤ d := by
    have hmul : L * (k - 1) ≤ q - 1 := by
      have hsplit : L * (k - 1) + L = k * L := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_rhs => rw [hk1]
        ring
      omega
    have hdiv : L ≤ (q - 1) / (k - 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    omega
  have hd_le_q : d ≤ q := by
    have hdiv : (q - 1) / (k - 1) ≤ q - 1 := Nat.div_le_self _ _
    omega
  have hkd_lt : (k - 1) * (d - 1) < q := by
    have hd1 : d - 1 = (q - 1) / (k - 1) := by omega
    rw [hd1]
    have hle := Nat.mul_div_le (q - 1) (k - 1)
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 r
  let : Fintype F := Fintype.ofFinite F
  let : DecidableEq F := Classical.decEq F
  have hcardF : Fintype.card F = q := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card (p := 2) (n := r) (by omega)
  let eF : F × F ≃ Fin (q * q) :=
    (Fintype.equivFin (F × F)).trans (finCongr (by rw [Fintype.card_prod, hcardF]))
  let polyOf (c : Fin d → F) : Polynomial F :=
    ∑ i : Fin d, Polynomial.monomial i.val (c i)
  have hcoeff : ∀ (c : Fin d → F) (i : Fin d), (polyOf c).coeff i.val = c i := by
    intro c i
    change (Polynomial.lcoeff F i.val) (∑ j : Fin d, Polynomial.monomial j.val (c j)) = c i
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdeg_le : ∀ c : Fin d → F, (polyOf c).natDegree ≤ d - 1 := by
    intro c
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  let graphOf (c : Fin d → F) : Finset (Fin (q * q)) :=
    Finset.univ.image fun x : F => eF (x, (polyOf c).eval x)
  have hgraph_card : ∀ c : Fin d → F, (graphOf c).card = q := by
    intro c
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, hcardF]
    · intro x y hxy
      exact congrArg Prod.fst (eF.injective hxy)
  have hinter_le : ∀ c₁ c₂ : Fin d → F, c₁ ≠ c₂ → (graphOf c₁ ∩ graphOf c₂).card ≤ d - 1 := by
    intro c₁ c₂ hne
    let p : Polynomial F := polyOf c₁ - polyOf c₂
    have hp0 : p ≠ 0 := by
      intro h0
      apply hne
      funext i
      have hci : p.coeff i.val = 0 := by rw [h0]; simp
      simp only [p, Polynomial.coeff_sub, hcoeff] at hci
      exact sub_eq_zero.mp hci
    have hpdeg : p.natDegree ≤ d - 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg_le c₁) (hdeg_le c₂))
    let Z : Finset F := (graphOf c₁ ∩ graphOf c₂).image fun u => (eF.symm u).1
    have hZ_card : Z.card = (graphOf c₁ ∩ graphOf c₂).card := by
      refine Finset.card_image_of_injOn fun u hu v hv huv => ?_
      have hu1 := (Finset.mem_inter.mp hu).1
      have hv1 := (Finset.mem_inter.mp hv).1
      simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hv1
      obtain ⟨x, rfl⟩ := hu1
      obtain ⟨y, rfl⟩ := hv1
      simp only [Equiv.symm_apply_apply] at huv
      subst huv
      rfl
    have hZ_sub : Z ⊆ p.roots.toFinset := by
      intro x hx
      simp only [Z, Finset.mem_image, Finset.mem_inter] at hx
      obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hx
      simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at hu1 hu2
      obtain ⟨x₁, rfl⟩ := hu1
      obtain ⟨x₂, hx₂⟩ := hu2
      have hpair := eF.injective hx₂
      have hx12 : x₂ = x₁ := congrArg Prod.fst hpair
      have heval : (polyOf c₂).eval x₁ = (polyOf c₁).eval x₁ := by
        simpa [hx12] using congrArg Prod.snd hpair
      rw [Equiv.symm_apply_apply, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
        Polynomial.IsRoot, Polynomial.eval_sub, heval, sub_self]
    calc
      (graphOf c₁ ∩ graphOf c₂).card = Z.card := hZ_card.symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hZ_sub
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ d - 1 := hpdeg
  have hgraph_inj : Function.Injective graphOf := by
    intro c₁ c₂ heq
    by_contra hne
    have hle := hinter_le c₁ c₂ hne
    rw [heq, Finset.inter_self, hgraph_card] at hle
    omega
  let ℋ : Finset (Finset (Fin (q * q))) := Finset.univ.image graphOf
  have hℋ_card : ℋ.card = q ^ d := by
    rw [Finset.card_image_of_injective _ hgraph_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, hcardF]
  have hℋ_uniform : ∀ H ∈ ℋ, H.card = q := by
    intro H hH
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hH
    exact hgraph_card c
  have hℋ_cf : IsCoverFree (k - 1) ℋ := by
    intro H hH 𝒢 h𝒢 hcard hcov
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hH
    have hsub : graphOf c ⊆ 𝒢.biUnion fun G => graphOf c ∩ G := by
      intro u hu
      have hu' := hcov hu
      simp only [Finset.mem_biUnion, id_eq] at hu' ⊢
      obtain ⟨G, hG, huG⟩ := hu'
      exact ⟨G, hG, Finset.mem_inter.mpr ⟨hu, huG⟩⟩
    have hsum : (graphOf c).card ≤ ∑ G ∈ 𝒢, (graphOf c ∩ G).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hterm : ∀ G ∈ 𝒢, (graphOf c ∩ G).card ≤ d - 1 := by
      intro G hG
      have hG' := h𝒢 hG
      rw [Finset.mem_erase] at hG'
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hG'.2
      exact hinter_le c c' (fun h => hG'.1 (congrArg graphOf h.symm))
    have hbound : ∑ G ∈ 𝒢, (graphOf c ∩ G).card ≤ 𝒢.card * (d - 1) := by
      calc
        ∑ G ∈ 𝒢, (graphOf c ∩ G).card ≤ ∑ _G ∈ 𝒢, (d - 1) := Finset.sum_le_sum hterm
        _ = 𝒢.card * (d - 1) := by simp
    have hbound2 : 𝒢.card * (d - 1) ≤ (k - 1) * (d - 1) := Nat.mul_le_mul_right _ hcard
    rw [hgraph_card] at hsum
    omega
  have hn_le_ℋ : n ≤ ℋ.card := by
    rw [hℋ_card]
    calc
      n ≤ k ^ L := hn_le_kL
      _ ≤ q ^ L := Nat.pow_le_pow_left hq_ge_k L
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd_geL
  have hsqrt_le : Real.sqrt ((n : ℝ) * (k : ℝ) * Real.logb k n) ≤ (ℋ.card : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have hq2_le : q * q ≤ ℋ.card := by
      rw [hℋ_card, ← sq]
      exact Nat.pow_le_pow_right (by omega) hd_ge2
    have h1 : (n : ℝ) ≤ (ℋ.card : ℝ) := by exact_mod_cast hn_le_ℋ
    have h2 : (q : ℝ) * (q : ℝ) ≤ (ℋ.card : ℝ) := by exact_mod_cast hq2_le
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have h3 : (k : ℝ) * Real.logb k n ≤ (ℋ.card : ℝ) := by nlinarith
    have hprod : (n : ℝ) * ((k : ℝ) * Real.logb k n) ≤ (ℋ.card : ℝ) * (ℋ.card : ℝ) :=
      mul_le_mul h1 h3 (by positivity) (by positivity)
    linarith [sq (ℋ.card : ℝ)]
  exact ⟨q, ℋ, hq_ge_R, hq_le_R, hℋ_uniform, hℋ_cf, hn_le_ℋ, hsqrt_le⟩

end CslibFrontier.Foundations.Combinatorics
