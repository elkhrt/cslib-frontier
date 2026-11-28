module

public import CslibFrontier.Probability.Product
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bonferroni, Product-Distribution FKG, and Tightened Janson Inequalities

Provides reusable finite-probability correlation and tail inequalities over Boolean product spaces:

- Odd-order Bonferroni inclusion-exclusion bounds (`bonferroniSum`, `bonferroni_ineq`) for any
  finite probability distribution.
- Product-distribution FKG / Harris correlation inequalities on `ι → Bool` (`pi_fkg_monotone`,
  `pi_fkg_antitone`, `pi_fkg_monotone_antitone`) derived from the four-functions theorem.
- Uncorrelatedness of disjoint-support observables under product distributions
  (`pi_expect_mul_of_disjoint_dependsOn`).
- Tightened product and polynomial-series forms of Janson's inequality (`jansonLocal`,
  `jansonDelta`, `janson_prod_ineq`, `janson_series_ineq`) for arbitrary monotone Boolean events
  over product distributions.
-/

public section

namespace CslibFrontier.Probability

open Finset
open Cslib.Probability.PMF
open scoped BigOperators

/-- The `k`-th inclusion-exclusion sum `S_k(Z_1, ..., Z_n) = ∑_{|S|=k} P[⋀_{i ∈ S} Z_i]` under a
finite distribution `D`. -/
@[expose] noncomputable def bonferroniSum {Ω : Type*} [Fintype Ω] {n : ℕ}
    (D : PMF Ω) (Z : Fin n → Ω → Bool) (k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ∑ x : Ω, (D x).toReal * if ∀ i ∈ S, Z i x = true then (1 : ℝ) else 0

private theorem sum_alt_choose (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) =
      (-1 : ℝ) ^ r * (Nat.choose (m - 1) r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : (Nat.choose m (r + 1) : ℝ) =
        (Nat.choose (m - 1) r : ℝ) + (Nat.choose (m - 1) (r + 1) : ℝ) := by
      have h := Nat.choose_succ_succ (m - 1) r
      have hm' : (m - 1).succ = m := by omega
      rw [hm'] at h
      exact_mod_cast h
    rw [hpascal, pow_succ]
    ring

private theorem pointwise_bonferroni {n : ℕ} (b : Fin n → Bool) {K : ℕ} (hK : Odd K) :
    let orVal : ℝ := if ∃ i : Fin n, b i = true then 1 else 0
    let s : ℕ → ℝ := fun k =>
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if ∀ i ∈ S, b i = true then (1 : ℝ) else 0
    0 ≤ orVal - ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) * s k ∧
      orVal - ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) * s k ≤ s K := by
  intro orVal s
  obtain ⟨r, rfl⟩ := hK
  set T : Finset (Fin n) := Finset.univ.filter fun i => b i = true
  have hs_eq : ∀ k : ℕ, s k = (Nat.choose #T k : ℝ) := by
    intro k
    simp only [s, Finset.sum_boole]
    have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun S => ∀ i ∈ S, b i = true) = T.powersetCard k := by
      ext S
      simp only [T, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_univ, true_and]
      tauto
    rw [hfilt, Finset.card_powersetCard]
  have hsum_eq : ∀ m : ℕ,
      1 - ∑ k ∈ Finset.Ico 1 (2 * r + 1), (-1 : ℝ) ^ (k - 1) * (Nat.choose m k : ℝ) =
        ∑ k ∈ Finset.range (2 * r + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) := by
    intro m
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < 2 * r + 1)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, sub_eq_add_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
      ring
    rw [hpow]; ring
  rcases Nat.eq_zero_or_pos #T with hT0 | hTpos
  · have hor0 : orVal = 0 := by
      simp only [orVal, ite_eq_right_iff]
      rintro ⟨i, hi⟩
      have : i ∈ T := by simp [T, hi]
      exact absurd (Finset.card_pos.mpr ⟨i, this⟩) (by omega)
    have hzero : ∑ k ∈ Finset.Ico 1 (2 * r + 1), (-1 : ℝ) ^ (k - 1) * s k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        rw [hs_eq, hT0, Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hk).1]; simp
    rw [hor0, hzero, sub_zero, hs_eq, hT0, Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * r + 1)]
    simp
  · have hor1 : orVal = 1 := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hTpos
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ite_eq_left ⟨i, hi⟩
    rw [hor1]
    simp_rw [hs_eq]
    rw [hsum_eq #T, sum_alt_choose #T hTpos (2 * r)]
    have heven : (-1 : ℝ) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
    rw [heven, one_mul]
    constructor
    · positivity
    · have hle : Nat.choose (#T - 1) (2 * r) ≤ Nat.choose #T (2 * r + 1) := by
        have hpascal := Nat.choose_succ_succ (#T - 1) (2 * r)
        have hT' : (#T - 1).succ = #T := by omega
        have hr' : (2 * r).succ = 2 * r + 1 := rfl
        rw [hT', hr'] at hpascal
        omega
      exact_mod_cast hle

/-- Odd-order Bonferroni inequality for Boolean events under any finite probability distribution. -/
theorem bonferroni_ineq {Ω : Type*} [Fintype Ω] {n : ℕ}
    (D : PMF Ω) (Z : Fin n → Ω → Bool) {K : ℕ} (hK : Odd K) :
    let probOr : ℝ := ∑ x : Ω, (D x).toReal * if ∃ i : Fin n, Z i x = true then 1 else 0
    0 ≤ probOr - ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) * bonferroniSum D Z k ∧
      probOr - ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) * bonferroniSum D Z k ≤
        bonferroniSum D Z K := by
  intro probOr
  have hsum_swap : ∀ k : ℕ,
      bonferroniSum D Z k =
        ∑ x : Ω, (D x).toReal *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            if ∀ i ∈ S, Z i x = true then (1 : ℝ) else 0 := by
    intro k
    simp only [bonferroniSum, Finset.mul_sum]
    exact Finset.sum_comm
  have hdiff_eq :
      probOr - ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) * bonferroniSum D Z k =
        ∑ x : Ω, (D x).toReal *
          ((if ∃ i : Fin n, Z i x = true then (1 : ℝ) else 0) -
            ∑ k ∈ Finset.Ico 1 K, (-1 : ℝ) ^ (k - 1) *
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                if ∀ i ∈ S, Z i x = true then (1 : ℝ) else 0) := by
    simp only [probOr, hsum_swap, Finset.mul_sum, mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
      Finset.sum_congr rfl fun S _ => by ring
  rw [hdiff_eq, hsum_swap K]
  constructor
  · exact Finset.sum_nonneg fun x _ =>
      mul_nonneg ENNReal.toReal_nonneg (pointwise_bonferroni (fun i => Z i x) hK).1
  · exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (pointwise_bonferroni (fun i => Z i x) hK).2 ENNReal.toReal_nonneg

private def piBoolOrderIsoFinset (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → Bool) ≃o Finset ι where
  toFun x := Finset.univ.filter fun i => x i = true
  invFun S i := decide (i ∈ S)
  left_inv x := by funext i; simp
  right_inv S := by ext i; simp
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i
      cases hx : x i with
      | false => simp
      | true => simp [h hx]
    · intro h i hx
      exact Bool.eq_true_of_true_le (hx ▸ h i)

/-- Product-distribution FKG inequality for nonnegative monotone functions on `ι → Bool`. -/
theorem pi_fkg_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) {f g : (ι → Bool) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf : Monotone f) (hg : Monotone g) :
    (∑ x, (pi p x).toReal * f x) * (∑ x, (pi p x).toReal * g x) ≤
      ∑ x, (pi p x).toReal * (f x * g x) := by
  let e := piBoolOrderIsoFinset ι
  let μ : Finset ι → ℝ := fun S => (pi p (e.symm S)).toReal
  let f' : Finset ι → ℝ := fun S => f (e.symm S)
  let g' : Finset ι → ℝ := fun S => g (e.symm S)
  have hlogsuper : ∀ S T : Finset ι, μ S * μ T ≤ μ (S ⊓ T) * μ (S ⊔ T) := by
    intro S T
    simp only [μ, pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    have hinf : e.symm (S ⊓ T) i = (e.symm S i && e.symm T i) := by
      simp [e, piBoolOrderIsoFinset]
    have hsup : e.symm (S ⊔ T) i = (e.symm S i || e.symm T i) := by
      simp [e, piBoolOrderIsoFinset]
    rw [hinf, hsup]
    cases e.symm S i <;> cases e.symm T i <;> simp [mul_comm]
  have hfkg := fkg (hμ₀ := fun _ => ENNReal.toReal_nonneg) (hf₀ := fun _ => hf0 _)
    (hg₀ := fun _ => hg0 _) (hf := fun _ _ h => hf (e.symm.monotone h))
    (hg := fun _ _ h => hg (e.symm.monotone h)) (hμ := hlogsuper)
  have hsum_μ : ∑ S : Finset ι, μ S = 1 :=
    (Fintype.sum_equiv e.symm.toEquiv μ (fun x => (pi p x).toReal) (fun _ => rfl)).trans
      (Cslib.Probability.PMF.sum_toReal (pi p))
  rw [hsum_μ, one_mul] at hfkg
  have hrew : ∀ h : (ι → Bool) → ℝ,
      ∑ S : Finset ι, μ S * h (e.symm S) = ∑ x : ι → Bool, (pi p x).toReal * h x := fun h =>
    Fintype.sum_equiv e.symm.toEquiv _ _ fun _ => rfl
  simpa only [f', g', hrew f, hrew g, hrew (fun x => f x * g x)] using hfkg

/-- Product-distribution FKG inequality for nonnegative antitone functions on `ι → Bool`. -/
theorem pi_fkg_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) {f g : (ι → Bool) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf : Antitone f) (hg : Antitone g) :
    (∑ x, (pi p x).toReal * f x) * (∑ x, (pi p x).toReal * g x) ≤
      ∑ x, (pi p x).toReal * (f x * g x) := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun x i => !x i, fun x i => !x i, fun x => by funext i; simp, fun x => by funext i; simp⟩
  let q : ι → PMF Bool := fun i => (p i).map Bool.not
  have hq : ∀ x : ι → Bool, pi q x = pi p (flip x) := by
    intro x
    simp only [pi_apply, q, flip, Equiv.coe_fn_mk]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    cases x i <;> simp
  have hf_mono : Monotone (fun x => f (flip x)) := fun x y hxy =>
    hf fun i => by have hi := hxy i; cases hx : x i <;> cases hy : y i <;> simp_all [flip]
  have hg_mono : Monotone (fun x => g (flip x)) := fun x y hxy =>
    hg fun i => by have hi := hxy i; cases hx : x i <;> cases hy : y i <;> simp_all [flip]
  have h := pi_fkg_monotone q (fun _ => hf0 _) (fun _ => hg0 _) hf_mono hg_mono
  have hrew : ∀ φ : (ι → Bool) → ℝ,
      ∑ x, (pi q x).toReal * φ (flip x) = ∑ x, (pi p x).toReal * φ x := by
    intro φ; simp_rw [hq]; exact Fintype.sum_equiv flip _ _ fun _ => rfl
  simpa only [hrew f, hrew g, hrew (fun x => f x * g x)] using h

/-- Product-distribution negative correlation between a monotone function bounded above by `1` and
a nonnegative antitone function on `ι → Bool`. -/
theorem pi_fkg_monotone_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) {f g : (ι → Bool) → ℝ}
    (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hf : Monotone f) (hg : Antitone g) :
    ∑ x, (pi p x).toReal * (f x * g x) ≤
      (∑ x, (pi p x).toReal * f x) * (∑ x, (pi p x).toReal * g x) := by
  have h := pi_fkg_antitone p (f := fun x => 1 - f x) (g := g)
    (fun x => sub_nonneg.mpr (hf1 x)) hg0 (fun _ _ hxy => sub_le_sub_left (hf hxy) 1) hg
  have hsum1 : ∑ x, (pi p x).toReal * (1 - f x) = 1 - ∑ x, (pi p x).toReal * f x := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal (pi p)]
  have hsum2 : ∑ x, (pi p x).toReal * ((1 - f x) * g x) =
      (∑ x, (pi p x).toReal * g x) - ∑ x, (pi p x).toReal * (f x * g x) := by
    simp_rw [sub_mul, one_mul, mul_sub]
    rw [Finset.sum_sub_distrib]
  rw [hsum1, hsum2] at h
  linarith

/-- Under a product distribution `pi p`, functions depending on disjoint coordinate sets are
uncorrelated. -/
theorem pi_expect_mul_of_disjoint_dependsOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → PMF Bool) {S T : Finset ι} (hST : Disjoint S T)
    {f g : (ι → Bool) → ℝ}
    (hf : DependsOn f (S : Set ι)) (hg : DependsOn g (T : Set ι)) :
    ∑ x, (pi p x).toReal * (f x * g x) =
      (∑ x, (pi p x).toReal * f x) * (∑ x, (pi p x).toReal * g x) := by
  let e : (ι → Bool) ≃ (({i // i ∈ S} → Bool) × ({i // i ∉ S} → Bool)) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)
  let p₁ : ({i // i ∈ S} → Bool) → ℝ := fun x₁ => ∏ i : {i // i ∈ S}, (p i.1 (x₁ i)).toReal
  let p₂ : ({i // i ∉ S} → Bool) → ℝ := fun x₂ => ∏ i : {i // i ∉ S}, (p i.1 (x₂ i)).toReal
  have hp_split : ∀ z : ({i // i ∈ S} → Bool) × ({i // i ∉ S} → Bool),
      (pi p (e.symm z)).toReal = p₁ z.1 * p₂ z.2 := by
    intro ⟨z₁, z₂⟩
    simp only [pi_apply, ENNReal.toReal_prod, p₁, p₂]
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S)
      (fun i => (p i (e.symm (z₁, z₂) i)).toReal)]
    congr 1
    · refine Finset.prod_congr (by ext; simp) fun i _ => ?_
      have hi : e.symm (z₁, z₂) i.1 = z₁ i := by simp [e, i.2]
      rw [hi]
    · refine Finset.prod_congr (by ext; simp) fun i _ => ?_
      have hi : e.symm (z₁, z₂) i.1 = z₂ i := by simp [e, i.2]
      rw [hi]
  let f₀ : ({i // i ∈ S} → Bool) → ℝ := fun z₁ => f (e.symm (z₁, fun _ => false))
  let g₀ : ({i // i ∉ S} → Bool) → ℝ := fun z₂ => g (e.symm (fun _ => false, z₂))
  have hf_eq : ∀ z : ({i // i ∈ S} → Bool) × ({i // i ∉ S} → Bool),
      f (e.symm z) = f₀ z.1 := by
    intro ⟨z₁, z₂⟩
    apply hf
    intro i hi
    have hmem : i ∈ S := hi
    change e.symm (z₁, z₂) i = e.symm (z₁, fun _ => false) i
    simp [e, hmem]
  have hg_eq : ∀ z : ({i // i ∈ S} → Bool) × ({i // i ∉ S} → Bool),
      g (e.symm z) = g₀ z.2 := by
    intro ⟨z₁, z₂⟩
    apply hg
    intro i hi
    have hnotmem : i ∉ S := Finset.disjoint_right.mp hST hi
    change e.symm (z₁, z₂) i = e.symm (fun _ => false, z₂) i
    simp [e, hnotmem]
  have hp₁_sum : ∑ z₁, p₁ z₁ = 1 := by
    simp only [p₁]
    rw [← Fintype.prod_sum fun (i : {i // i ∈ S}) (b : Bool) => (p i.1 b).toReal]
    exact Finset.prod_eq_one fun i _ => Cslib.Probability.PMF.sum_toReal (p i.1)
  have hp₂_sum : ∑ z₂, p₂ z₂ = 1 := by
    simp only [p₂]
    rw [← Fintype.prod_sum fun (i : {i // i ∉ S}) (b : Bool) => (p i.1 b).toReal]
    exact Finset.prod_eq_one fun i _ => Cslib.Probability.PMF.sum_toReal (p i.1)
  have h1 : ∑ x, (pi p x).toReal * (f x * g x) =
      (∑ z₁, p₁ z₁ * f₀ z₁) * (∑ z₂, p₂ z₂ * g₀ z₂) := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [hp_split, hf_eq, hg_eq]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ x, (pi p x).toReal * f x = ∑ z₁, p₁ z₁ * f₀ z₁ := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp_rw [hp_split, hf_eq]
    have : ∀ z₁, ∑ z₂, p₁ z₁ * p₂ z₂ * f₀ z₁ = (p₁ z₁ * f₀ z₁) * ∑ z₂, p₂ z₂ := fun z₁ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [this, hp₂_sum, mul_one]
  have h3 : ∑ x, (pi p x).toReal * g x = ∑ z₂, p₂ z₂ * g₀ z₂ := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hp_split, hg_eq]
    have : ∀ z₂, ∑ z₁, p₁ z₁ * p₂ z₂ * g₀ z₂ = (p₂ z₂ * g₀ z₂) * ∑ z₁, p₁ z₁ := fun z₂ => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [this, hp₁_sum, mul_one]
  rw [h1, h2, h3]

/-- Local pairwise dependency sum `L(C, i) = ∑_{j < i, supp j ∩ supp i ≠ ∅} P[C_j ∧ C_i]`. -/
@[expose] noncomputable def jansonLocal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p : ι → PMF Bool) (C : Fin m → (ι → Bool) → Bool) (supp : Fin m → Finset ι)
    (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j < i ∧ ¬Disjoint (supp j) (supp i)),
    ∑ x : ι → Bool, (pi p x).toReal * if C j x = true ∧ C i x = true then (1 : ℝ) else 0

/-- Total Janson dependency parameter `Δ(C) = ∑ i, L(C, i)`. -/
@[expose] noncomputable def jansonDelta {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p : ι → PMF Bool) (C : Fin m → (ι → Bool) → Bool) (supp : Fin m → Finset ι) : ℝ :=
  ∑ i : Fin m, jansonLocal p C supp i

/-- `jansonLocal` is nonnegative. -/
theorem jansonLocal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p : ι → PMF Bool) (C : Fin m → (ι → Bool) → Bool) (supp : Fin m → Finset ι)
    (i : Fin m) : 0 ≤ jansonLocal p C supp i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

/-- `jansonDelta` is nonnegative. -/
theorem jansonDelta_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p : ι → PMF Bool) (C : Fin m → (ι → Bool) → Bool) (supp : Fin m → Finset ι) :
    0 ≤ jansonDelta p C supp :=
  Finset.sum_nonneg fun i _ => jansonLocal_nonneg p C supp i

private theorem prod_one_add_two_mul_le_series {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∏ i : Fin m, (1 + 2 * a i) ≤
      1 + ∑ ℓ ∈ Finset.Icc 1 m, (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * (∑ i, a i) ^ ℓ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set S : ℝ := ∑ i : Fin m, a i
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => ha i
  have hamgm : ∏ i : Fin m, (1 + 2 * a i) ≤ (1 + 2 * S / m) ^ m := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin m => (1 : ℝ) / m) (fun i => 1 + 2 * a i)
      (fun _ _ => by positivity) (by simp [hm_pos.ne']) (fun i _ => by linarith [ha i])
    have hmean : ∑ i : Fin m, (1 : ℝ) / m * (1 + 2 * a i) = 1 + 2 * S / m := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, S]
      field_simp [hm_pos.ne']
    rw [hmean] at h
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun i _ =>
      Real.rpow_nonneg (by linarith [ha i]) _) h m
    have hlhs : (∏ i : Fin m, (1 + 2 * a i) ^ ((1 : ℝ) / m)) ^ m =
        ∏ i : Fin m, (1 + 2 * a i) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [ha i]),
        one_div_mul_cancel hm_pos.ne', Real.rpow_one]
    rwa [hlhs] at hpow
  have hbinom : (1 + 2 * S / m) ^ m ≤
      1 + ∑ ℓ ∈ Finset.Icc 1 m, (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * S ^ ℓ := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hIco]
    refine add_le_add_right (Finset.sum_le_sum fun ℓ _ => ?_) 1
    have hchoose : (Nat.choose m ℓ : ℝ) * (Nat.factorial ℓ : ℝ) ≤ (m : ℝ) ^ ℓ := by
      have hnat : Nat.factorial ℓ * Nat.choose m ℓ = Nat.descFactorial m ℓ :=
        (Nat.descFactorial_eq_factorial_mul_choose m ℓ).symm
      rw [mul_comm]
      exact_mod_cast hnat.symm ▸ Nat.descFactorial_le_pow m ℓ
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hfac_pos : (0 : ℝ) < Nat.factorial ℓ := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
    have hquot : (Nat.choose m ℓ : ℝ) / (m : ℝ) ^ ℓ ≤ 1 / (Nat.factorial ℓ : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hm_pos ℓ) hfac_pos, one_mul]
      exact hchoose
    calc (2 * S / m) ^ ℓ * (Nat.choose m ℓ : ℝ)
        = ((Nat.choose m ℓ : ℝ) / (m : ℝ) ^ ℓ) * ((2 : ℝ) ^ ℓ * S ^ ℓ) := by
          rw [div_pow, mul_pow]; ring
      _ ≤ (1 / (Nat.factorial ℓ : ℝ)) * ((2 : ℝ) ^ ℓ * S ^ ℓ) := by gcongr
      _ = (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * S ^ ℓ := by ring
  exact hamgm.trans hbinom

/-- Product form of Janson's inequality for monotone Boolean events with `P[C_i = false] ≥ 1 / 2`
over a product distribution `pi p`. -/
theorem janson_prod_ineq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p : ι → PMF Bool) (C : Fin m → (ι → Bool) → Bool) (supp : Fin m → Finset ι)
    (hmono : ∀ i, Monotone (C i))
    (hdep : ∀ i, DependsOn (C i) (supp i : Set ι))
    (hhalf : ∀ i, (1 / 2 : ℝ) ≤ ∑ x, (pi p x).toReal * if C i x = false then 1 else 0) :
    (∏ i : Fin m, ∑ x, (pi p x).toReal * if C i x = false then (1 : ℝ) else 0) ≤
      (∑ x, (pi p x).toReal * if ∀ i : Fin m, C i x = false then (1 : ℝ) else 0) ∧
    (∑ x, (pi p x).toReal * if ∀ i : Fin m, C i x = false then (1 : ℝ) else 0) ≤
      ∏ i : Fin m, ((∑ x, (pi p x).toReal * if C i x = false then (1 : ℝ) else 0) *
        (1 + 2 * jansonLocal p C supp i)) := by
  have hanti_all : ∀ A : Finset (Fin m),
      Antitone (fun x : ι → Bool => if ∀ j ∈ A, C j x = false then (1 : ℝ) else 0) := by
    intro A x y hxy
    dsimp only
    by_cases hy : ∀ j ∈ A, C j y = false
    · have hx : ∀ j ∈ A, C j x = false := fun j hj =>
        Bool.eq_false_iff.mpr fun hxt => by
          have := hmono j hxy; rw [hxt, hy j hj] at this; exact absurd this (by decide)
      rw [ite_eq_left hy, ite_eq_left hx]
    · rw [ite_eq_right hy]; split_ifs <;> norm_num
  have hlower : ∀ k : ℕ, (hk : k ≤ m) →
      (∏ j : Fin k, ∑ x, (pi p x).toReal * if C ⟨j.1, by omega⟩ x = false then (1 : ℝ) else 0) ≤
        ∑ x, (pi p x).toReal * if ∀ j : Fin k, C ⟨j.1, by omega⟩ x = false then (1 : ℝ) else 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.prod_empty, IsEmpty.forall_iff, ↓reduceIte, mul_one]
      exact (Cslib.Probability.PMF.sum_toReal (pi p)).ge
    | succ k ih =>
      intro hk
      rw [Fin.prod_univ_castSucc]
      have hfk : Antitone (fun x : ι → Bool =>
          if ∀ j : Fin k, C ⟨j.1, by omega⟩ x = false then (1 : ℝ) else 0) := by
        intro x y hxy
        dsimp only
        by_cases hy : ∀ j : Fin k, C ⟨j.1, by omega⟩ y = false
        · have hx : ∀ j : Fin k, C ⟨j.1, by omega⟩ x = false := fun j =>
            Bool.eq_false_iff.mpr fun hxt => by
              have := hmono ⟨j.1, by omega⟩ hxy
              rw [hxt, hy j] at this; exact absurd this (by decide)
          rw [ite_eq_left hy, ite_eq_left hx]
        · rw [ite_eq_right hy]; split_ifs <;> norm_num
      have hlast : Antitone (fun x : ι → Bool =>
          if C ⟨k, by omega⟩ x = false then (1 : ℝ) else 0) := by
        intro x y hxy
        dsimp only
        by_cases hy : C ⟨k, by omega⟩ y = false
        · have hx : C ⟨k, by omega⟩ x = false :=
            Bool.eq_false_iff.mpr fun hxt => by
              have := hmono ⟨k, by omega⟩ hxy; rw [hxt, hy] at this; exact absurd this (by decide)
          rw [ite_eq_left hy, ite_eq_left hx]
        · rw [ite_eq_right hy]; split_ifs <;> norm_num
      have hfkg := pi_fkg_antitone p
        (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) hfk hlast
      have hmul_eq : ∀ x : ι → Bool,
          (if ∀ j : Fin k, C ⟨j.1, by omega⟩ x = false then (1 : ℝ) else 0) *
            (if C ⟨k, by omega⟩ x = false then (1 : ℝ) else 0) =
          if ∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false then (1 : ℝ) else 0 := by
        intro x
        by_cases h1 : ∀ j : Fin k, C ⟨j.1, by omega⟩ x = false
        · by_cases h2 : C ⟨k, by omega⟩ x = false
          · have hall : ∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false :=
              Fin.lastCases h2 (fun j => h1 j)
            simp [h1, h2, hall]
          · have hnot : ¬∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false :=
              fun hall => h2 (hall (Fin.last k))
            simp [h1, h2, hnot]
        · have hnot : ¬∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false :=
            fun hall => h1 (fun j => hall j.castSucc)
          simp [h1, hnot]
      simp_rw [hmul_eq] at hfkg
      have hlast_nn : 0 ≤ ∑ x, (pi p x).toReal *
          if C ⟨k, by omega⟩ x = false then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) hlast_nn).trans hfkg
  have hupper : ∀ k : ℕ, (hk : k ≤ m) →
      (∑ x, (pi p x).toReal * if ∀ j : Fin k, C ⟨j.1, by omega⟩ x = false then (1 : ℝ) else 0) ≤
        ∏ j : Fin k,
          ((∑ x, (pi p x).toReal * if C ⟨j.1, by omega⟩ x = false then (1 : ℝ) else 0) *
            (1 + 2 * jansonLocal p C supp ⟨j.1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.prod_empty, IsEmpty.forall_iff, ↓reduceIte, mul_one]
      exact (Cslib.Probability.PMF.sum_toReal (pi p)).le
    | succ k ih =>
      intro hk
      rw [Fin.prod_univ_castSucc]
      set i : Fin m := ⟨k, hk⟩
      set E_prev : (ι → Bool) → Prop := fun x => ∀ j : Fin k, C ⟨j.1, by omega⟩ x = false
      set N : Finset (Fin m) :=
        Finset.univ.filter fun j : Fin m => j < i ∧ ¬Disjoint (supp j) (supp i)
      set R : Finset (Fin m) :=
        Finset.univ.filter fun j : Fin m => j < i ∧ Disjoint (supp j) (supp i)
      set E_N : (ι → Bool) → Prop := fun x => ∀ j ∈ N, C j x = false
      set E_R : (ι → Bool) → Prop := fun x => ∀ j ∈ R, C j x = false
      have hsplit_prev : ∀ x, E_prev x ↔ E_N x ∧ E_R x := by
        intro x
        constructor
        · intro h
          refine ⟨fun j hj => h ⟨j.1, (Finset.mem_filter.mp hj).2.1⟩,
            fun j hj => h ⟨j.1, (Finset.mem_filter.mp hj).2.1⟩⟩
        · rintro ⟨hN, hR⟩ ⟨j, hj⟩
          by_cases hd : Disjoint (supp ⟨j, by omega⟩) (supp i)
          · exact hR ⟨j, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hd⟩)
          · exact hN ⟨j, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hd⟩)
      set P_prev : ℝ := ∑ x, (pi p x).toReal * if E_prev x then 1 else 0
      set P_all : ℝ := ∑ x, (pi p x).toReal *
        if ∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false then 1 else 0
      set P_R : ℝ := ∑ x, (pi p x).toReal * if E_R x then 1 else 0
      set p_i : ℝ := ∑ x, (pi p x).toReal * if C i x = false then 1 else 0
      have hP_prev_nn : 0 ≤ P_prev :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hP_all_nn : 0 ≤ P_all :=
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      have hP_prev_le_R : P_prev ≤ P_R := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hx : E_prev x
        · rw [ite_eq_left hx, ite_eq_left ((hsplit_prev x).mp hx).2]
        · rw [ite_eq_right hx]; split_ifs <;> norm_num
      have hpi_ge : (1 / 2 : ℝ) ≤ p_i := hhalf i
      have hL_nn : 0 ≤ jansonLocal p C supp i := jansonLocal_nonneg p C supp i
      have hfac_nn : 0 ≤ p_i * (1 + 2 * jansonLocal p C supp i) := by positivity
      suffices hstep : P_all ≤ P_prev * (p_i * (1 + 2 * jansonLocal p C supp i)) by
        exact hstep.trans (mul_le_mul_of_nonneg_right (ih (by omega)) hfac_nn)
      rcases hP_prev_nn.eq_or_lt with hP0 | _
      · have hPall0 : P_all = 0 := by
          refine le_antisymm ?_ hP_all_nn
          rw [hP0]
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hx : ∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false
          · rw [ite_eq_left hx, ite_eq_left (show E_prev x from fun j : Fin k => hx j.castSucc)]
          · rw [ite_eq_right hx]; split_ifs <;> norm_num
        rw [hPall0, ← hP0, zero_mul]
      have hdiff : P_prev - P_all =
          ∑ x, (pi p x).toReal * if C i x = true ∧ E_N x ∧ E_R x then (1 : ℝ) else 0 := by
        simp only [P_prev, P_all, ← Finset.sum_sub_distrib, ← mul_sub]
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        have hiff : (∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false) ↔
            E_prev x ∧ C i x = false :=
          ⟨fun h => ⟨fun j => h j.castSucc, h (Fin.last k)⟩,
            fun ⟨h1, h2⟩ => Fin.lastCases h2 (fun j => h1 j)⟩
        simp only [hiff, hsplit_prev x]
        by_cases hN : E_N x <;> by_cases hR : E_R x <;> cases hC : C i x <;> simp [hN, hR]
      have hunion :
          (∑ x, (pi p x).toReal * if C i x = true ∧ E_R x then (1 : ℝ) else 0) -
            (∑ j ∈ N, ∑ x, (pi p x).toReal *
              if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0) ≤
          ∑ x, (pi p x).toReal * if C i x = true ∧ E_N x ∧ E_R x then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_sub]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        by_cases hCR : C i x = true ∧ E_R x
        · by_cases hN : E_N x
          · rw [ite_eq_left hCR, ite_eq_left ⟨hCR.1, hN, hCR.2⟩]
            have h0 : 0 ≤ ∑ j ∈ N, if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0 :=
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
            linarith
          · rw [ite_eq_left hCR, ite_eq_right (fun h => hN h.2.1)]
            simp only [E_N, not_forall] at hN
            obtain ⟨j₀, hj₀N, hj₀⟩ := hN
            have hj₀_true : C j₀ x = true := by cases h : C j₀ x <;> simp_all
            have hge1 : (1 : ℝ) ≤
                ∑ j ∈ N, if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0 := by
              calc (1 : ℝ) = if C j₀ x = true ∧ C i x = true ∧ E_R x then 1 else 0 := by
                    rw [ite_eq_left ⟨hj₀_true, hCR.1, hCR.2⟩]
                _ ≤ ∑ j ∈ N, if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0 :=
                    Finset.single_le_sum
                      (f := fun j => if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0)
                      (fun _ _ => by split_ifs <;> norm_num) hj₀N
            linarith
        · rw [ite_eq_right hCR, ite_eq_right (fun h => hCR ⟨h.1, h.2.2⟩)]
          have h0 : ∑ j ∈ N, (if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => ite_eq_right (fun h => hCR ⟨h.2.1, h.2.2⟩)
          linarith
      have hindep :
          (∑ x, (pi p x).toReal * if C i x = true ∧ E_R x then (1 : ℝ) else 0) =
            (1 - p_i) * P_R := by
        have hdisj : Disjoint (supp i) (R.biUnion supp) := by
          rw [Finset.disjoint_biUnion_right]
          intro j hj
          exact (Finset.mem_filter.mp hj).2.2.symm
        have hdep_Ci : DependsOn (fun x => if C i x = true then (1 : ℝ) else 0)
            (supp i : Set ι) :=
          fun x y hxy => by dsimp only; rw [hdep i hxy]
        have hdep_ER : DependsOn (fun x => if E_R x then (1 : ℝ) else 0)
            ((R.biUnion supp : Finset ι) : Set ι) := by
          intro x y hxy
          have hall : ∀ j ∈ R, C j x = C j y := fun j hj =>
            hdep j fun a ha => hxy a (by
              simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]; exact ⟨j, hj, ha⟩)
          have hiff : E_R x ↔ E_R y := forall₂_congr fun j hj => by rw [hall j hj]
          simp [hiff]
        have hmul := pi_expect_mul_of_disjoint_dependsOn p hdisj hdep_Ci hdep_ER
        have h1 : (∑ x, (pi p x).toReal *
            ((if C i x = true then (1 : ℝ) else 0) * if E_R x then 1 else 0)) =
            ∑ x, (pi p x).toReal * if C i x = true ∧ E_R x then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ => by
            congr 1; by_cases h1 : C i x = true <;> by_cases h2 : E_R x <;> simp [h1, h2]
        have h2 : ∑ x, (pi p x).toReal * (if C i x = true then (1 : ℝ) else 0) = 1 - p_i := by
          have hadd : (∑ x, (pi p x).toReal * if C i x = true then (1 : ℝ) else 0) + p_i = 1 := by
            simp only [p_i, ← Finset.sum_add_distrib, ← mul_add]
            have : ∀ x, (if C i x = true then (1 : ℝ) else 0) +
                (if C i x = false then 1 else 0) = 1 := fun x => by cases C i x <;> norm_num
            simp_rw [this, mul_one, Cslib.Probability.PMF.sum_toReal (pi p)]
          linarith
        rw [← h1, hmul, h2]
      have hfkg_N : ∀ j ∈ N,
          (∑ x, (pi p x).toReal * if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0) ≤
            (∑ x, (pi p x).toReal * if C j x = true ∧ C i x = true then (1 : ℝ) else 0) * P_R := by
        intro j _
        have hmono_ji : Monotone (fun x : ι → Bool =>
            if C j x = true ∧ C i x = true then (1 : ℝ) else 0) := by
          intro x y hxy
          by_cases hx : C j x = true ∧ C i x = true
          · have hyj := Bool.eq_true_of_true_le (hx.1 ▸ hmono j hxy)
            have hyi := Bool.eq_true_of_true_le (hx.2 ▸ hmono i hxy)
            simp [hx, hyj, hyi]
          · simp only [hx, ↓reduceIte]; split_ifs <;> norm_num
        have h := pi_fkg_monotone_antitone p
          (fun _ => by split_ifs <;> norm_num)
          (fun _ => by split_ifs <;> norm_num) hmono_ji (hanti_all R)
        refine le_trans ?_ h
        refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
        congr 1
        by_cases hj : C j x = true <;> by_cases hi : C i x = true <;> by_cases h2 : E_R x <;>
          simp only [E_R] at h2 ⊢ <;> simp [hj, hi, h2]
      have hsum_N :
          (∑ j ∈ N, ∑ x, (pi p x).toReal *
              if C j x = true ∧ C i x = true ∧ E_R x then (1 : ℝ) else 0) ≤
            jansonLocal p C supp i * P_R := by
        calc _ ≤ ∑ j ∈ N, (∑ x, (pi p x).toReal *
                if C j x = true ∧ C i x = true then (1 : ℝ) else 0) * P_R :=
              Finset.sum_le_sum hfkg_N
          _ = jansonLocal p C supp i * P_R := by rw [← Finset.sum_mul]; rfl
      have hcomb : (1 - p_i - jansonLocal p C supp i) * P_R ≤ P_prev - P_all := by
        linarith [hdiff, hunion, hindep, hsum_N]
      by_cases hsign : 0 ≤ 1 - p_i - jansonLocal p C supp i
      · have h1 : (1 - p_i - jansonLocal p C supp i) * P_prev ≤ P_prev - P_all :=
          (mul_le_mul_of_nonneg_left hP_prev_le_R hsign).trans hcomb
        have h2 : P_all ≤ P_prev * (p_i + jansonLocal p C supp i) := by linarith
        have h3 : p_i + jansonLocal p C supp i ≤ p_i * (1 + 2 * jansonLocal p C supp i) := by
          nlinarith
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hP_prev_nn)
      · have hgt : 1 < p_i + jansonLocal p C supp i := by linarith
        have hPall_le_prev : P_all ≤ P_prev := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hx : ∀ j : Fin (k + 1), C ⟨j.1, by omega⟩ x = false
          · rw [ite_eq_left hx, ite_eq_left (show E_prev x from fun j : Fin k => hx j.castSucc)]
          · rw [ite_eq_right hx]; split_ifs <;> norm_num
        have h3 : 1 ≤ p_i * (1 + 2 * jansonLocal p C supp i) := by nlinarith
        calc P_all ≤ P_prev := hPall_le_prev
          _ = P_prev * 1 := (mul_one _).symm
          _ ≤ P_prev * (p_i * (1 + 2 * jansonLocal p C supp i)) :=
              mul_le_mul_of_nonneg_left h3 hP_prev_nn
  exact ⟨hlower m le_rfl, hupper m le_rfl⟩

/-- Tightened polynomial-series Janson inequality for monotone Boolean events with
`P[C_i = false] ≥ 1 / 2` over any product distribution `pi p`:
`∏ i, P[C_i = 0] ≤ P[∀ i, C_i = 0] ≤ (∏ i, P[C_i = 0]) · (1 + ∑_{ℓ=1}^m (2^ℓ / ℓ!) Δ(C)^ℓ)`. -/
theorem janson_series_ineq {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p : ι → PMF Bool) (C : Fin m → (ι → Bool) → Bool) (supp : Fin m → Finset ι)
    (hmono : ∀ i, Monotone (C i))
    (hdep : ∀ i, DependsOn (C i) (supp i : Set ι))
    (hhalf : ∀ i, (1 / 2 : ℝ) ≤ ∑ x, (pi p x).toReal * if C i x = false then 1 else 0) :
    (∏ i : Fin m, ∑ x, (pi p x).toReal * if C i x = false then (1 : ℝ) else 0) ≤
      (∑ x, (pi p x).toReal * if ∀ i : Fin m, C i x = false then (1 : ℝ) else 0) ∧
    (∑ x, (pi p x).toReal * if ∀ i : Fin m, C i x = false then (1 : ℝ) else 0) ≤
      (∏ i : Fin m, ∑ x, (pi p x).toReal * if C i x = false then (1 : ℝ) else 0) *
        (1 + ∑ ℓ ∈ Finset.Icc 1 m,
          (2 : ℝ) ^ ℓ / (Nat.factorial ℓ : ℝ) * (jansonDelta p C supp) ^ ℓ) := by
  obtain ⟨hlo, hhi⟩ := janson_prod_ineq p C supp hmono hdep hhalf
  refine ⟨hlo, hhi.trans ?_⟩
  rw [Finset.prod_mul_distrib]
  have hprod_nn : 0 ≤ ∏ i : Fin m,
      ∑ x, (pi p x).toReal * if C i x = false then (1 : ℝ) else 0 :=
    Finset.prod_nonneg fun i _ => by linarith [hhalf i]
  exact mul_le_mul_of_nonneg_left
    (prod_one_add_two_mul_le_series (jansonLocal_nonneg p C supp)) hprod_nn

end CslibFrontier.Probability
