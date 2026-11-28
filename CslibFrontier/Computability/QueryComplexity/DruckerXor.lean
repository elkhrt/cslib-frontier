module

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Probability.PMF
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributional XOR Lemma for Decision Tree Query Complexity

A self-contained proof of Drucker's distributional XOR lemma for decision tree depth via a direct
potential-function induction over joint decision trees, together with the deterministic-to-
randomized distributional equivalence for decision tree query complexity.

Given a Boolean function `f : (Fin n → Bool) → Bool` and a distribution `D : PMF (Fin n → Bool)`
such that every decision tree of depth at most `d` errs on `f` with probability at least `ε` under
`D`, every decision tree of depth at most `α * ε * d * m` computing the `m`-fold parity composition
`f^{⊕m}` under the product distribution `D^m` (`α ∈ [0, 1]`) errs with probability at least
`(1 / 2) * (1 - (1 - 2 * ε + 6 * α * Real.log (2 / α) * ε) ^ m)`.

## Main definitions

* `Cslib.QueryComplexity.xorCompose`: the `m`-fold XOR composition `f^{⊕m}`.
* `Cslib.QueryComplexity.prodPMF`: the `m`-fold i.i.d. product distribution `D^m`.
* `Cslib.QueryComplexity.distError`: distributional disagreement probability
  `Pr_{x ~ D}[g x ≠ f x]`.

## Main results

* `Cslib.QueryComplexity.drucker_xor_lemma`: distributional XOR lemma for decision tree depth.
* `Cslib.QueryComplexity.randomized_distError_ge_iff_det`: equivalence between deterministic and
  randomized distributional error lower bounds at fixed depth `d`.
-/

public section

namespace Cslib.QueryComplexity

open Cslib Cslib.DecisionTree Cslib.BitString Cslib.Probability.PMF
open scoped ENNReal

/-- The `m`-fold XOR composition `f^{⊕m}(x^{(1)}, …, x^{(m)}) = f(x^{(1)}) ⊕ ⋯ ⊕ f(x^{(m)})`. -/
@[expose] def xorCompose {m : ℕ} {α : Type*} (f : α → Bool) (xs : Fin m → α) : Bool :=
  Cslib.parity m fun j => f (xs j)

/-- The `m`-fold product distribution `D^m` over `Fin m → α`. -/
@[expose] noncomputable def prodPMF {m : ℕ} {α : Type*} [Fintype α] (D : PMF α) :
    PMF (Fin m → α) :=
  PMF.ofFintype (fun xs => ∏ j : Fin m, D (xs j)) (by
    rw [← Fintype.prod_sum]
    have h1 : ∑ x : α, D x = 1 := by
      simpa [tsum_fintype] using D.tsum_coe
    simp [h1])

/-- Distributional disagreement probability `Pr_{x ~ D}[g x ≠ f x]`. -/
@[expose] noncomputable def distError {α β : Type*} [Fintype α] [DecidableEq β]
    (D : PMF α) (g f : α → β) : ℝ :=
  ∑ x : α, if g x ≠ f x then (D x).toReal else 0

private def signBit (b : Bool) : ℝ :=
  if b then -1 else 1

private theorem signBit_xor (a b : Bool) : signBit (xor a b) = signBit a * signBit b := by
  cases a <;> cases b <;> norm_num [signBit]

private theorem abs_signBit (b : Bool) : |signBit b| = 1 := by
  cases b <;> norm_num [signBit]

private theorem signBit_sum {α : Type*} (s : Finset α) (v : α → Bool) :
    signBit (∑ j ∈ s, v j) = ∏ j ∈ s, signBit (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signBit]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Bool.add_eq_xor, signBit_xor, ih]

private theorem signBit_parity (m : ℕ) (v : Fin m → Bool) :
    signBit (Cslib.parity m v) = ∏ j : Fin m, signBit (v j) := by
  rw [Cslib.parity, Cslib.parityOn_eq_sum]
  exact signBit_sum Finset.univ v

private theorem corr_eq_one_sub_two_distError {α : Type*} [Fintype α] (D : PMF α)
    (g f : α → Bool) :
    ∑ x : α, (D x).toReal * signBit (xor (g x) (f x)) = 1 - 2 * distError D g f := by
  rw [distError]
  have h1 : ∑ x : α, (D x).toReal * signBit (xor (g x) (f x)) =
      ∑ x : α, ((D x).toReal - 2 * if g x ≠ f x then (D x).toReal else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    cases g x <;> cases f x <;> simp [signBit] <;> ring
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal]

private theorem distError_nonneg {α β : Type*} [Fintype α] [DecidableEq β]
    (D : PMF α) (g f : α → β) : 0 ≤ distError D g f :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private theorem distError_le_one {α β : Type*} [Fintype α] [DecidableEq β]
    (D : PMF α) (g f : α → β) : distError D g f ≤ 1 := by
  calc distError D g f
      ≤ ∑ x : α, (D x).toReal :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := Cslib.Probability.PMF.sum_toReal D

private def weightMass {n : ℕ} (ν : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, ν x

private def restrictWt {n : ℕ} (ν : (Fin n → Bool) → ℝ) (q : Fin n) (b : Bool) :
    (Fin n → Bool) → ℝ :=
  fun x => if x q = b then ν x else 0

private theorem weightMass_nonneg {n : ℕ} {ν : (Fin n → Bool) → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    0 ≤ weightMass ν :=
  Finset.sum_nonneg fun x _ => hν x

private theorem restrictWt_nonneg {n : ℕ} {ν : (Fin n → Bool) → ℝ} (hν : ∀ x, 0 ≤ ν x)
    (q : Fin n) (b : Bool) : ∀ x, 0 ≤ restrictWt ν q b x :=
  fun x => by simp only [restrictWt]; split_ifs <;> [exact hν x; exact le_rfl]

private theorem weightMass_restrict_add {n : ℕ} (ν : (Fin n → Bool) → ℝ) (q : Fin n) :
    weightMass (restrictWt ν q false) + weightMass (restrictWt ν q true) = weightMass ν := by
  simp only [weightMass, restrictWt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x q <;> simp

private noncomputable def optCorr {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ℕ → ((Fin n → Bool) → ℝ) → ℝ
  | 0, ν => |∑ x, ν x * signBit (f x)|
  | c + 1, ν =>
      (List.finRange n).foldl
        (fun acc q => max acc
          (optCorr f c (restrictWt ν q false) + optCorr f c (restrictWt ν q true)))
        (optCorr f c ν)

private theorem foldl_max_ge_init {α : Type*} (l : List α) (g : α → ℝ) (init : ℝ) :
    init ≤ l.foldl (fun acc a => max acc (g a)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left init (g a)).trans (ih _)

private theorem foldl_max_ge_of_mem {α : Type*} {l : List α} {a : α} (ha : a ∈ l)
    (g : α → ℝ) (init : ℝ) : g a ≤ l.foldl (fun acc x => max acc (g x)) init := by
  induction l generalizing init with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact (le_max_right init (g a)).trans (foldl_max_ge_init l g _)
    · exact ih ha' _

private theorem foldl_max_le_of_forall {α : Type*} (l : List α) (g : α → ℝ) (init B : ℝ)
    (hinit : init ≤ B) (hg : ∀ a ∈ l, g a ≤ B) :
    l.foldl (fun acc x => max acc (g x)) init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a l ih =>
    exact ih (max init (g a)) (max_le hinit (hg a List.mem_cons_self))
      fun b hb => hg b (List.mem_cons_of_mem a hb)

private theorem foldl_max_eq_init_or_mem {α : Type*} (l : List α) (g : α → ℝ) (init : ℝ) :
    l.foldl (fun acc x => max acc (g x)) init = init ∨
      ∃ a ∈ l, l.foldl (fun acc x => max acc (g x)) init = g a := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases ih (max init (g a)) with h | ⟨b, hb, h⟩
    · rw [h]
      rcases le_total init (g a) with hle | hle
      · right; exact ⟨a, List.mem_cons_self, max_eq_right hle⟩
      · left; exact max_eq_left hle
    · right; exact ⟨b, List.mem_cons_of_mem a hb, h⟩

private theorem optCorr_nonneg {n : ℕ} (f : (Fin n → Bool) → Bool) (c : ℕ)
    (ν : (Fin n → Bool) → ℝ) : 0 ≤ optCorr f c ν := by
  induction c generalizing ν with
  | zero => exact abs_nonneg _
  | succ c ih => exact (ih ν).trans (foldl_max_ge_init _ _ _)

private theorem optCorr_mono {n : ℕ} (f : (Fin n → Bool) → Bool) {c₁ c₂ : ℕ} (h : c₁ ≤ c₂)
    (ν : (Fin n → Bool) → ℝ) : optCorr f c₁ ν ≤ optCorr f c₂ ν := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (foldl_max_ge_init _ _ _)

private theorem optCorr_restrict_add_le {n : ℕ} (f : (Fin n → Bool) → Bool) (c : ℕ)
    (ν : (Fin n → Bool) → ℝ) (q : Fin n) :
    optCorr f c (restrictWt ν q false) + optCorr f c (restrictWt ν q true) ≤
      optCorr f (c + 1) ν :=
  foldl_max_ge_of_mem (List.mem_finRange q)
    (fun q => optCorr f c (restrictWt ν q false) + optCorr f c (restrictWt ν q true))
    (optCorr f c ν)

private theorem optCorr_le_weightMass {n : ℕ} (f : (Fin n → Bool) → Bool) (c : ℕ)
    {ν : (Fin n → Bool) → ℝ} (hν : ∀ x, 0 ≤ ν x) : optCorr f c ν ≤ weightMass ν := by
  induction c generalizing ν with
  | zero =>
    calc |∑ x, ν x * signBit (f x)|
        ≤ ∑ x, |ν x * signBit (f x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, ν x := Finset.sum_congr rfl fun x _ => by
            rw [abs_mul, abs_of_nonneg (hν x), abs_signBit, mul_one]
  | succ c ih =>
    refine foldl_max_le_of_forall _ _ _ _ (ih hν) fun q _ => ?_
    calc optCorr f c (restrictWt ν q false) + optCorr f c (restrictWt ν q true)
        ≤ weightMass (restrictWt ν q false) + weightMass (restrictWt ν q true) :=
          add_le_add (ih (restrictWt_nonneg hν q false)) (ih (restrictWt_nonneg hν q true))
      _ = weightMass ν := weightMass_restrict_add ν q

private theorem exists_tree_signedSum_eq_optCorr {n : ℕ} (f : (Fin n → Bool) → Bool) (c : ℕ)
    (ν : (Fin n → Bool) → ℝ) :
    ∃ t : DecisionTree (Fin n) Bool, t.depth ≤ c ∧
      ∑ x, ν x * signBit (xor (t.eval x) (f x)) = optCorr f c ν := by
  induction c generalizing ν with
  | zero =>
    by_cases h : 0 ≤ ∑ x, ν x * signBit (f x)
    · refine ⟨.leaf false, le_rfl, ?_⟩
      simp [optCorr, abs_of_nonneg h]
    · refine ⟨.leaf true, le_rfl, ?_⟩
      have hneg : ∑ x, ν x * signBit (f x) < 0 := not_le.1 h
      rw [optCorr, abs_of_neg hneg]
      simp only [DecisionTree.eval_leaf, Bool.true_xor, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases f x <;> simp [signBit]
  | succ c ih =>
    rcases foldl_max_eq_init_or_mem (List.finRange n)
        (fun q => optCorr f c (restrictWt ν q false) + optCorr f c (restrictWt ν q true))
        (optCorr f c ν) with hinit | ⟨q, -, hq⟩
    · obtain ⟨t, hd, ht⟩ := ih ν
      exact ⟨t, hd.trans (Nat.le_succ c), ht.trans hinit.symm⟩
    · obtain ⟨t₀, hd₀, ht₀⟩ := ih (restrictWt ν q false)
      obtain ⟨t₁, hd₁, ht₁⟩ := ih (restrictWt ν q true)
      refine ⟨.node q t₀ t₁, by simp only [DecisionTree.depth_node]; omega, ?_⟩
      rw [optCorr, hq, ← ht₀, ← ht₁, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      cases hxq : x q <;> simp [DecisionTree.eval_node, restrictWt, hxq]

private def jointSignedSum {n m : ℕ} (T : DecisionTree (Fin m × Fin n) Bool)
    (ν : Fin m → (Fin n → Bool) → ℝ) (f : (Fin n → Bool) → Bool) : ℝ :=
  ∑ xs : Fin m → Fin n → Bool,
    (∏ j : Fin m, ν j (xs j)) * signBit (xor (T.eval fun p => xs p.1 p.2) (xorCompose f xs))

private theorem abs_jointSignedSum_le {n m d : ℕ} (f : (Fin n → Bool) → Bool)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (D_bud : ℕ)
    (T : DecisionTree (Fin m × Fin n) Bool) :
    ∀ (U : Finset (Fin m)) (c : Fin m → ℕ) (ν : Fin m → (Fin n → Bool) → ℝ),
      (∀ j x, 0 ≤ ν j x) →
      (∀ j, c j ≤ d) →
      T.depth + U.card * (d + 1) + ∑ j ∈ Finset.univ \ U, (d - c j) ≤ D_bud →
      |jointSignedSum T ν f| ≤
        lam⁻¹ ^ (D_bud / (d + 1) - U.card) *
          ∏ j : Fin m, if j ∈ U then weightMass (ν j)
            else (1 - lam) * optCorr f (c j) (ν j) + lam * weightMass (ν j) := by
  induction T with
  | leaf b =>
    intro U c ν hν hc hInv
    have hprod_eq : jointSignedSum (.leaf b) ν f =
        signBit b * ∏ j : Fin m, ∑ x : Fin n → Bool, ν j x * signBit (f x) := by
      simp only [jointSignedSum, DecisionTree.eval_leaf, xorCompose]
      have hrewrite : ∀ xs : Fin m → Fin n → Bool,
          (∏ j : Fin m, ν j (xs j)) * signBit (xor b (Cslib.parity m fun j => f (xs j))) =
          signBit b * ∏ j : Fin m, (ν j (xs j) * signBit (f (xs j))) := fun xs => by
        rw [signBit_xor, signBit_parity, mul_left_comm, ← Finset.prod_mul_distrib]
      simp_rw [hrewrite, ← Finset.mul_sum, Fintype.prod_sum]
    rw [hprod_eq, abs_mul, abs_signBit, one_mul, Finset.abs_prod]
    have hone_le_inv : 1 ≤ lam⁻¹ := (one_le_inv₀ hlam0).2 hlam1
    have hpow_ge : 1 ≤ lam⁻¹ ^ (D_bud / (d + 1) - U.card) := one_le_pow₀ hone_le_inv
    have hterm_le (j : Fin m) :
        |∑ x : Fin n → Bool, ν j x * signBit (f x)| ≤
          if j ∈ U then weightMass (ν j)
          else (1 - lam) * optCorr f (c j) (ν j) + lam * weightMass (ν j) := by
      have h0 : |∑ x : Fin n → Bool, ν j x * signBit (f x)| = optCorr f 0 (ν j) := rfl
      rw [h0]
      have hmono := optCorr_mono f (Nat.zero_le (c j)) (ν j)
      have hmass := optCorr_le_weightMass f (c j) (hν j)
      split_ifs
      · exact hmono.trans hmass
      · nlinarith
    have hprod_le : ∏ j : Fin m, |∑ x : Fin n → Bool, ν j x * signBit (f x)| ≤
        ∏ j : Fin m, if j ∈ U then weightMass (ν j)
          else (1 - lam) * optCorr f (c j) (ν j) + lam * weightMass (ν j) := by
      have hgen : ∀ s : Finset (Fin m),
          ∏ j ∈ s, |∑ x : Fin n → Bool, ν j x * signBit (f x)| ≤
          ∏ j ∈ s, if j ∈ U then weightMass (ν j)
            else (1 - lam) * optCorr f (c j) (ν j) + lam * weightMass (ν j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hterm_le a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            ((abs_nonneg _).trans (hterm_le a))
      exact hgen Finset.univ
    have hprod_nn : 0 ≤ ∏ j : Fin m, if j ∈ U then weightMass (ν j)
        else (1 - lam) * optCorr f (c j) (ν j) + lam * weightMass (ν j) :=
      Finset.prod_nonneg fun j _ => by
        split_ifs
        · exact weightMass_nonneg (hν j)
        · exact add_nonneg (mul_nonneg (by linarith) (optCorr_nonneg f _ _))
            (mul_nonneg hlam0.le (weightMass_nonneg (hν j)))
    exact hprod_le.trans (le_mul_of_one_le_left hprod_nn hpow_ge)
  | node p t₀ t₁ ih₀ ih₁ =>
    rcases p with ⟨jstar, q⟩
    intro U c ν hν hc hInv
    let ν₀ : Fin m → (Fin n → Bool) → ℝ := Function.update ν jstar (restrictWt (ν jstar) q false)
    let ν₁ : Fin m → (Fin n → Bool) → ℝ := Function.update ν jstar (restrictWt (ν jstar) q true)
    have hν₀ : ∀ j x, 0 ≤ ν₀ j x := fun j x => by
      by_cases hj : j = jstar
      · subst hj; simpa [ν₀] using restrictWt_nonneg (hν j) q false x
      · simpa [ν₀, Function.update_of_ne hj] using hν j x
    have hν₁ : ∀ j x, 0 ≤ ν₁ j x := fun j x => by
      by_cases hj : j = jstar
      · subst hj; simpa [ν₁] using restrictWt_nonneg (hν j) q true x
      · simpa [ν₁, Function.update_of_ne hj] using hν j x
    have hsplit : jointSignedSum (.node (jstar, q) t₀ t₁) ν f =
        jointSignedSum t₀ ν₀ f + jointSignedSum t₁ ν₁ f := by
      simp only [jointSignedSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hprod_other : ∀ b : Bool,
          ∏ j ∈ Finset.univ.erase jstar,
            (Function.update ν jstar (restrictWt (ν jstar) q b)) j (xs j) =
          ∏ j ∈ Finset.univ.erase jstar, ν j (xs j) := fun b =>
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ν j (xs j)) (Finset.mem_univ jstar),
        ← Finset.mul_prod_erase Finset.univ (fun j => ν₀ j (xs j)) (Finset.mem_univ jstar),
        ← Finset.mul_prod_erase Finset.univ (fun j => ν₁ j (xs j)) (Finset.mem_univ jstar),
        hprod_other false, hprod_other true]
      simp only [ν₀, ν₁, Function.update_self, restrictWt, DecisionTree.eval_node]
      cases xs jstar q <;> simp
    have htri : |jointSignedSum (.node (jstar, q) t₀ t₁) ν f| ≤
        |jointSignedSum t₀ ν₀ f| + |jointSignedSum t₁ ν₁ f| := by
      rw [hsplit]; exact abs_add_le _ _
    have hd₀ : t₀.depth + 1 ≤ (DecisionTree.node (jstar, q) t₀ t₁).depth := by
      simp only [DecisionTree.depth_node]; omega
    have hd₁ : t₁.depth + 1 ≤ (DecisionTree.node (jstar, q) t₀ t₁).depth := by
      simp only [DecisionTree.depth_node]; omega
    let Φ (U' : Finset (Fin m)) (c' : Fin m → ℕ) (ν' : Fin m → (Fin n → Bool) → ℝ) (j : Fin m) :
        ℝ :=
      if j ∈ U' then weightMass (ν' j)
      else (1 - lam) * optCorr f (c' j) (ν' j) + lam * weightMass (ν' j)
    have hrest_nn (U' : Finset (Fin m)) (c' : Fin m → ℕ) :
        0 ≤ ∏ j ∈ Finset.univ.erase jstar, Φ U' c' ν j :=
      Finset.prod_nonneg fun j _ => by
        dsimp only [Φ]
        split_ifs
        · exact weightMass_nonneg (hν j)
        · exact add_nonneg (mul_nonneg (by linarith) (optCorr_nonneg f _ _))
            (mul_nonneg hlam0.le (weightMass_nonneg (hν j)))
    by_cases hU : jstar ∈ U
    · have h0 := ih₀ U c ν₀ hν₀ hc (by omega)
      have h1 := ih₁ U c ν₁ hν₁ hc (by omega)
      have heq₀ : ∏ j ∈ Finset.univ.erase jstar, Φ U c ν₀ j =
          ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j :=
        Finset.prod_congr rfl fun j hj => by
          simp [Φ, ν₀, Function.update_of_ne (Finset.mem_erase.1 hj).1]
      have heq₁ : ∏ j ∈ Finset.univ.erase jstar, Φ U c ν₁ j =
          ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j :=
        Finset.prod_congr rfl fun j hj => by
          simp [Φ, ν₁, Function.update_of_ne (Finset.mem_erase.1 hj).1]
      change |jointSignedSum (.node (jstar, q) t₀ t₁) ν f| ≤
        lam⁻¹ ^ (D_bud / (d + 1) - U.card) * ∏ j : Fin m, Φ U c ν j
      change |jointSignedSum t₀ ν₀ f| ≤
        lam⁻¹ ^ (D_bud / (d + 1) - U.card) * ∏ j : Fin m, Φ U c ν₀ j at h0
      change |jointSignedSum t₁ ν₁ f| ≤
        lam⁻¹ ^ (D_bud / (d + 1) - U.card) * ∏ j : Fin m, Φ U c ν₁ j at h1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar), heq₀] at h0
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar), heq₁] at h1
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar)]
      have hadd : Φ U c ν₀ jstar + Φ U c ν₁ jstar = Φ U c ν jstar := by
        simp only [Φ, hU, ↓reduceIte, ν₀, ν₁, Function.update_self]
        exact weightMass_restrict_add (ν jstar) q
      calc |jointSignedSum (.node (jstar, q) t₀ t₁) ν f|
          ≤ |jointSignedSum t₀ ν₀ f| + |jointSignedSum t₁ ν₁ f| := htri
        _ ≤ lam⁻¹ ^ (D_bud / (d + 1) - U.card) *
              ((Φ U c ν₀ jstar + Φ U c ν₁ jstar) *
                ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j) := by linarith
        _ = lam⁻¹ ^ (D_bud / (d + 1) - U.card) *
              (Φ U c ν jstar * ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j) := by rw [hadd]
    · by_cases hcj : 0 < c jstar
      · let c' : Fin m → ℕ := Function.update c jstar (c jstar - 1)
        have hc' : ∀ j, c' j ≤ d := fun j => by
          by_cases hj : j = jstar
          · subst hj; simp only [c', Function.update_self]; have := hc j; omega
          · simp only [c', Function.update_of_ne hj]; exact hc j
        have hmem_sdiff : jstar ∈ Finset.univ \ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hU⟩
        have hsum_c' : ∑ j ∈ Finset.univ \ U, (d - c' j) =
            (∑ j ∈ Finset.univ \ U, (d - c j)) + 1 := by
          rw [← Finset.add_sum_erase (Finset.univ \ U) (fun j => d - c' j) hmem_sdiff,
            ← Finset.add_sum_erase (Finset.univ \ U) (fun j => d - c j) hmem_sdiff]
          have hrest : ∑ j ∈ (Finset.univ \ U).erase jstar, (d - c' j) =
              ∑ j ∈ (Finset.univ \ U).erase jstar, (d - c j) :=
            Finset.sum_congr rfl fun j hj => by
              simp [c', Function.update_of_ne (Finset.mem_erase.1 hj).1]
          rw [hrest]
          simp only [c', Function.update_self]
          have := hc jstar
          omega
        have h0 := ih₀ U c' ν₀ hν₀ hc' (by omega)
        have h1 := ih₁ U c' ν₁ hν₁ hc' (by omega)
        have heq₀ : ∏ j ∈ Finset.univ.erase jstar, Φ U c' ν₀ j =
            ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j :=
          Finset.prod_congr rfl fun j hj => by
            have hne := (Finset.mem_erase.1 hj).1
            simp [Φ, c', ν₀, Function.update_of_ne hne]
        have heq₁ : ∏ j ∈ Finset.univ.erase jstar, Φ U c' ν₁ j =
            ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j :=
          Finset.prod_congr rfl fun j hj => by
            have hne := (Finset.mem_erase.1 hj).1
            simp [Φ, c', ν₁, Function.update_of_ne hne]
        change |jointSignedSum (.node (jstar, q) t₀ t₁) ν f| ≤
          lam⁻¹ ^ (D_bud / (d + 1) - U.card) * ∏ j : Fin m, Φ U c ν j
        change |jointSignedSum t₀ ν₀ f| ≤
          lam⁻¹ ^ (D_bud / (d + 1) - U.card) * ∏ j : Fin m, Φ U c' ν₀ j at h0
        change |jointSignedSum t₁ ν₁ f| ≤
          lam⁻¹ ^ (D_bud / (d + 1) - U.card) * ∏ j : Fin m, Φ U c' ν₁ j at h1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar), heq₀] at h0
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar), heq₁] at h1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar)]
        have hadd : Φ U c' ν₀ jstar + Φ U c' ν₁ jstar ≤ Φ U c ν jstar := by
          simp only [Φ, hU, ↓reduceIte, c', ν₀, ν₁, Function.update_self]
          have hopt : optCorr f (c jstar - 1) (restrictWt (ν jstar) q false) +
              optCorr f (c jstar - 1) (restrictWt (ν jstar) q true) ≤
              optCorr f (c jstar) (ν jstar) := by
            have hstep := optCorr_restrict_add_le f (c jstar - 1) (ν jstar) q
            have hceq : c jstar - 1 + 1 = c jstar := by omega
            rwa [hceq] at hstep
          have hm_eq := weightMass_restrict_add (ν jstar) q
          nlinarith
        calc |jointSignedSum (.node (jstar, q) t₀ t₁) ν f|
            ≤ |jointSignedSum t₀ ν₀ f| + |jointSignedSum t₁ ν₁ f| := htri
          _ ≤ lam⁻¹ ^ (D_bud / (d + 1) - U.card) *
                ((Φ U c' ν₀ jstar + Φ U c' ν₁ jstar) *
                  ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j) := by linarith
          _ ≤ lam⁻¹ ^ (D_bud / (d + 1) - U.card) *
                (Φ U c ν jstar * ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hadd (hrest_nn U c)) (by positivity)
      · have hc0 : c jstar = 0 := by omega
        let U' : Finset (Fin m) := insert jstar U
        have hcard_U' : U'.card = U.card + 1 := Finset.card_insert_of_notMem hU
        have hmem_sdiff : jstar ∈ Finset.univ \ U := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hU⟩
        have hsdiff_eq : Finset.univ \ U' = (Finset.univ \ U).erase jstar := by
          ext j; simp [U']
        have hsum_drop : ∑ j ∈ Finset.univ \ U', (d - c j) + d =
            ∑ j ∈ Finset.univ \ U, (d - c j) := by
          rw [hsdiff_eq, ← Finset.add_sum_erase _ _ hmem_sdiff, hc0, Nat.sub_zero, add_comm]
        have hInv₀ : t₀.depth + U'.card * (d + 1) + ∑ j ∈ Finset.univ \ U', (d - c j) ≤ D_bud := by
          rw [hcard_U', Nat.add_mul, one_mul]; omega
        have hInv₁ : t₁.depth + U'.card * (d + 1) + ∑ j ∈ Finset.univ \ U', (d - c j) ≤ D_bud := by
          rw [hcard_U', Nat.add_mul, one_mul]; omega
        have hU'_le_K : U'.card ≤ D_bud / (d + 1) := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos d), Nat.succ_eq_add_one]
          omega
        have h0 := ih₀ U' c ν₀ hν₀ hc hInv₀
        have h1 := ih₁ U' c ν₁ hν₁ hc hInv₁
        have heq₀ : ∏ j ∈ Finset.univ.erase jstar, Φ U' c ν₀ j =
            ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j :=
          Finset.prod_congr rfl fun j hj => by
            have hne := (Finset.mem_erase.1 hj).1
            simp [Φ, U', ν₀, hne]
        have heq₁ : ∏ j ∈ Finset.univ.erase jstar, Φ U' c ν₁ j =
            ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j :=
          Finset.prod_congr rfl fun j hj => by
            have hne := (Finset.mem_erase.1 hj).1
            simp [Φ, U', ν₁, hne]
        change |jointSignedSum (.node (jstar, q) t₀ t₁) ν f| ≤
          lam⁻¹ ^ (D_bud / (d + 1) - U.card) * ∏ j : Fin m, Φ U c ν j
        change |jointSignedSum t₀ ν₀ f| ≤
          lam⁻¹ ^ (D_bud / (d + 1) - U'.card) * ∏ j : Fin m, Φ U' c ν₀ j at h0
        change |jointSignedSum t₁ ν₁ f| ≤
          lam⁻¹ ^ (D_bud / (d + 1) - U'.card) * ∏ j : Fin m, Φ U' c ν₁ j at h1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar), heq₀] at h0
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar), heq₁] at h1
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ jstar)]
        have hexp_eq : D_bud / (d + 1) - U.card = (D_bud / (d + 1) - U'.card) + 1 := by omega
        have hpow_step : lam⁻¹ ^ (D_bud / (d + 1) - U'.card) =
            lam⁻¹ ^ (D_bud / (d + 1) - U.card) * lam := by
          rw [hexp_eq, pow_succ, mul_assoc, inv_mul_cancel₀ hlam0.ne', mul_one]
        have hadd : Φ U' c ν₀ jstar + Φ U' c ν₁ jstar = weightMass (ν jstar) := by
          simp only [Φ, U', Finset.mem_insert_self, ↓reduceIte, ν₀, ν₁, Function.update_self]
          exact weightMass_restrict_add (ν jstar) q
        have hlam_le : lam * weightMass (ν jstar) ≤ Φ U c ν jstar := by
          simp only [Φ, hU, ↓reduceIte]
          have hnn := mul_nonneg (show 0 ≤ 1 - lam by linarith)
            (optCorr_nonneg f (c jstar) (ν jstar))
          linarith
        calc |jointSignedSum (.node (jstar, q) t₀ t₁) ν f|
            ≤ |jointSignedSum t₀ ν₀ f| + |jointSignedSum t₁ ν₁ f| := htri
          _ ≤ lam⁻¹ ^ (D_bud / (d + 1) - U'.card) *
                ((Φ U' c ν₀ jstar + Φ U' c ν₁ jstar) *
                  ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j) := by linarith
          _ = lam⁻¹ ^ (D_bud / (d + 1) - U.card) *
                ((lam * weightMass (ν jstar)) *
                  ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j) := by
                rw [hadd, hpow_step]; ring
          _ ≤ lam⁻¹ ^ (D_bud / (d + 1) - U.card) *
                (Φ U c ν jstar * ∏ j ∈ Finset.univ.erase jstar, Φ U c ν j) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hlam_le (hrest_nn U c)) (by positivity)

private theorem drucker_scalar_bound {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) :
    Real.exp (α * Real.log (2 / α) * ε) * (1 - (2 - α) * ε) ≤
      1 - 2 * ε + 6 * α * Real.log (2 / α) * ε := by
  have he_gt : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hlog_pos : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  have hlog_ge_half : (1 / 2 : ℝ) < Real.log (2 / α) := by
    have h2 : (2 : ℝ) ≤ 2 / α := by rw [le_div_iff₀ hα0]; linarith
    have hl := Real.log_le_log (by norm_num) h2
    linarith [Real.log_two_gt_d9]
  have hαlog_le : α * Real.log (2 / α) ≤ 1 := by
    have hpos : 0 < 2 / (Real.exp 1 * α) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    have hsplit : Real.log (2 / (Real.exp 1 * α)) = Real.log (2 / α) - 1 := by
      rw [show (2 : ℝ) / (Real.exp 1 * α) = (2 / α) / Real.exp 1 by ring,
        Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [hsplit] at h1
    have h2 : α * Real.log (2 / α) ≤ 2 / Real.exp 1 := by
      have hlog_le : Real.log (2 / α) ≤ 2 / (Real.exp 1 * α) := by linarith
      have hm := mul_le_mul_of_nonneg_left hlog_le hα0.le
      have hsimp : α * (2 / (Real.exp 1 * α)) = 2 / Real.exp 1 := by
        field_simp [hα0.ne', (Real.exp_pos 1).ne']
      linarith
    have h3 : 2 / Real.exp 1 ≤ 1 := by
      rw [div_le_one (Real.exp_pos 1)]; linarith
    exact h2.trans h3
  set x : ℝ := α * Real.log (2 / α) * ε
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    dsimp only [x]; nlinarith
  have hexp_le : Real.exp x ≤ 1 + 2 * x := by
    have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    rw [Real.exp_neg] at hneg
    have h1mx : 0 < 1 - x := by linarith
    have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos x) h1mx]
      exact hneg
    have hpoly : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ h1mx]
      nlinarith
    exact hinv.trans hpoly
  have h1m_nn : 0 ≤ 1 - (2 - α) * ε := by nlinarith
  have h1m_le1 : 1 - (2 - α) * ε ≤ 1 := by nlinarith
  have hmul : Real.exp x * (1 - (2 - α) * ε) ≤ (1 + 2 * x) * (1 - (2 - α) * ε) :=
    mul_le_mul_of_nonneg_right hexp_le h1m_nn
  have hα_le : α * ε ≤ 2 * x := by
    dsimp only [x]; nlinarith
  nlinarith

/-- **Distributional XOR Lemma for decision tree depth**:
if `f` is `ε`-far from every depth-`d` decision tree under `D`, then for every `m : ℕ` and
`α ∈ [0, 1]`, `f^{⊕m}` is `(1 / 2) * (1 - (1 - 2 * ε + 6 * α * ln (2 / α) * ε) ^ m)`-far from
every decision tree of depth at most `α * ε * d * m` under `D^m`. -/
theorem drucker_xor_lemma {n m d : ℕ} (f : (Fin n → Bool) → Bool) (D : PMF (Fin n → Bool))
    {ε α : ℝ} (hε0 : 0 ≤ ε) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hhard : ∀ t : DecisionTree (Fin n) Bool, t.depth ≤ d → ε ≤ distError D t.eval f)
    (T : DecisionTree (Fin m × Fin n) Bool)
    (hdepth : (T.depth : ℝ) ≤ α * ε * (d : ℝ) * (m : ℝ)) :
    (1 / 2 : ℝ) * (1 - (1 - 2 * ε + 6 * α * Real.log (2 / α) * ε) ^ m) ≤
      distError (prodPMF D) (fun xs => T.eval fun p => xs p.1 p.2) (xorCompose f) := by
  have hε_half : ε ≤ 1 / 2 := by
    have h0 := hhard (.leaf false) (Nat.zero_le d)
    have h1 := hhard (.leaf true) (Nat.zero_le d)
    have hsum : distError D (DecisionTree.leaf false).eval f +
        distError D (DecisionTree.leaf true).eval f = 1 := by
      have hc0 := corr_eq_one_sub_two_distError D (DecisionTree.leaf false).eval f
      have hc1 := corr_eq_one_sub_two_distError D (DecisionTree.leaf true).eval f
      have hneg : ∑ x : Fin n → Bool,
            (D x).toReal * signBit (xor ((DecisionTree.leaf false).eval x) (f x)) +
          ∑ x : Fin n → Bool,
            (D x).toReal * signBit (xor ((DecisionTree.leaf true).eval x) (f x)) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun x _ => ?_
        cases f x <;> norm_num [signBit]
      linarith
    linarith
  have hopt_le : optCorr f d (fun x => (D x).toReal) ≤ 1 - 2 * ε := by
    obtain ⟨t, hd, ht⟩ := exists_tree_signedSum_eq_optCorr f d (fun x => (D x).toReal)
    have hc := corr_eq_one_sub_two_distError D t.eval f
    have hdist := hhard t hd
    linarith
  have hcorr_eq : jointSignedSum T (fun _ x => (D x).toReal) f =
      1 - 2 * distError (prodPMF D) (fun xs => T.eval fun p => xs p.1 p.2) (xorCompose f) := by
    have hc := corr_eq_one_sub_two_distError (prodPMF D)
      (fun xs => T.eval fun p => xs p.1 p.2) (xorCompose f)
    rw [← hc, jointSignedSum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    change (∏ j : Fin m, (D (xs j)).toReal) * _ = (∏ j : Fin m, D (xs j)).toReal * _
    rw [ENNReal.toReal_prod]
  suffices hcorr_bound : |jointSignedSum T (fun _ x => (D x).toReal) f| ≤
      (1 - 2 * ε + 6 * α * Real.log (2 / α) * ε) ^ m by
    have hle : jointSignedSum T (fun _ x => (D x).toReal) f ≤
        (1 - 2 * ε + 6 * α * Real.log (2 / α) * ε) ^ m := (le_abs_self _).trans hcorr_bound
    linarith
  by_cases hbase : α = 0 ∨ ε = 0 ∨ d = 0 ∨ m = 0
  · rcases hbase with rfl | rfl | rfl | rfl
    · have hD0 : T.depth = 0 := by
        have : (T.depth : ℝ) ≤ 0 := by simpa using hdepth
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      cases T with
      | leaf b =>
        have hprod : |jointSignedSum (.leaf b : DecisionTree (Fin m × Fin n) Bool)
            (fun _ x => (D x).toReal) f| =
            (optCorr f 0 (fun x => (D x).toReal)) ^ m := by
          have hpeq : jointSignedSum (.leaf b : DecisionTree (Fin m × Fin n) Bool)
              (fun _ x => (D x).toReal) f =
              signBit b * ∏ _j : Fin m, ∑ x : Fin n → Bool, (D x).toReal * signBit (f x) := by
            simp only [jointSignedSum, DecisionTree.eval_leaf, xorCompose]
            have hrew : ∀ xs : Fin m → Fin n → Bool,
                (∏ j : Fin m, (D (xs j)).toReal) *
                  signBit (xor b (Cslib.parity m fun j => f (xs j))) =
                signBit b * ∏ j : Fin m, ((D (xs j)).toReal * signBit (f (xs j))) := fun xs => by
              rw [signBit_xor, signBit_parity, mul_left_comm, ← Finset.prod_mul_distrib]
            simp_rw [hrew, ← Finset.mul_sum, Fintype.prod_sum]
          rw [hpeq, abs_mul, abs_signBit, one_mul, Finset.abs_prod, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rfl
        rw [hprod]
        simp only [mul_zero, zero_mul, add_zero]
        exact pow_le_pow_left₀ (optCorr_nonneg f 0 _)
          ((optCorr_mono f (Nat.zero_le d) _).trans hopt_le) m
      | node _ _ _ => simp at hD0
    · simp only [mul_zero, sub_zero, add_zero, one_pow]
      rw [hcorr_eq]
      have h0 := distError_nonneg (prodPMF D) (fun xs => T.eval fun p => xs p.1 p.2) (xorCompose f)
      have h1' := distError_le_one (prodPMF D) (fun xs => T.eval fun p => xs p.1 p.2) (xorCompose f)
      rw [abs_le]; constructor <;> linarith
    · have hD0 : T.depth = 0 := by
        have : (T.depth : ℝ) ≤ 0 := by simpa using hdepth
        exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
      cases T with
      | leaf b =>
        have hprod : |jointSignedSum (.leaf b : DecisionTree (Fin m × Fin n) Bool)
            (fun _ x => (D x).toReal) f| =
            (optCorr f 0 (fun x => (D x).toReal)) ^ m := by
          have hpeq : jointSignedSum (.leaf b : DecisionTree (Fin m × Fin n) Bool)
              (fun _ x => (D x).toReal) f =
              signBit b * ∏ _j : Fin m, ∑ x : Fin n → Bool, (D x).toReal * signBit (f x) := by
            simp only [jointSignedSum, DecisionTree.eval_leaf, xorCompose]
            have hrew : ∀ xs : Fin m → Fin n → Bool,
                (∏ j : Fin m, (D (xs j)).toReal) *
                  signBit (xor b (Cslib.parity m fun j => f (xs j))) =
                signBit b * ∏ j : Fin m, ((D (xs j)).toReal * signBit (f (xs j))) := fun xs => by
              rw [signBit_xor, signBit_parity, mul_left_comm, ← Finset.prod_mul_distrib]
            simp_rw [hrew, ← Finset.mul_sum, Fintype.prod_sum]
          rw [hpeq, abs_mul, abs_signBit, one_mul, Finset.abs_prod, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
          rfl
        rw [hprod]
        have hlog_nn : 0 ≤ 6 * α * Real.log (2 / α) * ε := by
          by_cases hαz : α = 0
          · simp [hαz]
          · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
            have hl : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hαp]; linarith)
            positivity
        exact pow_le_pow_left₀ (optCorr_nonneg f 0 _) (by linarith) m
      | node _ _ _ => simp at hD0
    · simp only [pow_zero]
      rw [hcorr_eq]
      have h0 := distError_nonneg (prodPMF D) (fun xs => T.eval fun p => xs p.1 p.2) (xorCompose f)
      have h1' := distError_le_one (prodPMF D) (fun xs => T.eval fun p => xs p.1 p.2) (xorCompose f)
      rw [abs_le]; constructor <;> linarith
  · push Not at hbase
    obtain ⟨hαne, hεne, hdne, hmne⟩ := hbase
    have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαne)
    have hεpos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hεne)
    have hdpos : 0 < d := Nat.pos_of_ne_zero hdne
    let lam : ℝ := α / 2
    have hlam0 : 0 < lam := by positivity
    have hlam1 : lam ≤ 1 := by dsimp only [lam]; linarith
    have hpot := abs_jointSignedSum_le f hlam0 hlam1 T.depth T ∅ (fun _ => d)
      (fun _ x => (D x).toReal) (fun _ _ => ENNReal.toReal_nonneg) (fun _ => le_rfl) (by simp)
    have hmass1 : weightMass (fun x => (D x).toReal) = 1 := Cslib.Probability.PMF.sum_toReal D
    simp only [Finset.card_empty, Nat.sub_zero, Finset.notMem_empty, ↓reduceIte, hmass1,
      mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpot
    have hK_le : ((T.depth / (d + 1) : ℕ) : ℝ) ≤ α * ε * (m : ℝ) := by
      have h1 : (T.depth / (d + 1)) * (d + 1) ≤ T.depth := Nat.div_mul_le_self T.depth (d + 1)
      have h2 : ((T.depth / (d + 1) : ℕ) : ℝ) * ((d : ℝ) + 1) ≤ (T.depth : ℝ) := by
        exact_mod_cast h1
      have h3 : ((T.depth / (d + 1) : ℕ) : ℝ) * (d : ℝ) ≤ α * ε * (d : ℝ) * (m : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (T.depth / (d + 1))]
      have hdr : (0 : ℝ) < d := by exact_mod_cast hdpos
      nlinarith
    have hinv_eq : lam⁻¹ = 2 / α := by dsimp only [lam]; field_simp [hαpos.ne']
    have hinv_ge1 : 1 ≤ (2 / α : ℝ) := by rw [one_le_div hαpos]; linarith
    have hpow_le : lam⁻¹ ^ (T.depth / (d + 1)) ≤ Real.exp (α * Real.log (2 / α) * ε) ^ m := by
      rw [hinv_eq, ← Real.rpow_natCast]
      calc (2 / α : ℝ) ^ ((T.depth / (d + 1) : ℕ) : ℝ)
          ≤ (2 / α : ℝ) ^ (α * ε * (m : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hinv_ge1 hK_le
        _ = Real.exp (Real.log (2 / α) * (α * ε * (m : ℝ))) :=
            Real.rpow_def_of_pos (by positivity) _
        _ = Real.exp ((m : ℝ) * (α * Real.log (2 / α) * ε)) := by congr 1; ring
        _ = Real.exp (α * Real.log (2 / α) * ε) ^ m := by rw [Real.exp_nat_mul]
    have hbase_le : (1 - lam) * optCorr f d (fun x => (D x).toReal) + lam ≤ 1 - (2 - α) * ε := by
      dsimp only [lam]; nlinarith
    have hbase_nn : 0 ≤ (1 - lam) * optCorr f d (fun x => (D x).toReal) + lam :=
      add_nonneg (mul_nonneg (by linarith) (optCorr_nonneg f _ _)) hlam0.le
    have hprod_bound : lam⁻¹ ^ (T.depth / (d + 1)) *
        ((1 - lam) * optCorr f d (fun x => (D x).toReal) + lam) ^ m ≤
        (1 - 2 * ε + 6 * α * Real.log (2 / α) * ε) ^ m := by
      calc lam⁻¹ ^ (T.depth / (d + 1)) *
            ((1 - lam) * optCorr f d (fun x => (D x).toReal) + lam) ^ m
          ≤ Real.exp (α * Real.log (2 / α) * ε) ^ m * (1 - (2 - α) * ε) ^ m :=
            mul_le_mul hpow_le (pow_le_pow_left₀ hbase_nn hbase_le m)
              (by positivity) (by positivity)
        _ = (Real.exp (α * Real.log (2 / α) * ε) * (1 - (2 - α) * ε)) ^ m := (mul_pow _ _ m).symm
        _ ≤ (1 - 2 * ε + 6 * α * Real.log (2 / α) * ε) ^ m :=
            pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (by nlinarith))
              (drucker_scalar_bound hαpos hα1 hε0 hε_half) m
    exact hpot.trans hprod_bound

/-- **Equivalence with randomized decision trees**:
a function `f` is `ε`-far from every deterministic depth-`d` decision tree under `D` iff it is
`ε`-far (in expected distributional error) from every randomized depth-`d` decision tree under
`D`. -/
theorem randomized_distError_ge_iff_det {n d : ℕ} (f : (Fin n → Bool) → Bool)
    (D : PMF (Fin n → Bool)) (ε : ℝ) :
    (∀ t : DecisionTree (Fin n) Bool, t.depth ≤ d → ε ≤ distError D t.eval f) ↔
      (∀ μ : RandomizedDecisionTree (Fin n) Bool, μ.depth ≤ d →
        ε ≤ μ.weights.sum fun t w => w * distError D t.eval f) := by
  constructor
  · intro h μ hμ
    calc ε = μ.weights.sum fun _ w => w * ε := by
            rw [← Finsupp.sum_mul, μ.total, one_mul]
      _ ≤ μ.weights.sum fun t w => w * distError D t.eval f :=
            Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
              (h t ((Convexity.StdSimplex.le_maxCost ht).trans hμ)) (μ.weights_nonneg t)
  · intro h t ht
    have hs := h (Convexity.StdSimplex.single t)
      (by simpa [RandomizedDecisionTree.depth] using ht)
    simpa using hs

end Cslib.QueryComplexity
