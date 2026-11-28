module

public import Mathlib.Algebra.MvPolynomial.CommRing
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fischer's Identity for Products of Powers as Sums of Powers of Linear Forms

This module establishes Fischer's identity expressing any multivariate monomial $\prod_i x_i^{e_i}$
of total degree $D = \sum_i e_i$ over a field where $D! \neq 0$ as an explicit linear combination
of $\prod_i (e_i + 1)$ $D$-th powers of homogeneous linear forms with nonnegative integer
coefficients, together with its substitution form for products of powers of multivariate
polynomials over $\mathbb{Q}$ and an explicit binary bit-length bound on the rational coefficients.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.Waring.fischerCoeff`: explicit rational scalar
  coefficient in Fischer's identity.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.Waring.fischer_identity`: over any field $F$ with
  $(D! : F) \neq 0$, $\prod_i x_i^{e_i}$ equals a $\prod_i (e_i + 1)$-term linear combination of
  $D$-th powers of linear forms.
* `CslibFrontier.Computability.Circuit.Arithmetic.Waring.fischer_prod_pow`: substitution of
  Fischer's identity to express $\prod_i g_i^{e_i}$ over $\mathbb{Q}[x_1, \dots, x_n]$ as a linear
  combination of $D$-th powers of linear combinations of the $g_i$.
* `CslibFrontier.Computability.Circuit.Arithmetic.Waring.natSize_fischerCoeff_le`: binary
  bit-length bound $\mathrm{Nat.size}(\max(|p|, q)) \le (D + 1)^2$ for every rational
  coefficient $p / q$ in Fischer's identity.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.Waring

open Finset MvPolynomial

private theorem forward_diff_poly (e : ℕ) :
    ∀ p : Polynomial ℤ, p.natDegree ≤ e →
      ∑ a ∈ Finset.range (e + 1),
        (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * p.eval (a : ℤ) =
        (e.factorial : ℤ) * p.coeff e := by
  induction e with
  | zero =>
    intro p hp
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.factorial_zero]
    rw [Polynomial.eq_C_of_natDegree_le_zero hp]
    simp
  | succ e ih =>
    intro p hp
    set q : Polynomial ℤ := p.comp (Polynomial.X + 1) - p with hq_def
    have hq_eval : ∀ z : ℤ, q.eval z = p.eval (z + 1) - p.eval z := fun z => by
      simp [hq_def, Polynomial.eval_comp]
    have hq_deg_coeff : q.natDegree ≤ e ∧ q.coeff e = ((e + 1 : ℕ) : ℤ) * p.coeff (e + 1) := by
      have hmono : ∀ m : ℕ, m ≤ e + 1 →
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m - Polynomial.X ^ m).natDegree ≤ e ∧
          ((Polynomial.X + 1 : Polynomial ℤ) ^ m - Polynomial.X ^ m).coeff e =
            if m = e + 1 then ((e + 1 : ℕ) : ℤ) else 0 := by
        intro m hm
        have hexp : (Polynomial.X + 1 : Polynomial ℤ) ^ m - Polynomial.X ^ m =
            ∑ k ∈ Finset.range m, Polynomial.C ((m.choose k : ℕ) : ℤ) * Polynomial.X ^ k := by
          rw [add_pow, Finset.sum_range_succ]
          simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [mul_comm]
        rw [hexp]
        constructor
        · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
          have hk' : k < m := Finset.mem_range.mp hk
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
        · rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
          by_cases hme : m = e + 1
          · subst hme
            simp [Finset.sum_ite_eq, Nat.choose_succ_self_right]
          · simp only [hme, ↓reduceIte]
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk' : k < m := Finset.mem_range.mp hk
            have : e ≠ k := by omega
            simp [this]
      have hdecomp : q = ∑ m ∈ Finset.range (e + 2),
          Polynomial.C (p.coeff m) * ((Polynomial.X + 1) ^ m - Polynomial.X ^ m) := by
        have hp_eq : p = ∑ m ∈ Finset.range (e + 2),
            Polynomial.C (p.coeff m) * Polynomial.X ^ m :=
          Polynomial.as_sum_range_C_mul_X_pow' p (n := e + 2) (by omega)
        conv_lhs => rw [hq_def, hp_eq]
        rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp [Polynomial.mul_comp, Polynomial.pow_comp, mul_sub]
      rw [hdecomp]
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
        have hm' : m ≤ e + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hmono m hm').1
      · rw [Polynomial.finsetSum_coeff]
        trans ∑ m ∈ Finset.range (e + 2),
            if m = e + 1 then ((e + 1 : ℕ) : ℤ) * p.coeff (e + 1) else 0
        · refine Finset.sum_congr rfl fun m hm => ?_
          have hm' : m ≤ e + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [Polynomial.coeff_C_mul, (hmono m hm').2]
          split_ifs with hme
          · subst hme; ring
          · ring
        · simp
    have hsplit : ∑ a ∈ Finset.range (e + 2),
          (-1 : ℤ) ^ (e + 1 - a) * ((e + 1).choose a : ℤ) * p.eval (a : ℤ) =
        ∑ a ∈ Finset.range (e + 1),
          (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * q.eval (a : ℤ) := by
      have h1 : ∑ a ∈ Finset.range (e + 2),
            (-1 : ℤ) ^ (e + 1 - a) * ((e + 1).choose a : ℤ) * p.eval (a : ℤ) =
          (-1 : ℤ) ^ (e + 1) * p.eval 0 +
          ∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * ((e.choose a : ℤ) + (e.choose (a + 1) : ℤ)) *
              p.eval ((a + 1 : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
      have h2 : ∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * (e.choose (a + 1) : ℤ) * p.eval ((a + 1 : ℕ) : ℤ) +
          (-1 : ℤ) ^ (e + 1) * p.eval 0 =
          - ∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * p.eval (a : ℤ) := by
        have htail : ∑ a ∈ Finset.range (e + 1),
              (-1 : ℤ) ^ (e - a) * (e.choose (a + 1) : ℤ) * p.eval ((a + 1 : ℕ) : ℤ) =
            ∑ a ∈ Finset.range e,
              (-1 : ℤ) ^ (e - a) * (e.choose (a + 1) : ℤ) * p.eval ((a + 1 : ℕ) : ℤ) := by
          rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self e)]
          simp
        rw [htail, Finset.sum_range_succ' (fun a => (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) *
            p.eval (a : ℤ)) e]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.cast_zero,
          neg_add, pow_succ]
        have hneg : -(∑ k ∈ Finset.range e,
              (-1 : ℤ) ^ (e - (k + 1)) * (e.choose (k + 1) : ℤ) * p.eval ((k + 1 : ℕ) : ℤ)) =
            ∑ k ∈ Finset.range e,
              (-1 : ℤ) ^ (e - k) * (e.choose (k + 1) : ℤ) * p.eval ((k + 1 : ℕ) : ℤ) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k < e := Finset.mem_range.mp hk
          have hsub : e - k = (e - (k + 1)) + 1 := by omega
          rw [hsub, pow_succ]
          ring
        rw [hneg]
        ring
      rw [h1]
      have h3 : ∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * ((e.choose a : ℤ) + (e.choose (a + 1) : ℤ)) *
              p.eval ((a + 1 : ℕ) : ℤ) =
          (∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * p.eval ((a + 1 : ℕ) : ℤ)) +
          ∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * (e.choose (a + 1) : ℤ) * p.eval ((a + 1 : ℕ) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [h3]
      have h4 : ∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * q.eval (a : ℤ) =
          (∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * p.eval ((a + 1 : ℕ) : ℤ)) -
          ∑ a ∈ Finset.range (e + 1),
            (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * p.eval (a : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hq_eval, Nat.cast_add, Nat.cast_one]
        ring
      linarith
    rw [hsplit, ih q hq_deg_coeff.1, hq_deg_coeff.2, Nat.factorial_succ, Nat.cast_mul]
    ring

private theorem forward_diff_pow (e k : ℕ) (hk : k ≤ e) :
    ∑ a ∈ Finset.range (e + 1),
      (-1 : ℤ) ^ (e - a) * (e.choose a : ℤ) * (a : ℤ) ^ k =
      if k = e then (e.factorial : ℤ) else 0 := by
  have h := forward_diff_poly e (Polynomial.X ^ k) (by simp [hk])
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.coeff_X_pow] at h
  rw [h]
  by_cases hke : k = e
  · subst hke; simp
  · have hne : e ≠ k := Ne.symm hke
    simp [hke, hne]

private theorem card_fiber_counts_mul_prod_factorial {n D : ℕ} (e : Fin n → ℕ)
    (he : ∑ i : Fin n, e i = D) :
    (Finset.univ.filter fun f : Fin D → Fin n =>
      ∀ i : Fin n, (Finset.univ.filter fun t : Fin D => f t = i).card = e i).card *
      (∏ i : Fin n, (e i).factorial) = D.factorial := by
  classical
  set target := Finset.univ.filter fun f : Fin D → Fin n =>
    ∀ i : Fin n, (Finset.univ.filter fun t : Fin D => f t = i).card = e i
  have hcard_sigma : Fintype.card (Σ i : Fin n, Fin (e i)) = D := by
    simp [Fintype.card_sigma, he]
  have hcard_equiv : Fintype.card (Fin D ≃ Σ i : Fin n, Fin (e i)) = D.factorial := by
    let eq0 : Fin D ≃ Σ i : Fin n, Fin (e i) := Fintype.equivOfCardEq (by simp [hcard_sigma])
    calc Fintype.card (Fin D ≃ Σ i : Fin n, Fin (e i))
        = Fintype.card (Equiv.Perm (Fin D)) :=
          Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin D)) eq0.symm)
      _ = D.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  let proj : (Fin D ≃ Σ i : Fin n, Fin (e i)) → (Fin D → Fin n) := fun σ t => (σ t).1
  have hmaps : ∀ σ : Fin D ≃ Σ i : Fin n, Fin (e i), proj σ ∈ target := fun σ => by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin (e i))))
      (fun t ht => cast (congrArg (fun k => Fin (e k)) (Finset.mem_filter.mp ht).2) (σ t).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
    · intro t₁ ht₁ t₂ ht₂ h
      apply σ.injective
      exact Sigma.ext ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)
        ((cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _)))
    · intro y _
      refine ⟨σ.symm ⟨i, y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      have hcast : ∀ (p : Σ k : Fin n, Fin (e k)) (hp : p = ⟨i, y⟩),
          cast (congrArg (fun k => Fin (e k)) (congrArg Sigma.fst hp)) p.2 = y := by
        rintro _ rfl; rfl
      exact hcast (σ (σ.symm ⟨i, y⟩)) (σ.apply_symm_apply _)
  have hfiber : ∀ f ∈ target,
      (Finset.univ.filter fun σ : Fin D ≃ Σ i : Fin n, Fin (e i) => proj σ = f).card =
        ∏ i : Fin n, (e i).factorial := by
    intro f hf
    have hfi : ∀ i : Fin n, (Finset.univ.filter fun t : Fin D => f t = i).card = e i :=
      (Finset.mem_filter.mp hf).2
    let eqv : { σ : Fin D ≃ Σ i : Fin n, Fin (e i) // proj σ = f } ≃
        (∀ i : Fin n, { t : Fin D // f t = i } ≃ Fin (e i)) :=
      { toFun := fun ⟨σ, hσ⟩ i =>
          { toFun := fun ⟨t, ht⟩ =>
              cast (congrArg (fun k => Fin (e k)) (by simpa [proj, ← hσ] using ht)) (σ t).2
            invFun := fun y => ⟨σ.symm ⟨i, y⟩, by rw [← hσ]; simp [proj]⟩
            left_inv := fun ⟨t, ht⟩ => Subtype.ext <| by
              apply σ.injective
              rw [Equiv.apply_symm_apply]
              exact Sigma.ext (by simpa [proj, ← hσ] using ht.symm) (cast_heq _ _)
            right_inv := fun y => by
              have hcast : ∀ (p : Σ k : Fin n, Fin (e k)) (hp : p = ⟨i, y⟩),
                  cast (congrArg (fun k => Fin (e k)) (congrArg Sigma.fst hp)) p.2 = y := by
                rintro _ rfl; rfl
              exact hcast (σ (σ.symm ⟨i, y⟩)) (σ.apply_symm_apply _) }
        invFun := fun g =>
          ⟨{ toFun := fun t => ⟨f t, g (f t) ⟨t, rfl⟩⟩
             invFun := fun ⟨i, y⟩ => ((g i).symm y).1
             left_inv := fun t => by simp
             right_inv := fun ⟨i, y⟩ => by
               dsimp only
               rcases hgi : (g i).symm y with ⟨t, ht⟩
               have happ : g i ⟨t, ht⟩ = y := by
                 rw [← hgi]; exact Equiv.apply_symm_apply (g i) y
               subst ht
               exact Sigma.ext rfl (heq_of_eq happ) },
           funext fun _ => rfl⟩
        left_inv := fun ⟨σ, hσ⟩ => Subtype.ext <| Equiv.ext fun t => by
          dsimp
          have h1 : (σ t).1 = f t := congrFun hσ t
          exact Sigma.ext h1.symm (cast_heq _ _)
        right_inv := fun g => funext fun i => Equiv.ext fun ⟨t, ht⟩ => by
          cases ht; rfl }
    rw [← Fintype.card_subtype]
    calc Fintype.card { σ : Fin D ≃ Σ i : Fin n, Fin (e i) // proj σ = f }
        = Fintype.card (∀ i : Fin n, { t : Fin D // f t = i } ≃ Fin (e i)) :=
          Fintype.card_congr eqv
      _ = ∏ i : Fin n, Fintype.card ({ t : Fin D // f t = i } ≃ Fin (e i)) := Fintype.card_pi
      _ = ∏ i : Fin n, (e i).factorial := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hcard_sub : Fintype.card { t : Fin D // f t = i } = e i := by
            rw [Fintype.card_subtype]; exact hfi i
          let eqi : { t : Fin D // f t = i } ≃ Fin (e i) :=
            Fintype.equivOfCardEq (by simp [hcard_sub])
          calc Fintype.card ({ t : Fin D // f t = i } ≃ Fin (e i))
              = Fintype.card (Equiv.Perm (Fin (e i))) :=
                Fintype.card_congr (Equiv.equivCongr eqi (Equiv.refl (Fin (e i))))
            _ = (e i).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := proj) (s := Finset.univ) (t := target)
    (fun σ _ => hmaps σ)
  rw [Finset.card_univ, hcard_equiv] at hsum
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

/-- Explicit rational scalar weight in Fischer's identity for exponent vector `e` and grid point
`a`. -/
@[expose] def fischerCoeff {n : ℕ} (e : Fin n → ℕ) (a : Fin n → ℕ) : ℚ :=
  let D := ∑ i : Fin n, e i
  let num : ℤ := (-1 : ℤ) ^ (∑ i : Fin n, (e i - a i)) * ∏ i : Fin n, ((e i).choose (a i) : ℤ)
  Rat.divInt num (D.factorial : ℤ)

/-- Binary bit-length bound for `fischerCoeff e a`: at most `(D + 1) ^ 2` where `D = ∑ i, e i`. -/
theorem natSize_fischerCoeff_le {n : ℕ} (e : Fin n → ℕ) (a : Fin n → ℕ) :
    Nat.size (max (fischerCoeff e a).num.natAbs (fischerCoeff e a).den) ≤
      (∑ i : Fin n, e i + 1) ^ 2 := by
  set D := ∑ i : Fin n, e i
  rw [Nat.size_le, max_lt_iff]
  have hnum : ((-1 : ℤ) ^ (∑ i : Fin n, (e i - a i)) *
      ∏ i : Fin n, ((e i).choose (a i) : ℤ)).natAbs < 2 ^ ((D + 1) ^ 2) := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
    have hprod : (∏ i : Fin n, ((e i).choose (a i) : ℤ)).natAbs ≤ 2 ^ D := by
      have h1 : (∏ i : Fin n, ((e i).choose (a i) : ℤ)).natAbs =
          ∏ i : Fin n, (e i).choose (a i) := by
        rw [← Nat.cast_prod, Int.natAbs_natCast]
      rw [h1]
      calc ∏ i : Fin n, (e i).choose (a i)
          ≤ ∏ i : Fin n, 2 ^ (e i) := Finset.prod_le_prod fun i _ => by
              by_cases ha : a i ≤ e i
              · exact (Finset.single_le_sum (f := fun k => (e i).choose k)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))).trans_eq
                  (Nat.sum_range_choose (e i))
              · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
        _ = 2 ^ D := by rw [Finset.prod_pow_eq_pow_sum]
    exact hprod.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))
  have hden : ((D.factorial : ℤ)).natAbs < 2 ^ ((D + 1) ^ 2) := by
    rw [Int.natAbs_natCast]
    have hfact : D.factorial ≤ D ^ D := Nat.factorial_le_pow D
    have hpow : D ^ D ≤ (2 ^ D) ^ D := Nat.pow_le_pow_left Nat.lt_two_pow_self.le D
    rw [← pow_mul] at hpow
    exact (hfact.trans hpow).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))
  have hne : (D.factorial : ℤ) ≠ 0 := by positivity
  exact ⟨(Rat.natAbs_num_divInt_le _ _ hne).trans_lt hnum,
    (Rat.den_divInt_le _ _ hne).trans_lt hden⟩

/-- Fischer's identity over any field $F$ where $(D! : F) \neq 0$: every monomial
$\prod_i x_i^{e_i}$ of total degree $D = \sum_i e_i$ is an explicit linear combination of
$\prod_i (e_i + 1)$ $D$-th powers of homogeneous linear forms. -/
theorem fischer_identity {F : Type*} [Field F] {n D : ℕ} (e : Fin n → ℕ)
    (he : ∑ i : Fin n, e i = D) (hchar : (D.factorial : F) ≠ 0) :
    ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ e i =
      ∑ a ∈ Fintype.piFinset (fun i : Fin n => Finset.range (e i + 1)),
        C (((-1 : ℤ) ^ (∑ i : Fin n, (e i - a i)) *
            ∏ i : Fin n, ((e i).choose (a i) : ℤ) : ℤ) / (D.factorial : F)) *
          (∑ i : Fin n, C (a i : F) * X i) ^ D := by
  classical
  set S := Fintype.piFinset (fun i : Fin n => Finset.range (e i + 1))
  suffices hmul : C (D.factorial : F) * ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ e i =
      ∑ a ∈ S,
        C (((-1 : ℤ) ^ (∑ i : Fin n, (e i - a i)) *
            ∏ i : Fin n, ((e i).choose (a i) : ℤ) : ℤ) : F) *
          (∑ i : Fin n, C (a i : F) * X i) ^ D by
    calc ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ e i
        = C ((D.factorial : F)⁻¹) *
            (C (D.factorial : F) * ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ e i) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hchar, map_one, one_mul]
      _ = C ((D.factorial : F)⁻¹) * _ := by rw [hmul]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
  have hexp : ∀ a : Fin n → ℕ,
      (∑ i : Fin n, C (a i : F) * (X i : MvPolynomial (Fin n) F)) ^ D =
        ∑ f : Fin D → Fin n,
          C (∏ i : Fin n, (a i : F) ^ (Finset.univ.filter fun t : Fin D => f t = i).card) *
          ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^
            (Finset.univ.filter fun t : Fin D => f t = i).card := fun a => by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, ← Finset.prod_fiberwise_of_maps_to
      (g := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
      ← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2], Finset.prod_const]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2], Finset.prod_const]
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin D → Fin n,
      ∑ a ∈ S,
        C (((-1 : ℤ) ^ (∑ i : Fin n, (e i - a i)) *
            ∏ i : Fin n, ((e i).choose (a i) : ℤ) : ℤ) : F) *
          (C (∏ i : Fin n, (a i : F) ^ (Finset.univ.filter fun t : Fin D => f t = i).card) *
            ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^
              (Finset.univ.filter fun t : Fin D => f t = i).card) =
        if (∀ i : Fin n, (Finset.univ.filter fun t : Fin D => f t = i).card = e i) then
          C ((∏ i : Fin n, (e i).factorial : ℕ) : F) *
            ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ e i
        else 0 := by
    intro f
    set k : Fin n → ℕ := fun i => (Finset.univ.filter fun t : Fin D => f t = i).card
    have hksum : ∑ i : Fin n, k i = D := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [k] using hcard.symm
    have hcoeff_sum :
        ∑ a ∈ S,
          C (((-1 : ℤ) ^ (∑ i : Fin n, (e i - a i)) *
              ∏ i : Fin n, ((e i).choose (a i) : ℤ) : ℤ) : F) *
            (C (∏ i : Fin n, (a i : F) ^ k i) *
              ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ k i) =
        C ((∏ i : Fin n, ∑ a ∈ Finset.range (e i + 1),
              (-1 : ℤ) ^ (e i - a) * ((e i).choose a : ℤ) * (a : ℤ) ^ k i : ℤ) : F) *
          ∏ i : Fin n, (X i : MvPolynomial (Fin n) F) ^ k i := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      congr 1
      have hprod_sum :
          (∏ i : Fin n, ∑ a ∈ Finset.range (e i + 1),
              (-1 : ℤ) ^ (e i - a) * ((e i).choose a : ℤ) * (a : ℤ) ^ k i) =
            ∑ a ∈ S, (-1 : ℤ) ^ (∑ i : Fin n, (e i - a i)) *
              (∏ i : Fin n, ((e i).choose (a i) : ℤ)) * ∏ i : Fin n, (a i : ℤ) ^ k i := by
        rw [Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      rw [hprod_sum, Int.cast_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← map_mul]
      congr 1
      push_cast
      ring
    rw [hcoeff_sum]
    split_ifs with hke
    · have hke' : ∀ i : Fin n, k i = e i := hke
      have hprod_val : (∏ i : Fin n, ∑ a ∈ Finset.range (e i + 1),
            (-1 : ℤ) ^ (e i - a) * ((e i).choose a : ℤ) * (a : ℤ) ^ k i) =
          ∏ i : Fin n, ((e i).factorial : ℤ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hke' i, forward_diff_pow (e i) (e i) le_rfl]
        simp
      rw [hprod_val]
      simp only [hke', ← Nat.cast_prod, Int.cast_natCast]
    · push Not at hke
      obtain ⟨i₀, hi₀⟩ := hke
      have hlt : ∃ i : Fin n, k i < e i := by
        by_contra hall
        push Not at hall
        have heq_all : ∀ i ∈ (Finset.univ : Finset (Fin n)), k i = e i := by
          have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin n)), e i =
              ∑ i ∈ (Finset.univ : Finset (Fin n)), k i := he.trans hksum.symm
          exact fun i hi => ((Finset.sum_eq_sum_iff_of_le (fun j _ => hall j)).mp hsum_eq i hi).symm
        exact hi₀ (heq_all i₀ (Finset.mem_univ _))
      obtain ⟨j, hj⟩ := hlt
      have hzero : ∑ a ∈ Finset.range (e j + 1),
          (-1 : ℤ) ^ (e j - a) * ((e j).choose a : ℤ) * (a : ℤ) ^ k j = 0 := by
        rw [forward_diff_pow (e j) (k j) hj.le,
          ite_eq_right_iff.mpr fun h => absurd h (Nat.ne_of_lt hj)]
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hzero, Int.cast_zero, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun f _ => hinner f, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← map_natCast C, ← map_mul, ← Nat.cast_mul,
    card_fiber_counts_mul_prod_factorial e he]

/-- Fischer's identity over `ℚ` substituted into arbitrary polynomials `g : Fin m → MvPolynomial
(Fin n) ℚ`. -/
theorem fischer_prod_pow {m n D : ℕ} (g : Fin m → MvPolynomial (Fin n) ℚ) (e : Fin m → ℕ)
    (he : ∑ i : Fin m, e i = D) :
    ∏ i : Fin m, g i ^ e i =
      ∑ a ∈ Fintype.piFinset (fun i : Fin m => Finset.range (e i + 1)),
        C (fischerCoeff e a) * (∑ i : Fin m, C (a i : ℚ) * g i) ^ D := by
  have hchar : (D.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D)
  have hid := congrArg (MvPolynomial.aeval g) (fischer_identity (F := ℚ) e he hchar)
  simp only [map_prod, map_pow, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq] at hid
  rw [hid]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  simp only [fischerCoeff, he, Rat.divInt_eq_div, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_prod, Int.cast_natCast]

end CslibFrontier.Computability.Circuit.Arithmetic.Waring

end
