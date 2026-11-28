module

public import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinear
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Set-Multilinear Degree-Reduction Encoding of Univariate Polynomials

This module formalizes the base-`m₁` set-multilinear encoding of univariate polynomials of degree
at most `d < m₁^c` into `c * m₁`-variate set-multilinear polynomials of total degree at most `c`,
together with its monomial evaluation curve and univariate pullback degree bounds.

## Main definitions

- `digitBase`: `j`-th base-`m₁` digit of a natural number.
- `setMultilinearMonomial`: basis monomial `∏_{j < c} X_{j, k_j}` encoding `Y^k`.
- `setMultilinearEncode`: linear map sending `P ∈ F[Y]^{≤ d}` to a set-multilinear polynomial
  over `Fin c × Fin m₁`.
- `evaluationCurve`: polynomial curve `λ ↦ (λ^{r · m₁^j})_{j, r}`.
- `pullbackCurve`: univariate pullback `Q ∘ evaluationCurve`.

## Main results

- `setMultilinearEncode_isSetMultilinear`: `setMultilinearEncode d c m₁ hm₁ P` satisfies
  `MvPolynomial.IsSetMultilinear Prod.fst Finset.univ`.
- `eval_setMultilinearEncode_evaluationCurve`: evaluating the encoded polynomial along
  `evaluationCurve c m₁ λ` recovers `P.eval λ`.
- `pullbackCurve_setMultilinearEncode`: `pullbackCurve` is a left inverse to
  `setMultilinearEncode` on polynomials of degree at most `d < m₁^c`.
- `natDegree_pullbackCurve_le`, `natDegree_pullbackCurve_le_four_mul`: univariate degree bounds
  `≤ c * (m₁ - 1) * m₁ ^ (c - 1)` and `≤ 4 * c * d` for pullbacks of total-degree-`≤ c`
  polynomials.
-/

public section

open scoped BigOperators

namespace CslibFrontier.Code

private lemma prod_pow_eq_pow_sum {α M : Type*} [CommMonoid M]
    (s : Finset α) (x : M) (e : α → ℕ) :
    (∏ i ∈ s, x ^ (e i)) = x ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, pow_add]

/-- The `j`-th base-`m₁` digit of `k : ℕ`: `⌊k / m₁^j⌋ mod m₁`. -/
def digitBase (m₁ k j : ℕ) : ℕ :=
  (k / m₁ ^ j) % m₁

/-- Truncated base-`m₁` expansion with remainder. -/
theorem base_expansion_with_rem (m₁ k : ℕ) (hm₁ : 0 < m₁) :
    ∀ c : ℕ, (∑ j ∈ Finset.range c, digitBase m₁ k j * m₁ ^ j) + (k / m₁ ^ c) * m₁ ^ c = k
  | 0 => by simp
  | c + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := base_expansion_with_rem m₁ k hm₁ c
    unfold digitBase
    have hdiv : k / (m₁ ^ c * m₁) = (k / m₁ ^ c) / m₁ :=
      (Nat.div_div_eq_div_mul k (m₁ ^ c) m₁).symm
    rw [hdiv]
    have hmod_div : (k / m₁ ^ c) % m₁ + m₁ * ((k / m₁ ^ c) / m₁) = k / m₁ ^ c :=
      Nat.mod_add_div (k / m₁ ^ c) m₁
    calc
      (∑ j ∈ Finset.range c, (k / m₁ ^ j) % m₁ * m₁ ^ j) +
          (k / m₁ ^ c) % m₁ * m₁ ^ c + ((k / m₁ ^ c) / m₁) * (m₁ ^ c * m₁)
          = (∑ j ∈ Finset.range c, (k / m₁ ^ j) % m₁ * m₁ ^ j) +
              ((k / m₁ ^ c) % m₁ + m₁ * ((k / m₁ ^ c) / m₁)) * m₁ ^ c := by ring
      _ = (∑ j ∈ Finset.range c, (k / m₁ ^ j) % m₁ * m₁ ^ j) + (k / m₁ ^ c) * m₁ ^ c := by
            rw [hmod_div]
      _ = k := ih

/-- Exact `c`-digit base-`m₁` expansion for `k < m₁^c`. -/
theorem base_expansion_sum {m₁ c k : ℕ} (hm₁ : 0 < m₁) (hk : k < m₁ ^ c) :
    ∑ j : Fin c, digitBase m₁ k j.val * m₁ ^ j.val = k := by
  have hdiv0 : k / m₁ ^ c = 0 := Nat.div_eq_zero_iff.mpr (Or.inr hk)
  have h := base_expansion_with_rem m₁ k hm₁ c
  rw [hdiv0, zero_mul, add_zero, ← Fin.sum_univ_eq_sum_range] at h
  exact h

/-- Set-multilinear monomial `∏_{j < c} X_{j, k_j}` encoding `Y^k` in base `m₁`. -/
noncomputable def setMultilinearMonomial {F : Type*} [CommSemiring F]
    (c m₁ : ℕ) (hm₁ : 0 < m₁) (k : ℕ) : MvPolynomial (Fin c × Fin m₁) F :=
  ∏ j : Fin c, MvPolynomial.X (j, ⟨digitBase m₁ k j.val, Nat.mod_lt _ hm₁⟩)

/-- Base-`m₁` set-multilinear degree-reduction encoding of a univariate polynomial. -/
noncomputable def setMultilinearEncode {F : Type*} [CommSemiring F]
    (d c m₁ : ℕ) (hm₁ : 0 < m₁) (P : Polynomial F) : MvPolynomial (Fin c × Fin m₁) F :=
  ∑ k ∈ Finset.range (d + 1), MvPolynomial.C (P.coeff k) * setMultilinearMonomial c m₁ hm₁ k

/-- Monomial evaluation curve `λ ↦ (λ^{r · m₁^j})_{j < c, r < m₁}`. -/
def evaluationCurve {F : Type*} [Monoid F] (c m₁ : ℕ) (lam : F) : (Fin c × Fin m₁) → F :=
  fun p ↦ lam ^ (p.2.val * m₁ ^ p.1.val)

@[simp]
theorem setMultilinearEncode_zero {F : Type*} [CommSemiring F] (d c m₁ : ℕ) (hm₁ : 0 < m₁) :
    setMultilinearEncode d c m₁ hm₁ (0 : Polynomial F) = 0 := by
  simp [setMultilinearEncode]

/-- Additivity of `setMultilinearEncode`. -/
theorem setMultilinearEncode_add {F : Type*} [CommSemiring F] (d c m₁ : ℕ) (hm₁ : 0 < m₁)
    (P Q : Polynomial F) :
    setMultilinearEncode d c m₁ hm₁ (P + Q) =
      setMultilinearEncode d c m₁ hm₁ P + setMultilinearEncode d c m₁ hm₁ Q := by
  unfold setMultilinearEncode
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_add, MvPolynomial.C_add, add_mul]

/-- Scalar homogeneity of `setMultilinearEncode`. -/
theorem setMultilinearEncode_smul {F : Type*} [CommSemiring F] (d c m₁ : ℕ) (hm₁ : 0 < m₁)
    (a : F) (P : Polynomial F) :
    setMultilinearEncode d c m₁ hm₁ (a • P) =
      MvPolynomial.C a * setMultilinearEncode d c m₁ hm₁ P := by
  unfold setMultilinearEncode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, MvPolynomial.C_mul, mul_assoc]

/-- Each basis monomial `setMultilinearMonomial` is set-multilinear across blocks `Prod.fst`. -/
theorem setMultilinearMonomial_isSetMultilinear {F : Type*} [CommSemiring F]
    (c m₁ : ℕ) (hm₁ : 0 < m₁) (k : ℕ) :
    MvPolynomial.IsSetMultilinear (Prod.fst : Fin c × Fin m₁ → Fin c) Finset.univ
      (setMultilinearMonomial (F := F) c m₁ hm₁ k) := by
  unfold setMultilinearMonomial
  have h := MvPolynomial.IsSetMultilinear.prod
    (blk := (Prod.fst : Fin c × Fin m₁ → Fin c))
    (T := fun j : Fin c ↦ ({j} : Finset (Fin c)))
    (f := fun j : Fin c ↦
      (MvPolynomial.X (j, ⟨digitBase m₁ k j.val, Nat.mod_lt _ hm₁⟩) :
        MvPolynomial (Fin c × Fin m₁) F))
    Finset.univ
    (fun i _ j _ hij ↦ Finset.disjoint_singleton.mpr hij)
    (fun j _ ↦ MvPolynomial.isSetMultilinear_X Prod.fst _)
  simpa using h

/-- `setMultilinearEncode d c m₁ hm₁ P` is set-multilinear across the `c` coordinate blocks. -/
theorem setMultilinearEncode_isSetMultilinear {F : Type*} [CommSemiring F]
    (d c m₁ : ℕ) (hm₁ : 0 < m₁) (P : Polynomial F) :
    MvPolynomial.IsSetMultilinear (Prod.fst : Fin c × Fin m₁ → Fin c) Finset.univ
      (setMultilinearEncode d c m₁ hm₁ P) := by
  unfold setMultilinearEncode
  refine MvPolynomial.IsSetMultilinear.sum (Finset.range (d + 1)) fun k _ ↦ ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact MvPolynomial.IsSetMultilinear.smul (P.coeff k)
    (setMultilinearMonomial_isSetMultilinear c m₁ hm₁ k)

/-- Total degree of `setMultilinearEncode d c m₁ hm₁ P` is at most `c`. -/
theorem setMultilinearEncode_totalDegree_le {F : Type*} [CommSemiring F]
    (d c m₁ : ℕ) (hm₁ : 0 < m₁) (P : Polynomial F) :
    (setMultilinearEncode d c m₁ hm₁ P).totalDegree ≤ c := by
  simpa using (setMultilinearEncode_isSetMultilinear d c m₁ hm₁ P).totalDegree_le

/-- Individual degree of every variable in `setMultilinearEncode d c m₁ hm₁ P` is at most `1`. -/
theorem setMultilinearEncode_degreeOf_le_one {F : Type*} [CommSemiring F]
    (d c m₁ : ℕ) (hm₁ : 0 < m₁) (P : Polynomial F) (v : Fin c × Fin m₁) :
    (setMultilinearEncode d c m₁ hm₁ P).degreeOf v ≤ 1 :=
  (setMultilinearEncode_isSetMultilinear d c m₁ hm₁ P).degreeOf_le_one v

/-- Evaluating `setMultilinearMonomial c m₁ hm₁ k` along `evaluationCurve c m₁ lam` gives
`lam^k`. -/
theorem eval_setMultilinearMonomial_evaluationCurve {F : Type*} [CommSemiring F]
    {c m₁ k : ℕ} (hm₁ : 0 < m₁) (hk : k < m₁ ^ c) (lam : F) :
    MvPolynomial.eval (evaluationCurve c m₁ lam) (setMultilinearMonomial c m₁ hm₁ k) = lam ^ k := by
  unfold setMultilinearMonomial evaluationCurve
  rw [map_prod]
  simp only [MvPolynomial.eval_X]
  rw [prod_pow_eq_pow_sum, base_expansion_sum hm₁ hk]

/-- Evaluating `setMultilinearEncode d c m₁ hm₁ P` along `evaluationCurve c m₁ lam` equals
`P.eval lam` whenever `P.natDegree ≤ d < m₁^c`. -/
theorem eval_setMultilinearEncode_evaluationCurve {F : Type*} [CommSemiring F]
    {d c m₁ : ℕ} (hm₁ : 0 < m₁) (hd : d < m₁ ^ c)
    {P : Polynomial F} (hP : P.natDegree ≤ d) (lam : F) :
    MvPolynomial.eval (evaluationCurve c m₁ lam) (setMultilinearEncode d c m₁ hm₁ P) =
      P.eval lam := by
  unfold setMultilinearEncode
  rw [map_sum]
  have hterms : ∀ k ∈ Finset.range (d + 1),
      MvPolynomial.eval (evaluationCurve c m₁ lam)
        (MvPolynomial.C (P.coeff k) * setMultilinearMonomial c m₁ hm₁ k) =
      P.coeff k * lam ^ k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [map_mul, MvPolynomial.eval_C,
      eval_setMultilinearMonomial_evaluationCurve hm₁ (by omega) lam]
  rw [Finset.sum_congr rfl hterms]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]

/-- Univariate pullback `Q ∘ evaluationCurve c m₁`. -/
noncomputable def pullbackCurve {F : Type*} [CommSemiring F]
    (c m₁ : ℕ) (Q : MvPolynomial (Fin c × Fin m₁) F) : Polynomial F :=
  MvPolynomial.eval₂ Polynomial.C (fun p ↦ Polynomial.X ^ (p.2.val * m₁ ^ p.1.val)) Q

/-- Pointwise evaluation of `pullbackCurve c m₁ Q`. -/
theorem eval_pullbackCurve {F : Type*} [CommSemiring F]
    (c m₁ : ℕ) (Q : MvPolynomial (Fin c × Fin m₁) F) (lam : F) :
    (pullbackCurve c m₁ Q).eval lam = MvPolynomial.eval (evaluationCurve c m₁ lam) Q := by
  unfold pullbackCurve evaluationCurve
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add q₁ q₂ ih₁ ih₂ => simp [MvPolynomial.eval₂_add, ih₁, ih₂]
  | mul_X q p ih => simp [MvPolynomial.eval₂_mul, ih]

/-- `pullbackCurve` is a left inverse to `setMultilinearEncode` on `F[Y]^{≤ d}` (`d < m₁^c`). -/
theorem pullbackCurve_setMultilinearEncode {F : Type*} [CommSemiring F]
    {d c m₁ : ℕ} (hm₁ : 0 < m₁) (hd : d < m₁ ^ c)
    {P : Polynomial F} (hP : P.natDegree ≤ d) :
    pullbackCurve c m₁ (setMultilinearEncode d c m₁ hm₁ P) = P := by
  unfold pullbackCurve setMultilinearEncode
  change MvPolynomial.eval₂Hom Polynomial.C
      (fun p : Fin c × Fin m₁ ↦ Polynomial.X ^ (p.2.val * m₁ ^ p.1.val))
      (∑ k ∈ Finset.range (d + 1),
        MvPolynomial.C (P.coeff k) * setMultilinearMonomial c m₁ hm₁ k) = P
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      MvPolynomial.eval₂Hom Polynomial.C
        (fun p : Fin c × Fin m₁ ↦ Polynomial.X ^ (p.2.val * m₁ ^ p.1.val))
        (MvPolynomial.C (P.coeff k) * setMultilinearMonomial c m₁ hm₁ k) =
      Polynomial.monomial k (P.coeff k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    unfold setMultilinearMonomial
    rw [map_mul, MvPolynomial.eval₂Hom_C, map_prod]
    simp only [MvPolynomial.eval₂Hom_X']
    rw [prod_pow_eq_pow_sum, base_expansion_sum hm₁ (by omega),
      Polynomial.C_mul_X_pow_eq_monomial]
  rw [Finset.sum_congr rfl hterm, ← Polynomial.as_sum_range' P (d + 1) (Nat.lt_succ_of_le hP)]

/-- Degree bound for `pullbackCurve c m₁ Q` when `Q.totalDegree ≤ c`. -/
theorem natDegree_pullbackCurve_le {F : Type*} [CommSemiring F]
    {c m₁ : ℕ} {Q : MvPolynomial (Fin c × Fin m₁) F} (hQ : Q.totalDegree ≤ c) :
    (pullbackCurve c m₁ Q).natDegree ≤ c * (m₁ - 1) * m₁ ^ (c - 1) := by
  classical
  by_cases hc0 : c = 0
  · subst hc0
    have hsup : ∀ α ∈ Q.support, α = 0 := by
      intro α _
      ext ⟨j, _⟩
      exact j.elim0
    conv_lhs => unfold pullbackCurve; rw [MvPolynomial.as_sum Q]
    change (MvPolynomial.eval₂Hom Polynomial.C _ _).natDegree ≤ _
    rw [map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
    rw [hsup α hα]
    simp
  · have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero hc0
    conv_lhs => unfold pullbackCurve; rw [MvPolynomial.as_sum Q]
    change (MvPolynomial.eval₂Hom Polynomial.C
      (fun p : Fin c × Fin m₁ ↦ Polynomial.X ^ (p.2.val * m₁ ^ p.1.val)) _).natDegree ≤ _
    rw [map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hpow : (∏ p : Fin c × Fin m₁,
        (Polynomial.X ^ (p.2.val * m₁ ^ p.1.val) : Polynomial F) ^ (α p)) =
        Polynomial.X ^ (∑ p : Fin c × Fin m₁, α p * (p.2.val * m₁ ^ p.1.val)) := by
      have h1 : ∀ p : Fin c × Fin m₁,
          ((Polynomial.X : Polynomial F) ^ (p.2.val * m₁ ^ p.1.val)) ^ (α p) =
          (Polynomial.X : Polynomial F) ^ (α p * (p.2.val * m₁ ^ p.1.val)) := fun p ↦ by
        rw [← pow_mul, mul_comm]
      simp_rw [h1]
      exact prod_pow_eq_pow_sum Finset.univ Polynomial.X
        (fun p : Fin c × Fin m₁ ↦ α p * (p.2.val * m₁ ^ p.1.val))
    rw [hpow, Polynomial.C_mul_X_pow_eq_monomial]
    refine le_trans (Polynomial.natDegree_monomial_le _) ?_
    have hterm_le : ∀ p : Fin c × Fin m₁,
        p.2.val * m₁ ^ p.1.val ≤ (m₁ - 1) * m₁ ^ (c - 1) := by
      rintro ⟨j, r⟩
      have hr : r.val ≤ m₁ - 1 := by omega
      by_cases hm0 : m₁ = 0
      · subst hm0; exact r.elim0
      · have hp_le : m₁ ^ j.val ≤ m₁ ^ (c - 1) :=
          Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm0) (by omega)
        exact Nat.mul_le_mul hr hp_le
    have hwt : (∑ p : Fin c × Fin m₁, α p) ≤ c := by
      have h1 : (α.sum fun _ e ↦ e) = ∑ p : Fin c × Fin m₁, α p :=
        Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)
      rw [← h1]
      exact le_trans (MvPolynomial.le_totalDegree hα) hQ
    calc
      (∑ p : Fin c × Fin m₁, α p * (p.2.val * m₁ ^ p.1.val))
          ≤ ∑ p : Fin c × Fin m₁, α p * ((m₁ - 1) * m₁ ^ (c - 1)) :=
            Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_left (α p) (hterm_le p)
      _ = (∑ p : Fin c × Fin m₁, α p) * ((m₁ - 1) * m₁ ^ (c - 1)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ c * ((m₁ - 1) * m₁ ^ (c - 1)) := Nat.mul_le_mul_right _ hwt
      _ = c * (m₁ - 1) * m₁ ^ (c - 1) := (Nat.mul_assoc _ _ _).symm

private lemma two_pow_pred_le_factorial : ∀ {i : ℕ}, 1 ≤ i → 2 ^ (i - 1) ≤ Nat.factorial i
  | 0, hi => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih : 2 ^ k ≤ Nat.factorial (k + 1) :=
      two_pow_pred_le_factorial (i := k + 1) (by omega)
    change 2 ^ (k + 1) ≤ Nat.factorial (k + 2)
    rw [pow_succ, Nat.factorial_succ]
    calc
      2 ^ k * 2 = 2 * 2 ^ k := Nat.mul_comm _ _
      _ ≤ (k + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (k + 2) * Nat.factorial (k + 1) := Nat.mul_le_mul_left _ ih

private lemma choose_mul_factorial_le_pow (n k : ℕ) : n.choose k * k.factorial ≤ n ^ k := by
  rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

private lemma succ_pow_le_three_mul_pow {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    (k + 1) ^ s ≤ 3 * k ^ s := by
  have hpos : 0 < 2 ^ (s - 1) := Nat.pos_of_ne_zero (by positivity)
  suffices hmul : 2 ^ (s - 1) * (k + 1) ^ s ≤ 2 ^ (s - 1) * (3 * k ^ s) from
    Nat.le_of_mul_le_mul_left hmul hpos
  rw [add_comm k 1, add_pow]
  simp only [one_pow, one_mul, Nat.cast_id, Finset.mul_sum]
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.sub_zero, mul_one]
  have hterm : ∀ i ∈ Finset.range s,
      2 ^ (s - 1) * (k ^ (s - (i + 1)) * s.choose (i + 1)) ≤ 2 ^ (s - 1 - i) * k ^ s := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hfac : 2 ^ i ≤ Nat.factorial (i + 1) :=
      two_pow_pred_le_factorial (i := i + 1) (by omega)
    have hch : s.choose (i + 1) * Nat.factorial (i + 1) ≤ k ^ (i + 1) :=
      le_trans (choose_mul_factorial_le_pow s (i + 1)) (Nat.pow_le_pow_left hsk (i + 1))
    have hcore : 2 ^ i * (k ^ (s - (i + 1)) * s.choose (i + 1)) ≤ k ^ s := by
      calc
        2 ^ i * (k ^ (s - (i + 1)) * s.choose (i + 1))
            = k ^ (s - (i + 1)) * (s.choose (i + 1) * 2 ^ i) := by ring
        _ ≤ k ^ (s - (i + 1)) * (s.choose (i + 1) * Nat.factorial (i + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hfac)
        _ ≤ k ^ (s - (i + 1)) * k ^ (i + 1) := Nat.mul_le_mul_left _ hch
        _ = k ^ (s - (i + 1) + (i + 1)) := (pow_add k _ _).symm
        _ = k ^ s := by congr 1; omega
    have hsplit : 2 ^ (s - 1) = 2 ^ (s - 1 - i) * 2 ^ i := by
      rw [← pow_add]; congr 1; omega
    calc
      2 ^ (s - 1) * (k ^ (s - (i + 1)) * s.choose (i + 1))
          = 2 ^ (s - 1 - i) * (2 ^ i * (k ^ (s - (i + 1)) * s.choose (i + 1))) := by
            rw [hsplit]; ring
      _ ≤ 2 ^ (s - 1 - i) * k ^ s := Nat.mul_le_mul_left _ hcore
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 ^ j + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hrefl : (∑ i ∈ Finset.range s, 2 ^ (s - 1 - i)) = ∑ j ∈ Finset.range s, 2 ^ j := by
    have hr := Finset.sum_range_reflect (fun j ↦ 2 ^ j) s
    simpa using hr
  have hsum_le : (∑ i ∈ Finset.range s, 2 ^ (s - 1) * (k ^ (s - (i + 1)) * s.choose (i + 1))) ≤
      (2 ^ s - 1) * k ^ s := by
    calc
      (∑ i ∈ Finset.range s, 2 ^ (s - 1) * (k ^ (s - (i + 1)) * s.choose (i + 1)))
          ≤ ∑ i ∈ Finset.range s, 2 ^ (s - 1 - i) * k ^ s := Finset.sum_le_sum hterm
      _ = (∑ i ∈ Finset.range s, 2 ^ (s - 1 - i)) * k ^ s := (Finset.sum_mul _ _ _).symm
      _ = (∑ j ∈ Finset.range s, 2 ^ j) * k ^ s := by rw [hrefl]
      _ = (2 ^ s - 1) * k ^ s := by
            have hg := hgeom s
            congr 1
            omega
  have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
    ring
  calc
    (∑ i ∈ Finset.range s, 2 ^ (s - 1) * (k ^ (s - (i + 1)) * s.choose (i + 1))) +
        2 ^ (s - 1) * k ^ s
        ≤ (2 ^ s - 1) * k ^ s + 2 ^ (s - 1) * k ^ s := Nat.add_le_add_right hsum_le _
    _ = (2 ^ s - 1 + 2 ^ (s - 1)) * k ^ s := (Nat.add_mul _ _ _).symm
    _ ≤ (3 * 2 ^ (s - 1)) * k ^ s := by
          apply Nat.mul_le_mul_right
          omega
    _ = 2 ^ (s - 1) * (3 * k ^ s) := by ring

/-- Pullback degree bound `(pullbackCurve c m₁ Q).natDegree ≤ 4 * c * d` when `2 ≤ c ≤ m₁`,
`(m₁ - 1)^c ≤ d`, and `Q.totalDegree ≤ c`. -/
theorem natDegree_pullbackCurve_le_four_mul {F : Type*} [CommSemiring F]
    {d c m₁ : ℕ} (hc2 : 2 ≤ c) (hcm : c ≤ m₁) (hd : (m₁ - 1) ^ c ≤ d)
    {Q : MvPolynomial (Fin c × Fin m₁) F} (hQ : Q.totalDegree ≤ c) :
    (pullbackCurve c m₁ Q).natDegree ≤ 4 * c * d := by
  have hbase := natDegree_pullbackCurve_le hQ
  have hm_eq : m₁ = (m₁ - 1) + 1 := by omega
  have hpow3 : m₁ ^ (c - 1) ≤ 3 * (m₁ - 1) ^ (c - 1) := by
    conv_lhs => rw [hm_eq]
    exact succ_pow_le_three_mul_pow (by omega) (by omega)
  have hpow_c : (m₁ - 1) * (m₁ - 1) ^ (c - 1) = (m₁ - 1) ^ c := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  calc
    (pullbackCurve c m₁ Q).natDegree
        ≤ c * (m₁ - 1) * m₁ ^ (c - 1) := hbase
    _ ≤ c * (m₁ - 1) * (3 * (m₁ - 1) ^ (c - 1)) := Nat.mul_le_mul_left _ hpow3
    _ = 3 * c * ((m₁ - 1) * (m₁ - 1) ^ (c - 1)) := by ring
    _ = 3 * c * (m₁ - 1) ^ c := by rw [hpow_c]
    _ ≤ 3 * c * d := Nat.mul_le_mul_left _ hd
    _ ≤ 4 * c * d := by
          have : 3 * c ≤ 4 * c := by omega
          exact Nat.mul_le_mul_right d this

end CslibFrontier.Code
