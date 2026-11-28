module

public import Mathlib.Algebra.MvPolynomial.CommRing
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Low Hamming Weight Hitting Sets for Low-Degree Multivariate Polynomials

This module constructs the computable low Hamming weight hitting set over $\mathbb{Q}^n$ consisting
of all vectors with entries in $\{0, 1, \dots, B\}$ and Hamming weight at most $k$, and proves its
exact cardinality formula, polynomial upper bound $(1 + n B)^k$, and hitting-set property for every
nonzero $n$-variate rational polynomial of total degree at most $d$ (and more generally any nonzero
polynomial of degree at most $D$ whose support contains a monomial supported on at most $k$
variables).

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.lowHammingVectors`: computable list of
  all vectors in $\{0, 1, \dots, B\}^n$ of Hamming weight at most $k$.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.lowHammingWeightSet`: specialization
  with $B = k = d$, hitting every nonzero $n$-variate polynomial of total degree at most $d$.

## Main results

* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.mem_lowHammingVectors_iff`:
  characterization of membership by coordinate bounds and Hamming weight.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.lowHammingVectors_length`: exact
  cardinality $\sum_{j=0}^{k} \binom{n}{j} B^j$.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.lowHammingVectors_length_le`: upper
  bound $(1 + n B)^k$.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.exists_eval_ne_zero_lowHammingVectors`:
  hitting-set property for polynomials of total degree at most $D$ possessing a $k$-sparse monomial.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.isHittingSet_lowHammingWeightSet`:
  hitting-set property for all nonzero $n$-variate rational polynomials of total degree at most $d$.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.HittingSet

open Finset MvPolynomial

/-- Computable list of all vectors `Fin m → ℚ` with entries in `{0, 1, ..., B}` and Hamming weight
at most `k`. -/
@[expose] def lowHammingVectors (B : ℕ) : (m : ℕ) → (k : ℕ) → List (Fin m → ℚ)
  | 0, _ => [Fin.elim0]
  | _ + 1, 0 => [fun _ => 0]
  | m + 1, k + 1 =>
      let zeros := (lowHammingVectors B m (k + 1)).map fun v => Fin.cons (0 : ℚ) v
      let nonzeros := (List.range B).flatMap fun c =>
        (lowHammingVectors B m k).map fun v => Fin.cons ((c + 1 : ℕ) : ℚ) v
      zeros ++ nonzeros

/-- Computable low Hamming weight hitting set for degree-`≤ d` polynomials in `n` variables. -/
@[expose] def lowHammingWeightSet (n d : ℕ) : List (Fin n → ℚ) :=
  lowHammingVectors d n d

/-- Characterization of membership in `lowHammingVectors B n k`. -/
theorem mem_lowHammingVectors_iff :
    ∀ {B n k : ℕ} {v : Fin n → ℚ},
      v ∈ lowHammingVectors B n k ↔
        (∀ i : Fin n, ∃ c : ℕ, c ≤ B ∧ v i = (c : ℚ)) ∧
        (Finset.univ.filter fun i : Fin n => v i ≠ 0).card ≤ k
  | B, 0, k, v => by
      simp only [lowHammingVectors, List.mem_singleton, Finset.univ_eq_empty,
        Finset.filter_empty, Finset.card_empty, Nat.zero_le, and_true]
      exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | B, m + 1, 0, v => by
      simp only [lowHammingVectors, List.mem_singleton, Nat.le_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff, Finset.mem_univ, forall_true_left, not_not]
      constructor
      · rintro rfl; exact ⟨fun _ => ⟨0, Nat.zero_le _, rfl⟩, fun _ => rfl⟩
      · rintro ⟨_, h0⟩; exact funext h0
  | B, m + 1, k + 1, v => by
      simp only [lowHammingVectors, List.mem_append, List.mem_map, List.mem_flatMap,
        List.mem_range]
      have hcard_cons : ∀ (a : ℚ) (w : Fin m → ℚ),
          (Finset.univ.filter fun i : Fin (m + 1) =>
            (Fin.cons a w : Fin (m + 1) → ℚ) i ≠ 0).card =
            (if a = 0 then 0 else 1) + (Finset.univ.filter fun i : Fin m => w i ≠ 0).card := by
        intro a w
        have hbij : (Finset.univ.filter fun i : Fin (m + 1) =>
            (Fin.cons a w : Fin (m + 1) → ℚ) i ≠ 0).card =
            (if a ≠ 0 then 1 else 0) + (Finset.univ.filter fun i : Fin m => w i ≠ 0).card := by
          have hunion : (Finset.univ.filter fun i : Fin (m + 1) =>
              (Fin.cons a w : Fin (m + 1) → ℚ) i ≠ 0) =
              (if a ≠ 0 then ({0} : Finset (Fin (m + 1))) else ∅) ∪
              (Finset.univ.filter fun i : Fin m => w i ≠ 0).map
                ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext i
            refine Fin.cases ?_ (fun j => ?_) i
            · split_ifs with ha <;> simp [ha]
            · split_ifs with ha <;> simp [Fin.succ_ne_zero]
          have hdisj : Disjoint
              (if a ≠ 0 then ({0} : Finset (Fin (m + 1))) else ∅)
              ((Finset.univ.filter fun i : Fin m => w i ≠ 0).map
                ⟨Fin.succ, Fin.succ_injective _⟩) := by
            split_ifs
            · simp [Fin.succ_ne_zero]
            · simp
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
          split_ifs <;> simp
        rw [hbij]
        by_cases ha : a = 0 <;> simp [ha]
      constructor
      · rintro (⟨w, hw, rfl⟩ | ⟨c, hc, w, hw, rfl⟩)
        · obtain ⟨hw_bd, hw_card⟩ := mem_lowHammingVectors_iff.mp hw
          refine ⟨fun i =>
            Fin.cases ⟨0, Nat.zero_le _, by simp⟩ (fun j => by simpa using hw_bd j) i, ?_⟩
          rw [hcard_cons]; simpa using hw_card
        · obtain ⟨hw_bd, hw_card⟩ := mem_lowHammingVectors_iff.mp hw
          refine ⟨fun i => Fin.cases ⟨c + 1, by omega, by simp⟩ (fun j => by simpa using hw_bd j) i,
            ?_⟩
          rw [hcard_cons]
          have hne : ((c + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
          simp only [hne, ↓reduceIte]
          omega
      · rintro ⟨hv_bd, hv_card⟩
        let w : Fin m → ℚ := fun j => v j.succ
        have hv_eq : v = Fin.cons (v 0) w := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        rw [hv_eq, hcard_cons] at hv_card
        by_cases h0 : v 0 = 0
        · left
          refine ⟨w, mem_lowHammingVectors_iff.mpr ⟨fun j => hv_bd j.succ, ?_⟩, ?_⟩
          · simp only [h0, ↓reduceIte, zero_add] at hv_card; exact hv_card
          · rw [← h0]; exact hv_eq.symm
        · right
          obtain ⟨c, hcB, hc_eq⟩ := hv_bd 0
          have hc_pos : 1 ≤ c := by
            by_contra hc0; apply h0; rw [hc_eq]
            have hc_z : c = 0 := by omega
            rw [hc_z]; simp
          refine ⟨c - 1, by omega, w, mem_lowHammingVectors_iff.mpr ⟨fun j => hv_bd j.succ, ?_⟩,
            ?_⟩
          · simp only [h0, ↓reduceIte] at hv_card; omega
          · have hcast : ((c - 1 + 1 : ℕ) : ℚ) = v 0 := by
              rw [Nat.sub_add_cancel hc_pos, ← hc_eq]
            rw [hcast]; exact hv_eq.symm

/-- Exact length formula for `lowHammingVectors B n k`. -/
theorem lowHammingVectors_length :
    ∀ B n k : ℕ, (lowHammingVectors B n k).length =
      ∑ j ∈ Finset.range (k + 1), n.choose j * B ^ j
  | B, 0, k => by
      simp only [lowHammingVectors, List.length_singleton]
      rw [Finset.sum_range_succ']
      simp [Nat.choose_zero_succ]
  | B, m + 1, 0 => by
      simp [lowHammingVectors]
  | B, m + 1, k + 1 => by
      simp only [lowHammingVectors, List.length_append, List.length_map, List.length_flatMap,
        List.map_const', List.sum_replicate, smul_eq_mul, List.length_range,
        lowHammingVectors_length B m (k + 1), lowHammingVectors_length B m k]
      rw [Finset.sum_range_succ' (fun j => (m + 1).choose j * B ^ j) (k + 1),
        Finset.sum_range_succ' (fun j => m.choose j * B ^ j) (k + 1), Finset.mul_sum]
      simp only [Nat.choose_zero_right, pow_zero, mul_one]
      have hcomb : (∑ j ∈ Finset.range (k + 1), m.choose (j + 1) * B ^ (j + 1)) +
          ∑ j ∈ Finset.range (k + 1), B * (m.choose j * B ^ j) =
          ∑ j ∈ Finset.range (k + 1), (m + 1).choose (j + 1) * B ^ (j + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, pow_succ']
        ring
      omega

/-- Upper bound `(lowHammingVectors B n k).length ≤ (1 + n * B) ^ k`. -/
theorem lowHammingVectors_length_le (B n k : ℕ) :
    (lowHammingVectors B n k).length ≤ (1 + n * B) ^ k := by
  rw [lowHammingVectors_length, add_comm 1 (n * B), add_pow]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch1 : n.choose j ≤ n ^ j := by
    have h1 : n.choose j ≤ n.descFactorial j := by
      have hf : 1 ≤ j.factorial := Nat.factorial_pos j
      nlinarith [Nat.descFactorial_eq_factorial_mul_choose n j]
    exact h1.trans (Nat.descFactorial_le_pow n j)
  have hch2 : 1 ≤ k.choose j := Nat.choose_pos hjk
  calc n.choose j * B ^ j ≤ n ^ j * B ^ j := Nat.mul_le_mul_right _ hch1
    _ = (n * B) ^ j := (mul_pow n B j).symm
    _ ≤ (n * B) ^ j * k.choose j := Nat.le_mul_of_pos_right _ hch2
    _ = (n * B) ^ j * 1 ^ (k - j) * k.choose j := by simp

private theorem totalDegree_C_mul_le {σ R : Type*} [CommSemiring R] (c : R)
    (p : MvPolynomial σ R) : (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

/-- General low-Hamming hitting lemma: if a nonzero polynomial `f` of total degree at most `D` has
a monomial in its support involving at most `k` variables, then `lowHammingVectors D n k` contains a
point where `f` does not vanish. -/
theorem exists_eval_ne_zero_lowHammingVectors {n D k : ℕ} {f : MvPolynomial (Fin n) ℚ}
    (hdeg : f.totalDegree ≤ D) {m₀ : Fin n →₀ ℕ} (hm₀ : m₀ ∈ f.support)
    (hcard : m₀.support.card ≤ k) :
    ∃ a ∈ lowHammingVectors D n k, MvPolynomial.eval a f ≠ 0 := by
  classical
  set S : Finset (Fin n) := m₀.support
  let fS : MvPolynomial S ℚ :=
    MvPolynomial.aeval (fun i : Fin n => if h : i ∈ S then X ⟨i, h⟩ else 0) f
  have hfS_coeff : fS.coeff (m₀.comapDomain Subtype.val Subtype.val_injective.injOn) =
      f.coeff m₀ := by
    conv_lhs =>
      rw [show fS = MvPolynomial.aeval (fun i : Fin n => if h : i ∈ S then X ⟨i, h⟩ else 0) f
        from rfl, ← f.support_sum_monomial_coeff, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m₀]
    · rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
      have hprod : ∏ i ∈ m₀.support,
          (if h : i ∈ S then (X ⟨i, h⟩ : MvPolynomial S ℚ) else 0) ^ m₀ i =
          monomial (m₀.comapDomain Subtype.val Subtype.val_injective.injOn) 1 := by
        rw [monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_bij (fun i hi => ⟨i, hi⟩) (fun i hi => by
            simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
            exact Finsupp.mem_support_iff.mp hi)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun ⟨i, hi⟩ hj => ⟨i, hi, rfl⟩)
          (fun i hi => by
            simp only [show i ∈ S from hi, ↓reduceDIte, Finsupp.comapDomain_apply])
      rw [hprod, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
    · intro s _ hsne
      rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
      by_cases hsub : s.support ⊆ S
      · have hprod : ∏ i ∈ s.support,
            (if h : i ∈ S then (X ⟨i, h⟩ : MvPolynomial S ℚ) else 0) ^ s i =
            monomial (s.comapDomain Subtype.val Subtype.val_injective.injOn) 1 := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod]
          refine Finset.prod_bij (fun i hi => ⟨i, hsub hi⟩) (fun i hi => by
              simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
              exact Finsupp.mem_support_iff.mp hi)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨i, hi⟩ hj => ⟨i, by
              simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hj
              exact Finsupp.mem_support_iff.mpr hj, rfl⟩)
            (fun i hi => by simp [hsub hi, Finsupp.comapDomain_apply])
        rw [hprod, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        have hne_c : s.comapDomain (Subtype.val : S → Fin n) Subtype.val_injective.injOn ≠
            m₀.comapDomain (Subtype.val : S → Fin n) Subtype.val_injective.injOn := by
          intro heq
          apply hsne
          ext i
          by_cases hi : i ∈ S
          · simpa [Finsupp.comapDomain_apply] using DFunLike.congr_fun heq ⟨i, hi⟩
          · have hs0 : s i = 0 := by
              by_contra h; exact hi (hsub (Finsupp.mem_support_iff.mpr h))
            have hm0 : m₀ i = 0 := by
              by_contra h; exact hi (Finsupp.mem_support_iff.mpr h)
            rw [hs0, hm0]
        simp [hne_c]
      · rw [Finset.not_subset] at hsub
        obtain ⟨i, hi_s, hi_notS⟩ := hsub
        have hsi : s i ≠ 0 := Finsupp.mem_support_iff.mp hi_s
        have hzero : ∏ j ∈ s.support,
            (if h : j ∈ S then (X ⟨j, h⟩ : MvPolynomial S ℚ) else 0) ^ s j = 0 :=
          Finset.prod_eq_zero hi_s (by simp [hi_notS, zero_pow hsi])
        rw [hzero, mul_zero]; simp
    · intro hnot; exact absurd hm₀ hnot
  have hfS_ne : fS ≠ 0 := by
    intro h0
    have := hfS_coeff
    rw [h0] at this
    simp only [AddMonoidAlgebra.coeff_zero] at this
    exact (MvPolynomial.mem_support_iff.mp hm₀) this.symm
  have hfS_deg : fS.totalDegree ≤ D := by
    have h1 : ∀ i : Fin n,
        (if h : i ∈ S then (X ⟨i, h⟩ : MvPolynomial S ℚ) else 0).totalDegree ≤ 1 := by
      intro i; split_ifs <;> simp
    dsimp only [fS]
    rw [← f.support_sum_monomial_coeff, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
    rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
    refine (totalDegree_C_mul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ s.support,
          ((if h : i ∈ S then (X ⟨i, h⟩ : MvPolynomial S ℚ) else 0) ^ s i).totalDegree
        ≤ ∑ i ∈ s.support,
            s i * (if h : i ∈ S then (X ⟨i, h⟩ : MvPolynomial S ℚ) else 0).totalDegree :=
          Finset.sum_le_sum fun i _ => MvPolynomial.totalDegree_pow _ _
      _ ≤ ∑ i ∈ s.support, s i * 1 := Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (h1 i)
      _ = s.degree := by simp [Finsupp.degree_apply]
      _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
      _ ≤ D := hdeg
  let T : Finset ℚ := (Finset.range (D + 1)).image fun c : ℕ => (c : ℚ)
  have hTcard : T.card = D + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  obtain ⟨b, hbT, hbeval⟩ := MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hfS_ne
    (S := T) (by omega)
  let a : Fin n → ℚ := fun i => if h : i ∈ S then b ⟨i, h⟩ else 0
  have ha_mem : a ∈ lowHammingVectors D n k := by
    rw [mem_lowHammingVectors_iff]
    constructor
    · intro i
      by_cases hi : i ∈ S
      · have hbi := hbT ⟨i, hi⟩
        simp only [T, Finset.mem_image, Finset.mem_range] at hbi
        obtain ⟨c, hc, hceq⟩ := hbi
        exact ⟨c, Nat.lt_succ_iff.mp hc, by simp [a, hi, hceq]⟩
      · exact ⟨0, Nat.zero_le _, by simp [a, hi]⟩
    · refine (Finset.card_le_card (t := S) fun i hi => ?_).trans hcard
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, a] at hi
      by_contra hnot
      simp [hnot] at hi
  have ha_eval : MvPolynomial.eval a f = MvPolynomial.eval b fS := by
    have hcomp : (MvPolynomial.eval b).comp
        (MvPolynomial.aeval (fun i : Fin n => if h : i ∈ S then X ⟨i, h⟩ else 0)).toRingHom =
        MvPolynomial.eval a :=
      MvPolynomial.ringHom_ext (fun r => by simp) fun i => by
        by_cases hi : i ∈ S <;> simp [a, hi]
    exact (RingHom.congr_fun hcomp f).symm
  exact ⟨a, ha_mem, by rw [ha_eval]; exact hbeval⟩

/-- Every nonzero `n`-variate rational polynomial of total degree at most `d` has a non-root in
`lowHammingWeightSet n d`. -/
theorem isHittingSet_lowHammingWeightSet {n d : ℕ} {f : MvPolynomial (Fin n) ℚ} (hf : f ≠ 0)
    (hdeg : f.totalDegree ≤ d) :
    ∃ a ∈ lowHammingWeightSet n d, MvPolynomial.eval a f ≠ 0 := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m₀, hm₀⟩ := hne
  have hcard : m₀.support.card ≤ d := by
    calc m₀.support.card = ∑ _i ∈ m₀.support, 1 := by simp
      _ ≤ ∑ i ∈ m₀.support, m₀ i := Finset.sum_le_sum fun i hi =>
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      _ = m₀.degree := rfl
      _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hm₀
      _ ≤ d := hdeg
  exact exists_eval_ne_zero_lowHammingVectors hdeg hm₀ hcard

end CslibFrontier.Computability.Circuit.Arithmetic.HittingSet

end
