module

public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudo-Quotients and Algebraic Divisibility Testing

This module defines univariate and multivariate pseudo-quotients via truncated geometric power
series and proves the exact equivalence between polynomial divisibility and polynomial identity
testing of the pseudo-remainder over any field `F`:

- `polyTrunc`: truncation of a univariate polynomial to degree at most `k`.
- `uniPseudoQuotient`, `mvPseudoQuotient`, `mvPseudoQuotientAt`: truncated power-series
  pseudo-quotients around the origin and around any nonvanishing point `α`.
- `div_testing_uni`, `div_testing`, `div_testing_at`: for nonzero polynomials `f, g` with
  `g(0) ≠ 0` (respectively `g(α) ≠ 0`), `g ∣ f` if and only if `f - PQuo(f, g) * g = 0`.
-/

public section

namespace CslibFrontier.Circuits.Arithmetic

open Finset MvPolynomial

/-- Truncate a univariate polynomial `p` to terms of degree at most `k`. -/
@[expose] noncomputable def polyTrunc {R : Type*} [Semiring R] (k : ℕ) (p : Polynomial R) :
    Polynomial R :=
  ∑ i ∈ range (k + 1), Polynomial.monomial i (p.coeff i)

@[simp] theorem coeff_polyTrunc {R : Type*} [Semiring R] (k : ℕ) (p : Polynomial R) (i : ℕ) :
    (polyTrunc k p).coeff i = if i ≤ k then p.coeff i else 0 := by
  rw [polyTrunc, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hi : i ≤ k
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le hi)) h
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hlt : b < k + 1 := mem_range.1 hb
    have hne : b ≠ i := by omega
    simp [hne]

theorem polyTrunc_eq_self {R : Type*} [Semiring R] {k : ℕ} {p : Polynomial R}
    (hp : p.natDegree ≤ k) : polyTrunc k p = p := by
  ext i
  rw [coeff_polyTrunc]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem polyTrunc_sub {R : Type*} [Ring R] (k : ℕ) (p q : Polynomial R) :
    polyTrunc k (p - q) = polyTrunc k p - polyTrunc k q := by
  ext i; simp only [coeff_polyTrunc, Polynomial.coeff_sub]; split_ifs <;> simp

/-- Multivariate pseudo-quotient of `f` by `g` expanded at the origin via the truncated geometric
series `(f / g(0)) · ∑_{i=0}^{deg f - deg g} (1 - g / g(0))^i`. -/
@[expose] noncomputable def mvPseudoQuotient {σ F : Type*} [Field F]
    (f g : MvPolynomial σ F) : MvPolynomial σ F :=
  let D := f.totalDegree
  let d := g.totalDegree
  let β := constantCoeff g
  let gTilde := 1 - C β⁻¹ * g
  if d ≤ D then
    truncateTotalDegree (D - d) (C β⁻¹ * f * ∑ i ∈ range (D - d + 1), gTilde ^ i)
  else 0

/-- Multivariate pseudo-quotient of `f` by `g` expanded around an arbitrary point `α`. -/
@[expose] noncomputable def mvPseudoQuotientAt {σ F : Type*} [Field F]
    (α : σ → F) (f g : MvPolynomial σ F) : MvPolynomial σ F :=
  shift (-α) (mvPseudoQuotient (shift α f) (shift α g))

/-- Univariate pseudo-quotient of `f` by `g` expanded at `0`. -/
@[expose] noncomputable def uniPseudoQuotient {F : Type*} [Field F]
    (f g : Polynomial F) : Polynomial F :=
  let D := f.natDegree
  let d := g.natDegree
  let β := g.coeff 0
  let gTilde := 1 - Polynomial.C β⁻¹ * g
  if d ≤ D then
    polyTrunc (D - d) (Polynomial.C β⁻¹ * f * ∑ i ∈ range (D - d + 1), gTilde ^ i)
  else 0

private theorem geom_sum_one_sub {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (1 - x) * ∑ i ∈ range (k + 1), x ^ i = 1 - x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private theorem coeff_pow_eq_zero_of_coeff_zero {R : Type*} [CommRing R] {p : Polynomial R}
    (hp : p.coeff 0 = 0) : ∀ (m i : ℕ), i < m → (p ^ m).coeff i = 0 := by
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    rw [pow_succ, Polynomial.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.1 hx
    by_cases h2 : x.2 = 0
    · rw [h2, hp, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private theorem polyTrunc_mul_eq_zero_of_coeff_lt {R : Type*} [CommRing R] (k : ℕ)
    {h r : Polynomial R} (hr : ∀ i ≤ k, r.coeff i = 0) :
    polyTrunc k (h * r) = 0 := by
  ext i
  rw [coeff_polyTrunc, Polynomial.coeff_zero]
  split_ifs with hi
  · rw [Polynomial.coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = i := Finset.mem_antidiagonal.1 hx
    rw [hr x.2 (by omega), mul_zero]
  · rfl

/-- Univariate divisibility testing via pseudo-quotients: for nonzero `f, g ∈ F[y]` with
`g(0) ≠ 0`, `g ∣ f` iff `f - uniPseudoQuotient f g * g = 0`. -/
theorem div_testing_uni {F : Type*} [Field F] {f g : Polynomial F}
    (hf : f ≠ 0) (hg : g ≠ 0) (hg0 : g.coeff 0 ≠ 0) :
    g ∣ f ↔ f - uniPseudoQuotient f g * g = 0 := by
  constructor
  · rintro ⟨h, hf_eq⟩
    have hh : h ≠ 0 := fun h0 => hf (by rw [hf_eq, h0, mul_zero])
    have hdeg : f.natDegree = g.natDegree + h.natDegree := by
      rw [hf_eq, Polynomial.natDegree_mul hg hh]
    have hle : g.natDegree ≤ f.natDegree := by omega
    have hK : f.natDegree - g.natDegree = h.natDegree := by omega
    set K := f.natDegree - g.natDegree
    set β := g.coeff 0
    set gTilde := 1 - Polynomial.C β⁻¹ * g
    have hgTilde0 : gTilde.coeff 0 = 0 := by
      simp [gTilde, β, inv_mul_cancel₀ hg0]
    have h1sub : 1 - gTilde = Polynomial.C β⁻¹ * g := by simp [gTilde]
    have hprod : Polynomial.C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i =
        h - h * gTilde ^ (K + 1) := by
      calc Polynomial.C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i
          = h * ((Polynomial.C β⁻¹ * g) * ∑ i ∈ range (K + 1), gTilde ^ i) := by
              rw [hf_eq]; ring
        _ = h * ((1 - gTilde) * ∑ i ∈ range (K + 1), gTilde ^ i) := by rw [← h1sub]
        _ = h * (1 - gTilde ^ (K + 1)) := by rw [geom_sum_one_sub]
        _ = h - h * gTilde ^ (K + 1) := by ring
    have hQ : uniPseudoQuotient f g = h := by
      unfold uniPseudoQuotient
      rw [ite_eq_left hle]
      change polyTrunc K (Polynomial.C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i) = h
      rw [hprod, polyTrunc_sub, polyTrunc_eq_self (by omega),
        polyTrunc_mul_eq_zero_of_coeff_lt K (fun i hi =>
          coeff_pow_eq_zero_of_coeff_zero hgTilde0 (K + 1) i (by omega)), sub_zero]
    rw [hQ, hf_eq, mul_comm, sub_self]
  · intro hsub
    refine ⟨uniPseudoQuotient f g, ?_⟩
    rw [mul_comm]
    exact sub_eq_zero.1 hsub

private theorem totalDegree_mul_eq_of_isDomain {σ R : Type*} [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  classical
  apply le_antisymm (totalDegree_mul p q)
  have hhp : homogeneousComponent p.totalDegree p ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support (p.support_nonempty.2 hp)
      (fun s => s.sum fun _ e => e)
    intro h0
    have hc := congrArg (fun r => r.coeff m) h0
    rw [coeff_homogeneousComponent] at hc
    have hmeq : m.degree = p.totalDegree := by
      rw [Finsupp.degree_apply, totalDegree, hdeg]; rfl
    rw [ite_eq_left hmeq] at hc
    exact (mem_support_iff.1 hm) hc
  have hhq : homogeneousComponent q.totalDegree q ≠ 0 := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup q.support (q.support_nonempty.2 hq)
      (fun s => s.sum fun _ e => e)
    intro h0
    have hc := congrArg (fun r => r.coeff m) h0
    rw [coeff_homogeneousComponent] at hc
    have hmeq : m.degree = q.totalDegree := by
      rw [Finsupp.degree_apply, totalDegree, hdeg]; rfl
    rw [ite_eq_left hmeq] at hc
    exact (mem_support_iff.1 hm) hc
  have hprod_ne : homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q ≠ 0 :=
    mul_ne_zero hhp hhq
  have hhom_eq : homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      homogeneousComponent p.totalDegree p * homogeneousComponent q.totalDegree q := by
    ext m
    rw [coeff_homogeneousComponent, coeff_mul]
    by_cases hm : m.degree = p.totalDegree + q.totalDegree
    · rw [ite_eq_left hm, coeff_mul]
      refine sum_congr rfl fun x hx => ?_
      have hdeg_sum : x.1.degree + x.2.degree = m.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      by_cases hx1 : p.coeff x.1 = 0
      · simp [hx1]
      by_cases hx2 : q.coeff x.2 = 0
      · simp [hx2]
      have hle1 : x.1.degree ≤ p.totalDegree := by
        rw [Finsupp.degree_apply]; exact le_totalDegree (mem_support_iff.2 hx1)
      have hle2 : x.2.degree ≤ q.totalDegree := by
        rw [Finsupp.degree_apply]; exact le_totalDegree (mem_support_iff.2 hx2)
      have heq1 : x.1.degree = p.totalDegree := by omega
      have heq2 : x.2.degree = q.totalDegree := by omega
      rw [ite_eq_left heq1, ite_eq_left heq2]
    · rw [ite_eq_right hm, coeff_mul]
      refine (sum_eq_zero fun x hx => ?_).symm
      have hdeg_sum : x.1.degree + x.2.degree = m.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
      split_ifs with h1 h2
      · exfalso; omega
      · simp
      · simp
      · simp
  obtain ⟨m, hm⟩ :=
    (homogeneousComponent (p.totalDegree + q.totalDegree) (p * q)).support_nonempty.2
      (hhom_eq ▸ hprod_ne)
  have hc_ne : (homogeneousComponent (p.totalDegree + q.totalDegree) (p * q)).coeff m ≠ 0 :=
    mem_support_iff.1 hm
  rw [coeff_homogeneousComponent] at hc_ne
  split_ifs at hc_ne with hdeg
  · calc p.totalDegree + q.totalDegree = m.degree := hdeg.symm
      _ = m.sum fun _ e => e := Finsupp.degree_apply m
      _ ≤ (p * q).totalDegree := le_totalDegree (mem_support_iff.2 hc_ne)
  · exact absurd rfl hc_ne

private theorem coeff_pow_eq_zero_of_constantCoeff_zero {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} (hp : constantCoeff p = 0) :
    ∀ (m : ℕ) (s : σ →₀ ℕ), s.degree < m → (p ^ m).coeff s = 0 := by
  classical
  intro m
  induction m with
  | zero => intro s hs; omega
  | succ m ih =>
    intro s hs
    rw [pow_succ, coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1.degree + x.2.degree = s.degree := by
      rw [← map_add, Finset.mem_antidiagonal.1 hx]
    by_cases h2 : x.2.degree = 0
    · have hx20 : x.2 = 0 := by
        ext i
        by_contra hi
        have hpos : 0 < x.2 i := Nat.pos_of_ne_zero hi
        have hle : x.2 i ≤ x.2.degree := by
          rw [Finsupp.degree_apply]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finsupp.mem_support_iff.2 hi)
        omega
      rw [hx20, ← constantCoeff_eq, hp, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private theorem truncateTotalDegree_mul_eq_zero_of_coeff_lt {σ R : Type*} [CommRing R] (k : ℕ)
    {h r : MvPolynomial σ R} (hr : ∀ s : σ →₀ ℕ, s.degree ≤ k → r.coeff s = 0) :
    truncateTotalDegree k (h * r) = 0 := by
  classical
  ext s
  rw [coeff_truncateTotalDegree]
  change (if s.degree ≤ k then (h * r).coeff s else 0) = 0
  split_ifs with hs
  · rw [coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1.degree + x.2.degree = s.degree := by
      rw [← map_add, Finset.mem_antidiagonal.1 hx]
    rw [hr x.2 (by omega), mul_zero]
  · rfl

/-- Multivariate divisibility testing via pseudo-quotients: for nonzero `f, g ∈ F[x]` with
`g(0) ≠ 0`, `g ∣ f` iff `f - mvPseudoQuotient f g * g = 0`. -/
theorem div_testing {σ F : Type*} [Field F] {f g : MvPolynomial σ F}
    (hf : f ≠ 0) (hg : g ≠ 0) (hg0 : constantCoeff g ≠ 0) :
    g ∣ f ↔ f - mvPseudoQuotient f g * g = 0 := by
  constructor
  · rintro ⟨h, hf_eq⟩
    have hh : h ≠ 0 := fun h0 => hf (by rw [hf_eq, h0, mul_zero])
    have hdeg : f.totalDegree = g.totalDegree + h.totalDegree := by
      rw [hf_eq, totalDegree_mul_eq_of_isDomain hg hh]
    have hle : g.totalDegree ≤ f.totalDegree := by omega
    have hK : f.totalDegree - g.totalDegree = h.totalDegree := by omega
    set K := f.totalDegree - g.totalDegree
    set β := constantCoeff g
    set gTilde := 1 - C β⁻¹ * g
    have hgTilde0 : constantCoeff gTilde = 0 := by
      simp [gTilde, β, inv_mul_cancel₀ hg0]
    have h1sub : 1 - gTilde = C β⁻¹ * g := by simp [gTilde]
    have hprod : C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i =
        h - h * gTilde ^ (K + 1) := by
      calc C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i
          = h * ((C β⁻¹ * g) * ∑ i ∈ range (K + 1), gTilde ^ i) := by
              rw [hf_eq]; ring
        _ = h * ((1 - gTilde) * ∑ i ∈ range (K + 1), gTilde ^ i) := by rw [← h1sub]
        _ = h * (1 - gTilde ^ (K + 1)) := by rw [geom_sum_one_sub]
        _ = h - h * gTilde ^ (K + 1) := by ring
    have hQ : mvPseudoQuotient f g = h := by
      unfold mvPseudoQuotient
      rw [ite_eq_left hle]
      change truncateTotalDegree K (C β⁻¹ * f * ∑ i ∈ range (K + 1), gTilde ^ i) = h
      rw [hprod]
      have hsub_tr : truncateTotalDegree K (h - h * gTilde ^ (K + 1)) =
          truncateTotalDegree K h - truncateTotalDegree K (h * gTilde ^ (K + 1)) := by
        simpa [truncateTotalDegreeₗ_apply] using map_sub (truncateTotalDegreeₗ (V := σ) (R := F) K)
          h (h * gTilde ^ (K + 1))
      rw [hsub_tr, truncateTotalDegree_eq_self (by omega),
        truncateTotalDegree_mul_eq_zero_of_coeff_lt K (fun s hs =>
          coeff_pow_eq_zero_of_constantCoeff_zero hgTilde0 (K + 1) s (by omega)), sub_zero]
    rw [hQ, hf_eq, mul_comm, sub_self]
  · intro hsub
    refine ⟨mvPseudoQuotient f g, ?_⟩
    rw [mul_comm]
    exact sub_eq_zero.1 hsub

/-- Divisibility testing around any nonvanishing point `α`: when `g(α) ≠ 0`, `g ∣ f` iff
`f - mvPseudoQuotientAt α f g * g = 0`. -/
theorem div_testing_at {σ F : Type*} [Field F] (α : σ → F) {f g : MvPolynomial σ F}
    (hf : f ≠ 0) (hg : g ≠ 0) (hgα : eval α g ≠ 0) :
    g ∣ f ↔ f - mvPseudoQuotientAt α f g * g = 0 := by
  have hshift_inj : Function.Injective (shift α : MvPolynomial σ F → MvPolynomial σ F) :=
    shift_injective (RingHom.injective (algebraMap F F)) α
  have hsf : shift α f ≠ 0 := fun h0 => hf (hshift_inj (h0.trans (map_zero _).symm))
  have hsg : shift α g ≠ 0 := fun h0 => hg (hshift_inj (h0.trans (map_zero _).symm))
  have hsg0 : constantCoeff (shift α g) ≠ 0 := by
    rw [constantCoeff_eq, coeff_zero_shift]
    exact hgα
  have hback : ∀ p : MvPolynomial σ F, shift (-α) (shift α p) = p := shift_neg_shift α
  have hdiv_iff : g ∣ f ↔ shift α g ∣ shift α f := by
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨shift α q, map_mul (shift α) g q⟩
    · rintro ⟨q, hq⟩
      refine ⟨shift (-α) q, ?_⟩
      have := congrArg (shift (-α)) hq
      rwa [map_mul, hback, hback] at this
  rw [hdiv_iff, div_testing hsf hsg hsg0]
  constructor
  · intro h0
    have := congrArg (shift (-α)) h0
    rw [map_sub, map_mul, map_zero, hback, hback] at this
    exact this
  · intro h0
    have := congrArg (shift α) h0
    rw [map_sub, map_mul, map_zero, mvPseudoQuotientAt] at this
    have hfwd : ∀ p : MvPolynomial σ F, shift α (shift (-α) p) = p := fun p => by
      have := shift_neg_shift (-α) p
      simpa using this
    rwa [hfwd] at this

end CslibFrontier.Circuits.Arithmetic

end
