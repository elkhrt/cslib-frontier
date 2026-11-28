module
-- upstream: candidate

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density Hitting Set Generators and Polynomial Pseudorandom Generators

This module defines density hitting set generators (`IsPolyHSG`) and pseudorandom generators
(`IsPolyPRG`) for bounded-degree multivariate polynomials over fields, together with base-2 seed
length (`seedLength`), and develops their basic structural and existential theory.

## Main definitions

* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.seedLength`: base-2 seed length
  $\log_2 |S|$ of a finite seed space.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.IsPolyHSG`: a hitting set generator
  with density $1 - \delta$ for $n$-variate polynomials of total degree at most $d$.
* `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.IsPolyPRG`: an $\varepsilon$-PRG in
  statistical distance for $n$-variate polynomials of total degree at most $d$ over a finite field.

## Main results

* `IsPolyHSG.extension`: a hitting set generator with density $1 - \delta$ over a base field `F`
  remains a hitting set generator with the same degree and density over every extension field `K`.
* `exists_optimal_polyHSG_explicit` and `exists_optimal_polyHSG`: over any finite field of size
  $q \ge 16 d / \delta$, there exists a hitting set generator of density $1 - \delta$ for
  $n$-variate degree-$\le d$ polynomials with seed length
  $O(d \log_2(\max(n, 2)) + \log_2(1 / \delta) + 1)$.
* `schwartz_zippel_fraction`: real-valued Schwartz–Zippel vanishing fraction bound over finite
  fields.
* `dist_pmf_le_one`, `dist_uniform_eq_sum_posPart`, `dist_map_le`, `dist_prod_map_le`, and
  `map_uniformOfFintype_comp_equiv`: statistical-distance inequalities for finite `PMF`s.
-/

public section

namespace CslibFrontier.Computability.Circuit.Arithmetic.HittingSet

open scoped Cslib.Probability.PMF

/-! ### 1. Seed Length, Polynomial PRGs, and Density HSGs -/

/-- Base-2 seed length $\log_2 |S|$ of a finite seed space `S`. -/
@[expose] noncomputable def seedLength (S : Type*) [Fintype S] : ℝ :=
  Real.logb 2 (Fintype.card S : ℝ)

/-- Seed length of a product seed space is the sum of the component seed lengths. -/
theorem seedLength_prod (S T : Type*) [Fintype S] [Fintype T] [Nonempty S] [Nonempty T] :
    seedLength (S × T) = seedLength S + seedLength T := by
  unfold seedLength
  rw [Fintype.card_prod, Nat.cast_mul, Real.logb_mul
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- A map $G : S \to \mathbb{F}^n$ from a nonempty finite seed space $S$ is an $\varepsilon$-PRG
for $n$-variate polynomials of total degree at most $d$ over a finite field $\mathbb{F}$ if for
every such polynomial $f$, the pushforward distributions $f(G(\mathbf{U}_S))$ and
$f(\mathbf{U}_{\mathbb{F}^n})$ have statistical distance at most $\varepsilon$. -/
@[expose] def IsPolyPRG {F : Type*} [Field F] [Fintype F] {S : Type*} [Fintype S] [Nonempty S]
    (n d : ℕ) (ε : ℝ) (G : S → (Fin n → F)) : Prop :=
  ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
    dist (((Cslib.Probability.PMF.uniformOfFintype S).map G).map (fun x ↦ MvPolynomial.eval x f))
      ((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map (fun x ↦ MvPolynomial.eval x f)) ≤
      ε

/-- Half-$L^1$ sum characterization of `IsPolyPRG`. -/
theorem isPolyPRG_iff_sum_abs {F : Type*} [Field F] [Fintype F]
    {S : Type*} [Fintype S] [Nonempty S] (n d : ℕ) (ε : ℝ) (G : S → (Fin n → F)) :
    IsPolyPRG n d ε G ↔
      ∀ f : MvPolynomial (Fin n) F, f.totalDegree ≤ d →
        (1 / 2 : ℝ) * ∑ a : F,
          |(((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            ((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| ≤
          ε := by
  constructor <;> intro h f hf <;> specialize h f hf
  · rw [Cslib.Probability.PMF.dist_eq] at h
    have hcomm :
        ∑ a : F,
          |(((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            ((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| =
        ∑ a : F,
          |((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            (((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| :=
      Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    rw [hcomm]
    linarith
  · rw [Cslib.Probability.PMF.dist_eq]
    have hcomm :
        ∑ a : F,
          |((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            (((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| =
        ∑ a : F,
          |(((Cslib.Probability.PMF.uniformOfFintype (Fin n → F)).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal -
            ((((Cslib.Probability.PMF.uniformOfFintype S).map G).map
              (fun x ↦ MvPolynomial.eval x f)) a).toReal| :=
      Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
    rw [hcomm]
    linarith

/-- A map $H : S \to F^n$ from a nonempty finite seed space $S$ is a hitting set generator with
density $1 - \delta$ for $n$-variate polynomials of total degree at most $d$ over $F$ if every
nonzero polynomial of total degree at most $d$ vanishes on at most a $\delta$-fraction of $S$. -/
@[expose] def IsPolyHSG {F : Type*} [CommSemiring F] {S : Type*} [Fintype S]
    (n d : ℕ) (δ : ℝ) (H : S → (Fin n → F)) : Prop :=
  ∀ f : MvPolynomial (Fin n) F, f ≠ 0 → f.totalDegree ≤ d →
    (Set.ncard {y : S | MvPolynomial.eval (H y) f = 0} : ℝ) / (Fintype.card S : ℝ) ≤ δ

/-- Monotonicity of `IsPolyHSG` in the degree bound and error parameter. -/
theorem IsPolyHSG.mono {F : Type*} [CommSemiring F] {S : Type*} [Fintype S]
    {n d₁ d₂ : ℕ} {δ₁ δ₂ : ℝ} {H : S → (Fin n → F)} (hH : IsPolyHSG n d₂ δ₁ H)
    (hd : d₁ ≤ d₂) (hδ : δ₁ ≤ δ₂) : IsPolyHSG n d₁ δ₂ H :=
  fun f hf hdeg ↦ (hH f hf (hdeg.trans hd)).trans hδ

/-- Finset cardinality form of the HSG vanishing probability bound. -/
theorem IsPolyHSG.card_filter_div_le {F : Type*} [CommSemiring F] [DecidableEq F]
    {S : Type*} [Fintype S] {n d : ℕ} {δ : ℝ} {H : S → (Fin n → F)}
    (hH : IsPolyHSG n d δ H) {f : MvPolynomial (Fin n) F} (hf : f ≠ 0)
    (hdeg : f.totalDegree ≤ d) :
    ((Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
      (Fintype.card S : ℝ) ≤ δ := by
  have hcard :
      Set.ncard {y : S | MvPolynomial.eval (H y) f = 0} =
        (Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext y; simp
  rw [← hcard]
  exact hH f hf hdeg

/-- An HSG is equivalently characterized by the finset filter vanishing fraction. -/
theorem isPolyHSG_iff_card_filter {F : Type*} [CommSemiring F] [DecidableEq F]
    {S : Type*} [Fintype S] (n d : ℕ) (δ : ℝ) (H : S → (Fin n → F)) :
    IsPolyHSG n d δ H ↔
      ∀ f : MvPolynomial (Fin n) F, f ≠ 0 → f.totalDegree ≤ d →
        ((Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
          (Fintype.card S : ℝ) ≤ δ := by
  refine ⟨fun h _ hf hdeg ↦ h.card_filter_div_le hf hdeg, fun h f hf hdeg ↦ ?_⟩
  have hcard :
      Set.ncard {y : S | MvPolynomial.eval (H y) f = 0} =
        (Finset.univ.filter (fun y : S ↦ MvPolynomial.eval (H y) f = 0)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext y; simp
  rw [hcard]
  exact h f hf hdeg

/-! ### 2. Field-Extension Invariance of Density HSGs -/

/-- A density-$(1 - \delta)$ hitting set generator for $n$-variate degree-$\le d$ polynomials over
a field $F$ remains a density-$(1 - \delta)$ hitting set generator over every extension field $K$
of $F$. -/
theorem IsPolyHSG.extension {F K : Type*} [Field F] [Field K] [Algebra F K]
    {S : Type*} [Fintype S] {n d : ℕ} {δ : ℝ} {H : S → (Fin n → F)}
    (hH : IsPolyHSG n d δ H) :
    IsPolyHSG n d δ (fun y i ↦ algebraMap F K (H y i)) := by
  classical
  intro f hf hdeg
  let b := Module.Basis.ofVectorSpace F K
  have hne_coeff : ∃ m : Fin n →₀ ℕ, f.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (MvPolynomial.ext _ _ fun m ↦ by simpa using h m)
  obtain ⟨m₀, hm₀⟩ := hne_coeff
  have hne_coord : ∃ ι, b.repr (f.coeff m₀) ι ≠ 0 := by
    by_contra h
    push Not at h
    exact hm₀ (b.repr.map_eq_zero_iff.mp (Finsupp.ext h))
  obtain ⟨ι, hι⟩ := hne_coord
  let l : K →ₗ[F] F := (Finsupp.lapply ι).comp b.repr.toLinearMap
  let fι : MvPolynomial (Fin n) F :=
    ∑ m ∈ f.support, MvPolynomial.monomial m (l (f.coeff m))
  have hfι_coeff : ∀ m, fι.coeff m = l (f.coeff m) := by
    intro m
    simp only [fι, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro h; exact absurd hm h
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      simp [hkm]
  have hfι_ne : fι ≠ 0 := by
    intro h0
    have := congr_arg (fun p : MvPolynomial (Fin n) F ↦ p.coeff m₀) h0
    rw [hfι_coeff, AddMonoidAlgebra.coeff_zero] at this
    exact hι this
  have hfι_deg : fι.totalDegree ≤ d := by
    refine le_trans ?_ hdeg
    rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
    refine Finset.sup_mono fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [hfι_coeff] at hm
    intro hc0
    exact hm (by rw [hc0, map_zero])
  have heval_eq : ∀ y : S,
      l (MvPolynomial.eval (fun i ↦ algebraMap F K (H y i)) f) = MvPolynomial.eval (H y) fι := by
    intro y
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', map_sum]
    have hsub : fι.support ⊆ f.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff] at hm ⊢
      rw [hfι_coeff] at hm
      intro hc0; exact hm (by rw [hc0, map_zero])
    have hterm : ∀ m : Fin n →₀ ℕ,
        l (f.coeff m * ∏ i : Fin n, algebraMap F K (H y i) ^ m i) =
          l (f.coeff m) * ∏ i : Fin n, H y i ^ m i := by
      intro m
      have hprod : (∏ i : Fin n, algebraMap F K (H y i) ^ m i) =
          algebraMap F K (∏ i : Fin n, H y i ^ m i) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ ↦ (map_pow _ _ _).symm
      rw [hprod, mul_comm (f.coeff m), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hfι_coeff, hterm]
    · intro m _ hm
      rw [hterm, ← hfι_coeff, MvPolynomial.notMem_support_iff.mp hm, zero_mul]
  have hsubset :
      {y : S | MvPolynomial.eval (fun i ↦ algebraMap F K (H y i)) f = 0} ⊆
        {y : S | MvPolynomial.eval (H y) fι = 0} := by
    intro y hy
    change MvPolynomial.eval (H y) fι = 0
    rw [← heval_eq y, hy, map_zero]
  have hncard :
      Set.ncard {y : S | MvPolynomial.eval (fun i ↦ algebraMap F K (H y i)) f = 0} ≤
        Set.ncard {y : S | MvPolynomial.eval (H y) fι = 0} :=
    Set.ncard_le_ncard hsubset (Set.toFinite _)
  refine le_trans ?_ (hH fι hfι_ne hfι_deg)
  gcongr

/-! ### 3. Existence of Optimal-Density Polynomial HSGs Over Finite Fields -/

private noncomputable def boundedMonomials (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Fin d → Option (Fin n))).image
    (fun t ↦ ∑ j : Fin d, match t j with | none => 0 | some i => Finsupp.single i 1)

private lemma mem_boundedMonomials_of_sum_le {n d : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.sum (fun _ e ↦ e) ≤ d) : m ∈ boundedMonomials n d := by
  classical
  have hex : ∀ (k : ℕ) (s : Fin n →₀ ℕ), s.sum (fun _ e ↦ e) ≤ k →
      ∃ t : Fin k → Option (Fin n),
        (∑ j : Fin k, match t j with | none => 0 | some i => Finsupp.single i 1) = s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      refine ⟨Fin.elim0, ?_⟩
      ext i
      have hi : s i = 0 := by
        by_contra hne
        have hmem : i ∈ s.support := Finsupp.mem_support_iff.mpr hne
        have hle := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hmem
        have : s.sum (fun _ e ↦ e) = ∑ j ∈ s.support, s j := rfl
        omega
      simp [hi]
    | succ k ih =>
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        exact ⟨fun _ ↦ none, by simp⟩
      · obtain ⟨i₀, hi₀⟩ : ∃ i, s i ≠ 0 := by
          by_contra h; push Not at h; exact hs0 (Finsupp.ext h)
        let s' : Fin n →₀ ℕ := s - Finsupp.single i₀ 1
        have hs'_add : s' + Finsupp.single i₀ 1 = s := by
          ext j
          simp only [s', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : i₀ = j
          · subst hj; simp only [ite_true]; omega
          · simp [hj]
        have hs'_sum : s'.sum (fun _ e ↦ e) + 1 = s.sum (fun _ e ↦ e) := by
          rw [← hs'_add, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
        obtain ⟨t', ht'⟩ := ih s' (by omega)
        refine ⟨Fin.cons (some i₀) t', ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, ht']
        rw [add_comm]
        exact hs'_add
  obtain ⟨t, ht⟩ := hex d m hm
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩

private lemma card_boundedMonomials_le (n d : ℕ) :
    (boundedMonomials n d).card ≤ (n + 1) ^ d := by
  calc (boundedMonomials n d).card
      ≤ (Finset.univ : Finset (Fin d → Option (Fin n))).card := Finset.card_image_le
    _ = (n + 1) ^ d := by simp [Fintype.card_pi]

private lemma card_boundedMonomials_pos (n d : ℕ) : 0 < (boundedMonomials n d).card :=
  Finset.card_pos.mpr ⟨0, mem_boundedMonomials_of_sum_le (by simp)⟩

private noncomputable def polyCoeffEquiv (F : Type*) [CommSemiring F] (n d : ℕ) :
    {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d} ↪ (boundedMonomials n d → F) where
  toFun f m := f.1.coeff m.1
  inj' := by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ h
    apply Subtype.ext
    ext m
    by_cases hm : m.sum (fun _ e ↦ e) ≤ d
    · exact congr_fun h ⟨m, mem_boundedMonomials_of_sum_le hm⟩
    · have hf0 : f.coeff m = 0 := by
        by_contra hne
        have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : m.sum (fun _ e ↦ e) ≤ f.totalDegree :=
          Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
        omega
      have hg0 : g.coeff m = 0 := by
        by_contra hne
        have hmem : m ∈ g.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : m.sum (fun _ e ↦ e) ≤ g.totalDegree :=
          Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
        omega
      rw [hf0, hg0]

private lemma card_lowDegPolys_le (F : Type*) [Field F] [Fintype F] (n d : ℕ) :
    Nat.card {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d} ≤
      (Fintype.card F) ^ (boundedMonomials n d).card := by
  have : Finite {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d} :=
    Finite.of_injective _ (polyCoeffEquiv F n d).injective
  calc Nat.card {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d}
      ≤ Nat.card (boundedMonomials n d → F) :=
        Nat.card_le_card_of_injective _ (polyCoeffEquiv F n d).injective
    _ = (Fintype.card F) ^ (boundedMonomials n d).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]

private lemma sum_pow_count_eq {α : Type*} [Fintype α] [DecidableEq α]
    (M : ℕ) (Z : Finset α) (c : ℝ) :
    ∑ H : Fin M → α, c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card =
      ((Z.card : ℝ) * c + ((Fintype.card α - Z.card : ℕ) : ℝ)) ^ M := by
  have hterm : ∀ H : Fin M → α,
      c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card =
        ∏ y : Fin M, if H y ∈ Z then c else 1 := fun H ↦ by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin M) (x : α) ↦ if x ∈ Z then c else 1)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have h1 : (Finset.univ.filter (fun x : α ↦ x ∈ Z)).card = Z.card := by
    congr 1; ext x; simp
  have h2 : (Finset.univ.filter (fun x : α ↦ x ∉ Z)).card = Fintype.card α - Z.card := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (p := fun x ↦ x ∈ Z)
    rw [Finset.card_univ, h1] at hadd
    omega
  rw [h1, h2]

private lemma prob_bad_hsg_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d M : ℕ} {δ : ℝ} (hδ : 0 < δ) (hd : 1 ≤ d)
    (hq : 16 * (d : ℝ) / δ ≤ (Fintype.card F : ℝ))
    {f : MvPolynomial (Fin n) F} (hf : f ≠ 0) (hdeg : f.totalDegree ≤ d) :
    ((Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
        δ < ((Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
          (M : ℝ))).card : ℝ) ≤
      ((Fintype.card F : ℝ) ^ n) ^ M *
        Real.exp (- (M : ℝ) * δ *
          (Real.log (δ * (Fintype.card F : ℝ) / (4 * (d : ℝ))) - 1 / 4)) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set Z : Finset (Fin n → F) := Finset.univ.filter (fun x ↦ MvPolynomial.eval x f = 0)
  have hSZ : (Z.card : ℝ) / (q ^ n) ≤ (d : ℝ) / q := by
    have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := F) hf (Finset.univ : Finset F)
    have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset F)) = Finset.univ := by
      ext x; simp
    rw [hpi, Finset.card_univ] at hsz
    have hszR : ((Z.card : ℕ) : ℝ) / (q ^ n) ≤ (f.totalDegree : ℝ) / q := by
      have h1 : (((Z.card : ℚ≥0) / ((Fintype.card F : ℚ≥0) ^ n) : ℚ≥0) : ℝ) ≤
          (((f.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) : ℚ≥0) : ℝ) := by
        exact_mod_cast hsz
      simpa [q] using h1
    exact hszR.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) hq_pos.le)
  set c : ℝ := δ * q / (4 * (d : ℝ))
  have hc_ge : 4 ≤ c := by
    dsimp [c]
    rw [le_div_iff₀ (by positivity)]
    have hq' : 16 * (d : ℝ) ≤ q * δ := (div_le_iff₀ hδ).mp hq
    linarith
  have hc_pos : 0 < c := by linarith
  have hc_ge_one : 1 ≤ c := by linarith
  have hZ_le : (Z.card : ℝ) ≤ q ^ n * ((d : ℝ) / q) := by
    have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
    simpa [mul_comm] using (div_le_iff₀ hqn_pos).mp hSZ
  have hZ_le_card : Z.card ≤ Fintype.card (Fin n → F) := by simpa using Finset.card_le_univ Z
  have hstep :
      (Z.card : ℝ) * c + ((Fintype.card (Fin n → F) - Z.card : ℕ) : ℝ) ≤
        q ^ n * Real.exp (δ / 4) := by
    have hcard_fn : (Fintype.card (Fin n → F) : ℝ) = q ^ n := by simp [q, Fintype.card_pi]
    rw [Nat.cast_sub hZ_le_card, hcard_fn]
    have hlin : (Z.card : ℝ) * c + (q ^ n - (Z.card : ℝ)) =
        q ^ n + (Z.card : ℝ) * (c - 1) := by ring
    rw [hlin]
    have h1 : (Z.card : ℝ) * (c - 1) ≤ q ^ n * ((d : ℝ) / q) * c := by
      have hcm : (Z.card : ℝ) * (c - 1) ≤ (Z.card : ℝ) * c := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hZ_le hc_pos.le
      linarith
    have hcp : (d : ℝ) / q * c = δ / 4 := by
      dsimp [c]; field_simp [hq_pos.ne', hd_pos.ne']
    have h2 : q ^ n + (Z.card : ℝ) * (c - 1) ≤ q ^ n * (1 + δ / 4) := by
      calc q ^ n + (Z.card : ℝ) * (c - 1)
          ≤ q ^ n + q ^ n * ((d : ℝ) / q) * c := by linarith
        _ = q ^ n * (1 + (d : ℝ) / q * c) := by ring
        _ = q ^ n * (1 + δ / 4) := by rw [hcp]
    have hexp : 1 + δ / 4 ≤ Real.exp (δ / 4) := by linarith [Real.add_one_le_exp (δ / 4)]
    exact h2.trans (mul_le_mul_of_nonneg_left hexp (pow_nonneg hq_pos.le n))
  set Bad := Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
    δ < ((Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) /
      (M : ℝ))
  by_cases hM : M = 0
  · subst hM
    have hBad0 : Bad = ∅ := by
      ext H; simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt, Nat.cast_zero, div_zero]
      exact hδ.le
    rw [hBad0, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hmarkov :
        (Bad.card : ℝ) * c ^ ((M : ℝ) * δ) ≤
          ∑ H : Fin M → (Fin n → F),
            c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card := by
      calc (Bad.card : ℝ) * c ^ ((M : ℝ) * δ)
          = ∑ _H ∈ Bad, c ^ ((M : ℝ) * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ H ∈ Bad,
              c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card := by
            refine Finset.sum_le_sum fun H hH ↦ ?_
            have hlt : δ < ((Finset.univ.filter
                (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) / (M : ℝ) :=
              (Finset.mem_filter.mp hH).2
            have hcnt_gt : (M : ℝ) * δ <
                ((Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card : ℝ) := by
              have heq : Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z) =
                  Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0) := by
                ext y; simp [Z]
              rw [heq]
              have := (lt_div_iff₀ hM_pos).mp hlt
              linarith
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hc_ge_one hcnt_gt.le
        _ ≤ ∑ H : Fin M → (Fin n → F),
              c ^ (Finset.univ.filter (fun y : Fin M ↦ H y ∈ Z)).card := by
            refine Finset.sum_le_univ_sum_of_nonneg fun _ ↦ pow_nonneg hc_pos.le _
    rw [sum_pow_count_eq] at hmarkov
    have hpow : ((Z.card : ℝ) * c + ((Fintype.card (Fin n → F) - Z.card : ℕ) : ℝ)) ^ M ≤
        (q ^ n * Real.exp (δ / 4)) ^ M := pow_le_pow_left₀ (by positivity) hstep M
    have hmain : (Bad.card : ℝ) * c ^ ((M : ℝ) * δ) ≤
        (q ^ n) ^ M * Real.exp ((M : ℝ) * (δ / 4)) := by
      calc (Bad.card : ℝ) * c ^ ((M : ℝ) * δ)
          ≤ (q ^ n * Real.exp (δ / 4)) ^ M := hmarkov.trans hpow
        _ = (q ^ n) ^ M * (Real.exp (δ / 4)) ^ M := mul_pow _ _ _
        _ = (q ^ n) ^ M * Real.exp ((M : ℝ) * (δ / 4)) := by rw [← Real.exp_nat_mul]
    have hcrpow : c ^ ((M : ℝ) * δ) = Real.exp ((M : ℝ) * δ * Real.log c) := by
      rw [Real.rpow_def_of_pos hc_pos]; ring_nf
    rw [hcrpow] at hmain
    have hdiv := (le_div_iff₀ (Real.exp_pos _)).mpr hmain
    calc (Bad.card : ℝ)
        ≤ (q ^ n) ^ M * Real.exp ((M : ℝ) * (δ / 4)) / Real.exp ((M : ℝ) * δ * Real.log c) := hdiv
      _ = (q ^ n) ^ M * (Real.exp ((M : ℝ) * (δ / 4)) / Real.exp ((M : ℝ) * δ * Real.log c)) := by
          ring
      _ = (q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)) := by
          rw [← Real.exp_sub]; congr 2; ring

/-- Existence of an optimal-density hitting set generator for $n$-variate degree-$\le d$
polynomials over a finite field of size $q \ge 16 d / \delta$, with explicit constants `C = 16`
and `C' = 6`. -/
theorem exists_optimal_polyHSG_explicit {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1)
    (hq : 16 * (d : ℝ) / δ ≤ (Fintype.card F : ℝ)) :
    ∃ (M : ℕ) (_ : NeZero M) (H : Fin M → (Fin n → F)),
      IsPolyHSG n d δ H ∧
      seedLength (Fin M) ≤
        6 * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) + Real.logb 2 (1 / δ) + 1) := by
  classical
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨1, ⟨by omega⟩, fun _ _ ↦ 0, ?_, ?_⟩
    · rw [isPolyHSG_iff_card_filter]
      intro f _ _
      have hle : (Finset.univ.filter
          (fun y : Fin 1 ↦ MvPolynomial.eval (fun _ ↦ (0 : F)) f = 0)).card ≤
          Fintype.card (Fin 1) := Finset.card_le_univ _
      have h1 : ((Finset.univ.filter
          (fun y : Fin 1 ↦ MvPolynomial.eval (fun _ ↦ (0 : F)) f = 0)).card : ℝ) /
          (Fintype.card (Fin 1) : ℝ) ≤ 1 := by
        rw [div_le_one (by simp)]
        exact_mod_cast hle
      exact h1.trans hδ1
    · have hseed : seedLength (Fin 1) = 0 := by simp [seedLength]
      rw [hseed, le_antisymm hδ_le hδ1, div_one, Real.logb_one, add_zero]
      have hlog_n : 1 ≤ Real.logb 2 (max (n : ℝ) 2) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; simp
      have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      nlinarith
  · push Not at hδ1
    set q : ℝ := (Fintype.card F : ℝ)
    have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    set D : ℕ := (boundedMonomials n d).card
    have hD_pos : 0 < D := card_boundedMonomials_pos n d
    have hD_le : D ≤ (n + 1) ^ d := card_boundedMonomials_le n d
    set M : ℕ := Nat.ceil ((D : ℝ) * 8 * (d : ℝ) / δ ^ 2) + 1
    have hM_pos : 0 < M := Nat.succ_pos _
    have : NeZero M := ⟨hM_pos.ne'⟩
    let PolySet := {f : MvPolynomial (Fin n) F // f.totalDegree ≤ d}
    have : Finite PolySet := Finite.of_injective _ (polyCoeffEquiv F n d).injective
    let _ : Fintype PolySet := Fintype.ofFinite PolySet
    have hcard_poly : (Fintype.card PolySet : ℝ) ≤ q ^ D := by
      have h := card_lowDegPolys_le F n d
      rw [Nat.card_eq_fintype_card] at h
      calc (Fintype.card PolySet : ℝ) ≤ ((Fintype.card F ^ D : ℕ) : ℝ) := by exact_mod_cast h
        _ = q ^ D := by simp [q]
    set c : ℝ := δ * q / (4 * (d : ℝ))
    have hc_ge : 4 ≤ c := by
      dsimp [c]
      rw [le_div_iff₀ (by positivity)]
      have hq' : 16 * (d : ℝ) ≤ q * δ := (div_le_iff₀ hδ).mp hq
      linarith
    have hc_pos : 0 < c := by linarith
    have hlogc_ge : (5 / 4 : ℝ) ≤ Real.log c := by
      have hexp1 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have hexp2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
        rw [Real.exp_neg] at hexp1
        have hpos : 0 < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
        have hmul : (7 / 8 : ℝ) * Real.exp (1 / 8 : ℝ) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hexp1 hpos.le
          rwa [inv_mul_cancel₀ hpos.ne'] at this
        linarith
      have hexp3 : Real.exp (5 / 4 : ℝ) ≤ 4 := by
        have hpow : Real.exp (5 / 4 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ (10 : ℕ) := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        rw [hpow]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le hexp2 10).trans (by norm_num)
      have hlog4 : (5 / 4 : ℝ) ≤ Real.log 4 :=
        (Real.le_log_iff_exp_le (by norm_num)).mpr hexp3
      have hlc : Real.log 4 ≤ Real.log c := Real.log_le_log (by norm_num) hc_ge
      linarith
    have hcoef_pos : 1 ≤ Real.log c - 1 / 4 := by linarith
    have hcoef_half : (1 / 2 : ℝ) * Real.log c ≤ Real.log c - 1 / 4 := by linarith
    have hM_gt : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 < (M : ℝ) := by
      dsimp [M]; push_cast
      linarith [Nat.le_ceil ((D : ℝ) * 8 * (d : ℝ) / δ ^ 2)]
    have hexp_lt : (q ^ D) * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)) < 1 := by
      have hlog_ineq : (D : ℝ) * Real.log q < (M : ℝ) * δ * (Real.log c - 1 / 4) := by
        by_cases hbig : (4 * (d : ℝ) / δ) ^ 2 ≤ q
        · have hc_sqrt : Real.sqrt q ≤ c := by
            have h1 : 4 * (d : ℝ) / δ ≤ Real.sqrt q := by
              rw [Real.le_sqrt (by positivity) hq_pos.le]; exact hbig
            have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
            dsimp [c]
            rw [le_div_iff₀ (by positivity)]
            have h2 : Real.sqrt q * (4 * (d : ℝ)) ≤ q * δ := by
              have h3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg q)
              have h4 : Real.sqrt q * (4 * (d : ℝ) / δ) = Real.sqrt q * (4 * (d : ℝ)) / δ := by
                ring
              rw [h4, div_le_iff₀ hδ, hsq] at h3; exact h3
            linarith
          have hlogc_big : (1 / 2 : ℝ) * Real.log q ≤ Real.log c := by
            have h := Real.log_le_log (Real.sqrt_pos.mpr hq_pos) hc_sqrt
            rw [Real.log_sqrt hq_pos.le] at h; linarith
          have hquarter : (1 / 4 : ℝ) * Real.log q ≤ Real.log c - 1 / 4 := by linarith
          have hMd : 4 * (D : ℝ) < (M : ℝ) * δ := by
            have h1 : (D : ℝ) * 8 * (d : ℝ) / δ < (M : ℝ) * δ := by
              have := mul_lt_mul_of_pos_right hM_gt hδ
              have hsimp : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 * δ = (D : ℝ) * 8 * (d : ℝ) / δ := by
                field_simp [hδ.ne']
              linarith
            have h2 : 4 * (D : ℝ) ≤ (D : ℝ) * 8 * (d : ℝ) / δ := by
              rw [le_div_iff₀ hδ]
              have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
              nlinarith
            linarith
          have hlogq_pos : 0 < Real.log q := by
            apply Real.log_pos
            have h16 : (16 : ℝ) ≤ q := by
              have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              have : 16 ≤ 16 * (d : ℝ) / δ := by rw [le_div_iff₀ hδ]; nlinarith
              linarith
            linarith
          nlinarith
        · push Not at hbig
          have hlogq_le : Real.log q ≤ 8 * (d : ℝ) / δ := by
            have h1 : Real.log q ≤ Real.log ((4 * (d : ℝ) / δ) ^ 2) :=
              Real.log_le_log hq_pos hbig.le
            rw [Real.log_pow] at h1
            have h2 : Real.log (4 * (d : ℝ) / δ) ≤ 4 * (d : ℝ) / δ := by
              linarith [Real.log_le_sub_one_of_pos (show 0 < 4 * (d : ℝ) / δ by positivity)]
            push_cast at h1
            have hmul : 2 * (4 * (d : ℝ) / δ) = 8 * (d : ℝ) / δ := by ring
            linarith
          have hMd : (D : ℝ) * (8 * (d : ℝ) / δ) < (M : ℝ) * δ := by
            have := mul_lt_mul_of_pos_right hM_gt hδ
            have hsimp : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 * δ = (D : ℝ) * (8 * (d : ℝ) / δ) := by
              field_simp [hδ.ne']
            linarith
          have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
          have hDL : (D : ℝ) * Real.log q ≤ (D : ℝ) * (8 * (d : ℝ) / δ) :=
            mul_le_mul_of_nonneg_left hlogq_le hD_nn
          have hMd_pos : 0 < (M : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hM_pos) hδ
          nlinarith
      have hqD : q ^ D = Real.exp ((D : ℝ) * Real.log q) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos, mul_comm]
      rw [hqD, ← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    let BadAll : Finset (Fin M → (Fin n → F)) :=
      (Finset.univ : Finset PolySet).biUnion fun p ↦
        if p.1 = 0 then ∅
        else Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
          δ < ((Finset.univ.filter (fun y : Fin M ↦ MvPolynomial.eval (H y) p.1 = 0)).card : ℝ) /
            (M : ℝ))
    have hBadAll_lt : (BadAll.card : ℝ) < ((q ^ n) ^ M) := by
      have hle1 : (BadAll.card : ℝ) ≤
          ∑ p : PolySet, ((if p.1 = 0 then (∅ : Finset (Fin M → (Fin n → F)))
            else Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
              δ < ((Finset.univ.filter
                (fun y : Fin M ↦ MvPolynomial.eval (H y) p.1 = 0)).card : ℝ) /
                (M : ℝ))).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      have hle2 : ∑ p : PolySet, ((if p.1 = 0 then (∅ : Finset (Fin M → (Fin n → F)))
            else Finset.univ.filter (fun H : Fin M → (Fin n → F) ↦
              δ < ((Finset.univ.filter
                (fun y : Fin M ↦ MvPolynomial.eval (H y) p.1 = 0)).card : ℝ) /
                (M : ℝ))).card : ℝ) ≤
          ∑ _p : PolySet, ((q ^ n) ^ M *
            Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs with hp0
        · simp only [Finset.card_empty, Nat.cast_zero]; positivity
        · exact prob_bad_hsg_le hδ hd hq hp0 p.2
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle2
      have hle3 : (Fintype.card PolySet : ℝ) *
          ((q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) ≤
          (q ^ n) ^ M * (q ^ D * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) := by
        have hpos : 0 ≤ (q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)) := by
          positivity
        calc (Fintype.card PolySet : ℝ) *
              ((q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4)))
            ≤ (q ^ D) * ((q ^ n) ^ M * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) :=
              mul_le_mul_of_nonneg_right hcard_poly hpos
          _ = (q ^ n) ^ M * (q ^ D * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) := by ring
      have hqnM_pos : 0 < (q ^ n) ^ M := pow_pos (pow_pos hq_pos n) M
      calc (BadAll.card : ℝ)
          ≤ (q ^ n) ^ M * (q ^ D * Real.exp (- (M : ℝ) * δ * (Real.log c - 1 / 4))) :=
            (hle1.trans hle2).trans hle3
        _ < (q ^ n) ^ M * 1 := mul_lt_mul_of_pos_left hexp_lt hqnM_pos
        _ = (q ^ n) ^ M := mul_one _
    have hcard_all : Fintype.card (Fin M → (Fin n → F)) = ((Fintype.card F) ^ n) ^ M := by
      simp [Fintype.card_pi]
    have hBadAll_lt_univ : BadAll.card < (Finset.univ : Finset (Fin M → (Fin n → F))).card := by
      rw [Finset.card_univ, hcard_all]
      have h1 : (BadAll.card : ℝ) < (((Fintype.card F ^ n) ^ M : ℕ) : ℝ) := by
        simpa [q] using hBadAll_lt
      exact_mod_cast h1
    obtain ⟨H, -, hH_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hBadAll_lt_univ
    refine ⟨M, inferInstance, H, ?_, ?_⟩
    · rw [isPolyHSG_iff_card_filter]
      intro f hf hdeg
      have hnot : ¬ δ < ((Finset.univ.filter
          (fun y : Fin M ↦ MvPolynomial.eval (H y) f = 0)).card : ℝ) / (M : ℝ) := by
        intro hlt
        apply hH_not_bad
        refine Finset.mem_biUnion.mpr ⟨⟨f, hdeg⟩, Finset.mem_univ _, ?_⟩
        simp only [hf, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt
      simpa [Fintype.card_fin] using not_lt.mp hnot
    · unfold seedLength
      rw [Fintype.card_fin]
      have hM_le : (M : ℝ) ≤ ((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2 := by
        have h1 : (M : ℝ) ≤ (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 + 2 := by
          dsimp [M]; push_cast
          linarith [Nat.ceil_lt_add_one (show 0 ≤ (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 by positivity)]
        have hD_leR : (D : ℝ) ≤ (n + 1 : ℝ) ^ d := by exact_mod_cast hD_le
        have h2 : (D : ℝ) * 8 * (d : ℝ) / δ ^ 2 ≤ ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 := by
          gcongr
        have h3 : (2 : ℝ) ≤ ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          have hpow1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ d := one_le_pow₀ (by linarith)
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
          have hmul1 : (1 : ℝ) ≤ (n + 1 : ℝ) ^ d * (d : ℝ) :=
            one_le_mul_of_one_le_of_one_le hpow1 hd1
          have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
          have h8 : 8 * ((n + 1 : ℝ) ^ d * (d : ℝ)) = ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) := by ring
          linarith
        have hsum : ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 +
            ((n + 1 : ℝ) ^ d) * 8 * (d : ℝ) / δ ^ 2 =
            ((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2 := by ring
        linarith
      have hlogM : Real.logb 2 (M : ℝ) ≤
          Real.logb 2 (((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hM_pos) hM_le
      have hlog_expand : Real.logb 2 (((n + 1 : ℝ) ^ d) * 16 * (d : ℝ) / δ ^ 2) =
          (d : ℝ) * Real.logb 2 (n + 1 : ℝ) + 4 + Real.logb 2 (d : ℝ) +
            2 * Real.logb 2 (1 / δ) := by
        rw [Real.logb_div (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by positivity),
          Real.logb_mul (by positivity) (by norm_num),
          Real.logb_pow, Real.logb_pow,
          show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one (by norm_num),
          Real.logb_div one_ne_zero hδ.ne', Real.logb_one, zero_sub]
        ring
      rw [hlog_expand] at hlogM
      have hlog_n1 : Real.logb 2 (n + 1 : ℝ) ≤ 2 * Real.logb 2 (max (n : ℝ) 2) := by
        have hle : (n + 1 : ℝ) ≤ (max (n : ℝ) 2) ^ (2 : ℕ) := by
          rcases le_total (n : ℝ) 2 with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]; nlinarith
        calc Real.logb 2 (n + 1 : ℝ)
            ≤ Real.logb 2 ((max (n : ℝ) 2) ^ (2 : ℕ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
          _ = 2 * Real.logb 2 (max (n : ℝ) 2) := by rw [Real.logb_pow]; ring
      have hlog_d : Real.logb 2 (d : ℝ) ≤ (d : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) hd_pos, Real.rpow_natCast]
        exact_mod_cast Nat.lt_two_pow_self.le
      have hlog_m2 : 1 ≤ Real.logb 2 (max (n : ℝ) 2) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; simp
      have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
        Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
      nlinarith

/-- Asymptotic existence of optimal-density polynomial hitting set generators over finite fields. -/
theorem exists_optimal_polyHSG :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (F : Type*) [Field F] [Fintype F] (n d : ℕ), 1 ≤ d →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → C * (d : ℝ) / δ ≤ (Fintype.card F : ℝ) →
          ∃ (M : ℕ) (_ : NeZero M) (H : Fin M → (Fin n → F)),
            IsPolyHSG n d δ H ∧
            seedLength (Fin M) ≤
              C' * ((d : ℝ) * Real.logb 2 (max (n : ℝ) 2) + Real.logb 2 (1 / δ) + 1) :=
  ⟨16, 6, by norm_num, by norm_num, fun _ _ _ _ _ hd _ hδ hδ1 hq ↦
    exists_optimal_polyHSG_explicit hd hδ hδ1 hq⟩

/-! ### 4. Statistical Distance Inequalities and Schwartz–Zippel Fraction Bound -/

private lemma sum_pmf_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have htsum : ∑' a : α, μ a = 1 := μ.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ a ∈ (Finset.univ : Finset α), μ a ≠ ⊤ := fun a _ ↦ PMF.apply_ne_top μ a
  rw [← ENNReal.toReal_sum hne, htsum, ENNReal.toReal_one]

/-- Statistical distance between any two `PMF`s on a finite type is at most `1`. -/
theorem dist_pmf_le_one {α : Type*} [Fintype α] (μ ν : PMF α) : dist μ ν ≤ 1 := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hle : ∑ a : α, |(μ a).toReal - (ν a).toReal| ≤
      ∑ a : α, ((μ a).toReal + (ν a).toReal) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hμ : 0 ≤ (μ a).toReal := ENNReal.toReal_nonneg
    have hν : 0 ≤ (ν a).toReal := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, sum_pmf_toReal, sum_pmf_toReal] at hle
  linarith

/-- One-sided positive-part identity for statistical distance to the uniform distribution:
`dist μ U_α = ∑ a, max 0 (1 / |α| - μ(a))`. -/
theorem dist_uniform_eq_sum_posPart {α : Type*} [Fintype α] [Nonempty α] (μ : PMF α) :
    dist μ (Cslib.Probability.PMF.uniformOfFintype α) =
      ∑ a : α, max 0 (1 / (Fintype.card α : ℝ) - (μ a).toReal) := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hunif : ∀ a : α, ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal =
      1 / (Fintype.card α : ℝ) := fun a ↦ by
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      one_div]
  have hpt : ∀ a : α,
      |(μ a).toReal - ((Cslib.Probability.PMF.uniformOfFintype α) a).toReal| =
        2 * max 0 (1 / (Fintype.card α : ℝ) - (μ a).toReal) -
          (1 / (Fintype.card α : ℝ) - (μ a).toReal) := fun a ↦ by
    rw [hunif, abs_sub_comm]
    rcases le_total (1 / (Fintype.card α : ℝ) - (μ a).toReal) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_left h]; ring
    · rw [abs_of_nonneg h, max_eq_right h]; ring
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one_div,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), sum_pmf_toReal, sub_self, sub_zero]
  ring

/-- Data-processing inequality for statistical distance on finite types. -/
theorem dist_map_le {α β : Type*} [Fintype α] [Fintype β] (μ ν : PMF α) (g : α → β) :
    dist (μ.map g) (ν.map g) ≤ dist μ ν := by
  classical
  rw [Cslib.Probability.PMF.dist_eq, Cslib.Probability.PMF.dist_eq]
  have hmap_toReal : ∀ (ρ : PMF α) (b : β),
      ((ρ.map g) b).toReal = ∑ a ∈ Finset.univ.filter (fun x ↦ g x = b), (ρ a).toReal := by
    intro ρ b
    rw [PMF.map_apply, tsum_fintype]
    have hne : ∀ a ∈ (Finset.univ : Finset α), (if b = g a then ρ a else 0) ≠ ⊤ := fun a _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top ρ a
      · exact ENNReal.zero_ne_top
    rw [ENNReal.toReal_sum hne]
    have hterm : ∀ a : α, (if b = g a then ρ a else 0).toReal =
        if g a = b then (ρ a).toReal else 0 := fun a ↦ by
      by_cases h : g a = b
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hterm]
    rw [← Finset.sum_filter]
  have hsum_le : ∑ b : β, |((μ.map g) b).toReal - ((ν.map g) b).toReal| ≤
      ∑ a : α, |(μ a).toReal - (ν a).toReal| := by
    calc ∑ b : β, |((μ.map g) b).toReal - ((ν.map g) b).toReal|
        = ∑ b : β, |∑ a ∈ Finset.univ.filter (fun x ↦ g x = b), ((μ a).toReal - (ν a).toReal)| :=
          Finset.sum_congr rfl fun b _ ↦ by
            rw [hmap_toReal μ b, hmap_toReal ν b, Finset.sum_sub_distrib]
      _ ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun x ↦ g x = b), |(μ a).toReal - (ν a).toReal| :=
          Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, |(μ a).toReal - (ν a).toReal| :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  linarith

private lemma uniform_map_apply_toReal {X Y : Type*} [Fintype X] [Nonempty X]
    (g : X → Y) (y : Y) :
    open scoped Classical in
    (((Cslib.Probability.PMF.uniformOfFintype X).map g) y).toReal =
      ((Finset.univ.filter fun x : X ↦ g x = y).card : ℝ) / (Fintype.card X : ℝ) := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  have hne : ∀ x ∈ (Finset.univ : Finset X),
      (if y = g x then (Cslib.Probability.PMF.uniformOfFintype X) x else 0) ≠ ⊤ := fun x _ ↦ by
    split_ifs
    · exact PMF.apply_ne_top _ x
    · exact ENNReal.zero_ne_top
  rw [ENNReal.toReal_sum hne]
  have hterm : ∀ x : X,
      (if y = g x then (Cslib.Probability.PMF.uniformOfFintype X) x else 0).toReal =
        if g x = y then (1 : ℝ) / (Fintype.card X : ℝ) else 0 := fun x ↦ by
    by_cases h : g x = y
    · simp only [h, ↓reduceIte]
      rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, one_div]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one_div]

/-- Convexity of statistical distance over a product seed space `α × β`. -/
theorem dist_prod_map_le {α β γ : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] (F : α → β → γ) (ν : PMF γ) :
    dist ((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) ν ≤
      (1 / (Fintype.card α : ℝ)) *
        ∑ a : α, dist ((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) ν := by
  classical
  rw [Cslib.Probability.PMF.dist_eq]
  have hcardA_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardB_pos : (0 : ℝ) < (Fintype.card β : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have havg : ∀ c : γ,
      (((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) c).toReal =
        (1 / (Fintype.card α : ℝ)) *
          ∑ a : α, (((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal := by
    intro c
    rw [uniform_map_apply_toReal]
    simp_rw [uniform_map_apply_toReal]
    rw [← Finset.sum_div, Fintype.card_prod, Nat.cast_mul]
    have hcard_eq : (Finset.univ.filter fun p : α × β ↦ F p.1 p.2 = c).card =
        ∑ a : α, (Finset.univ.filter fun b : β ↦ F a b = c).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := Finset.univ.filter fun p : α × β ↦ F p.1 p.2 = c)
        (t := (Finset.univ : Finset α)) (fun _ _ ↦ Finset.mem_univ _)
      rw [h1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hpa⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa ▸ (Finset.mem_filter.mp hp1).2⟩
      · intro p₁ hp₁ p₂ hp₂ h2
        exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h2
      · intro b hb
        exact ⟨(a, b), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩, rfl⟩
    rw [hcard_eq, Nat.cast_sum]
    field_simp [hcardA_pos.ne', hcardB_pos.ne']
  have hsum_le : ∑ c : γ,
      |(((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) c).toReal -
          (ν c).toReal| ≤
      (1 / (Fintype.card α : ℝ)) *
        ∑ a : α, ∑ c : γ,
          |(((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal - (ν c).toReal| := by
    calc ∑ c : γ,
          |(((Cslib.Probability.PMF.uniformOfFintype (α × β)).map (fun p ↦ F p.1 p.2)) c).toReal -
              (ν c).toReal|
        = ∑ c : γ,
            |(1 / (Fintype.card α : ℝ)) *
              ∑ a : α, ((((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal -
                (ν c).toReal)| := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [havg c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_sub, ← mul_assoc, one_div_mul_cancel hcardA_pos.ne', one_mul]
      _ ≤ ∑ c : γ,
            (1 / (Fintype.card α : ℝ)) *
              ∑ a : α, |(((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal -
                (ν c).toReal| := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hcardA_pos)]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ = (1 / (Fintype.card α : ℝ)) *
            ∑ a : α, ∑ c : γ,
              |(((Cslib.Probability.PMF.uniformOfFintype β).map (F a)) c).toReal -
                (ν c).toReal| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Cslib.Probability.PMF.dist_eq]
  rw [← Finset.sum_div]
  linarith

/-- Mapping a uniform distribution through a bijection preserves the pushforward distribution. -/
theorem map_uniformOfFintype_comp_equiv {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) (g : β → γ) :
    (Cslib.Probability.PMF.uniformOfFintype α).map (fun a ↦ g (e a)) =
      (Cslib.Probability.PMF.uniformOfFintype β).map g := by
  classical
  ext c
  rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  have hcard : Fintype.card α = Fintype.card β := Fintype.card_congr e
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, hcard]

/-- Real-valued Schwartz–Zippel vanishing fraction bound over any finite field. -/
theorem schwartz_zippel_fraction {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    {P : MvPolynomial (Fin n) F} (hP : P ≠ 0) :
    ((Finset.univ.filter fun x : Fin n → F ↦ MvPolynomial.eval x P = 0).card : ℝ) /
      (Fintype.card (Fin n → F) : ℝ) ≤
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := F) hP (Finset.univ : Finset F)
  have hpi : Fintype.piFinset (fun _ : Fin n ↦ (Finset.univ : Finset F)) = Finset.univ := by
    ext x; simp
  rw [hpi, Finset.card_univ] at hsz
  have hcard : (Fintype.card (Fin n → F) : ℝ) = (Fintype.card F : ℝ) ^ n := by
    simp [Fintype.card_pi]
  rw [hcard]
  have h1 : (((Finset.univ.filter fun x : Fin n → F ↦ MvPolynomial.eval x P = 0).card : ℚ≥0) /
      ((Fintype.card F : ℚ≥0) ^ n) : ℚ≥0) ≤
      ((P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0)) := hsz
  have h2 : (((((Finset.univ.filter fun x : Fin n → F ↦ MvPolynomial.eval x P = 0).card : ℚ≥0) /
      ((Fintype.card F : ℚ≥0) ^ n) : ℚ≥0) : ℝ)) ≤
      ((((P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) : ℚ≥0) : ℝ)) :=
    NNRat.cast_le.mpr h1
  simpa using h2

end CslibFrontier.Computability.Circuit.Arithmetic.HittingSet
